#!/usr/bin/env python3
"""Download HK TD GTFS static feed and MTR open data CSVs to emit data.json and mtr_fares.json."""

from __future__ import annotations

import csv
import io
import json
import math
import os
import re
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from typing import Dict, Iterator, List, Optional, Set, Tuple

GTFS_URL = "https://static.data.gov.hk/td/pt-headway-en/gtfs.zip"
OUTPUT_PATH = "data.json"

MTR_LINES_CSV_URL = "https://opendata.mtr.com.hk/data/mtr_lines_and_stations.csv"
MTR_FARES_CSV_URL = "https://opendata.mtr.com.hk/data/mtr_lines_fares.csv"
MTR_OUTPUT_PATH = "mtr_fares.json"

LANDSD_SEARCH_ENDPOINTS = [
    "https://www.map.gov.hk/gs/api/v1.0.0/locationSearch",
    "https://geodata.gov.hk/gs/api/v1.0.0/locationSearch",
]

USER_AGENT = "Traffic-price-counter-B1-Lite/1.0 (+https://github.com/rickychan633-blip/Traffic-price-counter)"
DOWNLOAD_TIMEOUT = 120
SEARCH_TIMEOUT = 8
MAX_RETRIES = 3

BR_RE = re.compile(r"<br\s*/?>", re.IGNORECASE)
WS_RE = re.compile(r"\s+")

LINE_NAMES = {
    "EAL": "東鐵綫",
    "TML": "屯馬綫",
    "ISL": "港島綫",
    "TWL": "荃灣綫",
    "KTL": "觀塘綫",
    "TKL": "將軍澳綫",
    "TCL": "東涌綫",
    "SIL": "南港島綫",
    "DRL": "迪士尼綫",
}

# Verified WGS84 fallback coords ONLY used if both LandsD API and GTFS stop matching fail
FALLBACK_MTR_COORDS: Dict[str, Tuple[float, float]] = {
    "LOW": (22.52828, 114.11333),
    "LMC": (22.51448, 114.06592),
    "RAC": (22.39871, 114.20286),
    "DIS": (22.31552, 114.04504),
    "SUN": (22.33185, 114.02892),
    "HIK": (22.36463, 114.17076),
    "KAT": (22.33036, 114.19972),
    "SUW": (22.32578, 114.18716),
    "TKW": (22.31731, 114.18749),
    "EXC": (22.28162, 114.17538),
    "MOS": (22.42473, 114.23143),
    "WKS": (22.42897, 114.24391),
    "HEO": (22.41748, 114.22596),
    "CKT": (22.37466, 114.18625),
    "SHT": (22.38275, 114.18757),
    "TAW": (22.37305, 114.17869),
    "CEN": (22.28199, 114.15813),
    "ADM": (22.27900, 114.16457),
    "HOK": (22.28496, 114.15808),
    "TST": (22.29755, 114.17221),
    "ETS": (22.29553, 114.17527),
}


def clean_text(value: str) -> str:
    text = BR_RE.sub(" ", value or "")
    return WS_RE.sub(" ", text).strip()


def normalize_zh(text: str) -> str:
    # MTR CSV uses 茘 (U+8318) while LandsD map.gov.hk uses 荔 (U+8354)
    return (text or "").replace("\u8318", "\u8354").strip()


def hk80_to_wgs84(easting: float, northing: float) -> Tuple[float, float]:
    """Convert HK1980 Grid (EPSG:2326) easting/northing to WGS84 (lat, lon)."""
    a = 6378388.0
    f = 1.0 / 297.0
    e2 = 2.0 * f - f * f
    e4 = e2 * e2
    e6 = e4 * e2
    deg = math.pi / 180.0

    lat0 = 22.31213333333334 * deg
    lon0 = 114.1785555555556 * deg
    k0 = 1.0
    e0 = 836694.05
    n0 = 819069.8

    m0 = a * (
        (1.0 - e2 / 4.0 - 3.0 * e4 / 64.0 - 5.0 * e6 / 256.0) * lat0
        - (3.0 * e2 / 8.0 + 3.0 * e4 / 32.0 + 45.0 * e6 / 1024.0) * math.sin(2.0 * lat0)
        + (15.0 * e4 / 256.0 + 45.0 * e6 / 1024.0) * math.sin(4.0 * lat0)
        - (35.0 * e6 / 3072.0) * math.sin(6.0 * lat0)
    )

    m = m0 + (northing - n0) / k0
    mu = m / (a * (1.0 - e2 / 4.0 - 3.0 * e4 / 64.0 - 5.0 * e6 / 256.0))
    sqrt_term = math.sqrt(1.0 - e2)
    e1 = (1.0 - sqrt_term) / (1.0 + sqrt_term)

    phi1 = (
        mu
        + (3.0 * e1 / 2.0 - 27.0 * (e1 ** 3) / 32.0) * math.sin(2.0 * mu)
        + (21.0 * (e1 ** 2) / 16.0 - 55.0 * (e1 ** 4) / 32.0) * math.sin(4.0 * mu)
        + (151.0 * (e1 ** 3) / 96.0) * math.sin(6.0 * mu)
        + (1097.0 * (e1 ** 4) / 512.0) * math.sin(8.0 * mu)
    )

    sin_p = math.sin(phi1)
    cos_p = math.cos(phi1)
    tan_p = math.tan(phi1)
    ep2 = e2 / (1.0 - e2)

    n1 = a / math.sqrt(1.0 - e2 * sin_p * sin_p)
    t1 = tan_p * tan_p
    c1 = ep2 * cos_p * cos_p
    r1 = (a * (1.0 - e2)) / ((1.0 - e2 * sin_p * sin_p) ** 1.5)
    d = (easting - e0) / (n1 * k0)

    lat_hk = phi1 - ((n1 * tan_p) / r1) * (
        (d * d) / 2.0
        - ((5.0 + 3.0 * t1 + 10.0 * c1 - 4.0 * c1 * c1 - 9.0 * ep2) * (d ** 4)) / 24.0
        + (
            (61.0 + 90.0 * t1 + 298.0 * c1 + 45.0 * t1 * t1 - 252.0 * ep2 - 3.0 * c1 * c1)
            * (d ** 6)
        )
        / 720.0
    )

    lon_hk = lon0 + (
        d
        - ((1.0 + 2.0 * t1 + c1) * (d ** 3)) / 6.0
        + (
            (5.0 - 2.0 * c1 + 28.0 * t1 - 3.0 * c1 * c1 + 8.0 * ep2 + 24.0 * t1 * t1)
            * (d ** 5)
        )
        / 120.0
    ) / cos_p

    # International 1924 ECEF
    s_l = math.sin(lat_hk)
    c_l = math.cos(lat_hk)
    s_o = math.sin(lon_hk)
    c_o = math.cos(lon_hk)
    v = a / math.sqrt(1.0 - e2 * s_l * s_l)
    x = v * c_l * c_o
    y = v * c_l * s_o
    z = v * (1.0 - e2) * s_l

    # PROJ towgs84=-162.619,-276.959,-161.764,0.067753,-2.24365,-1.15883,-1.09425
    arcsec = math.pi / (180.0 * 3600.0)
    dx, dy, dz = -162.619, -276.959, -161.764
    rx = 0.067753 * arcsec
    ry = -2.24365 * arcsec
    rz = -1.15883 * arcsec
    s = 1.0 + (-1.09425e-6)

    xw = dx + s * (x - rz * y + ry * z)
    yw = dy + s * (rz * x + y - rx * z)
    zw = dz + s * (-ry * x + rx * y + z)

    # WGS84 ECEF -> geodetic
    aw = 6378137.0
    fw = 1.0 / 298.257223563
    e2w = 2.0 * fw - fw * fw
    p = math.hypot(xw, yw)
    lon_w = math.atan2(yw, xw)
    lat_w = math.atan2(zw, p * (1.0 - e2w))
    for _ in range(6):
        vw = aw / math.sqrt(1.0 - e2w * (math.sin(lat_w) ** 2))
        lat_w = math.atan2(zw + e2w * vw * math.sin(lat_w), p)

    return lat_w / deg, lon_w / deg


def download_gtfs_zip(url: str) -> tempfile.SpooledTemporaryFile:
    """Download GTFS zip into a temporary file with retry and backoff."""
    tmp = tempfile.TemporaryFile()
    last_err: Optional[Exception] = None

    for attempt in range(1, MAX_RETRIES + 1):
        try:
            tmp.seek(0)
            tmp.truncate(0)
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=DOWNLOAD_TIMEOUT) as resp:
                while True:
                    chunk = resp.read(1024 * 1024)
                    if not chunk:
                        break
                    tmp.write(chunk)
            size = tmp.tell()
            if size < 1024:
                raise RuntimeError(f"Downloaded zip unexpectedly small: {size} bytes")
            tmp.seek(0)
            print(f"Downloaded {size / (1024 * 1024):.2f} MB from {url} (attempt {attempt})")
            return tmp  # type: ignore[return-value]
        except (urllib.error.URLError, TimeoutError, OSError, RuntimeError) as exc:
            last_err = exc
            print(f"Download attempt {attempt}/{MAX_RETRIES} failed: {exc}", file=sys.stderr)
            if attempt < MAX_RETRIES:
                time.sleep(2**attempt)

    tmp.close()
    raise RuntimeError(f"Failed to download GTFS zip after {MAX_RETRIES} attempts: {last_err}")


def download_text(url: str, timeout: int = 60) -> str:
    last_err: Optional[Exception] = None
    for attempt in range(1, MAX_RETRIES + 1):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = resp.read()
            text = raw.decode("utf-8-sig")
            print(f"Downloaded {len(raw) / 1024:.1f} KB from {url} (attempt {attempt})")
            return text
        except (urllib.error.URLError, TimeoutError, OSError, UnicodeDecodeError) as exc:
            last_err = exc
            print(f"Text download attempt {attempt}/{MAX_RETRIES} failed ({url}): {exc}", file=sys.stderr)
            if attempt < MAX_RETRIES:
                time.sleep(2**attempt)
    raise RuntimeError(f"Failed to download {url} after {MAX_RETRIES} attempts: {last_err}")


def find_member(zf: zipfile.ZipFile, filename: str) -> str:
    target = filename.lower()
    suffix = "/" + target
    for name in zf.namelist():
        lower = name.lower()
        if lower == target or lower.endswith(suffix):
            return name
    raise KeyError(f"GTFS member not found in archive: {filename}")


@contextmanager
def open_csv(
    zf: zipfile.ZipFile, filename: str
) -> Iterator[Tuple[Dict[str, int], csv.reader]]:
    member = find_member(zf, filename)
    with zf.open(member, "r") as raw:
        with io.TextIOWrapper(raw, encoding="utf-8-sig", newline="") as text_io:
            reader = csv.reader(text_io)
            header = next(reader, None)
            if not header:
                raise ValueError(f"Empty CSV file: {filename}")
            col_map = {col.strip(): idx for idx, col in enumerate(header)}
            yield col_map, reader


def parse_stops(zf: zipfile.ZipFile) -> Dict[str, List[object]]:
    stops: Dict[str, List[object]] = {}
    with open_csv(zf, "stops.txt") as (cols, reader):
        i_id = cols["stop_id"]
        i_name = cols["stop_name"]
        i_lat = cols["stop_lat"]
        i_lon = cols["stop_lon"]
        max_idx = max(i_id, i_name, i_lat, i_lon)

        for row in reader:
            if len(row) <= max_idx:
                continue
            stop_id = row[i_id].strip()
            if not stop_id:
                continue
            try:
                lat = float(row[i_lat])
                lon = float(row[i_lon])
            except ValueError:
                continue
            if lat == 0.0 and lon == 0.0:
                continue
            if not (-90.0 <= lat <= 90.0 and -180.0 <= lon <= 180.0):
                continue
            name = clean_text(row[i_name])
            stops[stop_id] = [name, round(lat, 5), round(lon, 5)]
    return stops


def parse_fares(
    zf: zipfile.ZipFile,
) -> Tuple[Dict[Tuple[str, str], float], Dict[str, float]]:
    fare_prices: Dict[str, float] = {}
    with open_csv(zf, "fare_attributes.txt") as (cols, reader):
        i_fare = cols["fare_id"]
        i_price = cols["price"]
        max_idx = max(i_fare, i_price)

        for row in reader:
            if len(row) <= max_idx:
                continue
            fare_id = row[i_fare].strip()
            if not fare_id:
                continue
            try:
                price = float(row[i_price])
            except ValueError:
                continue
            if price < 0.0:
                continue
            fare_prices[fare_id] = price

    route_max_fare: Dict[str, float] = {}
    route_bound_max_fare: Dict[Tuple[str, str], float] = {}

    with open_csv(zf, "fare_rules.txt") as (cols, reader):
        i_fare = cols["fare_id"]
        i_route = cols["route_id"]
        max_idx = max(i_fare, i_route)

        for row in reader:
            if len(row) <= max_idx:
                continue
            fare_id = row[i_fare].strip()
            route_id = row[i_route].strip()
            price = fare_prices.get(fare_id)
            if price is None or not route_id:
                continue
            prev_r = route_max_fare.get(route_id)
            if prev_r is None or price > prev_r:
                route_max_fare[route_id] = price

            prefix = route_id + "-"
            if fare_id.startswith(prefix):
                rem = fare_id[len(prefix) :]
                bound = rem.split("-", 1)[0].strip()
                if bound:
                    key = (route_id, bound)
                    prev_rb = route_bound_max_fare.get(key)
                    if prev_rb is None or price > prev_rb:
                        route_bound_max_fare[key] = price

    # Fallback pass over fare_attributes for any route/bound missing from fare_rules
    fallback_rb: Dict[Tuple[str, str], float] = {}
    fallback_r: Dict[str, float] = {}
    for fare_id, price in fare_prices.items():
        parts = fare_id.split("-")
        if len(parts) < 2:
            continue
        route_id = parts[0].strip()
        bound = parts[1].strip()
        if not route_id or not bound:
            continue
        prev_r = fallback_r.get(route_id)
        if prev_r is None or price > prev_r:
            fallback_r[route_id] = price
        key = (route_id, bound)
        prev_rb = fallback_rb.get(key)
        if prev_rb is None or price > prev_rb:
            fallback_rb[key] = price

    for key, price in fallback_rb.items():
        if key not in route_bound_max_fare:
            route_bound_max_fare[key] = price
    for route_id, price in fallback_r.items():
        if route_id not in route_max_fare:
            route_max_fare[route_id] = price

    return route_bound_max_fare, route_max_fare


def parse_routes(zf: zipfile.ZipFile) -> Dict[str, Tuple[str, str, str]]:
    routes_meta: Dict[str, Tuple[str, str, str]] = {}
    with open_csv(zf, "routes.txt") as (cols, reader):
        i_id = cols["route_id"]
        i_agency = cols["agency_id"]
        i_short = cols["route_short_name"]
        i_long = cols["route_long_name"]
        max_idx = max(i_id, i_agency, i_short, i_long)

        for row in reader:
            if len(row) <= max_idx:
                continue
            route_id = row[i_id].strip()
            if not route_id:
                continue
            num = clean_text(row[i_short])
            agency = clean_text(row[i_agency])
            name = clean_text(row[i_long])
            routes_meta[route_id] = (num, agency, name)
    return routes_meta


def parse_trips(zf: zipfile.ZipFile) -> Dict[str, Tuple[str, str]]:
    trip_to_rb: Dict[str, Tuple[str, str]] = {}
    with open_csv(zf, "trips.txt") as (cols, reader):
        i_route = cols["route_id"]
        i_trip = cols["trip_id"]
        max_idx = max(i_route, i_trip)

        for row in reader:
            if len(row) <= max_idx:
                continue
            route_id = row[i_route].strip()
            trip_id = row[i_trip].strip()
            if not route_id or not trip_id:
                continue
            bound = "1"
            prefix = route_id + "-"
            if trip_id.startswith(prefix):
                rem = trip_id[len(prefix) :]
                cand = rem.split("-", 1)[0].strip()
                if cand:
                    bound = cand
            else:
                parts = trip_id.split("-")
                if len(parts) >= 2 and parts[0] == route_id and parts[1].strip():
                    bound = parts[1].strip()
            trip_to_rb[trip_id] = (route_id, bound)
    return trip_to_rb


def parse_stop_sequences(
    zf: zipfile.ZipFile,
    trip_to_rb: Dict[str, Tuple[str, str]],
    all_stops: Dict[str, List[object]],
) -> Dict[Tuple[str, str], List[str]]:
    trip_stops: Dict[str, List[Tuple[int, str]]] = defaultdict(list)
    with open_csv(zf, "stop_times.txt") as (cols, reader):
        i_trip = cols["trip_id"]
        i_stop = cols["stop_id"]
        i_seq = cols["stop_sequence"]
        max_idx = max(i_trip, i_stop, i_seq)

        for row in reader:
            if len(row) <= max_idx:
                continue
            trip_id = row[i_trip].strip()
            if trip_id not in trip_to_rb:
                continue
            stop_id = row[i_stop].strip()
            if stop_id not in all_stops:
                continue
            try:
                seq = int(float(row[i_seq]))
            except ValueError:
                continue
            trip_stops[trip_id].append((seq, stop_id))

    best_trip_for_rb: Dict[Tuple[str, str], Tuple[int, str]] = {}
    for trip_id, stops_list in trip_stops.items():
        rb = trip_to_rb[trip_id]
        count = len(stops_list)
        prev = best_trip_for_rb.get(rb)
        if prev is None or count > prev[0] or (count == prev[0] and trip_id < prev[1]):
            best_trip_for_rb[rb] = (count, trip_id)

    sequences: Dict[Tuple[str, str], List[str]] = {}
    for rb, (_, trip_id) in best_trip_for_rb.items():
        ordered = sorted(trip_stops[trip_id], key=lambda item: item[0])
        deduped: List[str] = []
        for _, stop_id in ordered:
            if not deduped or deduped[-1] != stop_id:
                deduped.append(stop_id)
        if len(deduped) >= 2:
            sequences[rb] = deduped

    return sequences


def format_route_name(name: str, bound: str) -> str:
    if bound == "2" and " - " in name and "CIRCULAR" not in name.upper():
        a, b = name.split(" - ", 1)
        return f"{b.strip()} - {a.strip()}"
    return name


def parse_pos_fare(val: Optional[str]) -> Optional[float]:
    if val is None:
        return None
    s = val.strip()
    if not s or s == "-":
        return None
    try:
        num = float(s)
    except ValueError:
        return None
    if num <= 0.0:
        return None
    return round(num, 2)


def parse_mtr_lines_and_stations(
    csv_text: str,
) -> Tuple[Dict[str, Dict[str, object]], Dict[str, List[List[str]]]]:
    station_meta: Dict[str, Dict[str, object]] = {}
    line_dir_seq: Dict[Tuple[str, str], List[Tuple[int, str]]] = defaultdict(list)

    reader = csv.reader(io.StringIO(csv_text))
    next(reader, None)  # skip header

    for row in reader:
        if len(row) < 7:
            continue
        line_code = row[0].strip()
        direction = row[1].strip()
        stop_code = row[2].strip()
        stop_id = row[3].strip()
        name_zh = row[4].strip()
        name_en = row[5].strip()
        seq_str = row[6].strip()

        # Skip AEL because HOK/KOW/TSY use TCL IDs (39/40/42) in mtr_lines_fares.csv
        if not line_code or line_code == "AEL" or not stop_id:
            continue
        try:
            seq = int(float(seq_str))
        except ValueError:
            continue

        entry = station_meta.get(stop_id)
        if entry is None:
            entry = {
                "code": stop_code or stop_id,
                "name_zh": name_zh or name_en,
                "name_en": name_en or name_zh,
                "lines": set(),
            }
            station_meta[stop_id] = entry
        lines_set = entry["lines"]
        assert isinstance(lines_set, set)
        lines_set.add(line_code)
        line_dir_seq[(line_code, direction)].append((seq, stop_id))

    edge_sets: Dict[str, Set[Tuple[str, str]]] = defaultdict(set)
    for (line_code, _direction), items in line_dir_seq.items():
        items.sort(key=lambda pair: pair[0])
        for i in range(len(items) - 1):
            u = items[i][1]
            v = items[i + 1][1]
            if u == v:
                continue
            edge_sets[u].add((v, line_code))
            edge_sets[v].add((u, line_code))

    # Official paid-area / interchange walkway links
    walk_links = [
        ("1", "39"),   # Central <-> Hong Kong
        ("3", "80"),   # Tsim Sha Tsui <-> East Tsim Sha Tsui
    ]
    for u, v in walk_links:
        if u in station_meta and v in station_meta:
            edge_sets[u].add((v, "WALK"))
            edge_sets[v].add((u, "WALK"))

    graph: Dict[str, List[List[str]]] = {
        sid: [[nbr, line] for nbr, line in sorted(edges)]
        for sid, edges in edge_sets.items()
    }
    return station_meta, graph


def parse_mtr_fares(
    csv_text: str,
    station_meta: Dict[str, Dict[str, object]],
) -> Tuple[Set[str], Dict[Tuple[str, str], List[Optional[float]]]]:
    fare_station_ids: Set[str] = set()
    fare_by_pair: Dict[Tuple[str, str], List[Optional[float]]] = {}

    reader = csv.DictReader(io.StringIO(csv_text))
    for raw_row in reader:
        row = {
            (k.strip() if k else ""): (v.strip() if v is not None else "")
            for k, v in raw_row.items()
        }
        src = row.get("SRC_STATION_ID", "")
        dst = row.get("DEST_STATION_ID", "")
        src_name = row.get("SRC_STATION_NAME", "")
        dst_name = row.get("DEST_STATION_NAME", "")
        if not src or not dst:
            continue

        if src not in station_meta:
            station_meta[src] = {
                "code": src,
                "name_zh": src_name or src,
                "name_en": src_name or src,
                "lines": set(),
            }
        if dst not in station_meta:
            station_meta[dst] = {
                "code": dst,
                "name_zh": dst_name or dst,
                "name_en": dst_name or dst,
                "lines": set(),
            }

        fare_station_ids.add(src)
        fare_station_ids.add(dst)
        if src == dst:
            continue

        adt = parse_pos_fare(row.get("OCT_ADT_FARE"))
        if adt is None:
            continue
        std = parse_pos_fare(row.get("OCT_STD_FARE"))
        chd = parse_pos_fare(row.get("OCT_CON_CHILD_FARE"))
        joy = parse_pos_fare(row.get("OCT_JOYYOU_SIXTY_FARE"))
        pwd = parse_pos_fare(row.get("OCT_CON_PWD_FARE"))

        fare_by_pair[(src, dst)] = [adt, std, chd, joy, pwd]

    return fare_station_ids, fare_by_pair


def is_valid_hk_coord(lat: float, lon: float) -> bool:
    return 22.1 <= lat <= 22.6 and 113.8 <= lon <= 114.5


def lookup_landsd_station(
    name_zh: str, name_en: str
) -> Tuple[Optional[Tuple[float, float]], bool]:
    """Return ((lat, lon), had_network_error)."""
    zh = normalize_zh(name_zh)
    queries = []
    if zh:
        queries.append(f"港鐵{zh}站")
        queries.append(f"{zh}站")
    if name_en:
        queries.append(f"{name_en} MTR Station")

    exact_target = f"港鐵{zh}站" if zh else ""
    saw_network_err = False
    saw_http_ok = False

    for q in queries:
        qs = "?q=" + urllib.parse.quote(q)
        for endpoint in LANDSD_SEARCH_ENDPOINTS:
            for ua in ("", USER_AGENT):
                try:
                    req = urllib.request.Request(
                        endpoint + qs,
                        headers={"Accept": "application/json", "User-Agent": ua},
                    )
                    with urllib.request.urlopen(req, timeout=SEARCH_TIMEOUT) as resp:
                        saw_http_ok = True
                        data = json.loads(resp.read().decode("utf-8"))
                    if not isinstance(data, list) or not data:
                        break
                    # Prefer exact station match
                    best_item = None
                    for item in data:
                        if not isinstance(item, dict):
                            continue
                        item_zh = normalize_zh(str(item.get("nameZH", "")))
                        if exact_target and item_zh == exact_target:
                            best_item = item
                            break
                        if best_item is None and zh and "港鐵" in item_zh and zh in item_zh:
                            best_item = item
                    if best_item is None:
                        for item in data:
                            if isinstance(item, dict) and "x" in item and "y" in item:
                                best_item = item
                                break
                    if best_item is not None:
                        try:
                            lat, lon = hk80_to_wgs84(
                                float(best_item["x"]), float(best_item["y"])
                            )
                            if is_valid_hk_coord(lat, lon):
                                return (round(lat, 5), round(lon, 5)), False
                        except (TypeError, ValueError):
                            pass
                    break
                except urllib.error.HTTPError as exc:
                    if exc.code == 403 and ua == "":
                        continue
                    saw_network_err = True
                    break
                except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError):
                    saw_network_err = True
                    break

    return None, (saw_network_err and not saw_http_ok)


def lookup_gtfs_station_coord(
    name_en: str, all_stops: Dict[str, List[object]]
) -> Optional[Tuple[float, float]]:
    en = (name_en or "").strip().upper()
    if not en:
        return None
    esc = re.escape(en)
    pat_station = re.compile(rf"(?:^|[\s\[\]|/]){esc}\s+STATION\b")
    pat_mtr = re.compile(rf"\bMTR\s+{esc}\b")
    hits: List[Tuple[float, float]] = []
    for info in all_stops.values():
        stop_name = str(info[0]).upper()
        if pat_station.search(stop_name) or pat_mtr.search(stop_name):
            lat = float(info[1])  # type: ignore[arg-type]
            lon = float(info[2])  # type: ignore[arg-type]
            if is_valid_hk_coord(lat, lon):
                hits.append((lat, lon))
    if not hits:
        return None
    avg_lat = sum(h[0] for h in hits) / len(hits)
    avg_lon = sum(h[1] for h in hits) / len(hits)
    return round(avg_lat, 5), round(avg_lon, 5)


def resolve_mtr_coords(
    fare_station_ids: Set[str],
    station_meta: Dict[str, Dict[str, object]],
    all_stops: Dict[str, List[object]],
) -> Tuple[Dict[str, Tuple[float, float]], Dict[str, int]]:
    coords: Dict[str, Tuple[float, float]] = {}
    stats = {"landsd": 0, "gtfs_fallback": 0, "static_fallback": 0, "missing": 0}

    net_lock = threading.Lock()
    consecutive_net_failures = 0
    landsd_disabled = False

    def worker(sid: str) -> Tuple[str, Optional[Tuple[float, float]], str]:
        nonlocal consecutive_net_failures, landsd_disabled
        meta = station_meta[sid]
        code = str(meta["code"])
        name_zh = str(meta["name_zh"])
        name_en = str(meta["name_en"])

        with net_lock:
            skip_landsd = landsd_disabled

        if not skip_landsd:
            coord, net_err = lookup_landsd_station(name_zh, name_en)
            if coord is not None:
                with net_lock:
                    consecutive_net_failures = 0
                return sid, coord, "landsd"
            if net_err:
                with net_lock:
                    consecutive_net_failures += 1
                    if consecutive_net_failures >= 5 and not landsd_disabled:
                        landsd_disabled = True
                        print(
                            "LandsD API unreachable repeatedly; switching to GTFS/static fallback.",
                            file=sys.stderr,
                        )
            else:
                with net_lock:
                    consecutive_net_failures = 0

        gtfs_coord = lookup_gtfs_station_coord(name_en, all_stops)
        if gtfs_coord is not None:
            return sid, gtfs_coord, "gtfs_fallback"

        static_coord = FALLBACK_MTR_COORDS.get(code)
        if static_coord is not None:
            return sid, static_coord, "static_fallback"

        return sid, None, "missing"

    sorted_sids = sorted(
        fare_station_ids, key=lambda s: (0, int(s)) if s.isdigit() else (1, s)
    )
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = [pool.submit(worker, sid) for sid in sorted_sids]
        for fut in as_completed(futures):
            sid, coord, source = fut.result()
            stats[source] += 1
            if coord is not None:
                coords[sid] = coord
            else:
                meta = station_meta[sid]
                print(
                    f"WARNING: Missing coord for MTR station {sid} ({meta['code']} / {meta['name_en']})",
                    file=sys.stderr,
                )

    return coords, stats


def build_mtr_fares(all_stops: Dict[str, List[object]], updated_at: str) -> None:
    lines_csv = download_text(MTR_LINES_CSV_URL)
    fares_csv = download_text(MTR_FARES_CSV_URL)

    station_meta, graph = parse_mtr_lines_and_stations(lines_csv)
    fare_station_ids, fare_by_pair = parse_mtr_fares(fares_csv, station_meta)
    coords, coord_stats = resolve_mtr_coords(fare_station_ids, station_meta, all_stops)

    station_order = sorted(
        (sid for sid in fare_station_ids if sid in coords),
        key=lambda s: (0, int(s)) if s.isdigit() else (1, s),
    )
    order_set = set(station_order)

    stations_out: Dict[str, List[object]] = {}
    for sid in station_order:
        meta = station_meta[sid]
        lat, lon = coords[sid]
        lines = sorted(meta["lines"])  # type: ignore[arg-type]
        stations_out[sid] = [
            str(meta["code"]),
            str(meta["name_zh"]),
            str(meta["name_en"]),
            lat,
            lon,
            lines,
        ]

    graph_out: Dict[str, List[List[str]]] = {}
    for sid in station_order:
        adj = graph.get(sid, [])
        pruned = [[nbr, line] for nbr, line in adj if nbr in order_set]
        if pruned:
            graph_out[sid] = pruned

    fares_matrix: List[List[Optional[List[Optional[float]]]]] = []
    asym: Dict[str, List[Optional[float]]] = {}
    non_null_pairs = 0

    for i, si in enumerate(station_order):
        row: List[Optional[List[Optional[float]]]] = []
        for sj in station_order[i + 1 :]:
            f_ij = fare_by_pair.get((si, sj))
            f_ji = fare_by_pair.get((sj, si))
            chosen = f_ij if f_ij is not None else f_ji
            if chosen is not None:
                non_null_pairs += 1
            row.append(chosen)
            if f_ij is not None and f_ji is not None and f_ij != f_ji:
                asym[f"{si}:{sj}"] = f_ij
                asym[f"{sj}:{si}"] = f_ji
        fares_matrix.append(row)

    assert len(station_order) >= 85, f"MTR station count too low: {len(station_order)}"
    assert non_null_pairs >= 3500, f"MTR fare pair count too low: {non_null_pairs}"

    mtr_payload = {
        "updated_at": updated_at,
        "source": MTR_FARES_CSV_URL,
        "fare_fields": ["adult", "student", "child", "joyyou", "pwd"],
        "line_names": LINE_NAMES,
        "station_order": station_order,
        "stations": stations_out,
        "graph": graph_out,
        "fares": fares_matrix,
        "asym": asym,
    }

    with open(MTR_OUTPUT_PATH, "w", encoding="utf-8") as f:
        json.dump(mtr_payload, f, ensure_ascii=False, separators=(",", ":"))

    size_kb = os.path.getsize(MTR_OUTPUT_PATH) / 1024
    print(f"mtr_fares.json updated_at: {updated_at}")
    print(f"mtr stations: {len(station_order)} (coords: {coord_stats})")
    print(f"mtr fare pairs: {non_null_pairs} (asym entries: {len(asym)})")
    print(f"mtr_fares.json size: {size_kb:.1f} KB")


def main() -> None:
    tmp_file = download_gtfs_zip(GTFS_URL)
    try:
        with zipfile.ZipFile(tmp_file, "r") as zf:
            all_stops = parse_stops(zf)
            route_bound_max_fare, route_max_fare = parse_fares(zf)
            routes_meta = parse_routes(zf)
            trip_to_rb = parse_trips(zf)
            sequences = parse_stop_sequences(zf, trip_to_rb, all_stops)
    finally:
        tmp_file.close()

    routes_out: Dict[str, List[object]] = {}
    used_stop_ids: Set[str] = set()
    agencies: Set[str] = set()

    for (route_id, bound), stop_ids in sorted(sequences.items()):
        meta = routes_meta.get(route_id)
        if meta is None:
            continue
        num, agency, raw_name = meta
        name = format_route_name(raw_name, bound)
        fare_val = route_bound_max_fare.get((route_id, bound))
        if fare_val is None:
            fare_val = route_max_fare.get(route_id)
        fare = round(fare_val, 2) if fare_val is not None else None

        rb_key = f"{route_id}-{bound}"
        routes_out[rb_key] = [num, agency, name, fare, stop_ids]
        used_stop_ids.update(stop_ids)
        if agency:
            agencies.add(agency)

    used_stops = {sid: all_stops[sid] for sid in sorted(used_stop_ids) if sid in all_stops}

    assert len(used_stops) > 100 and len(routes_out) > 100, (
        f"Sanity check failed: stops={len(used_stops)}, routes={len(routes_out)}"
    )

    hkt = timezone(timedelta(hours=8))
    updated_at = datetime.now(hkt).isoformat(timespec="seconds")

    payload = {
        "updated_at": updated_at,
        "stops": used_stops,
        "routes": routes_out,
    }

    with open(OUTPUT_PATH, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, separators=(",", ":"))

    size_mb = os.path.getsize(OUTPUT_PATH) / (1024 * 1024)
    print(f"updated_at: {updated_at}")
    print(f"stops: {len(used_stops)}")
    print(f"routes: {len(routes_out)}")
    print(f"agencies ({len(agencies)}): {', '.join(sorted(agencies))}")
    print(f"size: {size_mb:.2f} MB")

    build_mtr_fares(all_stops, updated_at)


if __name__ == "__main__":
    main()
