#!/usr/bin/env python3
"""Download Hong Kong TD GTFS static feed and emit compressed data.json."""

from __future__ import annotations

import csv
import io
import json
import os
import re
import sys
import tempfile
import time
import urllib.error
import urllib.request
import zipfile
from collections import defaultdict
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from typing import Dict, Iterator, List, Optional, Set, Tuple

GTFS_URL = "https://static.data.gov.hk/td/pt-headway-en/gtfs.zip"
OUTPUT_PATH = "data.json"
USER_AGENT = "Traffic-price-counter-B1-Lite/1.0 (+https://github.com/rickychan633-blip/Traffic-price-counter)"
DOWNLOAD_TIMEOUT = 120
MAX_RETRIES = 3

BR_RE = re.compile(r"<br\s*/?>", re.IGNORECASE)
WS_RE = re.compile(r"\s+")


def clean_text(value: str) -> str:
    text = BR_RE.sub(" ", value or "")
    return WS_RE.sub(" ", text).strip()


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


if __name__ == "__main__":
    main()
