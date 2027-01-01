#!/usr/bin/env python3
"""Verify the content-addressed local source closure before Lean compilation."""
from pathlib import Path
import csv
import hashlib
import re

ROOT = Path(__file__).resolve().parents[1]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest().lower()

def main():
    files = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        h, name = line.split("  ", 1)
        f = ROOT / name
        if name in files or f.resolve().parent != ROOT and ROOT not in f.resolve().parents:
            raise SystemExit(f"Invalid source path: {name}")
        if not f.is_file() or digest(f) != h.lower():
            raise SystemExit(f"Hash verification failed: {name}")
        files[name] = h
    rows = list(csv.DictReader((ROOT / "checks/source-closure.csv").open(encoding="utf-8")))
    modules = {r["module"] for r in rows}
    if len(modules) != len(rows):
        raise SystemExit("Duplicate source module")
    for row in rows:
        path = ROOT / row["path"]
        if digest(path) != row["sha256"].lower() or row["path"] not in files:
            raise SystemExit(f"Source ledger mismatch: {row['module']}")
        for d in row["local_imports"].split(";"):
            if d and d not in modules:
                raise SystemExit(f"Missing local import: {row['module']} -> {d}")
    print(f"PASS: {len(files)} files; {len(rows)} local source modules with matching hashes")
if __name__ == "__main__":
    main()
