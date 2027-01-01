#!/usr/bin/env python3
"""Reject missing Lean axiom reports or nonstandard axioms."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}

def read_log(path):
    raw = path.read_bytes()
    if raw.startswith((b"\xff\xfe", b"\xfe\xff")):
        return raw.decode("utf-16")
    if b"\x00" in raw[:200]:
        return raw.decode("utf-16-le")
    return raw.decode("utf-8-sig")

def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python scripts/check_audit.py audit.log")
    expected = (ROOT / "checks/audited-declarations.txt").read_text(encoding="utf-8").splitlines()
    if not expected or len(set(expected)) != len(expected):
        raise SystemExit("Expected declarations list absent or duplicated")
    log = read_log(Path(sys.argv[1]))
    if "sorryAx" in log or re.search(r"declaration uses ['\"]sorry['\"]", log):
        raise SystemExit("Proof hole detected")
    if re.search(r"(?m)(?:^|:\d+:\d+: )error:", log):
        raise SystemExit("Lean reported an error")
    reports = {}
    for match in re.finditer(r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
        decl = match.group(1)
        axioms = {v.strip() for v in (match.group(2) or "").split(",") if v.strip()}
        if axioms - ALLOWED:
            raise SystemExit(f"{decl}: unexpected axioms {sorted(axioms-ALLOWED)}")
        if decl in reports and reports[decl] != axioms:
            raise SystemExit(f"{decl}: inconsistent duplicate reports")
        reports[decl] = axioms
    missing = set(expected) - set(reports)
    if missing:
        raise SystemExit("Missing declarations: " + ", ".join(sorted(missing)))
    print(f"PASS: {len(expected)} expected declarations; standard axioms only")
if __name__ == "__main__":
    main()
