#!/usr/bin/env python3
"""Summarize completed/failed appbench runs without hiding refusals/timeouts."""
import csv
import json
from pathlib import Path
import re
import sys


def main(directory):
    directory = Path(directory)
    with (directory / "manifest.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    for row in rows:
        log = (directory / row["log"]).read_text(errors="replace")
        lines = [line for line in log.splitlines() if line.startswith("APPBENCH ")]
        fields = dict(re.findall(r"(\w+)=([^\s]+)", lines[-1])) if lines else {}
        rc = int(row["exit_code"])
        row["status"] = "timeout" if rc == 124 else fields.get("status", "error")
        if rc and row["status"] in ("ok", "checked"):
            row["status"] = "error"
        for key in ("median_us", "min_us", "facts", "ticks", "reps", "samples", "checked_ticks"):
            if key in fields:
                row[key] = float(fields[key]) if key.endswith("_us") else int(fields[key])
        if row["status"] in ("ok", "checked") and "median_us" not in row:
            row["status"] = "error"
    (directory / "results.json").write_text(json.dumps(rows, indent=2) + "\n")
    backends = list(dict.fromkeys(row["backend"] for row in rows))
    cases = list(dict.fromkeys((row["profile"], row["scale"]) for row in rows))
    lookup = {(r["profile"], r["scale"], r["backend"]): r for r in rows}
    print("Median microseconds per tick (trace-average batches, **not p95**).\n")
    print("| Profile | Scale | " + " | ".join(backends) + " |")
    print("| --- | ---: | " + " | ".join("---:" for _ in backends) + " |")
    for profile, scale in cases:
        cells = []
        for backend in backends:
            r = lookup.get((profile, scale, backend))
            if r is None:
                cells.append("—")
            elif r["status"] == "ok":
                cells.append(f'{r["median_us"]:,.2f}')
            else:
                cells.append(r["status"])
        print(f"| {profile} | {scale} | " + " | ".join(cells) + " |")
    failed = [r for r in rows if r["status"] not in ("ok", "checked")]
    if failed:
        print("\nRefusals, errors and timeouts have no usable timing; inspect their individual logs.")
    return bool(failed)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
