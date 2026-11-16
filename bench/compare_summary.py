"""Summarizes a bench/compare.sh run: OUTDIR/summary.md and results.json.

Each cell is the median over rounds of each launch's median microseconds per
request. A case whose output hash differs from the suite's, or with no timing,
is reported and left out.
"""
import glob, json, os, re, statistics, sys

out = sys.argv[1]
WORKLOADS = ["todo-get-10", "todo-get-100", "todo-get-1000", "todo-post-1000", "reach-200", "report-300x1500"]
COLUMNS = [("Rust", "ol/rust"), ("Node 24", "node/node"), ("Python 3.11", "ol/py"), ("Python 3.13", "py313/py"),
           ("OL Wasm", "ol/wasm"), ("OL interpreter", "ol/incr")]
YARDSTICKS = ["ol/rust", "node/rust", "py313/rust"]
runs, problems = {}, []
for f in sorted(glob.glob(os.path.join(out, "round-*", "*.log"))):
    m = re.match(r"(.+?)-(ol|node|py313)-(rust|node|py|incr|wasm)\.log$", os.path.basename(f))
    text = open(f, errors="replace").read()
    t = re.search(r"median_us=([\d.]+)", text)
    if "DIFFERENT" in text or "WRONG RESPONSE" in text or not t:
        problems.append(f)
        continue
    runs.setdefault(m.group(1), {}).setdefault(m.group(2) + "/" + m.group(3), []).append(float(t.group(1)))
med = {w: {k: statistics.median(v) for k, v in runs.get(w, {}).items()} for w in WORKLOADS}
json.dump({"revision": open(os.path.join(out, "revision.txt")).read().strip(), "unit": "microseconds per request",
           "runs": runs, "medians": med, "problems": problems}, open(os.path.join(out, "results.json"), "w"), indent=1)

def cell(w, k):
    return f"{med[w][k]:.3f}" if k in med[w] else "-"

lines = ["| Workload | " + " | ".join(n for n, _ in COLUMNS) + " |", "| --- |" + " ---: |" * len(COLUMNS)]
for w in WORKLOADS:
    lines.append(f"| {w} | " + " | ".join(cell(w, k) for _, k in COLUMNS) + " |")
lines += ["", "Rust in each container (the yardstick):", "", "| Workload | " + " | ".join(YARDSTICKS) + " |", "| --- |" + " ---: |" * len(YARDSTICKS)]
for w in WORKLOADS:
    lines.append(f"| {w} | " + " | ".join(cell(w, k) for k in YARDSTICKS) + " |")
if problems:
    lines += ["", "Cases left out (wrong output or no timing):"] + [f"- {p}" for p in problems]
open(os.path.join(out, "summary.md"), "w").write("\n".join(lines) + "\n")
print("\n".join(lines))
