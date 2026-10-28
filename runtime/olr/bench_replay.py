#!/usr/bin/env python3
"""Compare renderer programs on recorded ticks, checking outputs before timing.

Run under the machine's benchmark queue. Traces may contain private page text;
the JSON report contains only hashes, counts and timings, never page contents.

python bench_replay.py --tool olr_tool.exe --program before=before.olc \
    --program after=after.olc --trace history=history.ticks --output report.json
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import time


def named(value):
    name, sep, path = value.partition("=")
    if not sep or not name or not path:
        raise argparse.ArgumentTypeError("expected NAME=PATH")
    return name, str(Path(path).resolve())


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run(tool, program, trace, env, outputs=False):
    start = time.perf_counter()
    result = subprocess.run(
        [tool, program, trace] + ([] if outputs else ["none"]),
        env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True,
    )
    elapsed = (time.perf_counter() - start) * 1000
    ticks, facts = [], []
    for line in result.stdout.decode("utf-8").splitlines():
        match = re.fullmatch(r"tick (\d+): ([\d.]+) ms, (\d+) outputs, (\d+) state facts", line)
        if match:
            ticks.append({"tick": int(match[1]), "ms": float(match[2]), "outputs": int(match[3])})
            facts.append([])
        elif line.startswith("  ") and facts:
            facts[-1].append(line)
        elif line.strip():
            raise RuntimeError("unexpected renderer output: " + line[:160])
    if not ticks or any(t["tick"] != i + 1 for i, t in enumerate(ticks)):
        raise RuntimeError("incomplete tick sequence")
    if outputs and any(len(f) != t["outputs"] for f, t in zip(facts, ticks)):
        raise RuntimeError("output count mismatch")
    hashes = [hashlib.sha256("\n".join(sorted(f)).encode()).hexdigest() for f in facts] if outputs else []
    return ticks, hashes, elapsed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tool", required=True)
    p.add_argument("--runner", type=named, action="append", default=[],
                   help="NAME=TOOL overrides --tool for one program (compare runtimes)")
    p.add_argument("--program", type=named, action="append", required=True)
    p.add_argument("--trace", type=named, action="append", required=True)
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--warmup", type=int, default=1)
    p.add_argument("--fast", action="store_true", help="measure the optional unverified evaluator")
    p.add_argument("--output", required=True)
    args = p.parse_args()
    if args.rounds < 1 or args.warmup < 0:
        p.error("rounds must be positive and warmup nonnegative")
    for values in (args.program, args.trace, args.runner):
        if len(dict(values)) != len(values):
            p.error("names must be unique")
    tool = str(Path(args.tool).resolve())
    runners = dict(args.runner)
    if set(runners) - dict(args.program).keys():
        p.error("runner names must match program names")
    runners = {n: runners.get(n, tool) for n, _ in args.program}
    env = {k: v for k, v in os.environ.items() if not k.startswith("OLR_") and k != "OL_FAST"}
    env.update(OL_IVM="1", OLR_INCR="1")
    if args.fast:
        env["OLR_FAST"] = "1"
    report = {"platform": platform.platform(), "evaluator": "fast" if args.fast else "verified",
              "tools_sha256": {n: sha(f) for n, f in runners.items()},
              "rounds": args.rounds, "warmup": args.warmup,
              "programs": {n: sha(f) for n, f in args.program}, "traces": {}}
    for trace_name, trace in args.trace:
        data = {"sha256": sha(trace), "outputs_equal": True, "programs": {}}
        reference = None
        for name, program in args.program:
            ticks, hashes, _ = run(runners[name], program, trace, env, outputs=True)
            if reference is None:
                reference = hashes
            if hashes != reference:
                changed = [i + 1 for i in range(max(len(hashes), len(reference)))
                           if hashes[i:i+1] != reference[i:i+1]]
                raise RuntimeError(f"{trace_name}/{name}: output differs at ticks {changed[:20]}")
            data["programs"][name] = {"output_hashes": hashes, "samples": []}
        print(f"{trace_name}: all outputs agree on {len(reference)} ticks", flush=True)
        for repeat in range(args.warmup + args.rounds):
            order = args.program if repeat % 2 == 0 else list(reversed(args.program))
            for name, program in order:
                ticks, _, elapsed = run(runners[name], program, trace, env)
                if len(ticks) != len(reference):
                    raise RuntimeError("tick count changed while timing")
                if repeat >= args.warmup:
                    data["programs"][name]["samples"].append({"ticks": ticks, "wall_ms": elapsed})
        for name, _ in args.program:
            entry = data["programs"][name]
            entry["tick_medians_ms"] = [statistics.median(s["ticks"][i]["ms"] for s in entry["samples"])
                                        for i in range(len(reference))]
            entry["median_total_ms"] = statistics.median(sum(t["ms"] for t in s["ticks"]) for s in entry["samples"])
            entry["median_wall_ms"] = statistics.median(s["wall_ms"] for s in entry["samples"])
            hot = sorted(enumerate(entry["tick_medians_ms"], 1), key=lambda t: t[1], reverse=True)[:6]
            print(f"  {name}: total {entry['median_total_ms']:.1f} ms; hottest ticks {hot}", flush=True)
        report["traces"][trace_name] = data
        Path(args.output).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
