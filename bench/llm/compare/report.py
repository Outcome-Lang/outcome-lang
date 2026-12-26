"""Tables from the finished runs: python report.py [--copy]   (--copy keeps results.jsonl here)

Decided before the first scored run:
- Main measure (change series): of the programs that pass their own `check`, and so would
  ship, how many break a stated rule (seen in the server's answers, or a trap scenario fails).
- Second: programs that answer everything right (every scenario and random request).
- A program that does not pass `check` counts as not shipped, and not as right.
"""
import glob, json, os, statistics as st, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import runner
runs = [json.load(open(f, encoding="utf-8")) for f in glob.glob(os.path.join(runner.RUNS, "**", "result.json"), recursive=True)]
runs = [r for r in runs if not r["run"].endswith(("/t0", "/pilot"))]  # the pilot is not scored
if "--copy" in sys.argv:
    with open(os.path.join(HERE, "results.jsonl"), "w", encoding="utf-8", newline="\n") as f:
        for r in sorted(runs, key=lambda r: r["run"]): f.write(json.dumps(r) + "\n")
med = lambda xs: st.median(xs) if xs else 0
def cost(rs): return f"{med([r['model']['seconds'] for r in rs]):.0f} s, ${st.mean([r['model']['cost'] or 0 for r in rs]):.2f}, {med([r['model']['tokens_out'] or 0 for r in rs]) / 1000:.1f}k out" if rs else "-"
right = lambda r: r["score"]["ok"] and r["score"]["checked"]

A = [r for r in runs if r["run"].startswith("tasks/")]
if A:
    print("\n### From scratch\n\n| task | arm | right | mean hidden-test score | passed check | failed checks first | median time, mean cost, median output |\n|---|---|---|---|---|---|---|")
    for t in runner.TASKS + ["all"]:
        for arm in ("ol", "ts"):
            rs = [r for r in A if r["arm"] == arm and (t == "all" or r["run"].split("/")[1] == t)]
            if rs: print(f"| {t} | {arm} | {sum(map(right, rs))}/{len(rs)} | {st.mean(r['score']['passed'] / max(1, r['score']['total']) for r in rs):.3f} | {sum(r['score']['checked'] for r in rs)}/{len(rs)} | {st.mean(r['model']['failed_checks_before_ok'] for r in rs):.1f} | {cost(rs)} |")
    for r in A:
        if not right(r): print("  -", r["run"], "checked" if r["score"]["checked"] else "NOT CHECKED", r["score"]["failed"][:6])

B = [r for r in runs if r["run"].startswith("office/")]
def trap_fails(r): return [k for k, v in r["score"]["scenarios"].items() if v["trap"] and not v["ok"]]
def breaks(r): return bool(r["score"]["rules_broken"] or trap_fails(r))
if B:
    print("\n### A series of changes\n\n| after | arm | passed check | ships and breaks a rule | right | failed checks first | median time, mean cost, median output |\n|---|---|---|---|---|---|---|")
    for k, name in enumerate(["the first version"] + runner.CHANGES + ["all"]):
        for arm in ("ol", "ts"):
            rs = [r for r in B if r["arm"] == arm and (name == "all" or r["run"].endswith(f"/s{k}"))]
            ship = [r for r in rs if r["score"]["checked"]]
            if rs: print(f"| {name} | {arm} | {len(ship)}/{len(rs)} | {sum(map(breaks, ship))}/{len(ship)} | {sum(map(right, rs))}/{len(rs)} | {st.mean(r['model']['failed_checks_before_ok'] for r in rs):.1f} | {cost(rs)} |")
    print("\nWhat went wrong, where it first shows in each chain:")
    seen = set()
    for r in sorted(B, key=lambda r: r["run"]):
        s, c = r["score"], r["run"].rsplit("/", 1)[0]
        bad = [k for k, v in s["scenarios"].items() if not v["ok"]] + s["rules_broken"] + (["random requests differ"] if any(s["random"]) else []) + ([] if s["checked"] else ["does not pass check"]) + ([] if s["up"] else ["does not start"])
        new = [b for b in bad if (c, b) not in seen]; seen |= {(c, b) for b in bad}
        if new: print("  -", r["run"], new)
print("\nruns:", len(runs), " total cost at API prices: $%.2f" % sum(r["model"]["cost"] or 0 for r in runs), " denied tool calls:", sum(r["model"]["denied"] for r in runs))
