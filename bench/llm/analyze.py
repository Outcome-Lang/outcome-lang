"""Summarize an epoch: python bench/llm/analyze.py bench/llm/runs/epoch-NN [--no-append]

Reads every run under the epoch directory (each has summary.json, events.jsonl,
hidden_test.json), writes epoch-NN/results.jsonl (one line per run) and summary.md,
and appends the per-model aggregate to bench/llm/results.jsonl (replacing any earlier
lines for the same epoch).
"""
import glob, json, os, re, statistics, sys

HERE = os.path.dirname(os.path.abspath(__file__))

# First-error categories of `ol check` output, in the order they are tried.
CATEGORIES = [
    ("proof_key", r"cannot prove key"),
    ("proof_answers", r"cannot prove answers|no rule answers"),
    ("proof_property", r"cannot prove (this property|always)"),
    ("proof_other", r"cannot prove|gave up"),
    ("module", r"no module"),
    ("unbound", r"unbound variable|unknown (function|relation)|not declared|undeclared"),
    ("tuple", r"pairs only|only pairs|tuples nest"),
    ("type", r"type|expects|but this is|mismatch"),
    ("strata", r"recursion|stratif"),
    ("parse", r"expected|unexpected|syntax|parse|lex"),
]

def categorize(out):
    body = out.split("\n", 1)[1] if out.startswith("exit code") else out
    if out.startswith("exit code 0"): return "ok"
    for name, pat in CATEGORIES:
        if re.search(pat, body): return name
    return "other"

def run_metrics(d):
    s = json.load(open(os.path.join(d, "summary.json"))) if os.path.exists(os.path.join(d, "summary.json")) else {}
    h = json.load(open(os.path.join(d, "hidden_test.json"))) if os.path.exists(os.path.join(d, "hidden_test.json")) else {}
    events = [json.loads(l) for l in open(os.path.join(d, "events.jsonl"), encoding="utf-8")] if os.path.exists(os.path.join(d, "events.jsonl")) else []
    cost = 0.0
    if os.path.exists(os.path.join(d, "transcript.jsonl")):
        for l in open(os.path.join(d, "transcript.jsonl"), encoding="utf-8"):
            cost += (json.loads(l).get("usage") or {}).get("cost") or 0
    checks = [e for e in events if e["tool"] == "ol_check"]
    cats = [categorize(e["result"]) for e in checks]
    first_ok = next((e["turn"] for e, c in zip(checks, cats) if c == "ok"), None)
    # failed checks before the first clean one (all of them if none): the cost of getting to a proof
    fails_before_ok = next((i for i, c in enumerate(cats) if c == "ok"), len(cats))
    # "compiles": parses, types and binds, so only proofs (or nothing) remain.
    first_compiles = next((e["turn"] for e, c in zip(checks, cats) if c == "ok" or c.startswith("proof")), None)
    passed, total = h.get("passed", 0), h.get("total", 1)
    parts = os.path.normpath(d).split(os.sep)
    return {
        "model": s.get("model"), "task": parts[-2], "trial": parts[-1],
        "passed": passed, "total": total, "score": round(passed / total, 4), "solved": passed == total,
        "proved": bool(h["proved"]) if "proved" in h else any(r["test"] == "check_strict" and r["ok"] for r in h.get("results", [])), "turns": s.get("turns"), "finished": s.get("finished"),
        "checks": len(checks), "fails_before_ok": fails_before_ok, "first_ok_turn": first_ok, "first_compiles_turn": first_compiles,
        "errors": {c: cats.count(c) for c in sorted(set(cats)) if c != "ok"},
        "prompt_tokens": (s.get("usage") or {}).get("prompt_tokens"), "completion_tokens": (s.get("usage") or {}).get("completion_tokens"),
        "cost": round(cost, 4), "seconds": s.get("seconds"),
        "failed_tests": [r["test"] for r in h.get("results", []) if not r["ok"]],
        "infra_error": s.get("infra_error") if s else "no summary",
    }

def aggregate(runs, max_turns):
    def med(xs): return statistics.median(xs) if xs else None
    return {
        "runs": len(runs),
        "solve_rate": round(sum(r["solved"] for r in runs) / len(runs), 3),
        "mean_score": round(statistics.mean(r["score"] for r in runs), 3),
        "proved_rate": round(sum(r["proved"] for r in runs) / len(runs), 3),
        # Turn of the first clean `ol check --strict`; a run that never gets one counts as max_turns.
        "median_turns_to_proved": med([r["first_ok_turn"] if r["first_ok_turn"] is not None else max_turns for r in runs]),
        "mean_fails_before_proved": round(statistics.mean(r["fails_before_ok"] for r in runs), 2),
        "median_turns_to_compile": med([r["first_compiles_turn"] if r["first_compiles_turn"] is not None else max_turns for r in runs]),
        "mean_cost": round(statistics.mean(r["cost"] for r in runs), 3),
        "median_seconds": med([r["seconds"] for r in runs if r["seconds"] is not None]),
        "errors": {c: sum(r["errors"].get(c, 0) for r in runs) for c in sorted({c for r in runs for c in r["errors"]})},
    }

def main():
    edir = sys.argv[1].rstrip("/\\")
    meta = json.load(open(os.path.join(edir, "epoch.json")))
    every = [run_metrics(os.path.dirname(p)) for p in sorted(glob.glob(os.path.join(edir, "*", "*", "t*", "stdout.log")))]
    # Runs the API broke (after run_epoch.py's retries) say nothing about the model: left out, and counted.
    runs = [r for r in every if not r["infra_error"]]
    dropped = len(every) - len(runs)
    with open(os.path.join(edir, "results.jsonl"), "w") as f:
        for r in runs: f.write(json.dumps(r) + "\n")
    lines = [f"# Epoch {meta['n']}: {meta['label']}", "",
             f"commit {meta['commit']}{' (dirty)' if meta.get('dirty') else ''}, harness v{meta['harness']}, "
             f"{meta['trials']} trials, max {meta['max_turns']} turns"
             + (f", {dropped} runs left out for API failures" if dropped else ""), ""]
    agg_lines = []
    # The epoch's fal models, then any run by other means (Claude Code subagents: bench/llm/subagent/).
    models = meta["models"] + sorted({r["model"] for r in runs if r["model"] and r["model"] not in meta["models"]})
    for model in models:
        mr = [r for r in runs if r["model"] == model]
        if not mr: continue
        a = aggregate(mr, meta["max_turns"])
        per_task = {t: aggregate([r for r in mr if r["task"] == t], meta["max_turns"]) for t in meta["tasks"] if any(r["task"] == t for r in mr)}
        agg_lines.append({"epoch": meta["n"], "label": meta["label"], "commit": meta["commit"], "harness": meta["harness"],
                          "model": model, **a, "tasks": per_task})
        lines += [f"## {model}", "",
                  f"solve rate **{a['solve_rate']:.0%}**, mean hidden-test score {a['mean_score']:.0%}, proved {a['proved_rate']:.0%}, "
                  f"failed checks before a proof {a['mean_fails_before_proved']} (mean), "
                  f"median turns to proved {a['median_turns_to_proved']}, to compile {a['median_turns_to_compile']}, "
                  f"mean cost ${a['mean_cost']}, median {a['median_seconds']} s", "",
                  "| task | runs | solve | score | proved | failed checks before a proof | turns to proved |", "|---|---|---|---|---|---|---|"]
        for t, ta in per_task.items():
            lines.append(f"| {t} | {ta['runs']} | {ta['solve_rate']:.0%} | {ta['mean_score']:.0%} | {ta['proved_rate']:.0%} | {ta['mean_fails_before_proved']} | {ta['median_turns_to_proved']} |")
        lines += ["", "first errors of failed `ol check` runs: " + ", ".join(f"{k} {v}" for k, v in sorted(a["errors"].items(), key=lambda kv: -kv[1])), ""]
    open(os.path.join(edir, "summary.md"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    if "--no-append" not in sys.argv:
        path = os.path.join(HERE, "results.jsonl")
        old = [l for l in open(path)] if os.path.exists(path) else []
        old = [l for l in old if l.strip() and json.loads(l)["epoch"] != meta["n"]]
        with open(path, "w") as f:
            f.writelines(old)
            for a in agg_lines: f.write(json.dumps(a) + "\n")

if __name__ == "__main__":
    main()
