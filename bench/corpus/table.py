"""bench/corpus/table.py OUT: the corpus table (markdown) from bench/corpus.sh's
files in OUT: per program, events, whether the carried Wasm kind compiles
it (FUSE 0 / 1), OL_GEN=check agreement of h and w (and equal outputs to
the default kind), trapped steps, and mean microseconds per request
(median over three alternating replays) for default, h and w. Refusals are
listed after the table with OL_WASM_DIAG's first lines."""
import os, re, statistics as st, sys

out = sys.argv[1]
LINE = re.compile(r"^(\w+)(?: \d+)?: corpus \S+: kind (.*?); wasm compiled (.*?); (\d+) events; (\d+) failed; (\d+) trapped(.*?); "
                  r"(\d+) through generated code; (\d+) checked; mean ([\d.]+) us per event; outputs (\w+)")


def parse(path):
    rows = {}
    if not os.path.exists(path):
        return rows
    for l in open(path, encoding="utf-8", errors="replace"):
        m = LINE.match(l.strip())
        if m:
            rows.setdefault(m.group(1), []).append({
                "kind": m.group(2), "compiled": m.group(3), "events": int(m.group(4)), "failed": int(m.group(5)),
                "trapped": int(m.group(6)), "traps": m.group(7).strip(" []"), "gen": int(m.group(8)), "checked": int(m.group(9)),
                "us": float(m.group(10)), "digest": m.group(11)})
        else:
            m = re.match(r"^(\w+): exit (\d+)", l.strip())
            if m and m.group(2) != "0":
                rows.setdefault(m.group(1) + "_exit", []).append(int(m.group(2)))
    return rows


names = sorted({f.split(".")[0] for f in os.listdir(out) if f.endswith(".agree")})
print("| program | events | Wasm compiles (fuse 0 / 1) | check h | check w (0 / 1) | trapped (w) | default µs | genh µs | w µs |")
print("|---|---|---|---|---|---|---|---|---|")
refusals = []
for n in names:
    if n == "friendzi":
        continue
    a = parse(os.path.join(out, n + ".agree"))
    t = parse(os.path.join(out, n + ".time"))
    d = a.get("default", [None])[0]
    if d is None:
        txt = open(os.path.join(out, n + ".agree"), encoding="utf-8", errors="replace").read().strip()
        print(f"| {n} | - | - | - | - | - | - | - | - |  <!-- {txt[:200]} -->")
        continue

    def comp(lbl):
        r = a.get(lbl, [None])[0]
        if r is None:
            return "?"
        return "yes" if r["compiled"] == "yes" else "no"

    def chk(lbl):
        r = a.get(lbl, [None])[0]
        if r is None:
            return "exit %s" % a.get(lbl + "_exit", ["?"])[0]
        if lbl.startswith("w") and r["compiled"] != "yes":
            return "- (refused)"
        ok = r["digest"] == d["digest"] and lbl + "_exit" not in a
        return f"{'agree' if ok else 'DIFFER'} ({r['gen']}/{r['events']} gen, {r['checked']} checked)"

    def us(k):
        xs = [r["us"] for r in t.get(k, [])]
        return f"{st.median(xs):.0f}" if xs else "-"

    w0, w1 = a.get("w_check", [None])[0], a.get("wf_check", [None])[0]
    trapped = "-" if w1 is None else (str(w1["trapped"]) + (f" ({w1['traps'][:80]})" if w1["traps"] else ""))
    print(f"| {n} | {d['events']} | {comp('w_check')} / {comp('wf_check')} | {chk('h_check')} | {chk('w_check')} / {chk('wf_check')} | {trapped} | {us('default')} | {us('h')} | {us('w')} |")
    for lbl in ("w_check", "wf_check"):
        r = a.get(lbl, [None])[0]
        if r is not None and r["compiled"] != "yes":
            refusals.append((n, lbl, r["compiled"]))
if os.path.exists(os.path.join(out, "friendzi.agree")):
    print()
    print("Friendzi (fzprof 20 6 2):")
    print("```")
    print(open(os.path.join(out, "friendzi.agree"), encoding="utf-8", errors="replace").read().strip())
    print("```")
    tf = os.path.join(out, "friendzi.time")
    if os.path.exists(tf):
        cur, tot = None, {}
        for l in open(tf, encoding="utf-8", errors="replace"):
            m = re.match(r"^(default|h|w) \d+$", l.strip())
            if m:
                cur = m.group(1); tot.setdefault(cur, []).append([0.0, 0.0]); continue
            m = re.match(r"^(\S+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+([\d.]+)$", l.strip())
            if m and cur and not m.group(1).startswith("("):
                tot[cur][-1][0] += float(m.group(2)); tot[cur][-1][1] += float(m.group(2)) * float(m.group(3))
        print("Friendzi mean µs per event (median of 3): " + ", ".join(
            f"{k} {st.median([ms / c * 1e3 for c, ms in v if c]):.0f}" for k, v in tot.items() if v))
if refusals:
    print()
    print("Refused by the Wasm kind (OL_WASM_DIAG):")
    for n, lbl, why in refusals:
        print(f"- {n} ({'fuse' if lbl == 'wf_check' else 'no fuse'}): {why}")
        dp = os.path.join(out, n + ".diag")
        if os.path.exists(dp):
            txt = open(dp, encoding="utf-8", errors="replace").read()
            sec = txt.split("== " + lbl)[1].split("\n== ")[0] if ("== " + lbl) in txt else ""
            keep = [x for x in sec.splitlines()
                    if x.startswith("diag") and ("MISSING" in x or "smallest refused" in x or "refused:" in x or "REFUSED" in x or "part " in x)]
            for l in keep[:12]:
                print("    " + l[:300])
