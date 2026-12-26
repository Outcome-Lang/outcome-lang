"""Run the comparison: Claude Code headless, one fresh session per task or change.

  python runner.py pilot | all TRIALS CHAINS [--jobs J]     (one queue: two runners at once would share ports)

Everything a model sees is its run directory under ~/.cache/ol-ts-compare/runs: no
repository, user settings, hooks or memory (--safe-mode --restricted), the file tools
confined to that directory, and Bash only for box.py. A finished run (result.json) is
skipped, so a stopped batch continues where it was.
"""
import concurrent.futures as cf, hashlib, json, os, shutil, subprocess, sys, threading, time
import psutil
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import box
EVAL, ROOT, HOME = os.path.dirname(HERE), os.path.abspath(os.path.join(HERE, "..", "..", "..")), box.HOME
RUNS, MODEL, BUDGET = os.path.join(HOME, "runs"), "claude-haiku-5-5", 40
TASKS = ["bookmarks", "polls", "inventory", "reservations", "tickets"]
CHANGES = ["01-refund", "02-price", "03-list", "04-send", "05-seats", "06-cancel"]
BOXPY = os.path.join(HOME, "box.py").replace("\\", "/")
LOW_MB, stop_all, ports, gate = 2200, threading.Event(), iter(range(22000, 30000, 2)), threading.Lock()

APP = {"ol": "app.ol", "ts": "app.ts"}
LANG = {"ol": "an outcome-lang program", "ts": "a TypeScript program"}
WORK = {  # what "done" means in each language; the rest of the prompt is the same
 "ol": """The program is outcome-lang ("ol"). LANGUAGE.md is its complete reference; read what you need of it first.
`check` runs `ol check app.ol --strict`. The program must pass it, and must state and prove the rules the task gives (as `key`, `always` and `answers` or routes), as far as the language can state them. Standard modules are in work/std/.""",
 "ts": """The program is TypeScript, run by Node 24 directly (`node app.ts`), with Node's standard library only (no packages). It listens on 127.0.0.1 at the port in the environment variable PORT, and may keep its state in memory.
`check` runs `tsc --strict`. The program must pass it. You may split it into several .ts files in work/, and write and run your own tests with `script`.""",
}
TOOLS = """Your tools: read, write and edit files in this directory, and this command, run from Bash:
  box check
  box start                                  (re)start the server with an empty state
  box http METHOD PATH [key=value ...]       one request with form fields; redirects are not followed
  box batch FILE                             many requests: one `METHOD PATH [key=value ...]` a line in work/FILE{script}
Run each `box` command as a Bash call of its own: joined to another command (cd, a pipe, echo, &&) it is refused, and then you run it again on its own. You have {n} of these calls in all.

{work}

Check, run and test the program yourself, and stop when it meets the task and `check` passes. Then reply with one short paragraph on what you did and what was hardest; do not include code."""
SCRIPT = "\n  box script FILE.ts                         run work/FILE.ts, say a test; SERVER holds the running server's address"
NEW = "Read TASK.md (in this directory) and write work/{app} as it says.\n\n"
CHANGE = """The app in work/ is live. CHANGE.md (in this directory, beside work/) is a change its owner wants: make it, in work/{app}. HISTORY.md, beside it, is the original task and the changes made since; all of it still holds except where CHANGE.md says otherwise.

"""

def prompt(arm, change):
    b = lambda s: s.replace("{box}", BOXPY)
    return (CHANGE if change else NEW).format(app=APP[arm]) + b(TOOLS).replace("{script}", b(SCRIPT) if arm == "ts" else "").replace("{n}", str(BUDGET)).replace("{work}", WORK[arm])

def task_text(arm, task):
    s = open(os.path.join(EVAL, "tasks", task, "TASK.md"), encoding="utf-8").read()
    body, rest = s.split("## Proved properties"); props = rest.split("## How you work")[0]
    if arm == "ol": return body + "## Proved properties" + props.rstrip() + "\n"
    body = body.replace("`app.ol`, an outcome-lang program that", "`app.ts`, a TypeScript program that")
    bullets = [x for x in props[props.index("\n- "):].rstrip().split("\n")]
    text = body + "## Properties\n\nThese hold at all times, whatever requests arrive:\n" + "\n".join(bullets).replace(" (an `always next` property)", "") + "\n"
    assert "outcome" not in text and "app.ol" not in text and "prove" not in text.lower().split("## properties")[1], task
    return text

def office_text(arm): return open(os.path.join(HERE, "office", "BASE.md"), encoding="utf-8").read().replace("{APP}", APP[arm]).replace("{LANG}", LANG[arm])
def change_text(k): return open(os.path.join(HERE, "office", CHANGES[k - 1] + ".md"), encoding="utf-8").read()

def put(path, text):
    with open(path, "w", encoding="utf-8", newline="\n") as f: f.write(text)

def prepare(d, arm, before):
    if os.path.exists(d): shutil.rmtree(d)  # only ever an unfinished run of this script (no result.json)
    work = os.path.join(d, "work"); os.makedirs(work)
    if before:
        for f in os.listdir(before):
            if f.endswith((".ol", ".ts")): shutil.copy(os.path.join(before, f), work)
    if arm == "ol":
        shutil.copytree(os.path.join(HOME, "ol", "outcome-lang-0.1.0-windows-x86_64", "share", "outcome-lang", "std"), os.path.join(work, "std"))
        shutil.copy(os.path.join(HOME, "LANGUAGE.md"), d)
    else: put(os.path.join(work, "package.json"), '{"type": "module"}\n')

def model(d, arm, change):
    port = next(ports)
    json.dump({"arm": arm, "port": port, "budget": BUDGET}, open(os.path.join(d, "run.json"), "w"))
    env = {k: v for k, v in os.environ.items() if not k.startswith(("CLAUDE", "OL_", "ANTHROPIC"))}
    env.update(EVAL_RUN=d, EVAL_HOME=HOME, MSYS_NO_PATHCONV="1", PATH=os.path.join(HOME, "bin") + os.pathsep + os.environ["PATH"])
    cmd = [shutil.which("claude"), "-p", "--model", MODEL, "--safe-mode", "--restricted", "--strict-mcp-config", "--no-session-persistence",
           "--tools", "Read,Write,Edit,Bash", "--allowedTools", "Bash(box *)", "Read", "Write", "Edit",
           "--permission-mode", "acceptEdits", "--permission-prompts", "none", "--max-budget-usd", "3", "--output-format", "stream-json", "--verbose"]
    t0, log = time.time(), os.path.join(d, "transcript.jsonl")
    with open(log, "w", encoding="utf-8") as out:
        p = subprocess.Popen(cmd, cwd=d, env=env, stdin=subprocess.PIPE, stdout=out, stderr=open(os.path.join(d, "stderr.txt"), "w"),
                             creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        p.stdin.write(prompt(arm, change).encode()); p.stdin.close()
        try: p.wait(1800); late = False
        except subprocess.TimeoutExpired: p.kill(); late = True
    box.stop(d)
    last = {}
    for l in open(log, encoding="utf-8"):
        try: e = json.loads(l)
        except ValueError: continue
        if e.get("type") == "result": last = e
    u = last.get("usage") or {}
    ev = os.path.join(d, "events.jsonl")
    calls = [json.loads(l) for l in open(ev, encoding="utf-8")] if os.path.exists(ev) else []
    checks = [c["result"].startswith("exit code 0") for c in calls if c["tool"] == "check"]
    return {"seconds": round(time.time() - t0), "late": late, "end": last.get("subtype"), "is_error": last.get("is_error", True), "cost": last.get("total_cost_usd"),
            "turns": last.get("num_turns"), "tokens_out": u.get("output_tokens"), "tokens_in": sum(u.get(k) or 0 for k in ("input_tokens", "cache_read_input_tokens", "cache_creation_input_tokens")),
            "calls": len(calls), "checks": len(checks), "failed_checks_before_ok": checks.index(True) if True in checks else len(checks), "denied": len(last.get("permission_denials") or []),
            "reply": (last.get("result") or "")[:3000], "models": sorted((last.get("modelUsage") or {}))}

def room():  # start a model only when the machine has room for it
    with gate:
        while psutil.virtual_memory().available < LOW_MB * 2**20 and not stop_all.is_set(): time.sleep(3)
        time.sleep(2)

def one(d, arm, texts, score_args, before=None, change=False):
    done = os.path.join(d, "result.json")
    if os.path.exists(done): return json.load(open(done, encoding="utf-8"))
    if stop_all.is_set(): raise RuntimeError("stopped")
    prepare(d, arm, before)
    for n, t in texts.items(): put(os.path.join(d, n), t)
    room(); m = model(d, arm, change)
    if m["is_error"] and m["end"] not in ("error_max_budget_usd", "error_max_turns") and not m["late"]:
        stop_all.set(); raise RuntimeError(f"{d}: the model run failed ({m['end']}): {m['reply'][:300]}")
    r = subprocess.run([sys.executable, os.path.join(HERE, "score.py"), score_args[0], arm, os.path.join(d, "work"), score_args[1], str(next(ports))],
                       capture_output=True, text=True, encoding="utf-8", timeout=900, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    if r.returncode: raise RuntimeError(f"{d}: scoring failed\n{r.stderr[-1500:]}")
    res = {"arm": arm, "run": os.path.relpath(d, RUNS).replace("\\", "/"), "model": m, "score": json.loads(r.stdout)}
    put(done, json.dumps(res, indent=1)); s = res["score"]
    print(f"{time.strftime('%H:%M:%S')} {res['run']:34} ok={s['ok']!s:5} checked={s['checked']!s:5} fails={s['failed'] if 'failed' in s else [k for k, v in s['scenarios'].items() if not v['ok']] + s['rules_broken']}"
          f"  ${m['cost'] or 0:.2f} {m['seconds']}s calls={m['calls']} denied={m['denied']}"[:400], flush=True)
    return res

def task_run(arm, task, n): return one(os.path.join(RUNS, "tasks", task, arm, f"t{n}"), arm, {"TASK.md": task_text(arm, task)}, ("task", task))

def chain(arm, n):
    base, out = os.path.join(RUNS, "office", arm, f"c{n}"), []
    for k in range(len(CHANGES) + 1):
        texts = {"TASK.md": office_text(arm)} if k == 0 else {"CHANGE.md": change_text(k), "HISTORY.md": "\n\n".join([office_text(arm)] + [change_text(j) for j in range(1, k)])}
        out.append(one(os.path.join(base, f"s{k}"), arm, texts, ("office", str(k)), os.path.join(base, f"s{k-1}", "work") if k else None, k > 0))
    return out

def main():
    what = sys.argv[1]; n = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2].isdigit() else 1
    jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 4
    shutil.copy(os.path.join(HERE, "box.py"), BOXPY); os.makedirs(os.path.join(HOME, "bin"), exist_ok=True)
    put(os.path.join(HOME, "bin", "box"), f'#!/bin/sh\nexec python {BOXPY} "$@"\n')
    lang = subprocess.run(["git", "show", "v0.1.0:docs/language.md"], cwd=ROOT, capture_output=True, check=True).stdout
    open(os.path.join(HOME, "LANGUAGE.md"), "wb").write(lang)
    if what == "pilot": work = [(task_run, a, "tickets", 0) for a in ("ol", "ts")] + [(one_step, a) for a in ("ol", "ts")]
    elif what == "all":
        work = [(chain, a, i) for i in range(1, int(sys.argv[3]) + 1) for a in ("ol", "ts")] + [(task_run, a, t, i) for i in range(1, n + 1) for t in TASKS for a in ("ol", "ts")]
    bad = 0
    with cf.ThreadPoolExecutor(jobs) as ex:
        for f in cf.as_completed([ex.submit(*w) for w in work]):
            try: f.result()
            except Exception as e: bad += 1; print("ERROR", str(e)[:600], flush=True)
    print("finished,", bad, "errors", flush=True); sys.exit(bool(bad))

def one_step(arm): return one(os.path.join(RUNS, "office", arm, "pilot"), arm, {"TASK.md": office_text(arm)}, ("office", "0"))

if __name__ == "__main__": main()
