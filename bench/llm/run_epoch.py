"""Run one epoch of the LLM-writability eval.

  python bench/llm/run_epoch.py N "label" [--models m1,m2] [--tasks a,b] [--trials K] [--jobs J]
  python bench/llm/run_epoch.py --refs            # check every task's reference solution

Builds `ol` from this worktree, bakes it with docs/language.md into an image
(ol-llm-eval:epoch-N), runs every (model, task, trial) in its own container, and writes
bench/llm/runs/epoch-NN/: epoch.json, one directory per run, and results.jsonl. Then
analyze.py summarizes it and appends to bench/llm/results.jsonl.
"""
import argparse, concurrent.futures as cf, datetime, json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
HARNESS_VERSION = 1  # bump when the agent loop, tools or tests change what a run measures
DEFAULT_MODELS = ["qwen/qwen3.8-27b", "qwen/qwen3.5-9b", "qwen/qwen3.6-35b-a3b"]
DEFAULT_TASKS = ["bookmarks", "polls", "inventory", "reservations", "tickets"]

def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)

def fal_key():
    key = os.environ.get("FAL_KEY", "").strip()
    if not key:
        raise SystemExit("Set FAL_KEY to run a model evaluation; --refs needs no API key.")
    return key

def writable(fn, path, _):  # copied binaries are read-only, which Windows refuses to delete
    os.chmod(path, 0o700); fn(path)

def build_image(tag, commit=None):
    """The language (ol, LANGUAGE.md, std/) comes from this worktree, or from `commit` when
    given, so an old epoch's language can be run again with today's tasks and harness."""
    for f in ("harness/agent.py", "harness/testlib.py"):  # a broken harness wastes a whole epoch
        sh([sys.executable, "-m", "py_compile", os.path.join(HERE, f)])
    src = ROOT
    if commit:
        src = os.path.join(HERE, ".src", commit)
        if not os.path.exists(os.path.join(src, "runtime/_build/default/bin/ol.exe")):
            if os.path.exists(src): shutil.rmtree(src, onerror=writable)
            os.makedirs(src)
            archive = subprocess.run(["git", "-C", ROOT, "archive", commit], capture_output=True, check=True).stdout
            subprocess.run(["tar", "-x", "-C", src], input=archive, check=True)
    # The runtime, built inside the dev image like ol.sh does.
    sh(["docker", "run", "--rm", "-v", f"{src}:/work", "-w", "/work/runtime", "ol-dev:par",
        "opam", "exec", "--switch=5.3.0+flambda", "--", "dune", "build", "--display=quiet", "bin/ol.exe"],
       env={**os.environ, "MSYS_NO_PATHCONV": "1"})
    ctx = os.path.join(HERE, ".build")
    if os.path.exists(ctx): shutil.rmtree(ctx, onerror=writable)
    os.makedirs(ctx)
    shutil.copyfile(os.path.join(src, "runtime/_build/default/bin/ol.exe"), os.path.join(ctx, "ol"))
    # Preserve the harness's stable filename, including for historical revisions.
    reference = os.path.join(src, "docs", "language.md")
    if not os.path.isfile(reference):
        reference = os.path.join(src, "LANGUAGE.md")
    shutil.copyfile(reference, os.path.join(ctx, "LANGUAGE.md"))
    shutil.copytree(os.path.join(src, "std"), os.path.join(ctx, "std"))
    shutil.copytree(os.path.join(HERE, "harness"), os.path.join(ctx, "harness"),
                    ignore=shutil.ignore_patterns("__pycache__", "Dockerfile"))
    # Task statements and hidden tests only: the reference solutions stay out of the image.
    shutil.copytree(os.path.join(HERE, "tasks"), os.path.join(ctx, "tasks"),
                    ignore=shutil.ignore_patterns("reference.ol", "__pycache__"))
    shutil.copy(os.path.join(HERE, "harness/Dockerfile"), os.path.join(ctx, "Dockerfile"))
    sh(["docker", "build", "-q", "-t", tag, ctx], stdout=subprocess.DEVNULL)

def slug(model):
    return re.sub(r"[^a-z0-9.]+", "-", model.lower()).strip("-")

def complete(out):
    """A run counts once the agent finished without an API failure and the test scored it."""
    try:
        summ = json.load(open(os.path.join(out, "summary.json")))
        return not summ.get("infra_error") and os.path.exists(os.path.join(out, "hidden_test.json"))
    except (OSError, ValueError):
        return False

def run_one(tag, key, model, task, out, max_turns):
    t0 = time.time()
    for attempt in range(3):
        if complete(out):
            break
        shutil.rmtree(out, ignore_errors=True)
        os.makedirs(out, exist_ok=True)
        with open(os.path.join(out, "stdout.log"), "w", encoding="utf-8") as log:
            subprocess.run(["docker", "run", "--rm", "-e", f"FAL_KEY={key}", "-e", f"MODEL={model}",
                            "-e", f"TASK={task}", "-e", f"MAX_TURNS={max_turns}", "-v", f"{out}:/out", tag],
                           stdout=log, stderr=subprocess.STDOUT, env={**os.environ, "MSYS_NO_PATHCONV": "1"})
    return out, complete(out), round(time.time() - t0)

def check_refs(tag):
    out_root = os.path.join(HERE, ".refs")
    failures = []
    for task in sorted(os.listdir(os.path.join(HERE, "tasks"))):
        out = os.path.join(out_root, task); os.makedirs(out, exist_ok=True)
        score_path = os.path.join(out, "hidden_test.json")
        if os.path.exists(score_path):
            os.unlink(score_path)
        ref = os.path.join(HERE, "tasks", task, "reference.ol")
        r = subprocess.run(["docker", "run", "--rm", "-v", f"{ref}:/ref/app.ol:ro", "-v", f"{out}:/out", tag, "sh", "-c",
                            f"cp /ref/app.ol /work/app.ol && python3 /eval/tasks/{task}/test.py /work/app.ol /out"],
                           capture_output=True, text=True, env={**os.environ, "MSYS_NO_PATHCONV": "1"})
        print(task, (r.stdout + r.stderr).strip())
        try:
            with open(score_path) as f:
                score = json.load(f)
            passed = score.get("proved") and score.get("total", 0) > 0 and score.get("passed") == score["total"]
        except (OSError, ValueError):
            passed = False
        if r.returncode != 0 or not passed:
            failures.append(task)
    if failures:
        raise SystemExit("reference checks failed: " + ", ".join(failures))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", nargs="?", type=int)
    ap.add_argument("label", nargs="?")
    ap.add_argument("--models", default=",".join(DEFAULT_MODELS))
    ap.add_argument("--tasks", default=",".join(DEFAULT_TASKS))
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--model-trials", default="qwen/qwen3.8-27b=5,qwen/qwen3.6-35b-a3b=2", help="per-model trial counts: m1=N,m2=N")
    ap.add_argument("--commit", help="build the language from this commit instead of the worktree")
    ap.add_argument("--jobs", type=int, default=9)  # fal allows 10 requests at once
    ap.add_argument("--max-turns", type=int, default=40)
    ap.add_argument("--refs", action="store_true")
    ap.add_argument("--no-build", action="store_true")
    ap.add_argument("--build-only", action="store_true", help="build the image and write epoch.json only, for subagent runs (subagent/subrun.py)")
    a = ap.parse_args()

    if a.refs:
        tag = "ol-llm-eval:refs"
        if not a.no_build: build_image(tag)
        check_refs(tag); return

    if a.n is None or a.label is None:
        ap.error("an epoch number and label are required unless --refs is used")

    tag = f"ol-llm-eval:epoch-{a.n}"
    edir = os.path.join(HERE, "runs", f"epoch-{a.n:02d}")
    os.makedirs(edir, exist_ok=True)
    if not a.no_build: build_image(tag, a.commit)
    check_refs(tag)
    if a.commit:
        commit = subprocess.run(["git", "-C", ROOT, "rev-parse", "--short", a.commit], capture_output=True, text=True).stdout.strip()
        dirty = False
    else:
        commit = subprocess.run(["git", "-C", ROOT, "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "-C", ROOT, "status", "--porcelain", "--", "docs/language.md", "runtime", "std", "theories"],
                               capture_output=True, text=True).stdout.strip() != ""
    models, tasks = a.models.split(","), a.tasks.split(",")
    trials = {m: a.trials for m in models}
    for kv in filter(None, a.model_trials.split(",")):
        m, n = kv.split("=")
        if m in trials: trials[m] = int(n)
    path = os.path.join(edir, "epoch.json")
    meta = {"n": a.n, "label": a.label, "commit": commit, "dirty": dirty, "harness": HARNESS_VERSION,
            "models": models, "tasks": tasks, "trials": max(trials.values()), "trials_by_model": trials,
            "max_turns": a.max_turns, "started": datetime.datetime.now().isoformat(timespec="seconds")}
    if os.path.exists(path):
        # Extending an epoch (more tasks, models or trials) keeps its language: same commit only.
        old = json.load(open(path))
        if old["commit"] != commit and not old["commit"].startswith(commit) and not commit.startswith(old["commit"]):
            raise SystemExit(f"epoch {a.n} was built from {old['commit']}, not {commit}: pass --commit {old['commit']}")
        meta["commit"], meta["started"], meta["label"] = old["commit"], old["started"], old["label"]
        meta["models"] = old["models"] + [m for m in models if m not in old["models"]]
        meta["tasks"] = old["tasks"] + [t for t in tasks if t not in old["tasks"]]
        meta["trials_by_model"] = {**{m: old.get("trials", 3) for m in old["models"]}, **old.get("trials_by_model", {})}
        for m, n in trials.items(): meta["trials_by_model"][m] = max(n, meta["trials_by_model"].get(m, 0))
        meta["trials"] = max(meta["trials_by_model"].values())
        meta["extended"] = old.get("extended", []) + [datetime.datetime.now().isoformat(timespec="seconds")]
        meta.pop("finished", None)
    json.dump(meta, open(path, "w"), indent=2)
    if a.build_only: return

    key = fal_key()
    jobs = [(m, t, i) for i in range(1, max(trials.values()) + 1) for t in tasks for m in models if i <= trials[m]]
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(run_one, tag, key, m, t, os.path.join(edir, slug(m), t, f"t{i}"), a.max_turns)
                for m, t, i in jobs]
        for f in cf.as_completed(futs):
            out, ok, secs = f.result()
            hid = os.path.join(out, "hidden_test.json")
            score = json.load(open(hid)) if os.path.exists(hid) else {}
            print(f"{os.path.relpath(out, edir)}: {'ok' if ok else 'INFRA FAILURE'} {secs}s hidden {score.get('passed')}/{score.get('total')}", flush=True)
            # Keep the tracker current while the epoch runs: summarize the runs done so far.
            subprocess.run([sys.executable, os.path.join(HERE, "analyze.py"), edir], stdout=subprocess.DEVNULL)
            subprocess.run([sys.executable, os.path.join(HERE, "post_tracker.py")], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    meta["finished"] = datetime.datetime.now().isoformat(timespec="seconds")
    json.dump(meta, open(os.path.join(edir, "epoch.json"), "w"), indent=2)
    sh([sys.executable, os.path.join(HERE, "analyze.py"), edir])
    # The tracker page (examples/epochs, GET /llm) is a view of results.jsonl; skip it if it is not running.
    subprocess.run([sys.executable, os.path.join(HERE, "post_tracker.py")])

if __name__ == "__main__":
    main()
