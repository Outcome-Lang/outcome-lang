"""Claude Code subagent runs of the eval (no fal: the subagent is the model).

  python subrun.py prepare EPOCH TASK SLUG TRIAL BASE PORT   -> prints RUN_DIR
  python subrun.py finish RUN_DIR

prepare makes BASE/epoch-NN/SLUG/TASK/tTRIAL (outside the repo, so the subagent sees
nothing but what it is given): TASK.md and LANGUAGE.md as baked into that epoch's image,
std/, an empty work/, and run.json for olbox.py. finish runs the task's hidden test in the
image, writes summary.json, and copies the run into bench/llm/runs/epoch-NN/SLUG/TASK/tTRIAL.
"""
import json, os, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
EVAL = os.path.dirname(HERE)
env = {**os.environ, "MSYS_NO_PATHCONV": "1"}

def docker(*a):
    return subprocess.run(["docker", *a], capture_output=True, text=True, env=env)

def prepare(epoch, task, slug, trial, base, port):
    image = f"ol-llm-eval:epoch-{epoch}"
    d = os.path.abspath(os.path.join(base, f"epoch-{int(epoch):02d}", slug, task, f"t{trial}"))
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(os.path.join(d, "work"))
    # Copy the statement, the doc and std out of the image, so they are exactly what the fal runs saw.
    cid = docker("create", image).stdout.strip()
    for src, dst in [(f"/eval/tasks/{task}/TASK.md", "TASK.md"), ("/eval/LANGUAGE.md", "LANGUAGE.md"), ("/work/std", "work/std")]:
        docker("cp", f"{cid}:{src}", os.path.join(d, dst))
    docker("rm", cid)
    json.dump({"image": image, "port": int(port), "id": f"{slug}-{task}-{trial}-{port}", "epoch": int(epoch),
               "task": task, "slug": slug, "trial": int(trial), "started": time.time()},
              open(os.path.join(d, "run.json"), "w"))
    print(d)

def finish(d):
    cfg = json.load(open(os.path.join(d, "run.json")))
    subprocess.run([sys.executable, os.path.join(HERE, "olbox.py"), d, "stop"], capture_output=True)
    out = os.path.join(d, "out"); os.makedirs(out, exist_ok=True)
    r = docker("run", "--rm", "-v", f"{os.path.join(d, 'work')}:/w:ro", "-v", f"{out}:/out", cfg["image"], "sh", "-c",
               f"cp -r /w/. /work/ && python3 /eval/tasks/{cfg['task']}/test.py /work/app.ol /out")
    print(r.stdout + r.stderr)
    events = os.path.join(d, "events.jsonl")
    n = sum(1 for _ in open(events)) if os.path.exists(events) else 0
    summary = {"model": f"claude-code/{cfg['slug']}", "task": cfg["task"], "turns": n, "finished": True,
               "summary": "", "usage": {}, "seconds": round(time.time() - cfg["started"]), "infra_error": None,
               "harness": "claude-code subagent; one olbox call = one turn"}
    dest = os.path.join(EVAL, "runs", f"epoch-{cfg['epoch']:02d}", cfg["slug"], cfg["task"], f"t{cfg['trial']}")
    shutil.rmtree(dest, ignore_errors=True)
    os.makedirs(dest)
    json.dump(summary, open(os.path.join(dest, "summary.json"), "w"), indent=2)
    shutil.copy(os.path.join(out, "hidden_test.json"), dest)
    if os.path.exists(events): shutil.copy(events, dest)
    shutil.copytree(os.path.join(d, "work"), os.path.join(dest, "work"), ignore=shutil.ignore_patterns("std", ".ol-cache"))
    open(os.path.join(dest, "stdout.log"), "w").write(r.stdout + r.stderr)
    print("saved", dest)

if __name__ == "__main__":
    if sys.argv[1] == "prepare": prepare(*sys.argv[2:8])
    elif sys.argv[1] == "finish": finish(sys.argv[2])
