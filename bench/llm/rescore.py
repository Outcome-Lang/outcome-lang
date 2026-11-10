"""Run a task's hidden test again on the programs an epoch's runs wrote, with today's test.

  python bench/llm/rescore.py EPOCH TASK

For a fix to a test (not to what a run did): each run's work/app.ol is tested in that
epoch's image, with bench/llm/tasks mounted over the image's copy, and its hidden_test.json
replaced. The old result is kept as hidden_test.before-rescore.json.
"""
import glob, json, os, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
epoch, task = int(sys.argv[1]), sys.argv[2]
env = {**os.environ, "MSYS_NO_PATHCONV": "1"}
for run in sorted(glob.glob(os.path.join(HERE, "runs", f"epoch-{epoch:02d}", "*", task, "t*"))):
    work, out = os.path.join(run, "work"), os.path.join(run, ".rescore")
    if not os.path.exists(os.path.join(work, "app.ol")):
        continue
    shutil.rmtree(out, ignore_errors=True); os.makedirs(out)
    r = subprocess.run(["docker", "run", "--rm", "-v", f"{work}:/w:ro", "-v", f"{os.path.join(HERE, 'tasks')}:/eval/tasks:ro",
                        "-v", f"{out}:/out", f"ol-llm-eval:epoch-{epoch}", "sh", "-c",
                        f"cp -r /w/. /work/ && python3 /eval/tasks/{task}/test.py /work/app.ol /out"],
                       capture_output=True, text=True, env=env)
    new = os.path.join(out, "hidden_test.json")
    if not os.path.exists(new):
        print(run, "rescore failed:", (r.stdout + r.stderr)[-300:]); continue
    old = os.path.join(run, "hidden_test.json")
    before = json.load(open(old)) if os.path.exists(old) else {}
    if os.path.exists(old) and not os.path.exists(os.path.join(run, "hidden_test.before-rescore.json")):
        shutil.copy(old, os.path.join(run, "hidden_test.before-rescore.json"))
    shutil.copy(new, old)
    shutil.rmtree(out)
    after = json.load(open(old))
    print(f"{os.path.relpath(run, HERE)}: {before.get('passed')}/{before.get('total')} -> {after['passed']}/{after['total']}")
