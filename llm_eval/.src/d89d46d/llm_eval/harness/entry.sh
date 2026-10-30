# One run: the agent works in /work, then the task's hidden test scores /work/app.ol.
python3 /eval/harness/agent.py
python3 /eval/tasks/$TASK/test.py /work/app.ol /out
mkdir -p /out/work && cp -r /work/. /out/work/ 2>/dev/null
rm -rf /out/work/std
true
