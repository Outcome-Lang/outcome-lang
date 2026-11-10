"""Post every epoch in bench/llm/results.jsonl to the epochs tracker app (GET /llm).

  python bench/llm/post_tracker.py [TRACKER]     (default http://localhost:8798)

results.jsonl is the record; the tracker's database can always be rebuilt from it, since
each post replaces the epoch or (epoch, model) it names.
"""
import json, os, sys, urllib.parse, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
tracker = sys.argv[1] if len(sys.argv) > 1 else "http://localhost:8798"

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k): return None
opener = urllib.request.build_opener(NoRedirect)

def post(path, fields):
    data = urllib.parse.urlencode(fields).encode()
    try: opener.open(urllib.request.Request(tracker + path, data=data, method="POST"), timeout=30)
    except urllib.error.HTTPError as e:
        if e.code != 303: raise

labels = {}
for line in open(os.path.join(HERE, "results.jsonl")):
    r = json.loads(line)
    labels[r["epoch"]] = r["label"]
    post("/llm-result", {"n": r["epoch"], "model": r["model"],
                         "solve": round(r["solve_rate"] * 1000), "score": round(r["mean_score"] * 1000),
                         "proved": round(r["proved_rate"] * 1000), "turns": round(r["median_turns_to_proved"] * 10),
                         "cost": round(r["mean_cost"] * 1000), "secs": round(r["median_seconds"] or 0)})
for n, label in labels.items():
    post("/llm-epoch", {"n": n, "label": label})
print(f"posted {len(labels)} epochs to {tracker}/llm")
