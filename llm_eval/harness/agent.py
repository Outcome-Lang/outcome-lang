"""Agent loop: a model (via fal.ai's OpenRouter proxy) writes an outcome-lang program
with tools for files, `ol check`, running the server and HTTP requests.

Env: FAL_KEY, MODEL, TASK, MAX_TURNS (default 40), OUT (default /out), DOC (default /eval/LANGUAGE.md).
Another OpenAI-compatible API (not used by the eval's epochs): API_URL, API_KEY (sent as a Bearer
token), MAX_TOKENS, and KEEP_REASONING=1 to send reasoning_content back (DeepSeek's thinking mode).
Writes OUT/transcript.jsonl, OUT/events.jsonl (tool calls + results), OUT/summary.json.
"""
import json, os, socket, subprocess, sys, time, urllib.request, urllib.parse, urllib.error

API_KEY = os.environ.get("API_KEY")
KEY = API_KEY or os.environ["FAL_KEY"]
AUTH = f"Bearer {API_KEY}" if API_KEY else f"Key {KEY}"
MAX_TOKENS = int(os.environ.get("MAX_TOKENS", "24000"))
KEEP_REASONING = os.environ.get("KEEP_REASONING") == "1"
MODEL = os.environ.get("MODEL", "qwen/qwen3.8-27b")
MAX_TURNS = int(os.environ.get("MAX_TURNS", "40"))
OUT = os.environ.get("OUT", "/out")
DOC = open(os.environ.get("DOC", "/eval/LANGUAGE.md"), encoding="utf-8").read()
TASK = open(f"/eval/tasks/{os.environ['TASK']}/TASK.md", encoding="utf-8").read()
WORK = "/work"
URL = os.environ.get("API_URL", "https://fal.run/openrouter/router/openai/v1/chat/completions")
OL = "/usr/local/bin/ol"
PORT = 8080
os.makedirs(OUT, exist_ok=True)

SYSTEM = f"""You are an expert programmer writing programs in outcome-lang (ol), a small
declarative language whose compiler proves the program's stated properties.
Your working directory is {WORK}. The `ol` CLI is available through your tools.
Below is the complete language reference.

<language_reference>
{DOC}
</language_reference>
"""

TOOLS = [
    {"type": "function", "function": {
        "name": "write_file", "description": "Write (overwrite) a file in the working directory.",
        "parameters": {"type": "object", "properties": {
            "path": {"type": "string"}, "content": {"type": "string"}}, "required": ["path", "content"]}}},
    {"type": "function", "function": {
        "name": "read_file", "description": "Read a file in the working directory.",
        "parameters": {"type": "object", "properties": {"path": {"type": "string"}}, "required": ["path"]}}},
    {"type": "function", "function": {
        "name": "list_files", "description": "List the files under a directory of the working directory.",
        "parameters": {"type": "object", "properties": {"path": {"type": "string"}}, "required": ["path"]}}},
    {"type": "function", "function": {
        "name": "ol_check", "description": "Run `ol check FILE --strict` and return its output.",
        "parameters": {"type": "object", "properties": {"path": {"type": "string"}}, "required": ["path"]}}},
    {"type": "function", "function": {
        "name": "start_server",
        "description": "Start (or restart) `ol run FILE` on a fresh empty database. Returns the startup log.",
        "parameters": {"type": "object", "properties": {"path": {"type": "string"}}, "required": ["path"]}}},
    {"type": "function", "function": {
        "name": "http", "description": "Send an HTTP request to the running server. Redirects are not followed.",
        "parameters": {"type": "object", "properties": {
            "method": {"type": "string"}, "path": {"type": "string"},
            "form": {"type": "object", "description": "url-encoded body fields", "additionalProperties": {"type": "string"}}},
            "required": ["method", "path"]}}},
    {"type": "function", "function": {
        "name": "done", "description": "Finish. Give a short summary of what works and what does not.",
        "parameters": {"type": "object", "properties": {"summary": {"type": "string"}}, "required": ["summary"]}}},
]

def log(name, obj):
    with open(os.path.join(OUT, name), "a", encoding="utf-8") as f:
        f.write(json.dumps(obj, ensure_ascii=False) + "\n")

def clip(s, n=8000):
    return s if len(s) <= n else s[:n // 2] + f"\n... [{len(s) - n} chars cut] ...\n" + s[-n // 2:]

def safe(path):
    p = os.path.normpath(os.path.join(WORK, path))
    if not p.startswith(WORK):
        raise ValueError("path outside working directory")
    return p

server = None
def stop_server():
    global server
    if server and server.poll() is None:
        server.terminate()
        try: server.wait(5)
        except subprocess.TimeoutExpired: server.kill()
    server = None

def start_server(path):
    global server
    stop_server()
    db = "/tmp/app.sqlite"
    for ext in ("", "-journal"):
        if os.path.exists(db + ext): os.remove(db + ext)
    logf = open("/tmp/server.log", "w")
    server = subprocess.Popen([OL, "run", safe(path), "--port", str(PORT), "--db", db],
                              cwd=WORK, stdout=logf, stderr=subprocess.STDOUT)
    t0 = time.time()
    while time.time() - t0 < 300:
        if server.poll() is not None:
            break
        try:
            socket.create_connection(("127.0.0.1", PORT), 0.5).close()
            break
        except OSError:
            time.sleep(0.3)
    out = open("/tmp/server.log").read()
    if server.poll() is not None:
        return f"server exited with code {server.returncode}:\n{out}"
    return f"server listening on port {PORT}\n{out}"

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k): return None
opener = urllib.request.build_opener(NoRedirect)

def http(method, path, form=None):
    data = urllib.parse.urlencode(form).encode() if form else None
    req = urllib.request.Request(f"http://127.0.0.1:{PORT}{path}", data=data, method=method.upper())
    if data: req.add_header("Content-Type", "application/x-www-form-urlencoded")
    try:
        r = opener.open(req, timeout=30)
        status, headers, body = r.status, r.headers, r.read()
    except urllib.error.HTTPError as e:
        status, headers, body = e.code, e.headers, e.read()
    except Exception as e:
        return f"request failed: {e}"
    h = {k: v for k, v in headers.items() if k.lower() in ("content-type", "location")}
    return f"status {status}\nheaders {json.dumps(h)}\n\n{body.decode('utf-8', 'replace')}"

def run_tool(name, args):
    if name == "write_file":
        p = safe(args["path"]); os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "w", encoding="utf-8").write(args["content"])
        return f"wrote {len(args['content'])} chars to {args['path']}"
    if name == "read_file":
        return open(safe(args["path"]), encoding="utf-8").read()
    if name == "list_files":
        root = safe(args.get("path") or ".")
        found = []
        for d, _, fs in os.walk(root):
            if "/." in d: continue
            found += [os.path.relpath(os.path.join(d, f), WORK) for f in fs]
        return "\n".join(sorted(found)) or "(no files)"
    if name == "ol_check":
        try:
            r = subprocess.run([OL, "check", safe(args["path"]), "--strict"], cwd=WORK,
                               capture_output=True, text=True, timeout=600)
            return f"exit code {r.returncode}\n{r.stdout}{r.stderr}"
        except subprocess.TimeoutExpired:
            return "ol check timed out after 600s"
    if name == "start_server":
        return start_server(args["path"])
    if name == "http":
        return http(args["method"], args["path"], args.get("form"))
    raise ValueError(f"unknown tool {name}")

def chat(messages):
    body = json.dumps({"model": MODEL, "messages": messages, "tools": TOOLS,
                       "max_tokens": MAX_TOKENS, "temperature": 0.6}).encode()
    # fal allows 10 requests at once: a 429 waits its turn (for up to an hour); other
    # failures are retried a few times. If the API still fails, the run is an
    # infrastructure error (InfraError), not the model's, and run_epoch.py runs it again.
    failures, t0 = 0, time.time()
    while True:
        req = urllib.request.Request(URL, data=body, headers={
            "Authorization": AUTH, "Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=900) as r:
                resp = json.loads(r.read())
            if resp.get("choices"): return resp
            print(f"API returned no choices: {str(resp)[:500]}", file=sys.stderr)
            failures += 1
        except urllib.error.HTTPError as e:
            err = e.read().decode("utf-8", "replace")
            print(f"API error {e.code}: {err[:300]}", file=sys.stderr)
            if e.code == 429 and time.time() - t0 < 3600:
                time.sleep(20); continue
            failures += 1
        except Exception as e:
            print(f"API error: {e}", file=sys.stderr)
            failures += 1
        if failures >= 6: raise InfraError("API failed 6 times")
        time.sleep(15 * failures)

class InfraError(Exception):
    pass

def main():
    messages = [{"role": "system", "content": SYSTEM}, {"role": "user", "content": TASK}]
    usage = {"prompt_tokens": 0, "completion_tokens": 0, "cost": 0.0}
    counts, summary, t0, infra = {}, None, time.time(), None
    for turn in range(MAX_TURNS):
        try:
            resp = chat(messages)
        except InfraError as e:
            infra = str(e); break
        for k in usage: usage[k] += (resp.get("usage") or {}).get(k) or 0
        msg = resp["choices"][0]["message"]
        log("transcript.jsonl", {"turn": turn, "message": msg, "usage": resp.get("usage")})
        calls = msg.get("tool_calls") or []
        keep = {"role": "assistant", "content": msg.get("content") or ""}
        if calls: keep["tool_calls"] = calls
        if KEEP_REASONING and msg.get("reasoning_content"): keep["reasoning_content"] = msg["reasoning_content"]
        messages.append(keep)
        if not calls:
            messages.append({"role": "user", "content":
                "Use the tools to continue (write_file, ol_check, start_server, http), or call done."})
            log("events.jsonl", {"turn": turn, "tool": None, "text": (msg.get("content") or "")[:2000]})
            continue
        for c in calls:
            name = c["function"]["name"]
            counts[name] = counts.get(name, 0) + 1
            try:
                args = json.loads(c["function"]["arguments"] or "{}")
                if name == "done":
                    result = summary = args.get("summary", "")
                else:
                    result = run_tool(name, args)
            except Exception as e:
                result = f"tool error: {e}"
            log("events.jsonl", {"turn": turn, "tool": name, "args": c["function"]["arguments"][:20000],
                                 "result": result[:20000]})
            messages.append({"role": "tool", "tool_call_id": c["id"], "content": clip(result)})
            print(f"[{turn}] {name}: {result[:200]!r}", flush=True)
        if summary is not None:
            break
    stop_server()
    json.dump({"model": MODEL, "task": os.environ["TASK"], "turns": turn + 1, "finished": summary is not None, "summary": summary,
               "tool_counts": counts, "usage": usage, "seconds": round(time.time() - t0), "infra_error": infra},
              open(os.path.join(OUT, "summary.json"), "w"), indent=2)

if __name__ == "__main__":
    main()
