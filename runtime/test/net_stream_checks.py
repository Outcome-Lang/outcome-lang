"""A streamed reply, end to end: ol run, the net port and a local service.

Runs examples/egress/stream.ol against examples/egress/mock.py and checks
that a stream's events arrive as ticks, in order; that the program closes
an endless stream (and the service sees the connection go); and that the
port never runs ahead of the program: with no tick able to run, a service
that writes as fast as it can fills the buffers between them and stalls.

usage: net_stream_checks.py OL_EXE
"""
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import urllib.request
from http.server import ThreadingHTTPServer

# the repository: dune runs this from a copy under runtime/_build
ROOT = next(d for d in Path(__file__).resolve().parents if (d / "examples" / "egress" / "stream.ol").exists())
EXAMPLE = ROOT / "examples" / "egress"
PORT = 8797


def load_mock():
    spec = importlib.util.spec_from_file_location("mock", EXAMPLE / "mock.py")
    mock = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mock)
    return mock


def get(path="/"):
    with urllib.request.urlopen("http://127.0.0.1:%d%s" % (PORT, path), timeout=10) as r:
        return r.read().decode("utf-8")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


def post(path, **form):
    data = urllib.parse.urlencode(form).encode()
    try:
        urllib.request.build_opener(NoRedirect).open("http://127.0.0.1:%d%s" % (PORT, path), data, timeout=10)
    except urllib.error.HTTPError as e:
        if e.code not in (302, 303):
            raise


def wait_for(what, cond, seconds=30):
    end = time.time() + seconds
    last = None
    while time.time() < end:
        try:
            last = cond()
            if last:
                return last
        except OSError as e:
            last = e
        time.sleep(0.05)
    raise SystemExit("net_stream_checks: timed out waiting for %s (last: %r)" % (what, last))


def port_memory_kb(server_pid):
    """The resident memory of the server's children (the net port), where /proc says."""
    total = None
    try:
        for pid in os.listdir("/proc"):
            if not pid.isdigit():
                continue
            try:
                status = open("/proc/%s/status" % pid).read()
            except OSError:
                continue
            fields = dict(l.split(":", 1) for l in status.splitlines() if ":" in l)
            if fields.get("PPid", "").strip() == str(server_pid) and "VmRSS" in fields:
                total = (total or 0) + int(fields["VmRSS"].split()[0])
    except OSError:
        return None
    return total


def grants(ol, tmp):
    """--secret NAME=HOST: the secret goes to that host only, whether ol checks or runs, sandboxed or not."""
    program = Path(tmp) / "sends.ol"
    program.write_text("""input request(rid: int, method: str, path: str)
to net ping(x: str) post "https://a.example/x" header "K" = secret PING_KEY
  x from "hi" when request[path = "/ping"].
ping(rid, "hi") :- request(rid, _, "/ping").
""")

    def said(*args):
        try:
            r = subprocess.run([ol, *map(str, args)], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired:
            raise SystemExit("net_stream_checks: ol %s runs, with a secret for another host" % args[0])
        return r.returncode, r.stdout + r.stderr

    elsewhere = "the secret PING_KEY is given for b.example, not for a.example"
    for args, code, needle in [
            (["check", program], 0, "secret PING_KEY"),
            (["check", program, "--secret", "PING_KEY=a.example"], 0, "secret PING_KEY"),
            (["check", program, "--secret", "OTHER=b.example"], 0, "secret PING_KEY"),
            (["check", program, "--secret", "PING_KEY=b.example"], 1, elsewhere),
            (["check", program, "--sandbox", "--secret", "PING_KEY=b.example"], 1, elsewhere),
            (["check", program, "--sandbox", "--secret", "OTHER=b.example"], 1, "gets only the secrets it is given; PING_KEY is not"),
            (["check", program, "--secret", "PING_KEY"], 2, "--secret takes NAME=HOST"),
            (["run", program, "--port", PORT, "--bind", "127.0.0.1", "--secret", "PING_KEY=b.example"], 1, elsewhere)]:
        r, out = said(*args)
        if r != code or needle not in out:
            raise SystemExit("net_stream_checks: ol %s: exit %d, expected %d and %r in:\n%s" % (" ".join(map(str, args)), r, code, needle, out))


def main():
    ol = os.path.abspath(sys.argv[1])
    mock = load_mock()

    # count what the service manages to write, and notice when a stream is cut
    written = {"events": 0, "cut": 0}
    plain_stream = mock.Handler.stream

    def counting_stream(self, topic):
        inner = self.wfile

        class Counted:
            def write(_, data):
                try:
                    n = inner.write(data)
                    inner.flush()
                except OSError:
                    written["cut"] += 1
                    raise
                written["events"] += 1
                return n

            def __getattr__(_, name):
                return getattr(inner, name)

        self.wfile = Counted()
        if topic != "flood":
            return plain_stream(self, topic)
        # as fast as it will go, 16 kB an event
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream")
        self.end_headers()
        pad = "x" * 16384
        try:
            while True:
                self.wfile.write(("data: " + json.dumps({"delta": " x", "pad": pad}) + "\n\n").encode("utf-8"))
        except OSError:
            pass

    mock.Handler.stream = counting_stream
    service = ThreadingHTTPServer(("127.0.0.1", 8799), mock.Handler)
    threading.Thread(target=service.serve_forever, daemon=True).start()

    with tempfile.TemporaryDirectory() as tmp:
        log = open(os.path.join(tmp, "ol.log"), "wb")
        env = dict(os.environ, ANSWER_KEY="sk-test-123", OL_PORTS=str(ROOT / "runtime" / "ports"), OL_STD=str(ROOT / "std"))
        server = subprocess.Popen(
            [ol, "run", str(EXAMPLE / "stream.ol"), "--port", str(PORT), "--bind", "127.0.0.1", "--allow-cross-origin-post",
             "--db", os.path.join(tmp, "state.sqlite")],
            stdout=log, stderr=subprocess.STDOUT, env=env, cwd=tmp)
        try:
            wait_for("the server", lambda: get("/") == "no stories yet\n")

            # a stream that ends: every event's words, in order, then its end
            post("/tell", topic="rain")
            page = wait_for("the story of rain", lambda: "[finished]" in get("/") and get("/"))
            if "rain [finished]: once there was rain and then it was over\n" != page:
                raise SystemExit("net_stream_checks: unexpected page: %r" % page)

            # one that never ends: the program closes it, at 200 bytes, and
            # the service's stream is cut
            before = written["cut"]
            post("/tell", topic="forever")
            page = wait_for("the endless story to be closed", lambda: "[closed: long enough]" in get("/") and get("/"))
            line = [l for l in page.splitlines() if l.startswith("forever ")][0]
            words = line.split("]: ", 1)[1]
            if not (190 <= len(words) <= 200 and words.startswith("and on and on")):
                raise SystemExit("net_stream_checks: the endless story is %d bytes: %r" % (len(words), line))
            wait_for("the service to see its stream closed", lambda: written["cut"] > before)
            sent = written["events"]
            time.sleep(0.5)
            if written["events"] != sent:
                raise SystemExit("net_stream_checks: the service is still being read after the stream was closed")

            # the port waits for each event's tick. With the server stopped
            # (the port is not: it is another process), a service that
            # writes as fast as it can fills the buffers between them, and
            # then cannot write: the port holds one event, however many come
            post("/tell", topic="flood")
            wait_for("the flood", lambda: "flood [" in get("/"))
            server.send_signal(signal.SIGSTOP)
            try:
                a = None
                for _ in range(40):
                    time.sleep(0.5)
                    b = written["events"]
                    if b == a:
                        break
                    a = b
                else:
                    raise SystemExit("net_stream_checks: the service was never held back (%d events written)" % b)
                port_kb = port_memory_kb(server.pid)
            finally:
                server.send_signal(signal.SIGCONT)
            if port_kb is not None and port_kb > 200 * 1024:
                raise SystemExit("net_stream_checks: the net port holds %d MB of a stream it should hold one event of" % (port_kb // 1024))
            page = wait_for("the flood to be closed", lambda: get("/").count("[closed: long enough]") == 2 and get("/"))
            line = [l for l in page.splitlines() if l.startswith("flood ")][0]
            if line.split("]: ", 1)[1] != " x" * 100:
                raise SystemExit("net_stream_checks: the flood's story: %r" % line[:80])
        except SystemExit:
            log.flush()
            sys.stderr.write(open(os.path.join(tmp, "ol.log"), "rb").read().decode("utf-8", "replace")[-4000:])
            raise
        finally:
            server.kill()
            server.wait()
            log.close()
            service.shutdown()
    with tempfile.TemporaryDirectory(prefix="ol-net-") as tmp:
        grants(sys.argv[1], tmp)
    print("net port: a granted secret goes to its host only")
    print("net stream: events arrive as ticks, the program closes an endless stream, and the port waits for each tick")


if __name__ == "__main__":
    main()
