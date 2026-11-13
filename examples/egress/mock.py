"""A stand-in answering service for ask.ol and stream.ol, on port 8799.

It answers POST /v1/answer with a JSON object whose "answer" says what it
was sent: the question, the model and the Authorization header. Echoing the
header shows that the net port never hands a secret to the program: the key
comes back masked with asterisks. The reply has other fields too ("model",
"usage"), which ask.ol does not declare and so never sees.

It answers POST /v1/stream a little at a time, as server-sent events (the way
a chat completion with "stream": true is sent): one event for each word about
the topic, each a JSON object with a "delta", then "[DONE]". The topic
"forever" never ends: stream.ol closes that stream itself.
"""

import itertools
import json
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer


class Handler(BaseHTTPRequestHandler):
    def do_POST(self):
        body = self.rfile.read(int(self.headers.get("Content-Length") or 0))
        sent = json.loads(body or b"{}")
        if self.path.startswith("/v1/stream"):
            return self.stream(str(sent.get("topic")))
        answer = "you asked %r (model %s; authorization: %s)" % (
            sent.get("question"), sent.get("model"), self.headers.get("Authorization"))
        reply = {"model": sent.get("model"), "answer": answer, "usage": {"tokens": len(answer.split())}}
        data = json.dumps(reply, indent=1).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def stream(self, topic):
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        words = ("once there was %s and then it was over" % topic).split()
        if topic == "forever":
            words = itertools.cycle(["and", "on"])
        try:
            for i, word in enumerate(words):
                event = {"delta": ("" if i == 0 else " ") + word, "index": i}
                self.wfile.write(b"data: " + json.dumps(event).encode("utf-8") + b"\n\n")
                self.wfile.flush()
                time.sleep(0.01)
            self.wfile.write(b"data: [DONE]\n\n")
        except OSError:
            pass  # the other side closed the stream

    def log_message(self, *args):
        pass


if __name__ == "__main__":
    ThreadingHTTPServer(("127.0.0.1", 8799), Handler).serve_forever()
