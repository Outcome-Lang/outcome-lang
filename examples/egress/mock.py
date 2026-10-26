"""A stand-in answering service for ask.ol, on port 8799.

It answers POST /v1/answer with a JSON object whose "answer" says what it
was sent: the question, the model and the Authorization header. Echoing the
header shows that the net port never hands a secret to the program: the key
comes back masked with asterisks. The reply has other fields too ("model",
"usage"), which ask.ol does not declare and so never sees.
"""

import json
from http.server import BaseHTTPRequestHandler, HTTPServer


class Handler(BaseHTTPRequestHandler):
    def do_POST(self):
        body = self.rfile.read(int(self.headers.get("Content-Length") or 0))
        sent = json.loads(body or b"{}")
        answer = "you asked %r (model %s; authorization: %s)" % (
            sent.get("question"), sent.get("model"), self.headers.get("Authorization"))
        reply = {"model": sent.get("model"), "answer": answer, "usage": {"tokens": len(answer.split())}}
        data = json.dumps(reply, indent=1).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *args):
        pass


HTTPServer(("127.0.0.1", 8799), Handler).serve_forever()
