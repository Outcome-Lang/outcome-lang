"""Net-port grants and replies, without contacting an external service."""
import http.server
import importlib.util
import io
import json
from pathlib import Path
import socket
import threading
import unittest
from unittest.mock import Mock, patch

spec = importlib.util.spec_from_file_location("olnet", Path(__file__).parents[1] / "ports" / "olnet.py")
net = importlib.util.module_from_spec(spec)
spec.loader.exec_module(net)


class NetPortChecks(unittest.TestCase):
    def contract(self, url="https://api.example:8443/ask"):
        return dict(method="POST", url=url, fields=["q"], fixed=[],
                    headers=[["Authorization", [["text", "Bearer "], ["secret", "KEY"]]]])

    def test_denied_before_environment_or_network(self):
        for grants, url in [({}, "https://api.example:8443/ask"),
                            ({"KEY": "other.example"}, "https://api.example:8443/ask"),
                            ({"KEY": "api.example"}, "https://api.example:8443/ask"),
                            ({"KEY": "api.example"}, "https://api.example.evil/ask"),
                            ({"KEY": "user@api.example"}, "https://user@api.example/ask"),
                            ({"KEY": "api.example"}, "file://api.example/ask"),
                            ({"KEY": "api.example"}, "https://api.example/\nask")]:
            with self.subTest(grants=grants, url=url), patch.object(net.os, "environ") as env, \
                    patch.object(net.opener, "open") as opening, patch.object(net, "send") as send:
                net.request("ask", self.contract(url), [b"question"], grants)
                env.get.assert_not_called()
                opening.assert_not_called()
                self.assertEqual(send.call_args.args[1][-2], 0)

    def public_dns(self, host, port, *args, **kwargs):
        return [(socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP, "", ("93.184.216.34", port))]

    def test_granted_and_unsandboxed(self):
        for grants in [None, net.parse_grants('{"KEY":"API.EXAMPLE:8443"}')]:
            response = Mock(status=200)
            response.read.return_value = b"echo a-secret"
            response.__enter__ = Mock(return_value=response)
            response.__exit__ = Mock(return_value=False)
            with patch.dict(net.os.environ, {"KEY": "a-secret"}), \
                    patch.object(net.socket, "getaddrinfo", side_effect=self.public_dns), \
                    patch.object(net.opener, "open", return_value=response) as opening, \
                    patch.object(net, "send") as send:
                net.request("ask", self.contract("https://API.EXAMPLE:8443/ask"), [b"hello"], grants)
                req = opening.call_args.args[0]
                self.assertEqual(req.get_header("Authorization"), "Bearer a-secret")
                self.assertEqual(json.loads(req.data), {"q": "hello"})
                if grants is not None:
                    self.assertEqual(req._ol_pinned_addrs,
                                     [(socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP, ("93.184.216.34", 8443))])
                else:
                    self.assertIsNone(req._ol_pinned_addrs)
                self.assertEqual(send.call_args.args, ("ask_reply", [b"hello", 200, b"echo ********"]))

    def test_missing_secret_is_status_zero(self):
        with patch.dict(net.os.environ, {}, clear=True), \
                patch.object(net.socket, "getaddrinfo", side_effect=self.public_dns), \
                patch.object(net, "send") as send:
            net.request("ask", self.contract(), [], {"KEY": "api.example:8443"})
            self.assertEqual(send.call_args.args[1][-2], 0)
            self.assertIn(b"is not set", send.call_args.args[1][-1])

    def test_malformed_grants_fail_closed(self):
        for text in ["null", "[]", '"host"', '{"KEY":null}', '{"KEY":7}', '{"KEY":""}', "{"]:
            with self.subTest(text=text), self.assertRaises((ValueError, TypeError)):
                net.parse_grants(text)

    def test_main_passes_grants_to_every_request(self):
        body = b"ask 1:q"
        inp = Mock(buffer=io.BytesIO(str(len(body)).encode() + b"\n" + body))
        with patch.object(net.sys, "argv", ["olnet.py", json.dumps({"ask": self.contract()}), "{}"]), \
                patch.object(net.sys, "stdin", inp), patch.object(net.threading, "Thread") as thread:
            net.main()
            self.assertEqual(thread.call_args.kwargs["args"], ("ask", self.contract(), [b"q"], {}))

    # ---------- streamed replies ----------

    def reader(self, data, step=7):
        chunks = [data[i:i + step] for i in range(0, len(data), step)]
        return lambda n: chunks.pop(0) if chunks else b""

    def test_lines(self):
        body = b"one\r\n\ntwo\n" + b"x" * 50 + b"\nlast"
        self.assertEqual(list(net.pieces(self.reader(body), "lines", 10)), [b"one", b"two", b"x" * 10, b"last"])

    def test_server_sent_events(self):
        body = (b": a comment\n\ndata: {\"a\":1}\n\nevent: note\nid: 4\ndata: first\ndata:second\n\n"
                b"retry: 5\n\ndata\n\ndata: [DONE]\r\n\r\ndata: cut off")
        for step in (1, 3, 4096):
            self.assertEqual(list(net.pieces(self.reader(body, step), "sse", 100)),
                             [b'{"a":1}', b"first\nsecond", b"", b"[DONE]"])

    def test_a_long_piece_is_cut_and_masked(self):
        # the cut is at a character boundary, and a secret is masked before it
        body = "data: ab\u00e9\u00e9\n\n".encode("utf-8")
        self.assertEqual(list(net.pieces(self.reader(body), "sse", 3)), [b"ab"])
        body = b"data: 12345 hush!\n\ndata: " + b"y" * 100000 + b"\n\ndata: after\n\n"
        self.assertEqual(list(net.pieces(self.reader(body), "sse", 8, [b"hush!"])), [b"12345 **", b"y" * 8, b"after"])
        # an endless line is never held: one piece, then nothing until its end
        endless = iter([b"z" * 8192] * 40 + [b"\nnext\n"])
        self.assertEqual(list(net.pieces(lambda n: next(endless, b""), "lines", 16)), [b"z" * 16, b"next"])

    def response(self, parts):
        r = Mock(status=200)
        parts = list(parts)
        r.read1.side_effect = lambda n: parts.pop(0) if parts else b""
        return r

    def stream_contract(self):
        return dict(self.contract(), stream="sse", frame=64)

    def test_one_piece_at_a_time(self):
        r = self.response([b"data: a\n\n", b"data: b\n\ndata: c\n\n"])
        sent, acks = [], []

        def send(name, fields):
            done = net.threading.Event()
            sent.append((name, fields))
            acks.append(done)
            return done

        st, why = net.open_stream("ask", [b"q"])
        self.assertIsNone(why)
        # the same fields again: already open, so not made
        self.assertEqual(net.open_stream("ask", [b"q"]), (None, None))
        with patch.dict(net.os.environ, {"KEY": "k"}), patch.object(net.opener, "open", return_value=r), \
                patch.object(net, "send", side_effect=send):
            t = net.threading.Thread(target=net.stream, args=("ask", self.stream_contract(), [b"q"], st), daemon=True)
            t.start()
            for i, piece in enumerate([b"a", b"b", b"c"]):
                self.wait_for(lambda: len(sent) == i + 1)
                self.assertEqual(sent[i], ("ask_chunk", [b"q", i, 200, piece]))
                # nothing more is read or sent until this piece's tick has run
                net.time.sleep(0.05)
                self.assertEqual(len(sent), i + 1)
                acks[i].set()
            t.join(5)
        self.assertEqual(sent[3], ("ask_reply", [b"q", 200, b""]))
        self.assertNotIn(("ask", (b"q",)), net.streams)

    def test_stop_closes_the_stream(self):
        r = self.response([b"data: a\n\n"] * 50)
        sent, acks = [], []

        def send(name, fields):
            done = net.threading.Event()
            sent.append((name, fields))
            acks.append(done)
            return done

        st, _ = net.open_stream("ask", [b"q"])
        with patch.dict(net.os.environ, {"KEY": "k"}), patch.object(net.opener, "open", return_value=r), \
                patch.object(net, "send", side_effect=send), patch.object(net, "hang_up") as hang_up:
            t = net.threading.Thread(target=net.stream, args=("ask", self.stream_contract(), [b"q"], st), daemon=True)
            t.start()
            self.wait_for(lambda: len(sent) == 1)
            # the piece's tick asks to stop: the stop reaches the port before the ack
            net.stop_stream("ask", [b"q"])
            hang_up.assert_called_once_with(r)
            acks[0].set()
            t.join(5)
        self.assertEqual(sent, [("ask_chunk", [b"q", 0, 200, b"a"]), ("ask_reply", [b"q", 200, b""])])
        r.close.assert_called()
        # a stop for a stream that is not open does nothing
        net.stop_stream("ask", [b"q"])

    def test_a_reply_that_is_not_2xx_is_not_streamed(self):
        error = net.urllib.error.HTTPError("https://api.example:8443/ask", 429, "slow down", {}, io.BytesIO(b"too many: k"))
        st, _ = net.open_stream("ask", [b"q"])
        with patch.dict(net.os.environ, {"KEY": "k"}), patch.object(net.opener, "open", side_effect=error), \
                patch.object(net, "send") as send:
            net.stream("ask", self.stream_contract(), [b"q"], st)
        self.assertEqual(send.call_args.args, ("ask_reply", [b"q", 429, b"too many: *"]))

    def test_a_broken_stream_ends_with_status_zero(self):
        r = Mock(status=200)
        r.read1.side_effect = [b"data: a\n\n", TimeoutError("timed out")]
        st, _ = net.open_stream("ask", [b"q"])
        sent = []

        def send(name, fields):
            sent.append((name, fields))
            done = net.threading.Event()
            done.set()
            return done

        with patch.dict(net.os.environ, {"KEY": "k"}), patch.object(net.opener, "open", return_value=r), \
                patch.object(net, "send", side_effect=send):
            net.stream("ask", self.stream_contract(), [b"q"], st)
        self.assertEqual(sent, [("ask_chunk", [b"q", 0, 200, b"a"]), ("ask_reply", [b"q", 0, b"the stream broke: timed out"])])

    def test_too_many_streams(self):
        opened = [net.open_stream("ask", [i])[0] for i in range(net.MAX_STREAMS)]
        self.assertTrue(all(opened))
        st, why = net.open_stream("ask", [-1])
        self.assertIsNone(st)
        self.assertIn("too many open streams", why)
        net.streams.clear()

    def test_main_acks_stops_and_starts_streams(self):
        def framed(*msgs):
            return b"".join(str(len(m)).encode() + b"\n" + m for m in msgs)

        first, second = net.threading.Event(), net.threading.Event()
        net.unacked.extend([first, second])
        inp = Mock(buffer=io.BytesIO(framed(b"%ack", b"ask 1:q", b"ask_stop 1:q", b"ask_stop 1:z", b"other 1:q")))
        with patch.object(net.sys, "argv", ["olnet.py", json.dumps({"ask": self.stream_contract()})]), \
                patch.object(net.sys, "stdin", inp), patch.object(net.threading, "Thread") as thread, \
                patch.object(net, "hang_up"):
            net.main()
        # one ack releases the oldest message only
        self.assertTrue(first.is_set())
        self.assertFalse(second.is_set())
        net.unacked.clear()
        self.assertEqual(thread.call_args.kwargs["target"], net.stream)
        st = thread.call_args.kwargs["args"][3]
        self.assertTrue(st.stopped.is_set())
        net.streams.clear()

    def wait_for(self, cond):
        for _ in range(500):
            if cond():
                return
            net.time.sleep(0.01)
        self.fail("timed out waiting")

    def test_redirects_are_never_followed(self):
        self.assertIsNone(net.NoRedirect().redirect_request(None, None, 302, "", {}, "https://elsewhere/"))

    def test_sandbox_blocks_private_hosts_and_plaintext_secrets(self):
        for url in [
            "http://127.0.0.1:8080/secret",
            "http://169.254.169.254/latest/meta-data/",
            "http://10.0.0.1/internal",
            "http://localhost/admin",
            "http://[::1]/admin",
        ]:
            with self.subTest(url=url), patch.dict(net.os.environ, {}, clear=True), \
                    patch.object(net.opener, "open") as opening, patch.object(net, "send") as send:
                c = dict(method="GET", url=url, fields=[], fixed=[], headers=[])
                net.request("fetch", c, [], grants={})
                opening.assert_not_called()
                self.assertEqual(send.call_args.args[1][-2], 0)
        # Secrets over plaintext http:// are refused in sandbox mode
        with patch.dict(net.os.environ, {"KEY": "secret-val"}, clear=True), \
                patch.object(net.opener, "open") as opening, patch.object(net, "send") as send:
            net.request("ask", self.contract("http://api.example/ask"), [b"q"], grants={"KEY": "api.example"})
            opening.assert_not_called()
            self.assertEqual(send.call_args.args[1][-2], 0)

    def test_sandbox_dns_fails_closed_and_blocks_cgnat_and_mapped_ipv6(self):
        # DNS resolution failure must fail closed before reading secrets or connecting
        with patch.dict(net.os.environ, {"KEY": "secret-val"}, clear=True), \
                patch.object(net.socket, "getaddrinfo", side_effect=socket.gaierror("NXDOMAIN")), \
                patch.object(net.opener, "open") as opening, patch.object(net, "send") as send:
            net.request("ask", self.contract("https://api.example:8443/ask"), [b"q"],
                        grants={"KEY": "api.example:8443"})
            opening.assert_not_called()
            self.assertEqual(send.call_args.args[1][-2], 0)
            self.assertIn(b"resolution failed", send.call_args.args[1][-1])

        # Any disallowed IP in the answer set (CGNAT, IPv4-mapped loopback, mixed public+private) must fail closed
        for bad_addrs in [
            [(socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP, "", ("100.64.0.1", 443))],
            [(socket.AF_INET6, socket.SOCK_STREAM, socket.IPPROTO_TCP, "", ("::ffff:127.0.0.1", 443, 0, 0))],
            [(socket.AF_INET6, socket.SOCK_STREAM, socket.IPPROTO_TCP, "", ("::ffff:169.254.169.254", 443, 0, 0))],
            [
                (socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP, "", ("93.184.216.34", 443)),
                (socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP, "", ("10.0.0.5", 443)),
            ],
        ]:
            with self.subTest(bad_addrs=bad_addrs), patch.dict(net.os.environ, {"KEY": "secret-val"}, clear=True), \
                    patch.object(net.socket, "getaddrinfo", return_value=bad_addrs), \
                    patch.object(net.opener, "open") as opening, patch.object(net, "send") as send:
                net.request("ask", self.contract("https://api.example/ask"), [b"q"],
                            grants={"KEY": "api.example"})
                opening.assert_not_called()
                self.assertEqual(send.call_args.args[1][-2], 0)

    def test_sandbox_pins_resolved_ip_preventing_dns_rebinding(self):
        seen_hosts = []

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_POST(self):
                seen_hosts.append(self.headers.get("Host"))
                n = int(self.headers.get("Content-Length", "0"))
                body = self.rfile.read(n)
                self.send_response(200)
                self.end_headers()
                self.wfile.write(b"ok:" + body)

            def log_message(self, *args):
                pass

        srv = http.server.HTTPServer(("127.0.0.1", 0), Handler)
        port = srv.server_address[1]
        t = threading.Thread(target=srv.serve_forever, daemon=True)
        t.start()
        try:
            calls = [0]

            def fake_getaddrinfo(host, p, *args, **kwargs):
                calls[0] += 1
                if calls[0] > 1:
                    raise AssertionError("DNS rebinding TOCTOU: second getaddrinfo call during connect!")
                return [(socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP, "", ("127.0.0.1", port))]

            contract = dict(method="POST", url=f"http://rebind.example:{port}/hit",
                            fields=["q"], fixed=[], headers=[])
            with patch.dict(net.os.environ, {"OL_NET_ALLOW_PRIVATE": "1", "HTTP_PROXY": "http://127.0.0.1:1"}, clear=True), \
                    patch.object(net.socket, "getaddrinfo", side_effect=fake_getaddrinfo), \
                    patch.object(net, "send") as send:
                net.request("hit", contract, [b"hi"], grants={})
            self.assertEqual(calls[0], 1)
            self.assertEqual(seen_hosts, [f"rebind.example:{port}"])
            self.assertEqual(send.call_args.args[1][1], 200)
            self.assertEqual(send.call_args.args[1][2], b'ok:{"q": "hi"}')
        finally:
            srv.shutdown()
            srv.server_close()

    def test_pinned_https_preserves_sni_and_skips_second_dns_lookup(self):
        fake_sock = Mock()
        wrapped_sock = Mock()
        ctx = Mock()
        ctx.wrap_socket.return_value = wrapped_sock
        pinned = [(socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP, ("93.184.216.34", 8443))]
        conn = net.PinnedHTTPSConnection("api.example", 8443, context=ctx, pinned_addrs=pinned)
        with patch.object(net.socket, "getaddrinfo", side_effect=AssertionError("must not re-resolve DNS")), \
                patch.object(net.socket, "socket", return_value=fake_sock) as sock_ctor:
            conn.connect()
        sock_ctor.assert_called_once_with(socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP)
        fake_sock.connect.assert_called_once_with(("93.184.216.34", 8443))
        ctx.wrap_socket.assert_called_once_with(fake_sock, server_hostname="api.example")
        self.assertIs(conn.sock, wrapped_sock)

    def test_sandbox_proxy_handler_skips_proxy_for_pinned_requests(self):
        handler = net.SandboxSafeProxyHandler({"http": "http://127.0.0.1:1", "https": "http://127.0.0.1:1"})
        pinned_req = net.urllib.request.Request("http://api.example/hit")
        pinned_req._ol_pinned_addrs = [(socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP, ("93.184.216.34", 80))]
        self.assertIsNone(handler.proxy_open(pinned_req, "http://127.0.0.1:1", "http"))


if __name__ == "__main__":
    unittest.main()
