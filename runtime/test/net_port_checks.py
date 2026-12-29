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
            response = self.response([b"echo a-", b"secret"])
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
        ctx.wrap_socket.assert_called_once_with(fake_sock, server_hostname="api.example", do_handshake_on_connect=False)
        wrapped_sock.do_handshake.assert_called_once_with()
        self.assertIs(conn.sock, wrapped_sock)

    def test_sandbox_proxy_handler_skips_proxy_for_pinned_requests(self):
        handler = net.SandboxSafeProxyHandler({"http": "http://127.0.0.1:1", "https": "http://127.0.0.1:1"})
        pinned_req = net.urllib.request.Request("http://api.example/hit")
        pinned_req._ol_pinned_addrs = [(socket.AF_INET, socket.SOCK_STREAM, socket.IPPROTO_TCP, ("93.184.216.34", 80))]
        self.assertIsNone(handler.proxy_open(pinned_req, "http://127.0.0.1:1", "http"))

    # ---------- what a request is made of ----------

    def ask(self, contract, fields, grants=None, env=None):
        """The status and body of a request that must not reach the network."""
        with patch.dict(net.os.environ, env or {}, clear=True), \
                patch.object(net.socket, "getaddrinfo", side_effect=self.public_dns), \
                patch.object(net.opener, "open", side_effect=AssertionError("sent")) as opening, \
                patch.object(net, "send") as send:
            net.request("ask", contract, fields, grants)
            opening.assert_not_called()
            name, reply = send.call_args.args
            self.assertEqual((name, reply[:len(fields)]), ("ask_reply", fields))
            return reply[-2], reply[-1]

    def test_framing_and_routing_headers_are_the_ports(self):
        for h in ["Host", "host", "Content-Length", "content_length", "Transfer-Encoding", "Connection", "Upgrade",
                  "TE", "Trailer", "Expect", "Proxy-Authorization", "proxy_connection", "X-Forwarded-Host"]:
            c = dict(self.contract(), headers=[[h, [["text", "x"]]]])
            with self.subTest(header=h):
                status, body = self.ask(c, [b"q"])
                self.assertEqual((status, body), (0, b"a request does not set the header " + h.encode()))

    def test_a_secret_no_header_can_carry_is_never_quoted(self):
        for value in ["sk-live-0123\n", "sk-live-0123\r\nX: y", "sk-live-0123\u2026", "sk-live-0123\x7f"]:
            for grants in [None, {"KEY": "api.example:8443"}]:
                with self.subTest(value=value, grants=grants):
                    status, body = self.ask(self.contract(), [b"q"], grants, {"KEY": value})
                    self.assertEqual(status, 0)
                    self.assertIn(b"the secret KEY has a character no header can carry", body)
                    self.assertNotIn(b"0123", body)

    def test_an_error_never_quotes_a_secret(self):
        with patch.dict(net.os.environ, {"KEY": "hush-hush"}), patch.object(net, "send") as send, \
                patch.object(net.opener, "open", side_effect=OSError("bad reply: Bearer hush-hush")):
            net.request("ask", self.contract(), [b"q"])
        self.assertEqual(send.call_args.args, ("ask_reply", [b"q", 0, b"bad reply: Bearer *********"]))

    def test_secrets_that_overlap_are_masked_whole(self):
        for secrets in [[b"abc", b"abcdef-9"], [b"abcdef-9", b"abc"]]:
            self.assertEqual(net.mask(b"[abcdef-9] abc", secrets), b"[********] ***")
        # and one that begins inside the other, or inside itself
        self.assertEqual(net.mask(b"-abcdefg-", [b"abcd", b"cdefg"]), b"-*******-")
        self.assertEqual(net.mask(b"xababax", [b"aba"]), b"x*****x")
        self.assertEqual(list(net.pieces(self.reader(b"data: abcdef-9\n\n"), "sse", 99, [b"abc", b"abcdef-9"])), [b"********"])

    def test_a_plain_http_secret_goes_to_this_machine_only(self):
        c = self.contract("http://api.example/ask")
        self.assertEqual(self.ask(c, [b"q"], None, {"KEY": "k"})[0], 0)
        self.assertEqual(self.ask(self.contract("http://localhost.evil.example/"), [b"q"], None, {"KEY": "k"})[0], 0)
        for url, env in [("http://localhost:8799/ask", {}), ("http://127.0.0.1/ask", {}), ("http://[::1]:8799/ask", {}),
                         ("http://api.example/ask", {"OL_NET_ALLOW_HTTP_SECRETS": "1"}),
                         ("http://api.example/ask", {"OL_NET_ALLOW_HTTP_SECRETS": "other.example, API.example"})]:
            with self.subTest(url=url), patch.dict(net.os.environ, dict(env, KEY="k"), clear=True):
                secrets = []
                req = net.prepare("ask", self.contract(url), [b"q"], None, secrets)
                self.assertEqual((req.get_header("Authorization"), secrets), ("Bearer k", [b"k"]))

        with patch.dict(net.os.environ, {"OL_NET_ALLOW_HTTP_SECRETS": "other.example,api.example:8080"}):
            self.assertEqual(self.ask(c, [b"q"], None, {"KEY": "k"})[0], 0)

    def test_a_hole_of_no_field_is_status_zero(self):
        status, body = self.ask(dict(self.contract(), headers=[], body='{"a":{{q}},"b":{{nope}}}'), [b"q"])
        self.assertEqual(status, 0)
        self.assertIn(b"{{nope}}, which is not one of its fields", body)

    def test_addresses_that_are_not_the_public_network(self):
        for a in ["168.63.129.16", "192.88.99.1", "fec0::1", "::ffff:168.63.129.16", "64:ff9b::a9fe:a9fe", "64:ff9b:1::1",
                  "2002:7f00:1::1", "2001:0:1::1", "fd00:ec2::254", "100.100.100.200", "192.0.0.192", "nonsense"]:
            self.assertTrue(net._is_disallowed_ip(a, fail_closed=True), a)
        for a in ["93.184.216.34", "168.63.129.15", "2606:2800:220:1:248:1893:25c8:1946", "::ffff:93.184.216.34"]:
            self.assertFalse(net._is_disallowed_ip(a, fail_closed=True), a)

    def test_the_operator_allows_one_private_service(self):
        c = dict(method="GET", url="http://127.0.0.1:8799/x", fields=[], fixed=[], headers=[])
        for allowed, url, ok in [("127.0.0.1:8799", c["url"], True), ("a:1, 127.0.0.1:8799", c["url"], True),
                                 ("127.0.0.1:8799", "http://127.0.0.1:8798/x", False), ("127.0.0.1", c["url"], False),
                                 ("", c["url"], False), ("1", c["url"], True), ("0", c["url"], False)]:
            with self.subTest(allowed=allowed, url=url), patch.dict(net.os.environ, {"OL_NET_ALLOW_PRIVATE": allowed}, clear=True):
                if ok:
                    self.assertTrue(net.check_url(url, {})[1])
                else:
                    self.assertRaises(PermissionError, net.check_url, url, {})

    # ---------- what the port survives ----------

    def test_an_integer_too_long_is_answered(self):
        for digits in [b"9" * 4001, b"9" * 100000, b"-" + b"9" * 5000]:
            name, fields = net.decode(b"ask " + digits + b" 1:q")
            self.assertEqual((name, fields[1]), ("ask", b"q"))
            self.assertEqual(net.enc(fields[0]), digits)
            c = dict(self.contract(), headers=[], fields=["n", "q"])
            status, body = self.ask(c, fields)
            self.assertEqual((status, body), (0, b"a number of more than 4000 digits is not sent"))
        self.assertEqual(net.decode(b"ask " + b"9" * 4000)[1], [int("9" * 4000)])

    def test_a_bad_message_does_not_end_the_port(self):
        body = b"ask 1:q"
        bad = [b"ask x", b"ask 99:short", b"ask -1:q", b"ask " + b"9" * 5000 + b":q", b"ask 1.5"]
        frames = b"".join(str(len(m)).encode() + b"\n" + m for m in bad + [body])
        inp = Mock(buffer=io.BytesIO(frames))
        with patch.object(net.sys, "argv", ["olnet.py", json.dumps({"ask": self.contract()}), "{}"]), \
                patch.object(net.sys, "stdin", inp), patch.object(net.threading, "Thread") as thread, \
                patch.object(net.sys, "stderr", io.StringIO()) as said:
            net.main()
        self.assertEqual(said.getvalue().count("cannot be read"), len(bad))
        self.assertEqual(thread.call_args.kwargs["args"], ("ask", self.contract(), [b"q"], {}))
        for head in [b"-5\nask 1:q", b"five\nask 1:q"]:
            with patch.object(net.sys, "argv", ["olnet.py", "{}", "{}"]), \
                    patch.object(net.sys, "stdin", Mock(buffer=io.BytesIO(head))), patch.object(net.threading, "Thread"), \
                    self.assertRaises(SystemExit):
                net.main()

    def test_no_thread_is_an_answer(self):
        inp = Mock(buffer=io.BytesIO(b"7\nask 1:q7\ntap 1:q"))
        contracts = {"ask": self.contract(), "tap": self.stream_contract()}
        with patch.object(net.sys, "argv", ["olnet.py", json.dumps(contracts)]), patch.object(net.sys, "stdin", inp), \
                patch.object(net.threading, "Thread", side_effect=[Mock(), RuntimeError("can't start new thread"), RuntimeError("no")]), \
                patch.object(net, "send") as send:
            net.main()
        self.assertEqual([c.args[0] for c in send.call_args_list], ["ask_reply", "tap_reply"])
        for c in send.call_args_list:
            self.assertEqual(c.args[1], [b"q", 0, b"the net port has no thread for this request"])
        self.assertEqual(net.streams, {})

    def test_a_reply_is_text_cut_between_characters(self):
        self.assertEqual(net.text_of("ab\u00e9".encode(), 3), b"ab")
        self.assertEqual(net.text_of(b"a\xffb", 9), "a\ufffdb".encode())
        for part in [b"x" * (net.MAX_BODY - 1) + "\u00e9".encode() + b"yy", b"x" * net.MAX_BODY + b"y"]:
            r = self.response([part[i:i + 65536] for i in range(0, len(part), 65536)])
            r.__enter__ = Mock(return_value=r)
            r.__exit__ = Mock(return_value=False)
            with patch.object(net.opener, "open", return_value=r), patch.object(net, "send") as send:
                net.request("ask", dict(self.contract(), headers=[]), [b"q"])
            body = send.call_args.args[1][-1]
            self.assertLessEqual(len(body), net.MAX_BODY)
            self.assertEqual(set(body.decode("utf-8")), {"x"})

    def test_a_reply_that_trickles_is_given_up(self):
        """Headers, or a body, that come a byte at a time: each read is in time, the whole is not."""
        stop = threading.Event()

        def drip(conn, first, byte):
            try:
                conn.recv(65536)
                conn.sendall(first)
                while not stop.wait(0.05):
                    conn.sendall(byte)
            except OSError:
                pass

        def serve(srv, first, byte):
            while True:
                try:
                    conn, _ = srv.accept()
                except OSError:
                    return
                threading.Thread(target=drip, args=(conn, first, byte), daemon=True).start()

        stream = dict(self.contract(), headers=[], stream="lines", frame=64)
        whole = dict(self.contract(), headers=[])
        ok = b"HTTP/1.1 200 OK\r\nContent-Length: 100000\r\n\r\n"
        threading.Thread(target=net.watch_due, daemon=True).start()
        for what, first, byte, contract, expected in [
                ("headers", b"HTTP/1.1 200 OK\r\nX: ", b"x", whole, b"no whole reply within 1 seconds"),
                ("body", ok, b"x", whole, b"no whole reply within 1 seconds"),
                ("a stream's headers", b"HTTP/1.1 200 OK\r\nX: ", b"x", stream, b""),
                ("a stream's piece", ok, b"x", stream, b"the stream broke: no whole piece within 1 seconds")]:
            srv = socket.create_server(("127.0.0.1", 0))
            threading.Thread(target=serve, args=(srv, first, byte), daemon=True).start()
            c = dict(contract, url="http://127.0.0.1:%d/" % srv.getsockname()[1])
            with self.subTest(what=what), patch.object(net, "DEADLINE", 1), patch.object(net, "PIECE_WAIT", 1), \
                    patch.object(net, "send") as send:
                began = net.time.monotonic()
                if contract is stream:
                    st, _ = net.open_stream("ask", [b"q"])
                    run = threading.Thread(target=net.stream, args=("ask", c, [b"q"], st), daemon=True)
                else:
                    run = threading.Thread(target=net.request, args=("ask", c, [b"q"]), daemon=True)
                run.start()
                run.join(10)
                self.assertFalse(run.is_alive(), "still waiting")
                self.assertLess(net.time.monotonic() - began, 5)
                self.assertEqual(send.call_args.args[1][:2], [b"q", 0])
                self.assertIn(expected, send.call_args.args[1][2])
            srv.close()
        stop.set()
        self.assertEqual(net.streams, {})

    def test_net_rewrite(self):
        self.assertEqual(
            net.rewrite_url("https://api.example/v1/ask?a=1", "https://api.example=http://127.0.0.1:8080"),
            "http://127.0.0.1:8080/v1/ask?a=1",
        )
        # Never match across a hostname boundary.
        self.assertEqual(
            net.rewrite_url("https://api.example.evil/ask", "https://api.example=http://127.0.0.1:8080"),
            "https://api.example.evil/ask",
        )
        # Longest prefix wins.
        spec = "https://api.example=http://a:1, https://api.example/v2=http://b:2"
        self.assertEqual(net.rewrite_url("https://api.example/v2/items", spec), "http://b:2/items")
        self.assertEqual(net.rewrite_url("https://api.example/v1/items", spec), "http://a:1/v1/items")
        # End-to-end prepare() rewrites URL while still validating secret grants and rewritten target.
        response = self.response([b"ok"])
        response.__enter__ = Mock(return_value=response)
        response.__exit__ = Mock(return_value=False)
        with patch.dict(net.os.environ, {"KEY": "s3cr3t", "OL_NET_REWRITE": "https://api.example:8443=http://127.0.0.1:9999"}), \
                patch.object(net.opener, "open", return_value=response) as opening, \
                patch.object(net, "send") as send:
            net.request("ask", self.contract("https://api.example:8443/ask"), [b"hi"], grants=None)
            req = opening.call_args.args[0]
            self.assertEqual(req.full_url, "http://127.0.0.1:9999/ask")
            self.assertEqual(send.call_args.args, ("ask_reply", [b"hi", 200, b"ok"]))
        # In sandbox mode, rewriting to loopback still obeys OL_NET_ALLOW_PRIVATE.
        with patch.dict(net.os.environ, {"KEY": "s3cr3t", "OL_NET_REWRITE": "https://api.example:8443=https://127.0.0.1:9999"}), \
                patch.object(net.opener, "open") as opening, \
                patch.object(net, "send") as send:
            net.request("ask", self.contract("https://api.example:8443/ask"), [b"hi"], grants={"KEY": "api.example:8443"})
            opening.assert_not_called()
            self.assertEqual(send.call_args.args[1][-2], 0)
            self.assertIn(b"private or loopback", send.call_args.args[1][-1])


if __name__ == "__main__":
    unittest.main()
