"""Net-port grants and replies, without contacting an external service."""
import importlib.util
import io
import json
from pathlib import Path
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

    def test_granted_and_unsandboxed(self):
        for grants in [None, net.parse_grants('{"KEY":"API.EXAMPLE:8443"}')]:
            response = Mock(status=200)
            response.read.return_value = b"echo a-secret"
            response.__enter__ = Mock(return_value=response)
            response.__exit__ = Mock(return_value=False)
            with patch.dict(net.os.environ, {"KEY": "a-secret"}), \
                    patch.object(net.opener, "open", return_value=response) as opening, \
                    patch.object(net, "send") as send:
                net.request("ask", self.contract("https://API.EXAMPLE:8443/ask"), [b"hello"], grants)
                req = opening.call_args.args[0]
                self.assertEqual(req.get_header("Authorization"), "Bearer a-secret")
                self.assertEqual(json.loads(req.data), {"q": "hello"})
                self.assertEqual(send.call_args.args, ("ask_reply", [b"hello", 200, b"echo ********"]))

    def test_missing_secret_is_status_zero(self):
        with patch.dict(net.os.environ, {}, clear=True), patch.object(net, "send") as send:
            net.request("ask", self.contract(), [], {"KEY": "api.example:8443"})
            self.assertEqual(send.call_args.args[1][-2], 0)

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

    def test_redirects_are_never_followed(self):
        self.assertIsNone(net.NoRedirect().redirect_request(None, None, 302, "", {}, "https://elsewhere/"))


if __name__ == "__main__":
    unittest.main()
