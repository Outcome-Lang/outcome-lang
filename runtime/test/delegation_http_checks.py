"""Real HTTP, restart, and two sandboxed OL clients against extracted policy.

Usage: python3 delegation_http_checks.py OLCOORD_EXE [OL_EXE]
This is executable integration evidence, not a substitute for the Rocq proofs.
All credentials/tokens are generated and retained by this host-side driver.
"""
import concurrent.futures
import http.client
import json
import os
from pathlib import Path
import secrets
import socket
import sqlite3
import subprocess
import sys
import tempfile
import time
import unittest
import urllib.parse


COORD = str(Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else None
OL = str(Path(sys.argv[2]).resolve()) if len(sys.argv) > 2 else None
sys.argv[1:] = []
RESOURCE = "urn:outcome:resource:ledger"
TOKEN_TYPE = "urn:outcome:token-type:delegation"
ROOT = next(parent for parent in Path(__file__).resolve().parents
            if (parent / "examples" / "delegation").is_dir())


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def wait_until(check, timeout=30):
    deadline = time.monotonic() + timeout
    last = None
    while time.monotonic() < deadline:
        try:
            last = check()
            if last:
                return last
        except (OSError, http.client.HTTPException):
            pass
        time.sleep(.05)
    raise AssertionError("condition did not become true; last result: %r" % (last,))


class CoordinatorHTTP(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="ol_delegation_")
        self.directory = Path(self.temp.name)
        self.port = free_port()
        self.processes = []
        self.files = []
        self.auth = {name: "Bearer " + secrets.token_hex(24)
                     for name in ("owner-a", "owner-b", "client-a", "client-b")}
        self.root_tokens = {name: secrets.token_hex(24) for name in ("a", "b")}
        self.expires = int(time.time()) + 3600
        self.config = {
            "credentials": [{"secret": value, "principal": name} for name, value in self.auth.items()],
            "edges": [{"from": "owner-a", "to": "client-a"},
                      {"from": "owner-a", "to": "client-b"},
                      {"from": "owner-b", "to": "client-b"}],
            "roots": [dict(id=self.root_tokens[tenant], subject="user-" + tenant,
                           tenant="tenant-" + tenant, actor="owner-" + tenant,
                           audience="coordinator", scope="append", resource=RESOURCE,
                           expires_at=self.expires, depth=2, budget=2, uses=2)
                      for tenant in ("a", "b")],
        }
        self.config_file = self.directory / "config.json"
        self.config_file.write_text(json.dumps(self.config), encoding="utf-8")
        self.database = self.directory / "coordinator.sqlite"
        self.start_coordinator()

    def tearDown(self):
        for process in reversed(self.processes):
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=5)
        for f in self.files:
            f.close()
        self.temp.cleanup()

    def spawn(self, args, name, env=None):
        log = open(self.directory / (name + ".log"), "wb")
        self.files.append(log)
        process = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=log,
                                   stderr=subprocess.STDOUT, env=env)
        self.processes.append(process)
        return process

    def start_coordinator(self):
        self.coordinator = self.spawn([COORD, "--config", str(self.config_file),
                                      "--db", str(self.database), "--port", str(self.port)],
                                     "coordinator-%d" % len(self.processes))

        def ready():
            if self.coordinator.poll() is not None:
                logs = "\n".join(p.read_text(errors="replace") for p in self.directory.glob("*.log"))
                raise AssertionError("coordinator exited: " + logs)
            with socket.create_connection(("127.0.0.1", self.port), timeout=.2):
                return True
        wait_until(ready)

    def restart(self):
        self.coordinator.terminate()
        self.coordinator.wait(timeout=5)
        self.start_coordinator()

    def request(self, path, payload=None, principal="client-a", token=None, raw=None,
                extra_headers=(), ctype="application/json", method="POST"):
        body = raw if raw is not None else json.dumps(payload).encode()
        if isinstance(body, str):
            body = body.encode()
        connection = http.client.HTTPConnection("127.0.0.1", self.port, timeout=10)
        connection.putrequest(method, path)
        connection.putheader("Content-Type", ctype)
        connection.putheader("Content-Length", str(len(body)))
        if principal is not None:
            connection.putheader("Authorization", self.auth.get(principal, principal))
        if token is not None:
            connection.putheader("X-Outcome-Grant", token)
        for key, value in extra_headers:
            connection.putheader(key, value)
        connection.endheaders(body)
        response = connection.getresponse()
        data = response.read()
        status = response.status
        connection.close()
        return status, json.loads(data)

    def exchange(self, target="client-a", parent="a", key=None, **changes):
        payload = dict(request_id=key or secrets.token_hex(8), subject_token=self.root_tokens[parent],
                       target_client=target, audience="coordinator", scope="append", resource=RESOURCE,
                       expires_at=self.expires - 1, depth=0, budget=2, uses=2)
        payload.update(changes)
        return self.request("/v1/exchange", payload, "owner-" + parent)

    def child(self, target="client-a", **changes):
        status, result = self.exchange(target, **changes)
        self.assertEqual(status, 200, result)
        self.assertTrue(result["ok"], result)
        self.assertEqual(result["token_type"], "N_A")
        self.assertEqual(result["issued_token_type"], TOKEN_TYPE)
        self.assertTrue(result["access_token"])
        return result["access_token"]

    def reserve(self, token, key="reserve", principal="client-a", amount=1, **changes):
        payload = dict(request_id=key, audience="coordinator", scope="append", resource=RESOURCE, amount=amount)
        payload.update(changes)
        return self.request("/v1/reserve", payload, principal, token)

    def finish(self, reservation, key="commit", principal="client-a", route="commit"):
        return self.request("/v1/" + route, dict(request_id=key, reservation=reservation), principal)

    def test_allowed_exact_retry_and_changed_payload(self):
        token = self.child()
        first = self.reserve(token)
        self.assertEqual(first[0], 200, first)
        self.assertEqual(first[1]["access_token"], "")
        self.assertEqual(self.reserve(token), first)
        self.assertEqual(self.reserve(token, amount=2)[0], 403)
        committed = self.finish(first[1]["reservation"])
        self.assertEqual(committed[0], 200, committed)
        self.assertEqual(committed[1]["status"], "committed")
        self.assertEqual(self.finish(first[1]["reservation"]), committed)

    def test_parent_tenant_and_owner_substitution(self):
        token_a, token_b = self.child(), self.child("client-b", parent="b")
        self.assertEqual(self.reserve(token_b, key="foreign-token")[0], 403)
        status, reservation = self.reserve(token_a)
        self.assertEqual(status, 200, reservation)
        self.assertEqual(self.finish(reservation["reservation"], principal="client-b")[0], 403)
        self.assertEqual(self.exchange(subject_token=self.root_tokens["b"])[0], 403)
        self.assertEqual(self.reserve(token_a, key="forged-tenant", tenant="tenant-b")[0], 400)
        self.assertEqual(self.reserve(token_a, key="forged-parent", parent_id=self.root_tokens["b"])[0], 400)

    def test_no_credential_no_authority(self):
        token = self.child()
        self.assertEqual(self.reserve(token, principal=None)[0], 400)
        self.assertEqual(self.reserve(token, principal="Bearer wrong")[0], 403)
        self.assertEqual(self.reserve(token, principal="client-b")[0], 403)
        self.assertEqual(self.exchange("owner-b")[0], 403)

    def test_release_recovers_shared_budget_but_cannot_undo_commit(self):
        token = self.child()
        status, reserved = self.reserve(token, amount=2)
        self.assertEqual(status, 200)
        self.assertEqual(self.reserve(token, key="full")[0], 403)
        self.assertEqual(self.finish(reserved["reservation"], key="release", route="release")[0], 200)
        self.assertEqual(self.finish(reserved["reservation"])[0], 403)
        status, replacement = self.reserve(token, key="replacement", amount=2)
        self.assertEqual(status, 200)
        self.assertEqual(self.finish(replacement["reservation"], key="commit-replacement")[0], 200)
        self.assertEqual(self.finish(replacement["reservation"], key="release-committed", route="release")[0], 403)

    def test_duplicate_and_ambiguous_security_inputs(self):
        token = self.child()
        payload = dict(request_id="x", audience="coordinator", scope="append", resource=RESOURCE, amount=1)
        for headers in [(('Authorization', self.auth['client-a']),),
                        (('X-Outcome-Grant', token),),
                        (('Content-Type', 'application/json'),),
                        (('Content-Length', str(len(json.dumps(payload).encode()))),),
                        (('Transfer-Encoding', 'identity'),)]:
            with self.subTest(headers=[h[0] for h in headers]):
                self.assertEqual(self.request("/v1/reserve", payload, token=token, extra_headers=headers)[0], 400)
        for raw in [json.dumps(payload)[:-1] + ',"amount":2}',
                    json.dumps(payload)[:-1] + ',"act":{"sub":"owner-a"}}',
                    json.dumps(payload).replace('"amount": 1', '"amount": 1.0'),
                    json.dumps(payload).encode().replace(b'"x"', b'"\xff"')]:
            with self.subTest(raw=raw):
                self.assertEqual(self.request("/v1/reserve", token=token, raw=raw)[0], 400)

    def test_narrowing_and_revocation_at_commit(self):
        for changes in [dict(budget=3), dict(uses=3), dict(depth=2),
                        dict(expires_at=self.expires + 1), dict(scope="admin")]:
            with self.subTest(changes=changes):
                self.assertEqual(self.exchange(**changes)[0], 403)
        token = self.child()
        status, reserved = self.reserve(token)
        self.assertEqual(status, 200)
        self.assertEqual(self.request("/v1/revoke", dict(request_id="revoke", token=self.root_tokens["a"]), "owner-a")[0], 200)
        self.assertEqual(self.finish(reserved["reservation"])[0], 403)
        self.assertEqual(self.reserve(token, key="new-after-revoke")[0], 403)

    def test_committed_receipt_retry_after_revocation(self):
        token = self.child()
        status, reserved = self.reserve(token)
        self.assertEqual(status, 200)
        receipt = self.finish(reserved["reservation"])
        self.assertEqual(receipt[0], 200)
        self.assertEqual(self.request("/v1/revoke", dict(request_id="revoke", token=self.root_tokens["a"]), "owner-a")[0], 200)
        self.assertEqual(self.finish(reserved["reservation"]), receipt)

    def test_concurrent_siblings_share_ancestor_budget(self):
        a, b = self.child(), self.child("client-b")
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            futures = [pool.submit(self.reserve, token, "race-" + who, who, 2)
                       for who, token in [("client-a", a), ("client-b", b)]]
            results = [future.result() for future in futures]
        self.assertEqual(sorted(status for status, _ in results), [200, 403], results)

    def test_restart_preserves_receipts_quota_and_revocation(self):
        token = self.child()
        reserved = self.reserve(token)
        receipt = self.finish(reserved[1]["reservation"])
        self.assertEqual(receipt[0], 200)
        self.restart()
        self.assertEqual(self.reserve(token), reserved)
        self.assertEqual(self.finish(reserved[1]["reservation"]), receipt)
        self.assertEqual(self.reserve(token, key="second")[0], 200)
        self.assertEqual(self.reserve(token, key="third")[0], 403)
        self.assertEqual(self.request("/v1/revoke", dict(request_id="revoke", token=self.root_tokens["a"]), "owner-a")[0], 200)
        self.restart()
        self.assertEqual(self.reserve(token, key="revoked")[0], 403)

    def test_expiration_rechecked_after_reservation(self):
        token = self.child(expires_at=int(time.time()) + 2)
        status, reserved = self.reserve(token)
        self.assertEqual(status, 200)
        time.sleep(2.1)
        self.assertEqual(self.finish(reserved["reservation"])[0], 403)

    def test_rfc8693_profile_and_duplicate_form_fields(self):
        fields = dict(grant_type="urn:ietf:params:oauth:grant-type:token-exchange",
                      subject_token_type=TOKEN_TYPE, subject_token=self.root_tokens["a"],
                      outcome_request_id="form-exchange", outcome_target_client="client-a",
                      audience="coordinator", scope="append", resource=RESOURCE,
                      outcome_expires_at=self.expires - 1, outcome_depth=0, outcome_budget=1, outcome_uses=1)
        raw = urllib.parse.urlencode(fields)
        status, result = self.request("/oauth/token", principal="owner-a", raw=raw,
                                      ctype="application/x-www-form-urlencoded")
        self.assertEqual(status, 200, result)
        self.assertEqual(result["token_type"], "N_A")
        self.assertEqual(self.reserve(result["access_token"])[0], 200)
        for bad in [raw + "&subject_token=" + self.root_tokens["b"],
                    raw + "&actor_token=forged", raw + "&requested_token_type=jwt",
                    raw.replace("outcome_budget=1", "outcome_budget=01"),
                    raw.replace("form-exchange", "%FF"), raw.replace("form-exchange", "%Q0")]:
            self.assertEqual(self.request("/oauth/token", principal="owner-a", raw=bad,
                                         ctype="application/x-www-form-urlencoded")[0], 400)

    def test_invalid_genesis_fails_closed(self):
        for mutate in [lambda c: c["credentials"].append(c["credentials"][0]),
                       lambda c: c["edges"].append({"from": "owner-a", "to": "unregistered"}),
                       lambda c: c["roots"][0].update(budget=-1),
                       lambda c: c["roots"][0].update(id="")]:
            config = json.loads(json.dumps(self.config))
            mutate(config)
            path = self.directory / "invalid.json"
            path.write_text(json.dumps(config))
            result = subprocess.run([COORD, "--config", str(path), "--check"],
                                    capture_output=True, text=True, timeout=10)
            self.assertNotEqual(result.returncode, 0)
            for secret in self.auth.values():
                self.assertNotIn(secret, result.stdout + result.stderr)

    def test_corrupt_journal_response_rejected_on_restart(self):
        self.child()
        self.coordinator.terminate()
        self.coordinator.wait(timeout=5)
        with sqlite3.connect(self.database) as db:
            db.execute("UPDATE coord_events SET response = ? WHERE rowid = 1", ('{}',))
        process = self.spawn([COORD, "--config", str(self.config_file), "--db", str(self.database),
                              "--port", str(self.port)], "corrupt-replay")
        self.assertNotEqual(process.wait(timeout=10), 0)
        self.assertIn("journal rejected", (self.directory / "corrupt-replay.log").read_text())

    def test_disconnected_client_and_lost_response_retry(self):
        token = self.child()

        def abandon(path, payload, grant=None):
            body = json.dumps(payload).encode()
            headers = ["POST %s HTTP/1.1" % path, "Host: 127.0.0.1", "Connection: close",
                       "Content-Type: application/json", "Content-Length: %d" % len(body),
                       "Authorization: " + self.auth["client-a"]]
            if grant:
                headers.append("X-Outcome-Grant: " + grant)
            with socket.create_connection(("127.0.0.1", self.port), timeout=5) as connection:
                connection.sendall("\r\n".join(headers).encode() + b"\r\n\r\n" + body)
                connection.shutdown(socket.SHUT_WR)
                time.sleep(.1)
                # Close with a response unread: the host must survive lost replies.

        payload = dict(request_id="lost-reserve", audience="coordinator", scope="append", resource=RESOURCE, amount=2)
        abandon("/v1/reserve", payload, token)
        status, reserved = self.reserve(token, key="lost-reserve", amount=2)
        self.assertEqual(status, 200, reserved)
        abandon("/v1/commit", dict(request_id="lost-commit", reservation=reserved["reservation"]))
        status, observed = self.finish(reserved["reservation"], key="observe-lost", route="status")
        self.assertEqual(status, 200, observed)
        self.assertEqual(observed["status"], "committed")
        receipt = self.finish(reserved["reservation"], key="lost-commit")
        self.assertEqual(receipt[0], 200, receipt)
        self.assertEqual(self.finish(reserved["reservation"], key="lost-commit"), receipt)
        self.assertEqual(self.reserve(token, key="after-lost")[0], 403)
        self.assertIsNone(self.coordinator.poll())

    @unittest.skipUnless(OL, "supply OL_EXE to run the real sandbox client integration")
    def test_two_real_sandboxed_ol_programs(self):
        tokens = {"a": self.child(), "b": self.child("client-b")}
        ports = {}
        clients = {}
        for suffix in ("a", "b"):
            source = (ROOT / "examples" / "delegation" / ("client_" + suffix + ".ol")).read_text()
            source = source.replace("127.0.0.1:8799", "127.0.0.1:%d" % self.port)
            program = self.directory / ("client_" + suffix + ".ol")
            program.write_text(source)
            checked = subprocess.run([OL, "check", str(program), "--sandbox"], capture_output=True, text=True)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            env = dict(os.environ, COORDINATOR_AUTH=self.auth["client-" + suffix],
                       COORDINATOR_GRANT=tokens[suffix])
            ports[suffix] = free_port()
            clients[suffix] = self.spawn([OL, "run", str(program), "--sandbox", "--port", str(ports[suffix]),
                        "--state-facts", "100", "--input-facts", "32", "--value-size", "2048",
                        "--secret", "COORDINATOR_AUTH=127.0.0.1:%d" % self.port,
                        "--secret", "COORDINATOR_GRANT=127.0.0.1:%d" % self.port], "client-" + suffix, env)

        def client(suffix, path="/", fields=None):
            connection = http.client.HTTPConnection("127.0.0.1", ports[suffix], timeout=5)
            body = urllib.parse.urlencode(fields) if fields is not None else None
            connection.request("POST" if fields is not None else "GET", path, body,
                               {"Content-Type": "application/x-www-form-urlencoded"} if fields is not None else {})
            response = connection.getresponse()
            text = response.read().decode()
            connection.close()
            return response.status, text

        for suffix in ("a", "b"):
            def ready():
                if clients[suffix].poll() is not None:
                    self.fail((self.directory / ("client-" + suffix + ".log")).read_text(errors="replace"))
                return client(suffix)[0] == 200
            try:
                wait_until(ready)
            except AssertionError as error:
                self.fail(str(error) + "\n" + (self.directory / ("client-" + suffix + ".log")).read_text(errors="replace"))
        self.assertEqual(client("a", "/reserve", dict(request_id="a-one"))[0], 202)
        page_a = wait_until(lambda: (lambda text: text if "commit|commit:a-one|committed|" in text else None)(client("a")[1]))
        self.assertEqual(client("b", "/reserve", dict(request_id="b-one"))[0], 202)
        page_b = wait_until(lambda: (lambda text: text if "reserve|b-one|pending|" in text else None)(client("b")[1]))
        reservation = next(line.split("|")[3] for line in page_b.splitlines() if line.startswith("reserve|b-one|"))
        self.assertEqual(client("b", "/commit", dict(request_id="b-commit", reservation=reservation))[0], 202)
        page_b = wait_until(lambda: (lambda text: text if "commit|b-commit|committed|" in text else None)(client("b")[1]))
        self.assertEqual(client("a", "/reserve", dict(request_id="a-over-budget"))[0], 202)
        page_a = wait_until(lambda: (lambda text: text if "reserve|a-over-budget|http:403|" in text else None)(client("a")[1]))
        for secret in list(self.auth.values()) + list(tokens.values()) + list(self.root_tokens.values()):
            self.assertNotIn(secret, page_a + page_b)


if __name__ == "__main__":
    if not COORD:
        raise SystemExit("usage: delegation_http_checks.py OLCOORD_EXE [OL_EXE]")
    unittest.main(verbosity=2)
