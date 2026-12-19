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

    def start_coordinator(self, attempts=3, extra=()):
        for attempt in range(attempts):
            name = "coordinator-%d" % len(self.processes)
            self.coordinator = self.spawn([COORD, "--config", str(self.config_file),
                                          "--db", str(self.database), "--port", str(self.port),
                                          *extra], name)

            def ready():
                if self.coordinator.poll() is not None:
                    raise ChildProcessError(name)
                with socket.create_connection(("127.0.0.1", self.port), timeout=.2):
                    return True
            try:
                wait_until(ready)
                return
            except ChildProcessError:
                log = (self.directory / (name + ".log")).read_text(errors="replace")
                if "I/O failure" not in log or attempt == attempts - 1:
                    raise AssertionError("coordinator exited: " + log)
                self.port = free_port()  # another process took the port first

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
        self.assertEqual(self.reserve(token, amount=2)[0], 409)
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
        self.assertEqual(self.reserve(token, principal=None)[0], 401)
        self.assertEqual(self.reserve(token, principal="Bearer wrong")[0], 401)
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
        expires = int(time.time()) + 4
        token = self.child(expires_at=expires)
        status, reserved = self.reserve(token)
        self.assertEqual(status, 200)
        time.sleep(max(0, expires - time.time()) + 1.1)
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

    def journal_rows(self):
        # The coordinator holds an exclusive lock: stop it to inspect the journal.
        self.coordinator.terminate()
        self.coordinator.wait(timeout=5)
        with sqlite3.connect(self.database) as db:
            rows = db.execute("SELECT COUNT(*) FROM coord_events").fetchone()[0]
        self.start_coordinator()
        return rows

    def test_only_fresh_successes_are_journaled(self):
        token = self.child()
        before = self.journal_rows()
        self.assertEqual(before, 1)
        for _ in range(5):
            self.assertEqual(self.reserve(token, principal=None)[0], 401)
            self.assertEqual(self.reserve(token, key="bad", principal="Bearer wrong")[0], 401)
            self.assertEqual(self.request("/v1/reserve", token=token, raw="{")[0], 400)
            self.assertEqual(self.reserve(token, key="denied", amount=3)[0], 403)
        self.assertEqual(self.journal_rows(), before)
        first = self.reserve(token)
        self.assertEqual(first[0], 200)
        self.assertEqual(self.reserve(token), first)
        self.assertEqual(self.journal_rows(), before + 1)

    def test_denial_is_not_cached(self):
        token = self.child()
        status, held = self.reserve(token, key="hold", amount=2)
        self.assertEqual(status, 200)
        self.assertEqual(self.reserve(token, key="later")[0], 403)
        self.assertEqual(self.finish(held["reservation"], key="free", route="release")[0], 200)
        self.assertEqual(self.reserve(token, key="later")[0], 200)

    def test_revoking_a_delegate_releases_its_budget(self):
        a, b = self.child(), self.child("client-b")
        status, held = self.reserve(a, key="hoard", amount=2)
        self.assertEqual(status, 200)
        self.assertEqual(self.reserve(b, key="blocked", principal="client-b")[0], 403)
        self.assertEqual(self.request("/v1/revoke", dict(request_id="cut", token=a), "client-b")[0], 403)
        self.assertEqual(self.request("/v1/revoke", dict(request_id="cut", token=a), "owner-a")[0], 200)
        status, released = self.finish(held["reservation"], key="look", route="status")
        self.assertEqual((status, released["status"]), (200, "released"))
        self.assertEqual(self.reserve(b, key="blocked", principal="client-b", amount=2)[0], 200)

    def test_unknown_and_foreign_reservations_look_alike(self):
        token = self.child()
        status, reserved = self.reserve(token)
        self.assertEqual(status, 200)
        foreign = self.finish(reserved["reservation"], key="peek", principal="client-b", route="status")
        unknown = self.finish("no-such-reservation", key="peek2", principal="client-b", route="status")
        self.assertEqual((foreign[0], foreign[1]["status"]), (unknown[0], unknown[1]["status"]))

    def test_oversized_and_stalled_clients_do_not_block_others(self):
        token = self.child()
        stalled = socket.create_connection(("127.0.0.1", self.port), timeout=5)
        stalled.sendall(b"POST /v1/reserve HTTP/1.1\r\nContent-Length: 50\r\n")
        started = time.monotonic()
        status, _ = self.reserve(token)
        self.assertEqual(status, 200)
        self.assertLess(time.monotonic() - started, 3, "a stalled connection delayed another client")
        big = json.dumps(dict(request_id="big", audience="coordinator", scope="append",
                              resource=RESOURCE + "x" * 200000, amount=1))
        body = big.encode()
        head = ("POST /v1/reserve HTTP/1.1\r\nContent-Type: application/json\r\n"
                "Content-Length: %d\r\nAuthorization: %s\r\nX-Outcome-Grant: %s\r\n\r\n"
                % (len(body), self.auth["client-a"], token)).encode()
        started = time.monotonic()
        with socket.create_connection(("127.0.0.1", self.port), timeout=5) as connection:
            try:
                connection.sendall(head + body)
            except OSError:
                pass  # the coordinator may close before reading everything
            try:
                reply = connection.recv(4096)
            except OSError:
                reply = b""
        self.assertFalse(reply.startswith(b"HTTP/1.1 200"), reply[:200])
        self.assertLess(time.monotonic() - started, 5, "an oversized body was processed")
        self.assertEqual(self.reserve(token, key="after-big")[0], 200)
        stalled.close()
        self.assertIsNone(self.coordinator.poll())

    def test_invalid_target_only_for_the_parent_actor(self):
        other = "urn:outcome:resource:elsewhere"
        status, result = self.exchange(resource=other)
        self.assertEqual((status, result["status"]), (403, "invalid_target"))
        status, result = self.request("/v1/exchange", dict(
            request_id="probe", subject_token=self.root_tokens["a"], target_client="client-b",
            audience="coordinator", scope="append", resource=other, expires_at=self.expires - 1,
            depth=0, budget=1, uses=1), "client-a")
        self.assertEqual((status, result["status"]), (403, "invalid_grant"))
        fields = dict(grant_type="urn:ietf:params:oauth:grant-type:token-exchange",
                      subject_token_type=TOKEN_TYPE, subject_token=self.root_tokens["a"],
                      outcome_request_id="target", outcome_target_client="client-a",
                      audience="coordinator", scope="append", resource=other,
                      outcome_expires_at=self.expires - 1, outcome_depth=0, outcome_budget=1,
                      outcome_uses=1)
        status, result = self.request("/oauth/token", principal="owner-a",
                                      raw=urllib.parse.urlencode(fields),
                                      ctype="application/x-www-form-urlencoded")
        self.assertEqual((status, result), (400, {"error": "invalid_target"}))

    def test_long_references_are_rejected(self):
        token = self.child()
        self.assertEqual(self.reserve(token, key="k" * 257)[0], 400)
        self.assertEqual(self.reserve(token, key="k" * 256)[0], 200)
        self.assertEqual(self.finish("r" * 257, key="long")[0], 400)

    def test_restart_refused_after_forward_clock_jump(self):
        self.child()  # persists an event and a clock anchor
        self.coordinator.terminate()
        self.coordinator.wait(timeout=5)
        with sqlite3.connect(self.database) as db:
            boot_id, wall, boot = db.execute(
                "SELECT value FROM ol_meta WHERE key = 'coord_clock_anchor'").fetchone()[0].split()
            # Pretend the last request was 10000 s earlier on the wall clock than
            # the boot clock says: the wall clock now looks 10000 s ahead.
            db.execute("UPDATE ol_meta SET value = ? WHERE key = 'coord_clock_anchor'",
                       ("%s %.3f %s" % (boot_id, float(wall) - 10000, boot),))
        refused = self.spawn([COORD, "--config", str(self.config_file), "--db", str(self.database),
                              "--port", str(self.port)], "clock-refused")
        self.assertNotEqual(refused.wait(timeout=10), 0)
        self.assertIn("further ahead", (self.directory / "clock-refused.log").read_text())
        self.start_coordinator(extra=("--accept-clock",))
        self.assertEqual(self.reserve(self.child(key="after-clock"), key="ok")[0], 200)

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
                       COORDINATOR_GRANT=tokens[suffix],
                       OL_NET_ALLOW_HTTP_SECRETS="1",
                       OL_NET_ALLOW_PRIVATE="1")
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
