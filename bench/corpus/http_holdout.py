"""Run the fixed HTTP holdout on Linux against two built OL checkouts (stdlib only)."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from contextlib import contextmanager
import csv
import hashlib
from http.client import HTTPConnection
import math
import multiprocessing as mp
import os
from pathlib import Path
import re
import shutil
import socket
import sqlite3
import subprocess
import tempfile
import time
from urllib.parse import urlencode

SOURCES = {
    "tickets": "bench/llm/tasks/tickets/reference.ol",
    "rooms": "bench/llm/tasks/reservations/reference.ol",
    "shipping": "examples/shipping/shipping.ol",
}
PROFILES = ["tickets-sparse", "tickets-busy", "rooms-writes", "shipping"]
BACKENDS = ["previous", "current", "interpreter"]
CLIENTS = 4
PORT = 19384


def request(conn, method, path, status, expected=None, form=None):
    data = urlencode(form) if form is not None else None
    headers = {"Content-Type": "application/x-www-form-urlencoded"} if form is not None else {}
    start = time.perf_counter_ns()
    conn.request(method, path, body=data, headers=headers)
    response = conn.getresponse()
    body = response.read()
    stop = time.perf_counter_ns()
    if response.status != status or expected is not None and body != expected:
        raise ValueError(f"{method} {path}: {response.status}, {body[:120]!r}, expected {status}, {str(expected)[:120]}")
    return start, stop, body


def connection():
    return HTTPConnection("127.0.0.1", PORT, timeout=30)


@contextmanager
def server(root, service, backend, db, work, cpu, metrics=False):
    root = root.resolve()
    runtime = root / "runtime/_build/default/bin/ol.exe"
    env = {k: v for k, v in os.environ.items() if not k.startswith(("OL_", "FZ_"))}
    env.update(OL_STD=str(root / "std"), OL_INCR="1", OL_SQLITE_MODE="wal")
    if backend != "interpreter":
        env.update(OL_GEN="1", OL_GEN_KIND="w", OL_WASM_SKIP="1", OL_WASM_DELTA="1",
                   OL_WASM_EXTREMA="1", OL_WASM_FUSE="0", OL_WASM_SAVE=str(work / "served.wasm"))
    cmd = ["taskset", "-c", str(cpu), str(runtime), "run", str(root / SOURCES[service]),
           "--port", str(PORT), "--workers", "1"]
    if db is not None:
        cmd.extend(["--db", str(db)])
    if metrics:
        cmd.append("--metrics")
    log = work / "server.log"
    with log.open("wb") as stream:
        proc = subprocess.Popen(cmd, cwd=work, env=env, stdout=stream, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 120
            while proc.poll() is None and time.monotonic() < deadline:
                startup = log.read_text(errors="replace")
                if "listening on" in startup and (backend == "interpreter" or "generated code:" in startup):
                    break
                time.sleep(.05)
            else:
                raise RuntimeError(log.read_text(errors="replace")[-2000:])
            yield proc, log
        finally:
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(10)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def room_name(i):
    return f"room-{i:03d}"


def prepare(root, service, target, cpu):
    """Seed through the real HTTP API. Snapshot a checkpoint-consistent DB for every launch."""
    state = {}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        db = work / "state.sqlite"
        with server(root, service, "interpreter", db, work, cpu):
            conn = connection()
            if service == "tickets":
                rows = []
                for i in range(256):
                    title = f"repair ticket {i:03d}"
                    _, _, body = request(conn, "POST", "/tickets", 201, form={"title": title})
                    key = int(body)
                    status = "open" if i < 192 else "doing"
                    if status == "doing":
                        request(conn, "POST", f"/tickets/{key}/start", 200, b"doing")
                    if i >= 254:
                        request(conn, "POST", f"/tickets/{key}/finish", 200, b"done")
                        status = "done"
                    rows.append((key, status, title))
                for status in ("open", "done", "all"):
                    state[status] = "".join(f"{k} {s} {t}\n" for k, s, t in sorted(rows)
                                            if status == "all" or s == status).encode()
            else:
                for i in range(128):
                    request(conn, "POST", "/rooms", 201, b"created",
                            {"name": room_name(i), "capacity": "10"})
            conn.close()
            with sqlite3.connect(db) as source, sqlite3.connect(target) as dest:
                source.backup(dest)
    return state


def trace(profile, worker, state):
    if profile.startswith("tickets-"):
        status = "open" if profile == "tickets-busy" else "done"
        return [("GET", f"/tickets?status={status}", 200, state[status])]
    if profile == "shipping":
        calls = []
        for order in range(worker * 16, worker * 16 + 16):
            grams = (0, 75, 750, 20000)[order % 4]
            price = 100 if grams <= 100 else 200 + grams // 5
            msg = "weight must be 1 to 20000 grams" if not grams else f"{price} cents"
            calls.append(("GET", f"/quote/{order}?grams={grams}", 200, f"order {order}: {msg}\n".encode()))
        return calls
    calls = []
    for i in range(worker, 128, CLIENTS):
        name = room_name(i)
        path = "/rooms/" + name
        for _ in range(2):
            calls.append(("POST", path + "/book", 200, b"booked 1/10", {"who": "guest"}))
            calls.append(("POST", path + "/cancel", 200, b"cancelled 0/10", {"who": "guest"}))
        calls.append(("GET", path, 200, f"{name} 0/10\n".encode()))
    return calls


# Linux fork workers inherit only the shared timing barrier. Each opens its own HTTP connection.
def set_barrier(barrier):
    global gate
    gate = barrier


def client(profile, worker, state):
    conn = connection()
    calls = trace(profile, worker, state)
    warm = 20
    count = {"tickets-sparse": 256, "tickets-busy": 256, "rooms-writes": 480, "shipping": 2048}[profile]
    try:
        for i in range(warm):
            request(conn, *calls[i % len(calls)])
        gate.wait(90)
        samples = []
        for i in range(count):
            start, end, _ = request(conn, *calls[i % len(calls)])
            if i == 0:
                first = start
            samples.append(end - start)
        return first, end, samples
    except BaseException:
        gate.abort()
        raise
    finally:
        conn.close()


def memory(pid):
    status = Path(f"/proc/{pid}/status").read_text()
    return {k: int(re.search(rf"^{k}:\s+(\d+) kB", status, re.M)[1]) / 1024
            for k in ("VmRSS", "VmHWM")}


def final_check(service, state):
    conn = connection()
    try:
        if service == "tickets":
            request(conn, "GET", "/tickets", 200, state["all"])
            return 1
        if service == "rooms":
            for i in range(128):
                name = room_name(i)
                request(conn, "GET", "/rooms/" + name, 200, f"{name} 0/10\n".encode())
            return 128
        return 0
    finally:
        conn.close()


def check_storage(service, db, seed):
    tables = ("ticket",) if service == "tickets" else ("room", "booking")
    with sqlite3.connect(db) as actual, sqlite3.connect(seed) as expected:
        for table in tables:
            query = f'SELECT * FROM "{table}"'
            if sorted(actual.execute(query)) != sorted(expected.execute(query)):
                raise ValueError(f"Stored {table} rows differ from the seed after the final requests")


def commit_seconds():
    conn = connection()
    try:
        _, _, body = request(conn, "GET", "/_ol/metrics", 200)
        return float(re.search(rb"^ol_commit_seconds_total ([\d.]+)$", body, re.M)[1])
    finally:
        conn.close()


def measure(root, backend, profile, state, seed, cpu, commit_probe=False):
    service = profile.split("-")[0]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        db = None
        if seed is not None:
            db = work / "state.sqlite"
            shutil.copyfile(seed, db)
        with server(root, service, backend, db, work, cpu, metrics=commit_probe) as (proc, log):
            startup = log.read_text(errors="replace")
            registered = "generated code: ticks run through the compiled module" in startup
            rss_before = memory(proc.pid)["VmRSS"]
            ctx = mp.get_context("fork")
            probe = {}
            if commit_probe:
                commits_before = commit_seconds()
                probe_start = time.perf_counter()
            with ProcessPoolExecutor(CLIENTS, mp_context=ctx, initializer=set_barrier,
                                     initargs=(ctx.Barrier(CLIENTS),)) as pool:
                jobs = [pool.submit(client, profile, i, state) for i in range(CLIENTS)]
                runs = [job.result() for job in jobs]
            if commit_probe:
                elapsed = time.perf_counter() - probe_start
                probe = dict(probe_wall_s=elapsed, commit_s=commit_seconds() - commits_before)
            mem = memory(proc.pid)
            checks = final_check(service, state)
        if db is not None:
            check_storage(service, db, seed)
        samples = sorted(ns for _, _, worker_samples in runs for ns in worker_samples)
        span = max(end for _, end, _ in runs) - min(start for start, _, _ in runs)
        count = len(samples)
        compiled = 0
        if registered:
            report = re.search(r"generated code: (\d+) ticks ran through it", log.read_text(errors="replace"))
            if report is None:
                raise RuntimeError("Missing compiler tick count")
            compiled = int(report[1])
        expected = CLIENTS * 20 + count + checks
        digest = hashlib.sha256((work / "served.wasm").read_bytes()).hexdigest() if registered else ""
        return dict(requests=count, p95_ms=samples[math.ceil(.95 * count) - 1] / 1e6,
                    rps=count * 1e9 / span, ready_rss_mib=rss_before, end_rss_mib=mem["VmRSS"],
                    peak_rss_mib=mem["VmHWM"], registered=int(registered),
                    compiled_ticks=compiled, total_ticks=expected, module_sha256=digest, **probe)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("previous", type=Path)
    ap.add_argument("current", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--server-cpu", type=int, default=2)
    ap.add_argument("--client-cpus", default="4,6,8,10")
    ap.add_argument("--launches", type=int, default=3)
    ap.add_argument("--commit-probe", action="store_true", help="repeat room traffic and sample SQLite commit time")
    args = ap.parse_args()
    os.sched_setaffinity(0, {int(cpu) for cpu in args.client_cpus.split(",")})
    prev, cur = args.previous.resolve(), args.current.resolve()
    for source in SOURCES.values():
        if (prev / source).read_bytes() != (cur / source).read_bytes():
            raise ValueError(f"Fixture differs between revisions: {source}")
    # Refuse a busy port before the readiness probe or client can reach another service.
    with socket.socket() as sock:
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        sock.bind(("127.0.0.1", PORT))
    with args.output.open("x", newline="") as output, tempfile.TemporaryDirectory() as tmp:
        states = {"shipping": {}}
        seeds = {"shipping": None}
        for name in (("rooms",) if args.commit_probe else ("rooms", "tickets")):
            seeds[name] = Path(tmp) / (name + ".sqlite")
            states[name] = prepare(cur, name, seeds[name], args.server_cpu)
        writer = None
        profiles = ["rooms-writes"] if args.commit_probe else PROFILES
        for rep in range(args.launches):
            for j in range(len(profiles)):
                profile = profiles[(j + rep) % len(profiles)]
                service = profile.split("-")[0]
                for k in range(len(BACKENDS)):
                    backend = BACKENDS[(rep + PROFILES.index(profile) + k) % len(BACKENDS)]
                    result = measure(prev if backend == "previous" else cur, backend, profile,
                                     states[service], seeds[service], args.server_cpu, args.commit_probe)
                    row = dict(launch=rep + 1, profile=profile, backend=backend, **result)
                    if writer is None:
                        writer = csv.DictWriter(output, fieldnames=row)
                        writer.writeheader()
                    writer.writerow(row)
                    output.flush()
                    print(f"{profile} {backend} p95 {row['p95_ms']:.3f} ms, {row['rps']:.0f} req/s, "
                          f"{row['compiled_ticks']}/{row['total_ticks']} compiled", flush=True)


if __name__ == "__main__":
    main()
