"""What one deployment, or a stranger, cannot do to the others of an instance host: a program
that does not load, a worker that hangs or dies, stored state that is refused, damaged or in
use, a broken manifest, connections that send nothing; and what it refuses and keeps to itself. Linux fixture: python3 instance_host_faults.py OL"""
from concurrent.futures import ThreadPoolExecutor
import http.client
import json
import os
from pathlib import Path
import secrets
import shutil
import signal
import socket
import sqlite3
import ssl
import subprocess
import sys
import tempfile
import time

OL = str(Path(sys.argv[1]).resolve())
ENV = {k: v for k, v in os.environ.items() if k not in ('OL_GEN', 'OL_GEN_KIND', 'OL_SANDBOX_WASM')}
LIMITS = ['--state-facts', '32', '--input-facts', '64', '--value-size', '4096']
SOURCE = """input request(rid: int, method: str, path: str)
state counter(n: int) { key (). keep. init (0). }
output response(rid: int, status: int, mime: str, body: str) { key rid. }
always counter(n) => n >= 0 && n <= 100.
update counter(n+1) :- request(_, "POST", "/increment"), counter(n), n < 100.
response(r, 200, "text/plain", show(n)) :- request(r, "GET", "/"), counter(n).
response(r, 200, "text/javascript", "alert(1)") :- request(r, "GET", "/script").
answers request(rid) by response(rid) else response(rid, 204, "text/plain", "").
"""
# keeps a fact for every POST, up to more than the quota of 32 facts
FULL = """input request(rid: int, method: str, path: str)
state kept(id: int) { key id. keep. }
output response(rid: int, status: int, mime: str, body: str) { key rid. }
add kept(rid) :- request(rid, "POST", _).
response(r, 200, "text/plain", "ok") :- request(r, _, _).
answers request(rid) by response(rid).
"""
# replies with 64 times what it was sent
BIG = """input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, mime: str, body: str) { key rid. }
response(r, 200, "text/plain", let x = v ++ v ++ v ++ v in let w = x ++ x ++ x ++ x in w ++ w ++ w ++ w) :-
  request(r, _, _), form(r, "q", v).
answers request(rid) by response(rid) else response(rid, 204, "text/plain", "").
"""
BIG_LIMITS = ['--state-facts', '32', '--input-facts', '64', '--value-size', '1000000', '--tick-limit', '1000000000000000']


def require(value, message):
    if not value:
        raise AssertionError(message)


def free_port():
    with socket.socket() as s:
        s.bind(('127.0.0.1', 0))
        return s.getsockname()[1]


class Host:
    def __init__(self, root, name, *flags, context=None, limits=LIMITS, manifest='manifest'):
        self.port, self.context, self.log = free_port(), context, root / (name + '.log')
        self.out = open(self.log, 'w')
        self.process = subprocess.Popen(
            [OL, 'instances', str(root / manifest), '--sandbox', '--strict', '--port', str(self.port), '--key-file',
             str(root / 'key'), '--idle-seconds', '3600', *limits, *flags], env=ENV, stdout=self.out, stderr=subprocess.STDOUT)
        for _ in range(100):
            try:
                self.connect().close()
                return
            except OSError:
                time.sleep(.05)
        raise AssertionError('the host did not start: ' + self.text())

    def connect(self):
        return socket.create_connection(('127.0.0.1', self.port), timeout=30)

    def ask(self, name, path='/', method='GET', body=None, key=None, headers={}):
        c = http.client.HTTPSConnection('127.0.0.1', self.port, timeout=90, context=self.context) if self.context else \
            http.client.HTTPConnection('127.0.0.1', self.port, timeout=90)
        c.request(method, path, body, {'X-OL-Key': key or KEY, 'X-OL-Deployment': name, 'X-OL-Tenant': 't-' + name, **headers})
        r = c.getresponse()
        got = r.status, r.read().decode()
        self.headers = r.headers
        c.close()
        return got

    def status(self, name):
        return json.loads(self.ask(name, '/_ol/instance-status')[1])

    def workers(self):
        return [int(p) for p in Path(f'/proc/{self.process.pid}/task/{self.process.pid}/children').read_text().split()]

    def text(self):
        return self.log.read_text()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.process.terminate()
        self.process.wait(20)
        self.out.close()


def timed(f):
    start = time.monotonic()
    return f(), time.monotonic() - start


with tempfile.TemporaryDirectory(prefix='ol-host-faults-') as temp:
    root = Path(temp)
    KEY = secrets.token_hex(32)
    (root / 'key').write_text(KEY)
    lines = {}
    for name in ('a', 'b', 'stuck', 'full', 'big'):
        d = root / name
        d.mkdir()
        (d / 'main.ol').write_text({'full': FULL, 'big': BIG}.get(name, SOURCE))
        r = subprocess.run([OL, 'check', str(d / 'main.ol'), '--sandbox', '--strict', '--emit-admitted', str(d / 'artifact'),
                            *(BIG_LIMITS if name == 'big' else LIMITS)],
                           env=ENV, capture_output=True, text=True, timeout=60)
        require(r.returncode == 0, 'admission failed: ' + r.stdout + r.stderr)
        lines[name] = '\t'.join([name, 't-' + name, str(d / 'main.ol'), str(d / 'artifact'), str(d / 'state.sqlite')])
    (root / 'big-manifest').write_text(lines.pop('big'))
    # a program whose load never ends: opening its source waits for a writer
    (root / 'stuck' / 'main.ol').unlink()
    os.mkfifo(root / 'stuck' / 'main.ol')

    def manifest(text):
        (root / 'next').write_text(text)
        (root / 'next').rename(root / 'manifest')
        time.sleep(.8)
    manifest('\n'.join(lines.values()))

    with Host(root, 'main', '--max-warm', '3') as host, ThreadPoolExecutor(8) as pool:
        # a program that does not load holds up nobody else
        held = pool.submit(host.ask, 'stuck')
        time.sleep(.5)
        for name in 'ab':
            got, took = timed(lambda: host.ask(name))
            require(got == (200, '0') and took < 5, f'{name} waited {took:.1f} s for a program that does not load: {got}')
        require(not held.done(), 'the stuck program answered')
        require(host.ask('a', '/increment', 'POST')[0] == 204, 'increment')
        # a worker inherits no socket but its own, and not the operator's key
        require(len(host.workers()) == 3, 'a worker for each loaded program')
        for pid in host.workers():
            links = [os.readlink(f) for f in Path(f'/proc/{pid}/fd').iterdir()]
            require(sum(l.startswith('socket:') for l in links) == 1, f'a worker holds sockets of the host: {links}')
            require(KEY.encode() not in Path(f'/proc/{pid}/cmdline').read_bytes() + Path(f'/proc/{pid}/environ').read_bytes(), 'the key')

        def worker_of(name):
            for pid in host.workers():
                if any(os.readlink(f).startswith(str(root / name / 'state.sqlite')) for f in Path(f'/proc/{pid}/fd').iterdir()):
                    return pid
            raise AssertionError('no worker has the database of ' + name)
        # a worker that dies is started again, from the last committed state
        os.kill(worker_of('a'), signal.SIGKILL)
        time.sleep(.6)
        require(host.status('a')['failed'] and not host.status('a')['resident'], 'a dead worker is not noticed')
        require(host.ask('a') == (200, '1') and not host.status('a')['failed'], 'a dead worker was not replaced')
        # one that hangs is ended after 10 seconds; its requests fail, the others' do not
        os.kill(worker_of('a'), signal.SIGSTOP)
        hung = pool.submit(timed, lambda: host.ask('a'))
        time.sleep(.3)
        got, took = timed(lambda: host.ask('b'))
        require(got == (200, '0') and took < 5, f'b waited {took:.1f} s for a hung worker: {got}')
        got, took = hung.result()
        require(got[0] == 503 and 8 < took < 20, f'a hung worker: {got} after {took:.1f} s')
        require(host.ask('a') == (200, '1'), 'a hung worker was not replaced')
        require(host.process.poll() is None and 'did not answer in time' in host.text(), 'the log does not say why')

        # a manifest with a mistake changes nothing until it is right
        manifest('\n'.join(lines.values()) + '\nhalf a li')
        require(host.ask('a') == (200, '1') and host.ask('b') == (200, '0'), 'a broken manifest stopped the deployments')
        require('the last good one stays' in host.text(), 'the log does not say that the manifest is broken')
        manifest(lines['b'])
        require(host.ask('a')[0] == 404 and host.ask('b') == (200, '0'), 'a corrected manifest is not used')
        require(held.result(10)[0] == 404, 'a removed deployment kept a request')
        require(len(host.workers()) == 1, 'a removed deployment kept its worker')
        manifest('# none\n')
        require(host.ask('b')[0] == 404 and not host.workers(), 'an empty manifest did not remove the deployments')
        manifest(lines['a'] + '\n' + lines['b'])

        # strangers: idle connections make way, and a body is not read without the key
        idle = [host.connect() for _ in range(80)]
        got, took = timed(lambda: host.ask('a'))
        require(got == (200, '1') and took < 5, f'idle connections held up a request for {took:.1f} s: {got}')
        for s in idle:
            s.close()
        with host.connect() as s:
            s.sendall(b'POST / HTTP/1.1\r\nX-OL-Key: no\r\nContent-Length: 500000\r\n\r\n')
            s.settimeout(3)
            require(b' 403 ' in s.recv(100), 'a body was awaited without the operator key')

        # too many requests for one deployment are refused, not kept from the others
        os.kill(worker_of('a'), signal.SIGSTOP)
        with ThreadPoolExecutor(24) as many:
            asked = [many.submit(host.ask, 'a') for _ in range(24)]
            time.sleep(1)
            require(host.ask('b') == (200, '0'), 'a queue for a held up b')
            os.kill(worker_of('a'), signal.SIGCONT)
            answers = [f.result() for f in asked]
        require(all(g in ((200, '1'), (503, 'instance busy')) for g in answers), f'queued requests: {answers}')
        require(sum(g[0] == 503 for g in answers) == 7, f'1 in work and 16 waiting of 24: {answers}')
        pid = host.process.pid
    require('stopped cleanly' in host.text() and not Path(f'/proc/{pid}').exists(), 'the host did not stop')

    for flags in ([], ['--shared-process']):
        # requests past the state quota fail, and nothing else does
        manifest('\n'.join(lines.values()))
        with Host(root, 'full' + str(len(flags)), '--max-warm', '2', *flags) as host:
            got = [host.ask('full', '/', 'POST')[0] for _ in range(40)]
            if not flags:
                require(got[0] == 200 and got[-1] == 503, f'filling the state: {got}')
            require(set(got[-3:]) == {503} and host.ask('full') == (200, 'ok'), f'a full deployment does not answer: {got}')
            require('state quota exceeded' in host.text() and host.ask('b') == (200, '0'), 'the quota')
        manifest(lines['a'] + '\n' + lines['b'])
        # what is refused before a program sees it, and what a client is not told
        with Host(root, 'front' + str(len(flags)), '--max-warm', '2', *flags) as host:
            many = '/?' + '&'.join(f'k{i}=1' for i in range(5000))
            require(host.ask('a', many)[0] == 413 and host.ask('a', headers={f'x-{i}': '1' for i in range(2100)})[0] == 431, 'fields')
            status, body = host.ask('a', '/script')
            require(status == 500 and 'script' not in body and 'in the server' in body, f'a failed request says why: {body}')
            require('request failed: a: ' in host.text() and 'serves no scripts' in host.text(), 'the log does not say why')
            for said, wanted in (({'Sec-Fetch-Site': 'cross-site'}, 403), ({'Origin': 'https://other.example'}, 403),
                                 ({'Sec-Fetch-Site': 'same-origin', 'Origin': 'https://app.example'}, 204), ({}, 204)):
                require(host.ask('a', '/x', 'POST', headers=said)[0] == wanted, f'a post with {said}')
            require(host.ask('a', headers={'Sec-Fetch-Site': 'cross-site'}) == (200, '1'), 'a link from another site')
            require(host.headers['Referrer-Policy'] == 'same-origin', 'with no-referrer browsers send Origin: null in a page\'s own posts')
            require(not host.status('a')['failed'] and host.status('a')['starts'] == 1, 'a refused request cost an instance')
        with Host(root, 'names' + str(len(flags)), '--hosts', 'app.example,www.app.example', '--allow-cross-origin-post', *flags) as host:
            require(host.ask('a')[0] == 421 and host.ask('a', headers={'Host': 'App.example:443'}) == (200, '1'), '--hosts')
            require(host.ask('a', '/_ol/instance-ready', 'HEAD')[0] == 204 and host.status('a')['resident'], 'the operator\'s paths have no name')
            require(host.ask('a', '/x', 'POST', headers={'Host': 'app.example', 'Origin': 'https://other.example'})[0] == 204, '--allow-cross-origin-post')

        # two hosts on one volume, one taking over from the other
        with Host(root, 'new' + str(len(flags)), *flags) as new:
            with Host(root, 'old' + str(len(flags)), *flags) as old:
                require(old.ask('a') == (200, '1') and new.ask('a')[0] == 503, 'two hosts have one database')
                require('in use by another server' in new.text(), 'the log does not say that it is in use: ' + new.text())
            end = time.monotonic() + 10
            while new.ask('a') != (200, '1'):
                require(time.monotonic() < end, 'a database that is free again is not used: ' + new.text())
                time.sleep(.2)
            require(not new.status('a')['failed'], 'status')

        # a damaged database is not used, nor changed; the good one, put back, is
        (root / 'b' / 'state.sqlite').unlink(missing_ok=True)
        with Host(root, 'fill' + str(len(flags)), *flags) as host:
            require(host.ask('b', '/increment', 'POST')[0] == 204 and host.ask('b') == (200, '1'), 'increment')
        file = root / 'b' / 'state.sqlite'
        # a host that stops closes the databases: all of the state is in the one file
        require(not Path(str(file) + '-wal').exists(), 'the state is still in the log beside the database')
        good = file.read_bytes()
        bad = good[:100] + bytes(b ^ 0x5a for b in good[100:])
        file.write_bytes(bad)
        with Host(root, 'damaged' + str(len(flags)), *flags) as host:
            for _ in range(4):
                require(host.ask('b')[0] == 503, 'a damaged database was used')
            require(host.ask('a') == (200, '1') and file.read_bytes() == bad, 'a damaged database was changed')
            require('could not start: b: ' in host.text() and 'Storage' not in host.text(), 'the message: ' + host.text())
            file.write_bytes(good)
            time.sleep(4.5)
            require(host.ask('b') == (200, '1'), 'a restored database is not used: ' + host.text())
        # one that lost a value is used without it only if the operator says so
        with sqlite3.connect(file) as db:
            db.execute("update counter set n = x'00'")
        db.close()
        with Host(root, 'lost' + str(len(flags)), *flags) as host:
            require(host.ask('b')[0] == 503 and 'OL_DB_ACCEPT_LOSS=1' in host.text(), 'a lost value was passed over: ' + host.text())
        with Host(root, 'accepted' + str(len(flags)), '--accept-db-loss', *flags) as host:
            require(host.ask('b')[0] == 204 and 'going on without what is lost' in host.text(), '--accept-db-loss: ' + host.text())
        for part in ('', '-wal', '-shm'):
            Path(str(file) + part).unlink(missing_ok=True)

        # state the program does not allow stays refused, more and more seldom, until it is right
        database = root / 'a' / 'state.sqlite'
        table = 'counter'
        def store(n):
            with sqlite3.connect(database) as db:
                names = [r[0] for r in db.execute("select name from sqlite_master where type='table'")]
                t = next(x for x in names if x.endswith(table))
                column = db.execute(f'select * from "{t}"').description[-1][0]
                db.execute(f'update "{t}" set "{column}" = ?', (n,))
            db.close()
        store(-5)
        with Host(root, 'state' + str(len(flags)), '--max-warm', '2', *flags) as host:
            for _ in range(2):
                require(host.ask('a') == (503, 'instance could not start'), 'refused state was used')
            starts = host.text().count('could not start: a')
            require(starts == 2, f'{starts} starts for 2 requests')
            for _ in range(5):
                require(host.ask('a') == (503, 'instance could not start') and host.headers['Retry-After'] == '1', 'no back-off')
            require(host.text().count('could not start: a') == starts, 'a start was tried before its time')
            require(host.status('a')['failed'] and host.ask('b') == (200, '0'), 'status')
            store(1)
            time.sleep(1.2)
            require(host.ask('a') == (200, '1'), 'state that was put right is not used')

    if shutil.which('openssl'):
        subprocess.run(['openssl', 'req', '-x509', '-newkey', 'ec', '-pkeyopt', 'ec_paramgen_curve:prime256v1', '-nodes', '-days', '1',
                        '-subj', '/CN=localhost', '-keyout', str(root / 'tls.key'), '-out', str(root / 'tls.crt')], check=True, capture_output=True)
        context = ssl._create_unverified_context()
        with Host(root, 'tls', '--tls-cert', str(root / 'tls.crt'), '--tls-key', str(root / 'tls.key'), context=context) as host:
            for _ in range(20):
                require(host.ask('a') == (200, '1'), 'over TLS')
            # the request a while after the handshake, whose last bytes must not end the connection
            with context.wrap_socket(host.connect()) as s:
                time.sleep(.5)
                s.sendall(f'GET / HTTP/1.1\r\nX-OL-Key: {KEY}\r\nX-OL-Deployment: a\r\nX-OL-Tenant: t-a\r\n\r\n'.encode())
                require(b' 200 ' in s.recv(100), 'a request after a pause, over TLS')
        # a reply of many writes, to a client that takes its time
        with Host(root, 'big', '--tls-cert', str(root / 'tls.crt'), '--tls-key', str(root / 'tls.key'),
                  context=context, limits=BIG_LIMITS, manifest='big-manifest') as host:
            for pause in (0, 0, .02):
                raw = socket.socket()
                raw.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
                raw.settimeout(30)
                raw.connect(('127.0.0.1', host.port))
                with context.wrap_socket(raw) as s:
                    form = 'q=' + '0123456789abcdef' * 900
                    s.sendall((f'POST / HTTP/1.1\r\nX-OL-Key: {KEY}\r\nX-OL-Deployment: big\r\nX-OL-Tenant: t-big\r\nContent-Length: {len(form)}\r\n'
                               'Content-Type: application/x-www-form-urlencoded\r\n\r\n' + form).encode())
                    got = b''
                    while piece := s.recv(16384):
                        got += piece
                        time.sleep(pause)
                head, _, body = got.partition(b'\r\n\r\n')
                require(b' 200 ' in head and body == b'0123456789abcdef' * 57600, f'{len(body)} bytes of a long reply: {head[:200]}')
print('PASS instance host faults: loads, dead and hung workers, back-off, manifests, strangers, queues, TLS')
