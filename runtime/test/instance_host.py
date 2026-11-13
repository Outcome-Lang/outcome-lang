"""Admission invalidation and real shared-process HTTP acceptance. Linux fixture."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import http.client
import json
import os
from pathlib import Path
import secrets
import socket
import subprocess
import sys
import tempfile
import time

OL = str(Path(sys.argv[1]).resolve())
ENV = {k: v for k, v in os.environ.items() if k not in ('OL_GEN', 'OL_GEN_KIND', 'OL_SANDBOX_WASM')}
LIMITS = ['--state-facts','32','--input-facts','64','--value-size','4096','--int-max','9007199254740991','--tick-limit','1000000000000']
SOURCE = '''
always counter(n) => n >= 0 && n <= 100.
input request(rid: int, method: str, path: str)
input header(rid: int, name: str, value: str)
state counter(n: int) { key (). keep. init (0). }
output response(rid: int, status: int, mime: str, body: str) { key rid. }
update counter(n+1) :- request(_, "POST", "/increment"), counter(n), n < 100.
update counter(n+1) :- request(_, "POST", "/overflow"), counter(n), n < 100.
response(r, 200, "text/plain", show(n)) :- request(r, "GET", "/"), counter(n).
response(r, 200, "text/plain", value) :- request(r, "GET", "/secret"), header(r,"x-ol-key",value).
response(r, 200, "text/plain", show(4611686018427387903 + r)) :- request(r, "POST", "/overflow").
answers request(rid) by response(rid) else response(rid,204,"text/plain","").
'''


def require(value, message):
    if not value:
        raise AssertionError(message)


with tempfile.TemporaryDirectory(prefix='ol-instance-host-') as temp:
    root = Path(temp)
    manifest = root / 'instances.tsv'
    entries = []
    for name in ['a','b','c','trap']:
        folder = root / name
        folder.mkdir()
        source, artifact = folder / 'main.ol', folder / 'artifact'
        source.write_text(SOURCE)
        result = subprocess.run([OL,'check',str(source),'--sandbox','--strict','--fresh','--emit-admitted',str(artifact),*LIMITS],env=ENV,capture_output=True,text=True)
        require(result.returncode == 0, 'Fresh admission failed: ' + result.stdout + result.stderr)
        entries.append('\t'.join([name,'tenant-'+name,str(source),str(artifact),str(folder/'state.sqlite')]))
    # A native page must execute from its admitted cost plan too. Rendering
    # and quota checks remain active after its cached cold load.
    page=root/'page';page.mkdir()
    (page/'main.ol').write_text('''input request(rid: int, method: str, path: str)
output page_response(rid: int, status: int) { key rid. }
view shown(rid: int) { key rid. key (). }
shown(r) :- request(r,"GET","/").
page_response(r,200) :- request(r,_,_).
answers request(rid) by page_response(rid).
part ui-title(title: str) { <h1>{title}</h1> }
page { {with shown(_)}<html><body><ui-title title={"safe <OL>"}/></body></html>{/with} }
''')
    result=subprocess.run([OL,'check',str(page/'main.ol'),'--sandbox','--strict','--fresh','--emit-admitted',str(page/'artifact'),*LIMITS],env=ENV,capture_output=True,text=True,timeout=60)
    require(result.returncode==0,'Page admission failed: '+result.stdout+result.stderr)
    entries.append('\t'.join(['page','tenant-page',str(page/'main.ol'),str(page/'artifact'),str(page/'state.sqlite')]))
    manifest.write_text('\n'.join(entries))
    token = secrets.token_hex(32)
    (root/'key').write_text(token)
    before = {str(p): (p.stat().st_mtime_ns,hashlib.sha256(p.read_bytes()).hexdigest()) for p in root.rglob('*') if p.is_file() and 'artifact' in p.parts}
    with socket.socket() as reserve:
        reserve.bind(('127.0.0.1',0))
        port = reserve.getsockname()[1]
    log = open(root/'host.log','w+')
    process = subprocess.Popen([OL,'instances',str(manifest),'--sandbox','--strict','--port',str(port),
        '--key-file',str(root/'key'),'--max-warm','2','--idle-seconds','2',*LIMITS],env=ENV,stdout=log,stderr=subprocess.STDOUT)
    def request(name, path='/', method='GET', tenant=None, key=None):
        conn = http.client.HTTPConnection('127.0.0.1',port,timeout=10)
        conn.request(method,path,headers={'X-OL-Key':token if key is None else key,'X-OL-Deployment':name,'X-OL-Tenant':tenant or 'tenant-'+name})
        reply=conn.getresponse()
        result=reply.status,reply.read().decode()
        conn.close()
        return result
    try:
        for _ in range(80):
            try:
                if request('a',key='invalid')[0] == 403:
                    break
            except OSError:
                time.sleep(.1)
        else:
            log.flush();log.seek(0)
            raise AssertionError('Host did not start: '+log.read())
        require(request('a',tenant='tenant-b')[0] == 404,'Cross-tenant selector accepted')
        status,body=request('page')
        require(status==200 and 'safe &lt;OL&gt;' in body,'Cached native page failed or escaped incorrectly')
        for name,n in [('a',3),('b',7),('c',11)]:
            require(request(name)==(200,'0'),'Fresh instance failed: '+name)
            for _ in range(n):
                require(request(name,'/increment','POST')[0]==204,'Mutation failed')
        for name,n in [('a',3),('b',7),('c',11)]:
            require(request(name)==(200,str(n)),'LRU eviction lost or crossed state')
        require(request('trap')==(200,'0'),'Trap instance did not start')
        require(request('trap','/overflow','POST')[0]==503,'Wasm trap fell back to the reference evaluator')
        status=json.loads(request('trap','/_ol/instance-status')[1])
        require(status['failed'] and not status['resident'],'Trapped instance was not stopped')
        require(request('a')==(200,'3'),'Trap stopped or changed a neighbouring instance')
        require(request('a','/secret')==(204,''),'Operator credential reached OL inputs')
        time.sleep(2.8)
        log.flush();log.seek(0)
        require('instance idle:' in log.read(),'Idle instance was not evicted')
        started = time.perf_counter()
        with ThreadPoolExecutor(max_workers=8) as pool:
            replies=list(pool.map(lambda _:request('a'),range(8)))
        require(all(r==(200,'3') for r in replies),'Concurrent cached wake failed')
        elapsed=round((time.perf_counter()-started)*1000,1)
        after={str(p):(p.stat().st_mtime_ns,hashlib.sha256(p.read_bytes()).hexdigest()) for p in root.rglob('*') if p.is_file() and 'artifact' in p.parts}
        require(before==after,'Pool rewrote compiled artifacts')
        require(not Path(f'/proc/{process.pid}/task/{process.pid}/children').read_text().strip(),'Host spawned per-app child processes')
        print(json.dumps({'result':'PASS shared-process HTTP, tenant selector, LRU/idle reload, state isolation, key stripping, immutable caches','pid':process.pid,'concurrent_cold_batch_ms':elapsed}))
    finally:
        process.terminate()
        process.wait(timeout=10)
        log.close()

    # Standalone --sandbox also uses Wasm without environment switches.
    # Inheriting OL_GEN=check must not re-enable reference execution.
    with socket.socket() as reserve:
        reserve.bind(('127.0.0.1',0))
        solo_port=reserve.getsockname()[1]
    solo_source=root/'a/main.ol'; solo_artifact=root/'a/artifact'
    solo_db=root/'standalone.sqlite'
    def solo_request(path='/', method='GET'):
        conn=http.client.HTTPConnection('127.0.0.1',solo_port,timeout=10)
        try:
            conn.request(method,path)
            response=conn.getresponse()
            return response.status,response.read().decode()
        finally:
            conn.close()
    for checked in (False, True):
        log=open(root/f'standalone-{checked}.log','w+')
        env=dict(ENV, OL_GEN='check') if checked else ENV
        process=subprocess.Popen([OL,'run',str(solo_source),'--admitted',str(solo_artifact),
            '--sandbox','--strict','--port',str(solo_port),'--db',str(solo_db),*LIMITS],
            env=env,stdout=log,stderr=subprocess.STDOUT)
        try:
            for _ in range(80):
                try:
                    if solo_request()==(200,str(int(checked))):
                        break
                except OSError:
                    time.sleep(.1)
            else:
                log.flush();log.seek(0)
                raise AssertionError('Standalone Wasm server did not start: '+log.read())
            require(solo_request('/increment','POST')[0]==204,'Standalone Wasm mutation failed')
            try:
                solo_request('/overflow','POST')
                raise AssertionError('Standalone sandbox recovered from a Wasm trap')
            except (http.client.RemoteDisconnected, ConnectionResetError):
                pass
            require(process.wait(timeout=10)!=0,'Standalone sandbox did not stop on a trap')
            log.flush();log.seek(0); output=log.read()
            require('sandbox Wasm execution failed' in output and 'differs from ist_tick' not in output,
                'Standalone sandbox ran the reference evaluator after a trap: '+output)
        finally:
            if process.poll() is None:
                process.terminate();process.wait(timeout=10)
            log.close()
    print('PASS standalone Wasm-only execution, inherited OL_GEN=check, terminal traps and durable state rollback')

    # Reuse is refused when any admitted boundary changes, before HTTP binds.
    source=root/'a/main.ol'; artifact=root/'a/artifact'; admitted=artifact/'program.admitted'
    original_source=source.read_text(); original=admitted.read_bytes()
    def rejected(expected, extra=()):
        r=subprocess.run([OL,'run',str(source),'--admitted',str(artifact),'--sandbox','--strict',*LIMITS,*extra],env=ENV,capture_output=True,text=True,timeout=10)
        require(r.returncode!=0 and expected in r.stdout+r.stderr,'Artifact boundary did not fail closed: '+expected)
    source.write_text(original_source+'\n// modified\n')
    rejected('source, dependency or policy changed')
    source.write_text(original_source)
    budget=subprocess.run([OL,'check',str(source),'--sandbox','--strict','--fresh','--emit-admitted',str(root/'too-costly'),*LIMITS,'--tick-limit','1'],env=ENV,capture_output=True,text=True,timeout=30)
    require(budget.returncode!=0 and 'tick cost exceeds admission budget' in budget.stdout+budget.stderr and not (root/'too-costly/program.admitted').exists(),'Admission published an over-budget program')
    (root/'codestyles.ol').write_text('// newly introduced policy\n')
    rejected('source, dependency or policy changed')
    (root/'codestyles.ol').unlink()
    rejected('sandbox limits changed',['--state-facts','31'])
    corrupted=bytearray(original);corrupted[-1]^=1;admitted.chmod(0o644);admitted.write_bytes(corrupted)
    rejected('corrupt admitted artifact')
    corrupted=bytearray(original);corrupted[len('OL-ADMITTED-2\n')]=ord('z');admitted.write_bytes(corrupted)
    rejected('compiler changed')
    print('PASS admission refuses changed source, policy, limits, corrupt payload and compiler ABI before execution')
