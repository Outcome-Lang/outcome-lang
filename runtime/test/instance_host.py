"""Admission invalidation and real HTTP acceptance, with a process per loaded program
and with --shared-process. Linux fixture. Faults: instance_host_faults.py."""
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


def client_check(source, *extra):
    return subprocess.run([OL,'check',str(source),'--sandbox','--strict','--fresh','--admission',*LIMITS,*extra],env=ENV,capture_output=True,text=True,timeout=60)


def client_claim(source, *extra):
    result = client_check(source, *extra)
    require(result.returncode == 0, 'Client admission check failed: ' + result.stdout + result.stderr)
    line = next(l for l in result.stdout.splitlines() if l.startswith('deployment claim: '))
    return dict(part.split('=', 1) for part in line.split()[2:])


with tempfile.TemporaryDirectory(prefix='ol-instance-host-') as temp:
    root = Path(temp)
    manifest = root / 'instances.tsv'
    entries = []
    for name in ['a','b','c','trap']:
        folder = root / name
        folder.mkdir()
        source, artifact = folder / 'main.ol', folder / 'artifact'
        source.write_text(SOURCE)
        claimed = []
        if name == 'b':
            # The client's own check before upload, then the operator's admission
            # holding the upload to exactly that claim and its memory ceiling.
            claim = client_claim(source, '--memory-mib', '16')
            claimed = ['--admission','--expect-contract',claim['contract'],'--claim-tick-cost',claim['tick_cost'],'--memory-mib',claim['memory_mib']]
        result = subprocess.run([OL,'check',str(source),'--sandbox','--strict','--fresh','--emit-admitted',str(artifact),*LIMITS,*claimed],env=ENV,capture_output=True,text=True)
        require(not claimed or 'admission contract: '+claim['contract'] in result.stdout, 'Admission did not report the claimed contract')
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
    # Stored facts in more than one state relation: a reload must hand the
    # evaluator the state in its canonical order, whatever order the database
    # returns its tables in.
    pair=root/'pair';pair.mkdir()
    (pair/'main.ol').write_text('''input request(rid: int, method: str, path: str)
state zeta(owner: str, n: int) { key owner. keep. }
state alpha(owner: str, n: int) { key owner. keep. }
limit zeta 4.
limit alpha 4.
output response(rid: int, status: int, mime: str, body: str) { key rid. }
add zeta("z", 1) :- request(_, "POST", "/bump"), not zeta("z", _).
add alpha("a", 2) :- request(_, "POST", "/bump"), not alpha("a", _).
response(r, 200, "text/plain", show(x) ++ " " ++ show(y)) :- request(r, "GET", "/"), zeta("z", x), alpha("a", y).
answers request(rid) by response(rid) else response(rid,204,"text/plain","").
''')
    result=subprocess.run([OL,'check',str(pair/'main.ol'),'--sandbox','--strict','--fresh','--admission','--emit-admitted',str(pair/'artifact'),*LIMITS],env=ENV,capture_output=True,text=True,timeout=60)
    require(result.returncode==0,'Two-relation admission failed: '+result.stdout+result.stderr)
    entries.append('\t'.join(['pair','tenant-pair',str(pair/'main.ol'),str(pair/'artifact'),str(pair/'state.sqlite')]))
    manifest.write_text('\n'.join(entries))
    token = secrets.token_hex(32)
    (root/'key').write_text(token)
    before = {str(p): (p.stat().st_mtime_ns,hashlib.sha256(p.read_bytes()).hexdigest()) for p in root.rglob('*') if p.is_file() and 'artifact' in p.parts}
    for shared in (False, True):
        with socket.socket() as reserve:
            reserve.bind(('127.0.0.1',0))
            port = reserve.getsockname()[1]
        log = open(root/f'host-{shared}.log','w+')
        process = subprocess.Popen([OL,'instances',str(manifest),'--sandbox','--strict','--port',str(port),
            '--key-file',str(root/'key'),'--max-warm','2','--idle-seconds','2',*LIMITS,*(['--shared-process'] if shared else [])],env=ENV,stdout=log,stderr=subprocess.STDOUT)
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
            # The failed tick was not committed; the next request wakes the instance from
            # its last committed state, as often as it takes.
            for _ in range(3):
                require(request('trap')==(200,'0'),'A trapped instance did not come back')
                require(not json.loads(request('trap','/_ol/instance-status')[1])['failed'],'A recovered instance is marked failed')
                require(request('trap','/overflow','POST')[0]==503,'The second trap was not one')
            require(request('a','/secret')==(204,''),'Operator credential reached OL inputs')
            require(request('pair','/bump','POST')[0]==204 and request('pair')==(200,'1 2'),'Two-relation state was not written')
            time.sleep(2.8)
            status=json.loads(request('pair','/_ol/instance-status')[1])
            # Eviction frees the instance but keeps its program and native module
            # loaded for the next wake.
            require(not status['resident'] and status['loaded'],'Idle eviction dropped the loaded program: '+json.dumps(status))
            require(request('pair')==(200,'1 2'),'An instance with facts in two state relations did not reload after eviction')
            log.flush();log.seek(0)
            require(log.read().count('instance awake: pair (program kept loaded')==1,'Waking an evicted instance read its program from disk again')
            # A replaced admitted artifact is read again, never served from memory.
            admitted=pair/'artifact'/'program.admitted'
            stamp=admitted.stat()
            os.utime(admitted,ns=(stamp.st_atime_ns,stamp.st_mtime_ns+1_000_000_000))
            time.sleep(2.8)
            require(request('pair')==(200,'1 2'),'Instance did not wake after its artifact changed on disk')
            os.utime(admitted,ns=(stamp.st_atime_ns,stamp.st_mtime_ns))
            log.flush();log.seek(0)
            require(log.read().count('instance awake: pair (program loaded from disk')==2,'A changed admitted artifact was not loaded again')
            require(not json.loads(request('pair','/_ol/instance-status')[1])['failed'],'Reloaded two-relation instance is marked failed')
            log.flush();log.seek(0)
            require('instance idle:' in log.read(),'Idle instance was not evicted')
            started = time.perf_counter()
            with ThreadPoolExecutor(max_workers=8) as pool:
                replies=list(pool.map(lambda _:request('a'),range(8)))
            require(all(r==(200,'3') for r in replies),'Concurrent cached wake failed')
            elapsed=round((time.perf_counter()-started)*1000,1)
            after={str(p):(p.stat().st_mtime_ns,hashlib.sha256(p.read_bytes()).hexdigest()) for p in root.rglob('*') if p.is_file() and 'artifact' in p.parts}
            require(before==after,'Pool rewrote compiled artifacts')
            children=len(Path(f'/proc/{process.pid}/task/{process.pid}/children').read_text().split())
            require(children==0 if shared else 1<=children<=2,f'{children} worker processes, with --max-warm 2 and shared={shared}')
            print(json.dumps({'result':'PASS '+('shared-process' if shared else 'process-per-program')+' HTTP, tenant selector, LRU/idle reload, state isolation, key stripping, immutable caches','pid':process.pid,'concurrent_cold_batch_ms':elapsed}))
        finally:
            process.terminate()
            process.wait(timeout=10)
            log.close()
            for database in root.glob('*/state.sqlite*'):
                database.unlink()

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
        process=subprocess.Popen([OL,'run',str(solo_source),'--bind','127.0.0.1','--admitted',str(solo_artifact),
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
            # its client is told that it failed, and nothing else; then the server ends
            status,body=solo_request('/overflow','POST')
            require(status==500 and 'Wasm' not in body and 'overflow' not in body,
                f'Standalone sandbox answered a Wasm trap with {status} {body!r}')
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
        r=subprocess.run([OL,'run',str(source),'--bind','127.0.0.1','--admitted',str(artifact),'--sandbox','--strict',*LIMITS,*extra],env=ENV,capture_output=True,text=True,timeout=10)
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
    corrupted=bytearray(original);corrupted[len('OL-ADMITTED-3\n')]=ord('z');admitted.write_bytes(corrupted)
    rejected('compiler changed')
    print('PASS admission refuses changed source, policy, limits, corrupt payload and compiler ABI before execution')

    # A client's claim is checked, never believed: admission recomputes the
    # contract and tick bound from the uploaded source and refuses any drift.
    admitted.write_bytes(original)
    claim = client_claim(source)
    require(len(claim['contract']) == 64 and int(claim['tick_cost']) > 0 and claim['memory_mib'] == '128', 'Malformed deployment claim')
    require(client_claim(source)['contract'] == claim['contract'], 'Deployment claim is not deterministic')
    def admit(target, *extra):
        return subprocess.run([OL,'check',str(source),'--sandbox','--strict','--fresh','--admission','--emit-admitted',str(root/target),*LIMITS,*extra],env=ENV,capture_output=True,text=True,timeout=60)
    def refused(target, expected, *extra):
        r = admit(target, *extra)
        require(r.returncode != 0 and expected in r.stdout+r.stderr and not (root/target/'program.admitted').exists(),
            'Admission accepted a false claim: '+expected+'\n'+r.stdout+r.stderr)
    ok = admit('claimed', '--expect-contract', claim['contract'], '--claim-tick-cost', claim['tick_cost'])
    require(ok.returncode == 0 and (root/'claimed/program.admitted').exists(), 'Admission refused a true claim: '+ok.stdout+ok.stderr)
    refused('wrong-contract', 'certificate mismatch', '--expect-contract', '0'*64)
    refused('low-cost', 'more than the claimed', '--claim-tick-cost', str(int(claim['tick_cost'])-1))
    refused('bad-cost', 'whole number', '--claim-tick-cost', '-1')
    refused('big-memory', 'MiB from 1 to 128', '--memory-mib', '129')
    # The same claim does not cover other source, or the same rules under another state limit.
    source.write_text(original_source.replace('n < 100.\nupdate', 'n < 99.\nupdate', 1))
    refused('other-source', 'certificate mismatch', '--expect-contract', claim['contract'])
    source.write_text(original_source + 'limit counter 1.\n')
    require(client_claim(source)['contract'] != claim['contract'], 'A state limit is not part of the contract')
    refused('other-limit', 'certificate mismatch', '--expect-contract', claim['contract'])
    # What the instance host would refuse at wake is refused before upload.
    source.write_text(original_source + 'input clock(rid: int)\n')
    r = client_check(source)
    require(r.returncode != 0 and 'outside the HTTP sandbox profile' in r.stdout+r.stderr, 'Client check admitted a clock program')
    source.write_text(original_source)
    r = client_check(source, '--tick-limit', '1')
    require(r.returncode != 0 and 'tick cost exceeds admission budget' in r.stdout+r.stderr, 'Client check ignored the tick limit')
    plain = subprocess.run([OL,'check',str(source),'--sandbox','--admission',*LIMITS],env=ENV,capture_output=True,text=True,timeout=60)
    require(plain.returncode == 2, '--admission ran without --strict')
    print('PASS client claims: contract, tick bound and memory ceiling are recomputed at admission; false or stale claims fail closed')
