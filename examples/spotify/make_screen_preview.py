"""Build a browser fixture from cadence_checks' real, account-free snapshots.

Run cadence_checks.exe spoltify.ol preview/spoltify-snapshots first, then run
this script and open preview/screens.html. No live Spotify connection is made.
"""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
names = ['library', 'smart-shuffle', 'cached-library', 'light-library', 'cached-settings', 'cached-queue', 'playlist-picker', 'playing-picker']
fixtures = {name: json.loads((root / 'preview/spoltify-snapshots' / (name + '.json')).read_text(encoding='utf8')) for name in names}
stub = '''window.screenFixtures=FIXTURES;
window.olhost={inputs:()=>[],tick(){}};
window.WebSocket=class {static OPEN=1;readyState=0;send(){}close(){}};
'''.replace('FIXTURES', json.dumps(fixtures))
scripts = [stub, (root / 'transport.js').read_text(encoding='utf8'),
           (root.parents[1] / 'runtime/web/ol-dom.js').read_text(encoding='utf8'),
           (root / 'screens.browser.js').read_text(encoding='utf8')]
body = ''.join('<script>' + script.replace('</script', '<\\/script') + '</script>' for script in scripts)
shell = (root / 'shell.html').read_text(encoding='utf8')
(root / 'preview/screens.html').write_text(shell.replace('</body>', body + '</body>'), encoding='utf8')
print('Prepared preview/screens.html from native OL snapshots')
