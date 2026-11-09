// Cross-platform equivalent of build.sh. No shell, ignored errors or stale assets.
import { spawnSync } from 'node:child_process';
import { cpSync, readFileSync, readdirSync, writeFileSync, mkdirSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { resolve, join } from 'node:path';
const root = fileURLToPath(new URL('..', import.meta.url));
if (!process.argv.includes('--copy-only')) {
  const r = spawnSync('docker', ['run', '--rm', '-e', 'OL_PLAYGROUND=1', '-v', `${root}:/work`, '-w', '/work/runtime', 'ol-dev:wasm', 'opam', 'exec', '--switch=5.3.0+flambda', '--', 'dune', 'build', '--build-dir=_build_play', '--display=quiet', './play/olplay.bc.wasm.js', './play/olplay.bc.js'], { stdio: 'inherit' });
  if (r.error) throw r.error;
  if (r.status !== 0) process.exit(r.status || 1);
}
const out = resolve(root, 'runtime/_build_play/default/play');
const dest = resolve(root, 'docs/play');
mkdirSync(dest, { recursive: true });
for (const name of ['olplay.bc.js', 'olplay.bc.wasm.js', 'olplay.bc.wasm.assets']) cpSync(join(out, name), join(dest, name), { recursive: true });
cpSync(resolve(root, 'runtime/web/ol-dom.js'), join(dest, 'ol-dom.js'));
const std = Object.fromEntries(readdirSync(resolve(root, 'std')).filter(f => f.endsWith('.ol')).sort().map(f => [f, readFileSync(resolve(root, 'std', f), 'utf8')]));
writeFileSync(join(dest, 'std.js'), `self.OL_STD = ${JSON.stringify(std)};\n`);
console.log('Built current-source compiler, renderer and standard library in docs/play/.');
