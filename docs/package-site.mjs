import { cpSync, existsSync, mkdirSync, writeFileSync, readdirSync, statSync, chmodSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { resolve, join } from 'node:path';
import { buildData } from './build-app.mjs';

const here = fileURLToPath(new URL('.', import.meta.url));
const dest = resolve(here, 'dist');
// Docker-generated Wasm files can be read-only. Keep our package writable so it
// can be rebuilt on Windows as well as Unix.
function makeWritable(path) {
  if (!existsSync(path)) return;
  const stat = statSync(path);
  if (stat.isDirectory()) for (const name of readdirSync(path)) makeWritable(join(path, name));
  else chmodSync(path, stat.mode | 0o200);
}
const runtime = ['worker.js', 'ol-dom.js', 'std.js', 'olplay.bc.js', 'olplay.bc.wasm.js', 'olplay.bc.wasm.assets'];
for (const file of runtime) if (!existsSync(join(here, 'play', file))) throw new Error(`Missing play/${file}. Run npm run build:runtime before packaging.`);
mkdirSync(join(dest, 'generated'), { recursive: true });
mkdirSync(join(dest, 'play'), { recursive: true });
makeWritable(dest);
for (const file of ['index.html', 'assets']) cpSync(join(here, file), join(dest, file), { recursive: true });
for (const file of runtime) cpSync(join(here, 'play', file), join(dest, 'play', file), { recursive: true });
makeWritable(dest);
writeFileSync(join(dest, 'generated/reference.json'), JSON.stringify(buildData()));
console.log('Packaged the static docs app in docs/dist/. Serve over HTTP with application/wasm for .wasm files.');
