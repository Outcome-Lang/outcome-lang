// Only virtual files supplied by the embedding app are visible in a browser.
// The normal analyzer keeps using real fs/path/url when built for VS Code.
const files = new Map<string, string>();
let revision = 0;
export const sep = '/';
export function resolve(...parts: string[]): string {
  let raw = '';
  for (const part of parts) raw = part.startsWith('/') ? part : raw + '/' + part;
  const out: string[] = [];
  for (const part of raw.split('/')) {
    if (part === '..') out.pop();
    else if (part && part !== '.') out.push(part);
  }
  return '/' + out.join('/');
}
export const parse = (_file: string) => ({root: '/'});
export const join = (...parts: string[]) => resolve(parts.join('/'));
export const dirname = (file: string) => resolve(file).replace(/\/[^/]+$/, '') || '/';
export function relative(from: string, to: string): string {
  const a = resolve(from).split('/').filter(Boolean), b = resolve(to).split('/').filter(Boolean);
  while (a.length && b.length && a[0] === b[0]) { a.shift(); b.shift(); }
  return [...a.map(() => '..'), ...b].join('/');
}
export const pathToFileURL = (file: string) => ({toString: () => 'file://' + resolve(file).split('/').map(encodeURIComponent).join('/')});
export function setFiles(values: Record<string, string>) {
  files.clear(); revision++;
  for (const [path, source] of Object.entries(values)) files.set(resolve(path), source);
}
export const existsSync = (file: string) => files.has(resolve(file));
export function readFileSync(file: string, _encoding: string): string {
  const source = files.get(resolve(file));
  if (source === undefined) throw new Error('No bundled module: ' + file);
  return source;
}
// A standalone browser document has no surrounding project to scan for users.
export const readdirSync = (_dir: string): string[] => [];
export const statSync = (file: string) => {
  if (!existsSync(file)) throw new Error('No bundled module: ' + file);
  return {mtimeMs: revision};
};
