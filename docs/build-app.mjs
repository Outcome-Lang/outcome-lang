import { readFileSync, readdirSync, mkdirSync, writeFileSync, existsSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { resolve, join } from 'node:path';
import { marked } from 'marked';
import { demos as authoredDemos } from './content/demos.mjs';
import { tourCopy, rulesRestSyntax } from './content/tour-copy.mjs';
import { copyedit, introductions } from './content/copyedit.mjs';
import { formatCode, formatMarkdown, relationColumns } from './content/code-style.mjs';

export const here = fileURLToPath(new URL('.', import.meta.url));
const root = resolve(here, '..');
const read = p => readFileSync(resolve(root, p), 'utf8').replace(/\r\n/g, '\n');
export const slug = s => s.toLowerCase().replace(/[`'’]/g, '').replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '');
const plain = s => s.replace(/<[^>]*>/g, ' ').replace(/[`*_#]/g, '').replace(/\s+/g, ' ').trim();
const escape = s => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
const attr = (s, n) => new RegExp(`${n}="([^"]*)"`).exec(s)?.[1];
const script = (s, type) => new RegExp(`<script type="${type}">([\\s\\S]*?)<\\/script>`).exec(s)?.[1]?.trim();
const tour = read('docs/tour.html');
const legacyDemos = [...tour.matchAll(/<figure class="ol"([^>]*)>([\s\S]*?)<\/figure>/g)].map(([, attrs, body]) => {
  const title = attr(attrs, 'data-name');
  return { id: 'tour-' + slug(title), title, category: 'Language tour', source: script(body, 'text/x-ol'), ticks: script(body, 'text/x-ticks') || '', live: /data-live\b/.test(attrs), expectError: attr(attrs, 'data-expect') === 'error', refused: (attr(attrs, 'data-refused') || '').split(',').filter(Boolean).map(Number), description: plain(/<figcaption>([\s\S]*?)<\/figcaption>/.exec(body)?.[1] || 'Edit the program and inspect the real compiler report and tick results.') };
});
export const allDemos = [...legacyDemos, ...authoredDemos].map(demo => {
  const imported = [...demo.source.matchAll(/use "(std\/[a-z]+\.ol)"/g)].map(m => read(m[1])).join('\n');
  return { ...demo, source: formatCode(demo.source, new Map([...relationColumns(imported), ...relationColumns(demo.source)])) };
});

const refConfig = [
  ['server', 'Writing a server', 'Start here', ['tour-a-notes-server']],
  ['running', 'Running and persistence', 'Tooling & deployment', ['tour-a-counter'], 'run'],
  ['relations', 'Relations and types', 'Language', ['tour-types', 'enum-payload', 'case-pattern', 'records', 'results', 'nominal-error', 'exhaustiveness']],
  ['rules', 'Rules and binding', 'Language', ['tour-rules', 'named-columns', 'event-block']],
  ['combining-facts', 'Combining facts', 'Language', ['logic']],
  ['named-columns', 'Named columns', 'Language', ['named-columns']],
  ['blocks', 'Blocks and keyed mutations', 'Language', ['event-block', 'tour-todos', 'upsert', 'rebuild', 'mutation-precedence', 'next-state']],
  ['ownership', 'Ownership and lifetimes', 'Invariants & proofs', ['tour-ownership']],
  ['aggregation', 'Aggregation', 'Language', ['tour-aggregates', 'group-less']],
  ['recursion', 'Recursion and strata', 'Language', ['tour-reachability', 'negative-cycle', 'growing-recursion']],
  ['in', 'List iteration and enumerate', 'Language', ['tour-lines', 'enumerate']],
  ['expressions', 'Expressions and builtins', 'Language', ['tour-expressions', 'fold', 'division', 'safe-div', 'html', 'sha256']],
  ['properties', 'Properties and inference', 'Invariants & proofs', ['tour-properties', 'tour-titles', 'modular-invariant']],
  ['proof-cost', 'Proof budgets and limitations', 'Invariants & proofs', ['tour-orders-missing-a-bound'], 'check'],
  ['across-ticks', 'Properties across ticks', 'Invariants & proofs', ['tour-ownership', 'tour-titles']],
  ['outcomes', 'Keys, answers and contracts', 'Invariants & proofs', ['tour-a-default-answer', 'tour-a-checked-key', 'input-contracts', 'input-keys', 'foreign', 'promise', 'limit']],
  ['eventually', 'Liveness and eventually', 'Invariants & proofs', ['tour-a-timeout']],
  ['fuzz', 'Fuzzing stuck states', 'Tooling & deployment', ['tour-a-timeout'], 'fuzz'],
  ['http', 'HTTP platform relations', 'Web & native apps', ['tour-a-notes-server']],
  ['routes', 'Routes and decoding', 'Web & native apps', ['tour-a-notes-server']],
  ['websockets', 'WebSockets', 'Web & native apps', ['ws-library']],
  ['messages', 'Typed messages', 'Web & native apps', ['typed-messages']],
  ['clients', 'Client programs', 'Web & native apps', ['tour-a-counter-page', 'client-protocol']],
  ['pages', 'Pages drawn from facts', 'Web & native apps', ['tour-a-todo-list', 'page-with']],
  ['parts', 'Reusable page parts', 'Web & native apps', ['parts', 'page-with']],
  ['grids', 'Grids and boards', 'Web & native apps', ['grid']],
  ['shared-state', 'Shared state and replicas', 'Web & native apps', ['sharing']],
  ['paired-checking', 'Checking client/server pairs', 'Invariants & proofs', ['typed-messages', 'sharing'], 'check'],
  ['developing', 'Development workflow', 'Tooling & deployment', [], 'check'],
  ['proof-failure', 'Understanding proof failures', 'Invariants & proofs', ['tour-orders-missing-a-bound', 'tour-a-key-that-fails']],
  ['core', 'Inspecting the compiled core', 'Tooling & deployment', ['event-block'], 'check'],
  ['watching', 'Observing a running server', 'Tooling & deployment', [], 'run'],
  ['failover', 'Replication and failover', 'Tooling & deployment', [], 'run'],
  ['migrations', 'Schema migrations', 'Tooling & deployment', ['migration', 'migration-error'], 'run'],
  ['cache', 'The proof cache', 'Tooling & deployment', [], 'check'],
  ['dev-mode', 'Dev mode', 'Tooling & deployment', ['tour-a-todo-list'], 'dev'],
  ['dev-tools', 'Dev tools and traces', 'Tooling & deployment', ['tour-a-counter'], 'dev'],
  ['modules', 'Modules', 'Language', ['tour-modules']],
  ['instances', 'Parameterized module instances', 'Language', ['rate-limit']],
  ['extending', 'Extending the platform', 'Web & native apps', ['ports']],
  ['ports', 'External ports', 'Web & native apps', ['ports']],
  ['network', 'Network contracts and JSON replies', 'Web & native apps', ['network', 'json-reply']],
  ['sandbox', 'Sandboxed programs', 'Tooling & deployment', ['network'], 'sandbox'],
  ['tick-bounds', 'Runtime resource bounds', 'Tooling & deployment', ['group-less'], 'sandbox'],
  ['static-bounds', 'Static cost bounds', 'Invariants & proofs', ['tour-aggregates'], 'bounds'],
  ['widgets', 'Custom widgets', 'Web & native apps', ['page-with']],
  ['typescript', 'TypeScript clients', 'Web & native apps', ['typed-messages'], 'typescript'],
  ['parallel', 'Ticks in parallel', 'Tooling & deployment', ['partition'], 'run'],
  ['workers', 'Distributed workers', 'Tooling & deployment', ['partition'], 'run'],
  ['partitions', 'Partitions and locality', 'Language', ['partition']],
  ['cloudflare', 'Hosting on Cloudflare', 'Tooling & deployment', [], 'cloudflare'],
  ['blobs', 'Files and the blobs port', 'Web & native apps', ['ports'], 'cloudflare'],
  ['access', 'Connections and the access port', 'Web & native apps', ['typed-messages'], 'cloudflare'],
  ['generated-code', 'Generated code', 'Tooling & deployment', [], 'generated'],
  ['wasm', 'WebAssembly execution', 'Tooling & deployment', ['arithmetic'], 'generated'],
  ['what-is-trusted', 'What is trusted', 'Invariants & proofs', ['input-contracts']],
  ['desktop', 'The desktop host', 'Web & native apps', ['desktop', 'terminal']],
];

function sections(markdown) {
  const result = [];
  let current;
  for (const token of marked.lexer(markdown)) {
    if (token.type === 'heading' && token.depth >= 2 && token.depth <= 4) {
      current = { title: token.text, depth: token.depth, raw: '', heading: token.raw };
      result.push(current);
    } else if (current) current.raw += token.raw;
  }
  return result;
}

export function buildData() {
  const language = read('LANGUAGE.md');
  const referenceColumns = relationColumns([...language.matchAll(/^\s*```[^\n]*\n([\s\S]*?)^\s*```/gm)].map(m => m[1]).join('\n'));
  const sourceSections = sections(language);
  if (sourceSections.length !== refConfig.length) throw new Error(`LANGUAGE.md now has ${sourceSections.length} sections; update the ${refConfig.length}-entry reference/demo coverage map.`);
  // In the single reference document, some parent-topic prose follows a subsection.
  // Keep that prose with its topic when turning the document into separate pages.
  const sectionFor = key => sourceSections[refConfig.findIndex(c => c[0] === key)];
  function moveTail(from, to, marker) {
    const source = sectionFor(from), at = source.raw.indexOf(marker);
    if (at < 0) throw new Error(`Missing ${from} section boundary: ${marker}`);
    sectionFor(to).raw += '\n\n' + source.raw.slice(at);
    source.raw = source.raw.slice(0, at);
  }
  moveTail('parts', 'pages', 'The renderer, `ol-dom.js`');
  moveTail('static-bounds', 'sandbox', 'Everything else leaves only toward');
  moveTail('access', 'cloudflare', '`--cache-gets`');
  let revision;
  try { revision = execFileSync('git', ['rev-parse', 'HEAD'], { cwd: root, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] }).trim(); } catch { revision = 'main'; }
  const repo = `https://github.com/the-rooster/outcome-lang/blob/${revision}/`;
  const pages = [];
  const mapping = new Map([['LANGUAGE.md', 'ref-server'], ['GUIDE.md', 'guide'], ['CALCULUS.md', 'calculus']]);
  const headingMapping = new Map(sourceSections.map((s, i) => [slug(s.title), 'ref-' + refConfig[i][0]]));
  function render(raw, pageId, source = 'LANGUAGE.md') {
    // The aggregate fragment names line(id, item, price) in its property but
    // omits the declaration; retain those column names when formatting it.
    const columns = pageId === 'ref-aggregation' ? new Map([...referenceColumns, ['line/3', ['id', 'item', 'price']]]) : referenceColumns;
    raw = formatMarkdown(copyedit(raw), columns);
    const toc = [], seen = new Map();
    const renderer = new marked.Renderer();
    renderer.heading = function (token) {
      const base = slug(token.text), n = seen.get(base) || 0;
      seen.set(base, n + 1);
      const id = base + (n ? '-' + n : '');
      toc.push({ id, title: plain(token.text), depth: token.depth });
      return `<h${token.depth} id="${id}"><a class="heading-link" href="#/${pageId}/${id}">${this.parser.parseInline(token.tokens)}</a></h${token.depth}>\n`;
    };
    renderer.link = function (token) {
      let href = token.href;
      if (/^(javascript|data):/i.test(href)) href = '#';
      else if (href.startsWith('#/') || /^(https?:|mailto:)/.test(href)) { /* retain */ }
      else if (href.startsWith('#')) href = headingMapping.has(href.slice(1)) ? '#/' + headingMapping.get(href.slice(1)) : `#/${pageId}/${href.slice(1)}`;
      else {
        const [file, anchor] = href.split('#');
        href = mapping.has(file) ? '#/' + (anchor && headingMapping.get(anchor) || mapping.get(file)) : repo + href;
      }
      return `<a href="${escape(href)}"${href.startsWith('http') ? ' target="_blank" rel="noopener noreferrer"' : ''}>${this.parser.parseInline(token.tokens)}</a>`;
    };
    renderer.html = ({ text }) => escape(text);
    const html = marked.parse(raw, { renderer, gfm: true });
    return { html, toc, text: plain(raw) };
  }
  sourceSections.forEach((s, i) => {
    const [key, title, group, demos, lab] = refConfig[i], id = 'ref-' + key;
    const line = language.slice(0, language.indexOf(s.heading)).split('\n').length;
    const children = [];
    for (let j = i + 1; j < sourceSections.length && sourceSections[j].depth > s.depth; j++) children.push({ id: 'ref-' + refConfig[j][0], title: refConfig[j][1] });
    const extra = key === 'rules' ? '\n\n' + rulesRestSyntax : '';
    pages.push({ id, title, group, demos, lab, children, source: repo + 'LANGUAGE.md#L' + line, originalHeading: s.title, ...render((introductions[id] || '') + s.raw + extra, id) });
  });
  const authored = [
    ['guide', 'Your first app', 'Start here', 'GUIDE.md', ['tour-a-todo-list']],
    ['syntax', 'Syntax handbook', 'Language', 'docs/content/syntax.md', ['strings', 'named-columns', 'event-block']],
    ['invariants', 'Invariants and guarantees', 'Invariants & proofs', 'docs/content/invariants.md', ['input-contracts', 'foreign', 'promise']],
    ['calculus', 'Core calculus and formalization', 'Invariants & proofs', 'CALCULUS.md', ['tour-reachability']],
  ];
  for (const [id, title, group, file, demos] of authored) pages.push({ id, title, group, demos, source: repo + (file.startsWith('docs/content/') ? 'LANGUAGE.md' : file), ...render(read(file).replace(/^# .+\n/, ''), id, file) });

  for (const match of tour.matchAll(/<section id="([^"]+)">([\s\S]*?)<\/section>/g)) {
    const [, key, body] = match, title = plain(/<h3[^>]*>([\s\S]*?)<\/h3>/.exec(body)?.[1] || key);
    const ds = [...body.matchAll(/data-name="([^"]+)"/g)].map(m => 'tour-' + slug(m[1]));
    if (key === 'rules') ds.push('named-columns');
    if (!tourCopy[key]) throw new Error(`Missing standalone tour prose for ${key}`);
    pages.push({ id: 'tour-' + key, title, group: 'Guided tour', ...render(tourCopy[key], 'tour-' + key), demos: ds, source: repo + 'docs/index.html#' + key });
  }
  const modules = [];
  for (const file of readdirSync(resolve(root, 'std')).filter(f => f.endsWith('.ol')).sort()) {
    const name = file.slice(0, -3), src = read('std/' + file), id = 'std-' + name;
    const declarations = [...src.matchAll(/^(fn|type|enum|newtype|refine|input|output|state|view|param|export)\s+([^\n]+)/gm)].map(m => {
      const symbol = /^([A-Za-z_][\w]*)/.exec(m[2])?.[1] || m[2];
      const start = m.index, line = src.slice(0, start).split('\n').length;
      // Keep the full implementation until the next top-level declaration, including multiline signatures.
      const rest = src.slice(start), next = /\n(?=(?:fn|type|enum|newtype|refine|input|output|state|view|param|export)\s)/.exec(rest);
      const code = formatCode(rest.slice(0, next ? next.index : rest.length).trim(), relationColumns(src));
      const before = src.slice(0, start).split('\n'); before.pop();
      const comment = []; while (before.length && /^\/\//.test(before.at(-1))) comment.unshift(before.pop().replace(/^\/\/ ?/, ''));
      return { kind: m[1], name: symbol, signature: m[0], code, description: comment.join('\n'), line, anchor: `${m[1]}-${slug(symbol)}` };
    });
    const intro = src.match(/^(?:\/\/[^\n]*\n|\n)+/)?.[0]?.replace(/^\/\/ ?/gm, '') || '';
    const ds = allDemos.filter(d => d.source.includes(`std/${file}`)).map(d => d.id);
    const publicExports = /^export ([^.]+)\./m.exec(src)?.[1]?.split(',').map(s => s.trim());
    const html = render(intro, id).html + `<h2 id="api">Declarations</h2><p>${declarations.length} declarations from the checked-in source. ${publicExports ? `This instance exports <code>${escape(publicExports.join(', '))}</code>; its other declarations are implementation details.` : 'This module has no explicit export list; importing it makes its declarations available. Helpers are included for completeness.'}</p>` + declarations.map(s => `<section class="symbol" id="${s.anchor}"><h3><a class="heading-link" href="#/${id}/${s.anchor}">${escape(s.name)}</a><span class="kind">${s.kind}</span></h3>${s.description ? render(s.description, id).html : ''}<pre><code>${escape(s.signature)}</code></pre><details><summary>Implementation and source</summary><pre><code>${escape(s.code)}</code></pre><a href="${repo}std/${file}#L${s.line}" target="_blank" rel="noopener noreferrer">View in std/${file}, line ${s.line}</a></details></section>`).join('');
    pages.push({ id, title: `std/${name}`, group: 'Standard library', demos: ds, html, text: plain(intro + '\n' + src), toc: [{ id: 'api', title: 'Declarations' }, ...declarations.map(s => ({ id: s.anchor, title: s.name, depth: 3 }))], source: repo + 'std/' + file, symbols: declarations });
    modules.push({ id, name, count: declarations.length, exports: publicExports });
  }
  const known = new Set(allDemos.map(d => d.id));
  for (const p of pages) for (const id of p.demos) if (!known.has(id)) throw new Error(`${p.id} links missing demo ${id}`);
  for (const d of allDemos) d.pages = pages.filter(p => p.demos.includes(d.id)).map(p => ({ id: p.id, title: p.title }));
  return { revision, pages, demos: allDemos, modules, referenceSections: sourceSections.length, runtimeAvailable: existsSync(join(here, 'play/olplay.bc.js')) };
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const data = buildData();
  mkdirSync(join(here, 'generated'), { recursive: true });
  writeFileSync(join(here, 'generated/reference.json'), JSON.stringify(data));
  console.log(`Built ${data.pages.length} pages, ${data.demos.length} executable demos, ${data.modules.length} standard modules, all ${data.referenceSections} language-reference sections.`);
  if (!data.runtimeAvailable) console.log('Compiler assets are missing. Run npm run build:runtime before publishing or running demos.');
}
