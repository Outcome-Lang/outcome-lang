let worker, nextId = 0;
const pending = new Map();
export function stopCompiler(message = 'Run stopped. Your edits are still here; run again when ready.') {
  worker?.terminate(); worker = null;
  for (const { resolve, timer } of pending.values()) { clearTimeout(timer); resolve({ ok: false, unavailable: true, errors: [{ msg: message }] }); }
  pending.clear();
}
export function askCompiler(request) {
  if (!worker) {
    worker = new Worker(new URL('../play/worker.js', import.meta.url));
    worker.onmessage = ({ data }) => { const p = pending.get(data.id); if (!p) return; clearTimeout(p.timer); pending.delete(data.id); p.resolve(data); if (data.unavailable) stopCompiler(); };
    worker.onerror = () => stopCompiler('The compiler could not load. Run npm run build:runtime in docs/, then serve the app over HTTP and retry.');
  }
  return new Promise(resolve => {
    const id = ++nextId;
    const timer = setTimeout(() => stopCompiler('The compiler exceeded the 60-second demo limit. Simplify the program or its inputs, then run again.'), 60000);
    pending.set(id, { resolve, timer }); worker.postMessage({ ...request, id });
  });
}
export const escape = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
export const show = x => typeof x === 'string' ? JSON.stringify(x) : JSON.stringify(x, (_, v) => typeof v === 'bigint' ? v.toString() : v) ?? String(x);
const el = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text !== undefined) e.textContent = text; return e; };
export async function copy(text, button) {
  const label = button.textContent;
  try { await navigator.clipboard.writeText(text); button.textContent = 'Copied'; setTimeout(() => { if (button.isConnected) button.textContent = label; }, 1600); }
  catch { button.textContent = 'Select text to copy'; }
}
export function highlight(src, lineElements = false) {
  const html = src.split(/(\/\/[^\n]*|"""[\s\S]*?"""|"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|\b\d+\b|\b[A-Za-z_][\w]*\b)/g).map(t => {
    const cls = /^\/\//.test(t) ? 'tok-comment' : /^["']/.test(t) ? 'tok-string' : /^\d+$/.test(t) ? 'tok-number' : /^(input|output|state|view|init|next|key|keep|rebuild|add|update|upsert|delete|prefer|always|answers|checked|foreign|references|promise|eventually|on|fn|enum|type|newtype|refine|where|route|otherwise|bad|use|as|with|param|export|not|if|then|else|let|in|fold|from|match|page|part|serve|client|to|server|shared|share|own|by|partition|limit)$/.test(t) ? 'tok-keyword' : /^(int|str|bool|unit|list|option|result|html|true|false|nil|none|some|ok|err)$/.test(t) ? 'tok-type' : '';
    const paint = text => cls ? `<span class="${cls}">${escape(text)}</span>` : escape(text);
    return lineElements ? t.split('\n').map(paint).join('\n') : paint(t);
  }).join('');
  return lineElements ? html.split('\n').map(line => `<span class="source-line">${line || '\u200b'}</span>`).join('') : html;
}
let sequence = 0;
export function mountDemo(container, demo, { initialSource, initialTicks, autorun = false } = {}) {
  const key = 'docs' + ++sequence;
  const root = el('section', 'demo'); root.dataset.demo = demo.id;
  const head = el('div', 'demo-head'); const name = el('div'); name.append(el('span', 'demo-dot'), el('strong', '', demo.title));
  const open = el('a', 'text-link', 'Open in playground'); open.href = '#/playground?demo=' + encodeURIComponent(demo.id); head.append(name, open); root.append(head);
  root.append(el('p', 'demo-description', demo.description));
  if (demo.boundary) root.append(el('p', 'boundary', demo.boundary));
  if (demo.expectError) root.append(el('p', 'expected-error', 'This example intentionally fails. Edit it to satisfy the compiler.'));
  const workspace = el('div', 'demo-workspace'), inputs = el('div', 'demo-inputs');
  const editorHead = el('div', 'pane-label'); editorHead.append(el('label', '', 'Program')); editorHead.firstChild.htmlFor = key + '-source';
  const dirty = el('span', 'edited', ''), sourceCopy = el('button', 'small-button', 'Copy'); editorHead.append(dirty, sourceCopy);
  const editor = el('div', 'source-editor'), lines = el('pre', 'line-numbers'); lines.setAttribute('aria-hidden', 'true');
  const code = el('div', 'code-area'), painted = el('pre', 'source-highlight'); painted.setAttribute('aria-hidden', 'true');
  const source = el('textarea', 'source-input'); source.id = key + '-source'; source.setAttribute('aria-label', `${demo.title}: OL program`); source.spellcheck = false; source.autocapitalize = 'off'; source.autocomplete = 'off'; source.wrap = 'soft';
  let saved; try { saved = JSON.parse(localStorage.getItem('ol-demo:' + demo.id)); } catch {}
  source.value = initialSource ?? saved?.source ?? demo.source;
  code.append(painted, source); editor.append(lines, code); inputs.append(editorHead, editor);
  let ticks;
  if (!demo.live) {
    const label = el('label', 'pane-label', 'Input ticks'); label.htmlFor = key + '-ticks';
    ticks = el('textarea', 'tick-input'); ticks.id = key + '-ticks'; ticks.setAttribute('aria-label', `${demo.title}: input ticks`); ticks.spellcheck = false; ticks.rows = Math.max(2, Math.min(6, (demo.ticks || '').split('\n').length)); ticks.value = initialTicks ?? saved?.ticks ?? demo.ticks ?? '';
    inputs.append(label, ticks, el('p', 'input-hint', 'One tick per line. Separate facts with ;. Omit rid; the runner supplies it. Use - for an empty tick.'));
  }
  const output = el('div', 'demo-output'), status = el('div', 'run-status', 'Ready to run'); status.setAttribute('role', 'status');
  const result = el('div', 'result-body'); result.append(el('p', 'empty-result', 'Run the program to see its proof report, derived facts and state changes. Everything is evaluated in your browser.'));
  output.append(el('div', 'pane-label', 'Compiler & results'), status, result); workspace.append(inputs, output); root.append(workspace);
  const toolbar = el('div', 'demo-toolbar'), run = el('button', 'primary-button', demo.live ? 'Run & render' : 'Run program');
  const stop = el('button', 'small-button', 'Stop'); stop.hidden = true;
  const reset = el('button', 'small-button', 'Reset'), download = el('button', 'small-button', 'Download .ol'), share = el('button', 'small-button', 'Share'), engine = el('span', 'engine-label', 'Real OL compiler');
  toolbar.append(run, stop, reset, download, share, engine); root.insertBefore(toolbar, workspace);
  if (demo.challenge) root.append(el('p', 'challenge', 'Try it: ' + demo.challenge)); container.append(root);
  let active = true, generation = 0, frame, messageListener;
  function sizeToContent() {
    if (!active) return;
    // Match each line number to its source line, including any visual wraps.
    [...painted.children].forEach((line, i) => { lines.children[i].style.height = line.getBoundingClientRect().height + 'px'; });
    if (ticks) { ticks.style.height = 'auto'; ticks.style.height = (ticks.scrollHeight + 1) + 'px'; }
  }
  function sync() {
    painted.innerHTML = highlight(source.value, true);
    lines.replaceChildren(...source.value.split('\n').map((_, i) => el('span', '', String(i + 1))));
    dirty.textContent = source.value !== demo.source || (ticks && ticks.value !== demo.ticks) ? 'Edited' : '';
    sizeToContent();
  }
  const resize = new ResizeObserver(sizeToContent); resize.observe(code);
  function save() { try { localStorage.setItem('ol-demo:' + demo.id, JSON.stringify({ source: source.value, ticks: ticks?.value })); } catch {} sync(); }
  source.addEventListener('input', save); ticks?.addEventListener('input', save);
  source.addEventListener('keydown', e => { if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') { e.preventDefault(); go(); } });
  sourceCopy.onclick = () => copy(source.value, sourceCopy);
  reset.onclick = () => { generation++; if (run.disabled) stopCompiler(); run.disabled = false; stop.hidden = true; source.value = demo.source; if (ticks) ticks.value = demo.ticks || ''; try { localStorage.removeItem('ol-demo:' + demo.id); } catch {} sync(); status.className = 'run-status'; status.textContent = 'Original example restored. Run to evaluate it.'; result.replaceChildren(); clearFrame(); };
  download.onclick = () => { const url = URL.createObjectURL(new Blob([source.value], { type: 'text/plain;charset=utf-8' })); const a = el('a'); a.href = url; a.download = demo.id + '.ol'; a.click(); setTimeout(() => URL.revokeObjectURL(url), 1000); };
  share.onclick = () => { const query = new URLSearchParams({ demo: demo.id, code: source.value, ticks: ticks?.value || '' }); const url = new URL(location.href); url.hash = '/playground?' + query; copy(url.href, share); };
  stop.onclick = () => stopCompiler();
  function table(name, rows, rels, state = false) {
    const group = el('div', 'fact-table'); group.append(el('h4', '', name)); if (!rows.length) { group.append(el('p', 'empty-facts', 'No facts')); return group; }
    const columns = rels?.find(r => r.name === name)?.cols || [], labels = state ? columns : columns.slice(columns.length - rows[0].length);
    const t = el('table'), th = el('tr'); rows[0].forEach((_, i) => th.append(el('th', '', labels[i] || `value ${i + 1}`))); const thead = el('thead'); thead.append(th); t.append(thead);
    const tbody = el('tbody'); for (const row of rows) { const tr = el('tr'); row.forEach(value => tr.append(el('td', '', show(value)))); tbody.append(tr); } t.append(tbody); group.append(t); return group;
  }
  function drawStep(s, i, rels) {
    const step = el('details', 'tick-result' + (s.error ? ' tick-error' : '')); step.open = i === 0 || Boolean(s.error); step.append(el('summary', '', `Tick ${i + 1}${s.error ? ' · refused' : ''} — ${s.text || 'page event'}`));
    if (s.error) step.append(el('pre', 'diagnostic', s.error));
    else { let count = 0; for (const [n, rows] of Object.entries(s.out || {})) { count += rows.length; step.append(table(n, rows, rels)); } for (const m of s.send || []) step.append(el('pre', 'message-output', 'Message: ' + m)); if (!count && !(s.send || []).length) step.append(el('p', 'empty-facts', 'No output facts.')); }
    if (Object.keys(s.state || {}).length) { const details = el('details', 'state-result'); details.append(el('summary', '', 'State after this tick')); for (const [n, rows] of Object.entries(s.state)) details.append(table(n, rows, rels, true)); step.append(details); } return step;
  }
  function clearFrame() { frame?.remove(); frame = null; if (messageListener) window.removeEventListener('message', messageListener); messageListener = null; }
  function startFrame(r) {
    clearFrame(); frame = el('iframe', 'live-preview'); frame.title = demo.title + ': rendered OL page'; frame.setAttribute('sandbox', 'allow-scripts allow-forms');
    const url = new URL('../play/ol-dom.js', import.meta.url).href, css = new URL('frame.css', import.meta.url).href;
    frame.srcdoc = `<!doctype html><meta charset="utf-8"><link rel="stylesheet" href="${css}"><div id="app"></div><script>const K=${JSON.stringify(key)},I=${JSON.stringify(r.inputs).replace(/</g, '\\u003c')};window.olhost={inputs:()=>I,tick:inputs=>parent.postMessage({olframe:K,inputs},'*')};addEventListener('message',e=>{if(e.source===parent&&e.data.olresult&&olhost.handle)olhost.handle(e.data.olresult)});<\/script><script src="${url}"><\/script>`;
    root.insertBefore(frame, workspace); let count = 0;
    messageListener = async e => { if (!active || e.source !== frame?.contentWindow || e.data?.olframe !== key) return; const response = await askCompiler({ op: 'tick', key, inputs: e.data.inputs }); if (!active || !frame) return; for (const s of response.steps || []) { if (!s.error) frame.contentWindow.postMessage({ olresult: { out: s.out, send: s.send } }, '*'); if (count++ < 20) result.append(drawStep(s, count - 1, r.rels)); } if (response.errors) status.textContent = response.errors[0].msg; };
    window.addEventListener('message', messageListener);
  }
  async function go() {
    if (run.disabled) return; const g = ++generation; run.disabled = true; stop.hidden = false; status.className = 'run-status working'; status.textContent = 'Compiling, checking and evaluating…';
    const evaluatedSource = source.value, evaluatedTicks = ticks?.value || '';
    const r = await askCompiler({ op: demo.live ? 'open' : evaluatedTicks.trim() ? 'run' : 'check', key, src: evaluatedSource, ticks: evaluatedTicks });
    if (!active || g !== generation) return; run.disabled = false; stop.hidden = true; result.replaceChildren(); engine.textContent = r.engine ? `${r.engine} · ${Math.round(r.ms || 0)} ms` : 'Compiler unavailable';
    if (source.value !== evaluatedSource || (ticks?.value || '') !== evaluatedTicks) { status.className = 'run-status'; status.textContent = 'The program changed during evaluation. Run to check the current edits.'; clearFrame(); return; }
    if (!r.ok) { status.className = 'run-status rejected'; status.textContent = r.unavailable ? 'Run unavailable' : 'Program rejected'; for (const error of r.errors || []) result.append(el('pre', 'diagnostic', `${error.line ? `Line ${error.line}:${error.col}\n` : ''}${error.msg}`)); clearFrame(); return; }
    const warned = [...(r.report || []), ...(r.printed || [])].some(s => /WARNING|not proved/i.test(s)), refused = r.steps?.filter(s => s.error).length || 0;
    status.className = 'run-status ' + (warned || refused ? 'warning' : 'accepted'); status.textContent = refused ? `Compiled · ${refused} tick${refused === 1 ? '' : 's'} refused` : warned ? 'Compiled with warnings' : 'Compiler accepted';
    const report = el('details', 'proof-report'); report.open = !r.steps?.length; report.append(el('summary', '', 'Proof report and diagnostics'), el('pre', '', [...(r.report || []), ...(r.printed || [])].join('\n'))); result.append(report);
    if (Object.keys(r.init || {}).length) { const initial = el('details', 'state-result'); initial.append(el('summary', '', 'Initial state')); for (const [n, rows] of Object.entries(r.init)) initial.append(table(n, rows, r.rels, true)); result.append(initial); }
    r.steps?.forEach((s, i) => result.append(drawStep(s, i, r.rels)));
    if (r.steps?.length) { const state = r.steps.at(-1).state; if (Object.keys(state || {}).length) { const final = el('details', 'state-result final-state'); final.open = true; final.append(el('summary', '', 'Final state')); for (const [n, rows] of Object.entries(state)) final.append(table(n, rows, r.rels, true)); result.append(final); } }
    if (demo.live) startFrame(r);
  }
  run.onclick = go; sync(); if (autorun) go();
  return () => { active = false; generation++; resize.disconnect(); clearFrame(); if (demo.live) askCompiler({ op: 'close', key }); };
}
