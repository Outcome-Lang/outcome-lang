// Keep examples in the named-column style without changing the source reference.
// Strings, comments, constructors and tuple patterns are left intact.
const constructors = new Set(['some', 'none', 'ok', 'err']);
function tokens(source) {
  return [...source.matchAll(/\/\/[^\n]*|"""[\s\S]*?(?:"""|$)|"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|[A-Za-z_][\w]*(?:[.#][A-Za-z_][\w]*)*|\.\.|[^\s]/g)].filter(m => !m[0].startsWith('//')).map(m => ({ text: m[0], start: m.index, end: m.index + m[0].length }));
}
function calls(source) {
  const ts = tokens(source), stack = [], pairs = new Map();
  ts.forEach((t, i) => { if (t.text === '(') stack.push(i); else if (t.text === ')' && stack.length) pairs.set(stack.pop(), i); });
  return [...pairs].filter(([i]) => i > 0 && /^[A-Za-z_][\w]*(?:[.#][A-Za-z_][\w]*)*$/.test(ts[i - 1].text)).map(([i, j]) => {
    const peer = ts[i - 2]?.text;
    const message = ['client', 'server'].includes(peer) && ['to', 'from'].includes(ts[i - 3]?.text);
    const declaration = message || ['input', 'output', 'state', 'view', 'shared'].includes(peer);
    let depth = 0, start = i + 1; const args = [];
    for (let k = start; k <= j; k++) {
      const t = ts[k].text;
      if (k === j || t === ',' && depth === 0) {
        const begin = ts[start]?.start ?? ts[j].start, end = ts[k - 1]?.end ?? begin;
        if (start < k) args.push({ text: source.slice(begin, end), start: begin, end });
        start = k + 1;
      } else if (['(', '[', '{', ...(declaration ? ['<'] : [])].includes(t)) depth++;
      else if ([')', ']', '}', ...(declaration ? ['>'] : [])].includes(t)) depth--;
    }
    return { name: ts[i - 1].text, before: peer, declaration, implicit: message ? (peer === 'client' ? ['rid', 'conn'] : ['rid']) : [], start: ts[i].end, end: ts[j].start, args };
  });
}
export function relationColumns(source) {
  const schemas = new Map();
  for (const call of calls(source)) if (call.declaration) {
    const columns = [...call.implicit, ...call.args.map(a => /^([A-Za-z_]\w*)\s*:/.exec(a.text)?.[1])];
    if (columns.every(Boolean)) {
      const key = call.name + '/' + columns.length, old = schemas.get(key);
      schemas.set(key, old === undefined || JSON.stringify(old) === JSON.stringify(columns) ? columns : null);
    }
  }
  return schemas;
}
export function formatCode(source, context = relationColumns(source)) {
  const edits = [];
  for (const call of calls(source)) {
    if (call.declaration || call.before === 'fn' || !/^[a-z_]/.test(call.name) || constructors.has(call.name) || !call.args.some(a => a.text === '_')) continue;
    const args = call.args.map(a => a.text), firstHole = args.indexOf('_');
    const columns = context.get(call.name + '/' + args.length) || context.get(call.name.replace(/#[\w]+$/, '') + '/' + args.length);
    if (columns && !args.some(a => a === '..' || /^[A-Za-z_]\w*\s*:/.test(a))) {
      const result = args.slice(0, firstHole);
      args.slice(firstHole).forEach((arg, i) => { if (arg !== '_') result.push(`${columns[firstHole + i]}: ${arg}`); });
      result.push('..');
      edits.push({ start: call.start, end: call.end, text: result.join(', ') });
    } else {
      let firstTrailing = args.length;
      while (args[firstTrailing - 1] === '_') firstTrailing--;
      if (firstTrailing < args.length) edits.push({ start: call.args[firstTrailing].start, end: call.args.at(-1).end, text: '..' });
    }
  }
  // Outermost edits retain their original nested expressions. Never overlap replacements.
  edits.sort((a, b) => a.start - b.start || b.end - a.end);
  const selected = []; for (const edit of edits) if (!selected.length || edit.start >= selected.at(-1).end) selected.push(edit);
  for (const edit of selected.reverse()) source = source.slice(0, edit.start) + edit.text + source.slice(edit.end);
  return source;
}
export function formatMarkdown(markdown, context = new Map()) {
  const schemas = new Map([...context, ...relationColumns([...markdown.matchAll(/^\s*```[^\n]*\n([\s\S]*?)^\s*```/gm)].map(m => m[1]).join('\n'))]);
  return markdown.split(/(^[ \t]*```[^\n]*\n[\s\S]*?^[ \t]*```[^\n]*(?:\n|$))/gm).map((part, i) => i % 2 ? part.replace(/(^[ \t]*```[^\n]*\n)([\s\S]*?)(^[ \t]*```[^\n]*(?:\n|$))/m, (_, open, code, close) => open + formatCode(code, new Map([...schemas, ...relationColumns(code)])) + close) : part.replace(/`([^`]+)`/g, (_, code) => '`' + formatCode(code, schemas) + '`')).join('');
}
