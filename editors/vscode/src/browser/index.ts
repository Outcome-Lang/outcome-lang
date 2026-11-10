// The same analysis/features as the language server, without an LSP transport
// or a filesystem. Intended to be bundled and run inside a browser worker.
import {TextDocument} from 'vscode-languageserver-textdocument';
import {analyze, Analysis} from '../lang/analysis';
import {pageRelDecls} from '../lang/page';
import * as features from '../features';
import {setFiles as installFiles} from './platform';

let cached: Analysis | undefined;
export function setFiles(files: Record<string, string>) { installFiles(files); cached = undefined; }
export function inspect(source: string, offset: number, mode: 'cursor' | 'hover' = 'cursor') {
  if (!cached || cached.src !== source) {
    cached = analyze(source, '/playground/main.ol', '/');
    // An unfinished call may precede the page block, where recovery stops.
    // Keep the page's implicit input signatures available while typing it.
    const page = cached.tokens.find((t, i) => t.kind === 'ident' && t.text === 'page' && cached!.tokens[i + 1]?.kind === 'template');
    if (page) for (const decl of pageRelDecls(page, new Set(cached.check.rels.keys()))) {
      if (decl.d === 'rel') cached.check.rels.set(decl.name.name, {name: decl.name, role: decl.role, cols: decl.cols, decl});
    }
  }
  const doc = TextDocument.create('file:///playground/main.ol', 'outcome-lang', 0, source);
  offset = Math.max(0, Math.min(offset, source.length));
  return mode === 'hover'
    ? {hover: features.hover(doc, cached, offset)}
    : {signature: features.signatureHelp(cached, offset), completions: features.completion(doc, cached, offset)};
}
