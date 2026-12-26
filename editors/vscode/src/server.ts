// The outcome-lang language server (LSP over stdio or node IPC).
//
// Two sources of diagnostics:
//  - "ol": a TypeScript port of the parser and type checker, run on every edit;
//  - "ol check": the real compiler, run in the background (on open and save by
//    default). It is authoritative: it adds the verified checker and property
//    proofs, and when it accepts a buffer the port's errors for it are dropped.

import {
  createConnection, Diagnostic, DiagnosticSeverity, InitializeResult, ProposedFeatures, TextDocuments,
  TextDocumentSyncKind,
} from "vscode-languageserver/node";
import { TextDocument } from "vscode-languageserver-textdocument";
import * as F from "./features";
import { Analysis, analyze } from "./lang/analysis";
import { CompilerResult, CompilerSettings, offsetOf, runCompiler } from "./olcheck";
import * as path from "path";
import { fileURLToPath, pathToFileURL } from "url";

interface Settings {
  compiler: CompilerSettings & { trigger: "onSave" | "onType" | "off"; debounceMs: number };
  inlayHints: { columnNames: F.ColumnHints };
}

const defaults: Settings = {
  compiler: { trigger: "onSave", command: [], root: "", timeoutMs: 30000, debounceMs: 800 },
  inlayHints: { columnNames: "nonVariables" },
};

const connection = createConnection(ProposedFeatures.all);
const documents = new TextDocuments(TextDocument);
let settings: Settings = defaults;
let hasConfig = false;
/**
 * Whether the compiler may run. Not in a VS Code folder the user has not said
 * to trust: the compiler may be one that the folder has (its ol.sh and
 * runtime/_build). Other editors do not say, and start the server themselves.
 */
let trusted = true;

// ---------- analysis cache ----------

const cache = new Map<string, { version: number; analysis: Analysis }>();

function analysisOf(doc: TextDocument): Analysis {
  const hit = cache.get(doc.uri);
  if (hit && hit.version === doc.version) return hit.analysis;
  const analysis = analyze(doc.getText(), filePath(doc.uri), settings.compiler.root || undefined);
  cache.set(doc.uri, { version: doc.version, analysis });
  return analysis;
}

const getDoc = (uri: string) => documents.get(uri);

// ---------- diagnostics ----------

interface CompilerState {
  /** The text the last result is for. */
  text?: string;
  result?: CompilerResult;
  running: boolean;
  /** Run again when the current run finishes. */
  again: boolean;
  timer?: NodeJS.Timeout;
}

const compilerState = new Map<string, CompilerState>();

function stateOf(uri: string): CompilerState {
  let s = compilerState.get(uri);
  if (!s) compilerState.set(uri, (s = { running: false, again: false }));
  return s;
}

function publish(doc: TextDocument): void {
  const a = analysisOf(doc);
  const cs = stateOf(doc.uri);
  const text = doc.getText();
  const current = cs.text === text;
  const diags: Diagnostic[] = [];

  // The compiler stops at the first syntax error, and so does this: later errors would only be noise.
  const live = a.syntaxErrors.length ? a.syntaxErrors.map((e) => ({ ...e, pos: e.start })) : a.check.errors;
  let compilerDiag: Diagnostic | undefined;
  if (cs.result?.kind === "error" && cs.result.other) {
    // An error in the client program this server serves: shown on the serve declaration.
    const r = cs.result;
    const serve = a.decls.find((d) => d.d === "serve");
    compilerDiag = {
      range: F.range(doc, serve?.d === "serve" ? serve.fileSpan : { start: 0, end: 0 }),
      severity: DiagnosticSeverity.Error,
      source: "ol check",
      message: `${r.other}:${r.line}:${r.col}: ${r.message}`,
    };
    const here = filePath(doc.uri);
    if (here) {
      const line = r.line - 1;
      compilerDiag.relatedInformation = [{
        location: {
          uri: pathToFileURL(path.resolve(path.dirname(here), r.other!)).toString(),
          range: { start: { line, character: r.col - 1 }, end: { line, character: r.col - 1 } },
        },
        message: "the error in the client program",
      }];
    }
    if (!current) compilerDiag.message += "\n(from the last check; the text has changed since)";
  } else if (cs.result?.kind === "error") {
    const r = cs.result;
    // Only place it while the text is the one checked (or still has as many lines).
    const at = offsetOf(text, r.line, r.col);
    const tok = a.tokens.find((t) => t.start <= at && at < Math.max(t.end, t.start + 1));
    const end = tok && tok.kind !== "eof" ? tok.end : wordEnd(text, at);
    compilerDiag = {
      range: F.range(doc, { start: at, end }),
      severity: DiagnosticSeverity.Error,
      source: "ol check",
      message: r.message,
    };
    // A property the checker cannot prove names the rule that may break it.
    const rule = /The rule at line (\d+)/.exec(r.message);
    if (rule && Number(rule[1]) <= doc.lineCount) {
      const line = Number(rule[1]) - 1;
      const lineText = doc.getText({ start: { line, character: 0 }, end: { line: line + 1, character: 0 } }).trimEnd();
      compilerDiag.relatedInformation = [{
        location: { uri: doc.uri, range: { start: { line, character: 0 }, end: { line, character: lineText.length } } },
        message: "the rule that may break it",
      }];
    }
    if (!current) compilerDiag.message += "\n(from the last check; the text has changed since)";
  }
  const accepted = current && cs.result?.kind === "ok";
  for (const e of live) {
    if (accepted && a.syntaxErrors.length === 0) break; // the compiler accepted this exact text
    if (compilerDiag && current && cs.result?.kind === "error" && doc.offsetAt(compilerDiag.range.start) === e.pos && cs.result.message === e.message)
      continue; // reported by the compiler itself
    diags.push({ range: F.range(doc, e), severity: DiagnosticSeverity.Error, source: "ol", message: e.message });
  }
  if (compilerDiag) diags.push(compilerDiag);
  // what the program says in a discouraged way (a comma between the targets of answers)
  for (const w of a.warnings) diags.push({ range: F.range(doc, w), severity: DiagnosticSeverity.Warning, source: "ol", message: w.message });
  connection.sendDiagnostics({ uri: doc.uri, version: doc.version, diagnostics: diags });
}

function wordEnd(text: string, at: number): number {
  let e = at;
  while (e < text.length && /[A-Za-z0-9_]/.test(text[e])) e++;
  return e > at ? e : Math.min(at + 1, text.length);
}

function filePath(uri: string): string | undefined {
  try {
    return uri.startsWith("file:") ? fileURLToPath(uri) : undefined;
  } catch {
    return undefined;
  }
}

async function compile(uri: string): Promise<void> {
  const cs = stateOf(uri);
  if (cs.running) {
    cs.again = true;
    return;
  }
  const doc = getDoc(uri);
  if (!doc) return;
  cs.running = true;
  const text = doc.getText();
  connection.sendNotification("outcomeLang/compilerStatus", { uri, state: "running" });
  try {
    const result: CompilerResult = trusted
      ? await runCompiler(text, filePath(uri), settings.compiler)
      : { kind: "unavailable", message: "the compiler runs once you trust this folder; until then only the built-in checks do" };
    cs.text = text;
    cs.result = result;
    connection.sendNotification("outcomeLang/compilerStatus", {
      uri,
      state: result.kind,
      message: result.kind === "ok" ? result.summary : result.message,
    });
    const now = getDoc(uri);
    if (now) publish(now);
  } finally {
    cs.running = false;
    if (cs.again) {
      cs.again = false;
      void compile(uri);
    }
  }
}

function scheduleCompile(uri: string, delay: number): void {
  if (settings.compiler.trigger === "off") return;
  const cs = stateOf(uri);
  if (cs.timer) clearTimeout(cs.timer);
  cs.timer = setTimeout(() => void compile(uri), delay);
}

// ---------- lifecycle ----------

connection.onInitialize((params): InitializeResult => {
  hasConfig = !!params.capabilities.workspace?.configuration;
  trusted = (params.initializationOptions as { trusted?: boolean } | undefined)?.trusted !== false;
  return {
    capabilities: {
      textDocumentSync: { openClose: true, change: TextDocumentSyncKind.Incremental, save: { includeText: false } },
      hoverProvider: true,
      definitionProvider: true,
      referencesProvider: true,
      documentHighlightProvider: true,
      renameProvider: { prepareProvider: true },
      documentSymbolProvider: true,
      foldingRangeProvider: true,
      completionProvider: { triggerCharacters: [":", "<", "(", " "] },
      signatureHelpProvider: { triggerCharacters: ["(", ","], retriggerCharacters: [","] },
      inlayHintProvider: true,
      semanticTokensProvider: {
        legend: { tokenTypes: F.tokenTypes, tokenModifiers: F.tokenModifiers },
        full: true,
      },
      executeCommandProvider: { commands: ["outcomeLang.server.checkNow"] },
    },
    serverInfo: { name: "outcome-lang", version: "0.1.0" },
  };
});

connection.onNotification("outcomeLang/trusted", () => {
  trusted = true;
  for (const doc of documents.all()) scheduleCompile(doc.uri, 0);
});

connection.onInitialized(async () => {
  await loadSettings();
  connection.onDidChangeConfiguration(async () => {
    await loadSettings();
    documents.all().forEach(publish);
    connection.languages.inlayHint.refresh();
  });
});

async function loadSettings(): Promise<void> {
  if (!hasConfig) return;
  const s = (await connection.workspace.getConfiguration("outcomeLang")) ?? {};
  settings = {
    compiler: { ...defaults.compiler, ...(s.compiler ?? {}) },
    inlayHints: { ...defaults.inlayHints, ...(s.inlayHints ?? {}) },
  };
}

documents.onDidOpen((e) => {
  publish(e.document);
  scheduleCompile(e.document.uri, 0);
});
documents.onDidChangeContent((e) => {
  publish(e.document);
  if (settings.compiler.trigger === "onType") scheduleCompile(e.document.uri, settings.compiler.debounceMs);
});
documents.onDidSave((e) => {
  if (settings.compiler.trigger !== "off") scheduleCompile(e.document.uri, 0);
});
documents.onDidClose((e) => {
  cache.delete(e.document.uri);
  const cs = compilerState.get(e.document.uri);
  if (cs?.timer) clearTimeout(cs.timer);
  compilerState.delete(e.document.uri);
  connection.sendDiagnostics({ uri: e.document.uri, diagnostics: [] });
});

connection.onExecuteCommand(async (p) => {
  if (p.command === "outcomeLang.server.checkNow") {
    const uri = p.arguments?.[0] as string | undefined;
    if (uri) await compile(uri);
    return stateOf(uri ?? "").result ?? null;
  }
  return null;
});

// ---------- features ----------

const withDoc = <T, R>(uri: string, f: (doc: TextDocument, a: Analysis) => R, none: R): R => {
  const doc = getDoc(uri);
  return doc ? f(doc, analysisOf(doc)) : none;
};

connection.onHover((p) => withDoc(p.textDocument.uri, (d, a) => F.hover(d, a, d.offsetAt(p.position)), null));
connection.onDefinition((p) => withDoc(p.textDocument.uri, (d, a) => F.definition(d, a, d.offsetAt(p.position)), null));
connection.onReferences((p) =>
  withDoc(p.textDocument.uri, (d, a) => F.references(d, a, d.offsetAt(p.position), p.context.includeDeclaration), []));
connection.onDocumentHighlight((p) => withDoc(p.textDocument.uri, (d, a) => F.highlights(d, a, d.offsetAt(p.position)), []));
connection.onPrepareRename((p) => withDoc(p.textDocument.uri, (d, a) => F.prepareRename(d, a, d.offsetAt(p.position)), null));
connection.onRenameRequest((p) =>
  withDoc(p.textDocument.uri, (d, a) => {
    const r = F.rename(d, a, d.offsetAt(p.position), p.newName);
    if (typeof r === "string") throw new Error(r);
    return { changes: { [d.uri]: r } };
  }, null));
connection.onDocumentSymbol((p) => withDoc(p.textDocument.uri, F.symbols, []));
connection.onFoldingRanges((p) => withDoc(p.textDocument.uri, F.folding, []));
connection.onCompletion((p) => withDoc(p.textDocument.uri, (d, a) => F.completion(d, a, d.offsetAt(p.position)), []));
connection.onSignatureHelp((p) => withDoc(p.textDocument.uri, (d, a) => F.signatureHelp(a, d.offsetAt(p.position)), null));
connection.languages.inlayHint.on((p) =>
  withDoc(p.textDocument.uri, (d, a) => F.inlayHints(d, a, p.range, settings.inlayHints.columnNames), []));
connection.languages.semanticTokens.on((p) =>
  withDoc(p.textDocument.uri, (d, a) => ({ data: F.semanticTokens(d, a) }), { data: [] }));

documents.listen(connection);
connection.listen();
