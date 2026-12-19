// VS Code client: starts the language server and adds a status bar item for
// the compiler, plus commands to check and run the current program.

import { existsSync } from "fs";
import * as path from "path";
import * as vscode from "vscode";
import { LanguageClient, LanguageClientOptions, ServerOptions, TransportKind } from "vscode-languageclient/node";
import { findNativeOl, findRoot } from "./olcheck";

let client: LanguageClient | undefined;

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  const module = context.asAbsolutePath(path.join("dist", "server.js"));
  const serverOptions: ServerOptions = {
    run: { module, transport: TransportKind.ipc },
    debug: { module, transport: TransportKind.ipc, options: { execArgv: ["--nolazy", "--inspect=6019"] } },
  };
  const clientOptions: LanguageClientOptions = {
    documentSelector: [{ language: "outcome-lang" }],
    synchronize: { configurationSection: "outcomeLang" },
  };
  client = new LanguageClient("outcomeLang", "outcome-lang", serverOptions, clientOptions);

  const status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 10);
  status.command = "outcomeLang.checkFile";
  context.subscriptions.push(status);
  const statusByUri = new Map<string, { state: string; message?: string }>();
  const showStatus = () => {
    const ed = vscode.window.activeTextEditor;
    if (!ed || ed.document.languageId !== "outcome-lang") return status.hide();
    const s = statusByUri.get(ed.document.uri.toString());
    if (!s) return status.hide();
    switch (s.state) {
      case "running":
        status.text = "$(sync~spin) ol check";
        status.tooltip = "Running the verified compiler";
        break;
      case "ok":
        status.text = "$(pass) ol check";
        status.tooltip = s.message;
        break;
      case "error":
        status.text = "$(error) ol check";
        status.tooltip = s.message;
        break;
      default:
        status.text = "$(warning) ol check";
        status.tooltip = `Compiler unavailable: ${s.message}`;
    }
    status.show();
  };
  context.subscriptions.push(vscode.window.onDidChangeActiveTextEditor(showStatus));

  await client.start();
  client.onNotification("outcomeLang/compilerStatus", (p: { uri: string; state: string; message?: string }) => {
    // A run finishing replaces "running"; keep the last real result visible while a new run starts.
    if (p.state === "running" && statusByUri.has(p.uri) && statusByUri.get(p.uri)!.state !== "running") {
      statusByUri.set(p.uri, { ...statusByUri.get(p.uri)!, state: "running" });
    } else statusByUri.set(p.uri, p);
    showStatus();
  });

  context.subscriptions.push(
    vscode.commands.registerCommand("outcomeLang.checkFile", async () => {
      const ed = vscode.window.activeTextEditor;
      if (!ed || ed.document.languageId !== "outcome-lang") return;
      const r = (await client!.sendRequest("workspace/executeCommand", {
        command: "outcomeLang.server.checkNow",
        arguments: [ed.document.uri.toString()],
      })) as { kind: string; summary?: string; message?: string } | null;
      if (!r) return;
      if (r.kind === "ok") vscode.window.showInformationMessage(r.summary!);
      else if (r.kind === "error") vscode.window.showErrorMessage(`ol check: ${r.message!.split("\n")[0]}`);
      else vscode.window.showWarningMessage(`ol check unavailable: ${r.message}`);
    }),
    vscode.commands.registerCommand("outcomeLang.runFile", async () => {
      const ed = vscode.window.activeTextEditor;
      if (!ed || ed.document.languageId !== "outcome-lang" || ed.document.isUntitled) return;
      await ed.document.save();
      const file = ed.document.uri.fsPath;
      const port = await vscode.window.showInputBox({ prompt: "Port to serve on", value: "8080", validateInput: (v) => (/^\d+$/.test(v) ? null : "a port number") });
      if (!port) return;
      const native = findNativeOl();
      if (native) {
        const dir = path.dirname(file);
        const base = path.basename(file);
        const db = base.replace(/\.ol$/, ".sqlite");
        const term = vscode.window.createTerminal({ name: `ol run ${base}`, cwd: dir });
        term.show();
        term.sendText(`ol run "${base}" --port ${port} --db "${db}"`);
        return;
      }
      const root = vscode.workspace.getConfiguration("outcomeLang").get<string>("compiler.root") || findRoot(file);
      if (!root) {
        vscode.window.showErrorMessage("Install `ol` on PATH or open a file inside an outcome-lang checkout (with ol.sh).");
        return;
      }
      const rel = path.relative(root, file).split(path.sep).join("/");
      const db = rel.replace(/\.ol$/, ".sqlite");
      const term = vscode.window.createTerminal({
        name: `ol run ${path.basename(file)}`,
        cwd: root,
        env: { OL_DOCKER_FLAGS: `-p ${port}:${port}` },
        shellPath: process.platform === "win32" ? findGitBash() : undefined,
      });
      term.show();
      term.sendText(`bash ol.sh run ${rel} --port ${port} --db ${db}`);
    }),
  );
}

/** ol.sh is a bash script: on Windows, run it from Git Bash when it is installed. */
function findGitBash(): string | undefined {
  for (const p of ["C:\\Program Files\\Git\\bin\\bash.exe", "C:\\Program Files (x86)\\Git\\bin\\bash.exe"])
    if (existsSync(p)) return p;
  return undefined;
}

export async function deactivate(): Promise<void> {
  await client?.stop();
}
