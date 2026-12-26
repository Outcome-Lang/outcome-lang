// VS Code client: starts the language server and adds a status bar item for
// the compiler, plus commands to check and run the current program.

import * as path from "path";
import * as vscode from "vscode";
import { LanguageClient, LanguageClientOptions, ServerOptions, TransportKind } from "vscode-languageclient/node";
import { runPlan } from "./run";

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
    // in a folder the user has not said to trust, only the built-in checks run
    initializationOptions: () => ({ trusted: vscode.workspace.isTrusted }),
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
  context.subscriptions.push(vscode.workspace.onDidGrantWorkspaceTrust(() => client!.sendNotification("outcomeLang/trusted")));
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
      if (!ed || ed.document.languageId !== "outcome-lang" || ed.document.isUntitled || !vscode.workspace.isTrusted) return;
      await ed.document.save();
      const file = ed.document.uri.fsPath;
      const port = await vscode.window.showInputBox({ prompt: "Port to serve on", value: "8080", validateInput: (v) => (/^\d+$/.test(v) ? null : "a port number") });
      if (!port) return;
      const plan = runPlan(file, port, vscode.workspace.getConfiguration("outcomeLang").get<string>("compiler.root") ?? "");
      if ("error" in plan) {
        vscode.window.showErrorMessage(plan.error);
        return;
      }
      // a task rather than a terminal's shell: the process gets its arguments as they are
      const name = `ol run ${path.basename(file)}`;
      const task = new vscode.Task(
        { type: "process" }, vscode.workspace.workspaceFolders ? vscode.TaskScope.Workspace : vscode.TaskScope.Global, name, "outcome-lang",
        new vscode.ProcessExecution(plan.command, plan.args, { cwd: plan.cwd, env: plan.env }));
      task.presentationOptions = { reveal: vscode.TaskRevealKind.Always, panel: vscode.TaskPanelKind.Dedicated };
      await vscode.tasks.executeTask(task);
    }),
  );
}

export async function deactivate(): Promise<void> {
  await client?.stop();
}
