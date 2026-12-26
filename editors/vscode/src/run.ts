// "Run as a web server": which process that is. (Not part of extension.ts, so
// the tests can load it without VS Code.)

import { existsSync } from "fs";
import * as path from "path";
import { findNativeOl, findRoot, onPath } from "./olcheck";

export interface RunPlan {
  command: string;
  args: string[];
  cwd: string;
  env?: Record<string, string>;
}

/**
 * The process that serves [file] on [port] of this machine: `ol`, or the
 * checkout's ol.sh (in Docker). It is started with these arguments as they
 * are, by no shell: a file may have any name.
 */
export function runPlan(
  file: string, port: string, rootSetting: string,
  native: string | undefined = findNativeOl(), bash: string | undefined = findBash(),
): RunPlan | { error: string } {
  if (native) {
    const db = file.replace(/\.ol$/, "") + ".sqlite";
    return { command: native, args: ["run", file, "--bind", "127.0.0.1", "--port", port, "--db", db], cwd: path.dirname(file) };
  }
  const root = rootSetting || findRoot(file);
  if (!root) return { error: "Install `ol` on PATH or open a file inside an outcome-lang checkout (with ol.sh)." };
  const rel = path.relative(root, file).split(path.sep).join("/");
  if (rel.startsWith("../") || path.isAbsolute(rel)) return { error: `${file} is not in the outcome-lang checkout ${root}` };
  if (!bash) return { error: "ol.sh needs bash: install Git for Windows, or `ol` on PATH." };
  // ./ so that no name is read as an option
  return {
    command: bash,
    args: ["ol.sh", "run", "./" + rel, "--port", port, "--db", "./" + rel.replace(/\.ol$/, "") + ".sqlite"],
    cwd: root,
    env: { OL_DOCKER_FLAGS: `-p 127.0.0.1:${port}:${port}` },
  };
}

/** ol.sh is a bash script: on Windows, Git's bash runs it when it is installed. */
function findBash(): string | undefined {
  if (process.platform === "win32")
    for (const p of ["C:\\Program Files\\Git\\bin\\bash.exe", "C:\\Program Files (x86)\\Git\\bin\\bash.exe"])
      if (existsSync(p)) return p;
  return onPath("bash");
}
