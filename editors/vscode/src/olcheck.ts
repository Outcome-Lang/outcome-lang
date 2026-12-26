// Runs the real compiler (`ol check`) on a buffer: the authoritative check,
// including the verified checker and property proofs.
//
// Prefers a native `ol` binary on PATH; otherwise falls back to the runtime's
// own build inside the ol-dev Docker image, the same way ol.sh does.

import { spawn } from "child_process";
import { existsSync, readFileSync, unlinkSync, writeFileSync } from "fs";
import * as os from "os";
import * as path from "path";

export interface CompilerSettings {
  /** Command and arguments; the program text arrives on stdin. Empty: auto-detect native `ol` or Docker. */
  command: string[];
  /** The outcome-lang checkout (holding ol.sh). Empty: found from the file's directory. */
  root: string;
  timeoutMs: number;
}

export type CompilerResult =
  | { kind: "ok"; summary: string }
  /**
   * [line] and [col] are 1-based; [col] counts UTF-8 bytes, as the compiler does.
   * [other] names the file the error is in when it is not the buffer (the client
   * program a server serves), relative to the buffer's directory.
   */
  | { kind: "error"; line: number; col: number; message: string; other?: string }
  | { kind: "unavailable"; message: string };

const DOCKER_IMAGE = "ol-dev:par";
/** An image's name, which docker cannot take for an option. */
const imageName = (s: string) => (/^[A-Za-z0-9][\w./:@-]*$/.test(s) ? s : DOCKER_IMAGE);

/** The image the checkout's ol.sh runs in (ol-dev:1, or ol-dev:par for parallel ticks). */
export function imageOf(root: string): string {
  try {
    const src = readFileSync(path.join(root, "ol.sh"), "utf8");
    const assign = /^\s*image=["']?\$\{OL_IMAGE:-([^}"']+)\}["']?/m.exec(src);
    if (assign?.[1]) return imageName(assign[1].trim());
    const fallback = /(?:^|\s)(ol-dev:[\w.-]+)/m.exec(src.replace(/^#.*$/gm, ""));
    return fallback?.[1] ?? DOCKER_IMAGE;
  } catch {
    return DOCKER_IMAGE;
  }
}

/**
 * The program [name] on PATH, as an absolute path. Given only the name,
 * Windows would look in the working directory first: the workspace's, where
 * anything may lie. (On Windows only an .exe: a .cmd is run by a shell.)
 */
export function onPath(name: string): string | undefined {
  const file = process.platform === "win32" && !/\.exe$/i.test(name) ? name + ".exe" : name;
  for (const dir of (process.env.PATH ?? "").split(path.delimiter)) {
    if (!path.isAbsolute(dir)) continue;
    const full = path.join(dir, file);
    if (existsSync(full)) return full;
  }
  return undefined;
}

/** Find a native `ol` binary (OL_BIN env var or on PATH, preferred over Docker). */
export function findNativeOl(): string | undefined {
  const explicit = process.env.OL_BIN;
  if (explicit && existsSync(explicit)) return path.resolve(explicit);
  return onPath("ol");
}

const BINARY = "runtime/_build/default/bin/ol.exe";
/** Where the default command puts the buffer. */
const WORKDIR = "/tmp/w/";

/** The nearest directory above [file] that holds ol.sh and the runtime. */
export function findRoot(file: string): string | undefined {
  let dir = path.dirname(file);
  for (;;) {
    if (existsSync(path.join(dir, "ol.sh")) && existsSync(path.join(dir, "runtime", "dune-project"))) return dir;
    const up = path.dirname(dir);
    if (up === dir) return undefined;
    dir = up;
  }
}

/**
 * The Docker fallback command, and the path the compiler sees the buffer at.
 * The buffer is checked at the file's place in the checkout, so the files it
 * names (serve client "x.ol") are found: a scratch copy of the checkout is
 * made of links, real directories only along the file's path, and the buffer
 * takes the file's place in it.
 */
export function defaultCommand(root: string, file?: string): { cmd: string[]; checked: string } {
  const rel = file ? path.relative(root, file).split(path.sep).join("/") : "";
  const inside = rel !== "" && !rel.startsWith("../") && !path.isAbsolute(rel);
  const dir = inside ? path.posix.dirname(rel) : ".";
  const base = inside ? path.posix.basename(rel) : "in.ol";
  // $1: the file's directory in the checkout ("." for the top), $2: its name.
  const script = `
    set -e
    src=/work; w=${WORKDIR.replace(/\/$/, "")}; mkdir -p "$w"
    IFS=/ read -ra parts <<< "$1"
    for p in "\${parts[@]}" ""; do
      [ "$p" = "." ] && continue
      for f in "$src"/* "$src"/.[!.]*; do
        n=\${f##*/}
        if [ -e "$f" ] && [ "$n" != "$p" ]; then ln -s "$f" "$w/$n"; fi
      done
      [ -z "$p" ] && break
      src="$src/$p"; w="$w/$p"; mkdir -p "$w"
    done
    rm -f "$w/$2"
    cat > "$w/$2"
    exec /work/${BINARY} check "$w/$2"`;
  // (--mount reads its value as CSV: a folder's name may have a comma)
  const source = `source=${root}`;
  return {
    cmd: [
      "docker", "run", "--rm", "-i",
      "--mount", `type=bind,${/[",]/.test(source) ? `"${source.replace(/"/g, '""')}"` : source},target=/work,readonly`,
      "-w", "/work", imageOf(root),
      "bash", "-c", script, "ol-check", dir, base,
    ],
    checked: path.posix.join(WORKDIR, dir, base),
  };
}

export function runCompiler(text: string, file: string | undefined, s: CompilerSettings): Promise<CompilerResult> {
  const root = s.root || (file ? findRoot(file) : undefined);
  let cmd = s.command;
  let checked: string | undefined;
  let tempFile: string | undefined;
  let useStdin = true;
  // the unsaved text is a new file, and the user's alone
  const fresh = { encoding: "utf8", flag: "wx", mode: 0o600 } as const;
  if (cmd.length === 0) {
    const native = findNativeOl();
    if (native) {
      useStdin = false;
      const onDisk = file && existsSync(file) ? (() => { try { return readFileSync(file, "utf8"); } catch { return undefined; } })() : undefined;
      if (file && onDisk === text) {
        checked = file;
        cmd = [native, "check", file];
      } else {
        const dir = file ? path.dirname(file) : os.tmpdir();
        const base = `.ol-lsp-check-${process.pid}-${Date.now()}-${Math.random().toString(16).slice(2)}.ol`;
        tempFile = path.join(dir, base);
        try {
          writeFileSync(tempFile, text, fresh);
        } catch {
          tempFile = path.join(os.tmpdir(), base);
          writeFileSync(tempFile, text, fresh);
        }
        checked = tempFile;
        cmd = [native, "check", tempFile];
      }
    } else if (!root) {
      return Promise.resolve({
        kind: "unavailable",
        message: "install `ol` on PATH, open an outcome-lang checkout (with ol.sh), or set outcomeLang.compiler.command",
      });
    } else if (!existsSync(path.join(root, BINARY))) {
      return Promise.resolve({
        kind: "unavailable",
        message: `the compiler is not built yet (${BINARY}); install \`ol\` on PATH or run \`bash ol.sh check <file>\` once`,
      });
    } else {
      ({ cmd, checked } = defaultCommand(root, file));
    }
  } else if (root) {
    cmd = cmd.map((a) => a.split("${root}").join(root));
  }
  const program = /[\\/]/.test(cmd[0]) ? cmd[0] : onPath(cmd[0]);
  if (!program) return Promise.resolve({ kind: "unavailable", message: `could not start ${cmd[0]}: it is not on PATH` });
  return new Promise((resolve) => {
    let out = "";
    let err = "";
    let done = false;
    const cleanup = () => {
      if (tempFile) {
        try { unlinkSync(tempFile); } catch {}
        tempFile = undefined;
      }
    };
    const finish = (r: CompilerResult) => {
      if (!done) {
        done = true;
        clearTimeout(timer);
        cleanup();
        resolve(r);
      }
    };
    const child = spawn(program, cmd.slice(1), { cwd: root ?? (file ? path.dirname(file) : undefined), windowsHide: true });
    const timer = setTimeout(() => {
      child.kill();
      finish({ kind: "unavailable", message: `the compiler took longer than ${s.timeoutMs} ms` });
    }, s.timeoutMs);
    child.stdout.on("data", (d) => (out += d));
    child.stderr.on("data", (d) => (err += d));
    child.on("error", (e) => finish({ kind: "unavailable", message: `could not start ${cmd[0]}: ${e.message}` }));
    child.on("close", (code) => finish(interpret(code, out, err, checked)));
    child.stdin.on("error", () => {});
    if (useStdin) child.stdin.end(text);
    else child.stdin.end();
  });
}

/**
 * Reads `ol check` output: "ok: ..." or "FILE:LINE:COL: message" (the message
 * may span lines). [checked] is the path the compiler saw the buffer at, if
 * known: an error in another file is marked [other].
 */
export function interpret(code: number | null, out: string, err: string, checked?: string): CompilerResult {
  // "ok: ..." may follow warnings (a division the prover could not clear, a slow proof)
  if (code === 0 && /^ok:/m.test(out)) return { kind: "ok", summary: out.trim() };
  const m = /^([^\n]*?):(\d+):(\d+): ([\s\S]*)$/.exec(err.replace(/\r\n/g, "\n"));
  if (code === 1 && m) {
    const r: CompilerResult = { kind: "error", line: Number(m[2]), col: Number(m[3]), message: m[4].trimEnd() };
    const norm = (p: string) => p.replace(/\\/g, "/");
    if (checked && norm(m[1]) !== norm(checked)) r.other = path.posix.relative(path.posix.dirname(norm(checked)), norm(m[1]));
    // other places in the program ("the other is at FILE:1:1"): not by the name of the copy that was checked
    if (checked) r.message = r.message.split(`${checked}:`).join(r.other ? "this file:" : "");
    return r;
  }
  const detail = (err || out).trim().split("\n").slice(-5).join("\n");
  return { kind: "unavailable", message: `the compiler failed (exit ${code})${detail ? `: ${detail}` : ""}` };
}

/** Converts the compiler's byte column to an offset into [text]. */
export function offsetOf(text: string, line: number, byteCol: number): number {
  let start = 0;
  for (let l = 1; l < line; l++) {
    const nl = text.indexOf("\n", start);
    if (nl < 0) return text.length;
    start = nl + 1;
  }
  let bytes = 0;
  let i = start;
  while (i < text.length && bytes < byteCol - 1 && text[i] !== "\n") {
    const cp = text.codePointAt(i)!;
    bytes += cp < 0x80 ? 1 : cp < 0x800 ? 2 : cp < 0x10000 ? 3 : 4;
    i += cp > 0xffff ? 2 : 1;
  }
  return i;
}
