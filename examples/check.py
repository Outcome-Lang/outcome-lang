#!/usr/bin/env python3
"""Check every OL example without starting hosts or contacting external services."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"

# Clients need their server's shared-state properties and protocol. Modules
# need their caller. List them explicitly so new sources cannot evade checking.
CATALOG = json.loads((EXAMPLES / "catalog.json").read_text(encoding="utf-8"))
ENTRIES = {entry["path"]: entry.get("companions", []) for entry in CATALOG}
SANDBOX = tuple(entry["path"] for entry in CATALOG if entry.get("sandbox"))


def inventory():
    """Check the catalog even on machines without the compiler toolchain."""
    covered = set(ENTRIES) | {path for companions in ENTRIES.values() for path in companions}
    ignored_dirs = {"dist", "preview", ".ol-cache", "__pycache__"}
    sources = {
        path.relative_to(EXAMPLES).as_posix()
        for path in EXAMPLES.rglob("*.ol")
        if path.name != "runtime_config.ol"
        and not ignored_dirs.intersection(path.relative_to(EXAMPLES).parts)
    }
    if len(ENTRIES) != len(CATALOG):
        raise ValueError("duplicate entry points in catalog.json")
    if sources != covered:
        raise ValueError(f"update catalog.json: uncovered={sorted(sources - covered)}, missing={sorted(covered - sources)}")
    for entry in CATALOG:
        if not entry.get("features") or not entry.get("host"):
            raise ValueError(f"catalog entry needs features and host: {entry['path']}")
    return covered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ol", type=Path, default=ROOT / "runtime/_build/default/bin/ol.exe")
    parser.add_argument("--fresh", action="store_true", help="reprove without cached proofs")
    parser.add_argument("--list", action="store_true", help="validate and print the catalog without compiling")
    parser.add_argument("--timeout", type=int, default=180, help="seconds per compiler invocation")
    args = parser.parse_args()
    try:
        covered = inventory()
    except ValueError as error:
        parser.error(str(error))
    if args.list:
        for entry in CATALOG:
            print(f"{entry['path']} [{entry['host']}]: {', '.join(entry['features'])}")
        print(f"{len(covered)} OL sources; {len(ENTRIES)} entry points.")
        return 0
    compiler = args.ol.resolve()
    if not compiler.is_file():
        parser.error(f"compiler not found: {compiler}; build with bash ol.sh check examples/todo/todo.ol first")

    failures = []
    env = dict(os.environ, OL_STD=str(ROOT / "std"))

    def check(label, source, extra=()):
        command = [str(compiler), "check", str(source), "--strict", *extra]
        if args.fresh:
            command.append("--fresh")
        try:
            result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True,
                                    encoding="utf-8", errors="replace", timeout=args.timeout)
        except subprocess.TimeoutExpired:
            failures.append(label)
            print(f"FAIL {label}: exceeded {args.timeout}s", flush=True)
            return
        log = result.stdout + result.stderr
        if result.returncode:
            failures.append(label)
            print(f"FAIL {label}\n{log}", flush=True)
        else:
            warnings = [line.strip() for line in log.splitlines() if "warning:" in line.lower()]
            noun = "warning" if len(warnings) == 1 else "warnings"
            suffix = f" ({len(warnings)} compiler {noun})" if warnings else ""
            print(f"PASS {label}{suffix}", flush=True)
            for warning in warnings:
                print(f"  {warning}", flush=True)

    with tempfile.TemporaryDirectory(prefix="ol-example-check-") as temporary:
        desktop = Path(temporary) / "spotify"
        desktop.mkdir()
        # Never require or overwrite a developer's generated runtime_config.ol.
        # This configuration is only compiled; its external command is not run.
        for name in ("spoltify.ol", "protocol.ol", "shell.html", "transport.js", "assets/spoltify.png"):
            destination = desktop / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(EXAMPLES / "spotify" / name, destination)
        (desktop / "runtime_config.ol").write_text('fn adapter_command() = "python3 bridge.py".\n', encoding="utf-8")
        for entry, companions in ENTRIES.items():
            label = entry + (" + " + ", ".join(companions) if companions else "")
            source = desktop / "spoltify.ol" if entry == "spotify/spoltify.ol" else EXAMPLES / entry
            check(label, source)
        for entry in SANDBOX:
            check(entry + " [sandbox]", EXAMPLES / entry, ("--sandbox",))

    print(f"{len(covered)} OL sources covered; {len(failures)} failed checks.", flush=True)
    return bool(failures)


if __name__ == "__main__":
    raise SystemExit(main())
