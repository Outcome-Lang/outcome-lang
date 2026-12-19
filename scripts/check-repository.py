#!/usr/bin/env python3
"""Check repository inventories and local documentation links without a toolchain."""

import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


def main():
    errors = []
    equations = subprocess.run([sys.executable, str(ROOT / "scripts/compiler-equations.py"), "--check"],
                               cwd=ROOT, capture_output=True, text=True)
    if equations.returncode:
        errors.append(equations.stderr.strip() or "compiler equation source check failed")
    # A bind-mounted worktree has an absolute .git pointer from the host, which
    # may be inaccessible inside Docker. Source archives also lack Git metadata.
    try:
        paths = subprocess.check_output(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
            cwd=ROOT, stderr=subprocess.PIPE
        ).decode("utf-8").split("\0")
    except (subprocess.CalledProcessError, FileNotFoundError):
        print("Git metadata unavailable; checking the source tree (tracked-artifact audit requires the host checkout).")
        paths = []
        excluded = {".git", ".claude", ".worktrees", "scratch", "node_modules", "__pycache__", "_opam",
                    ".ol-cache", ".src", ".build", ".refs", ".fix", ".smoke", "runs", "dist", "preview", "target"}
        for directory, dirs, names in os.walk(ROOT):
            dirs[:] = [d for d in dirs if d not in excluded and not d.startswith("_build")]
            for name in names:
                if not name.endswith((".vo", ".vok", ".vos", ".glob", ".pyc", ".sqlite", ".aux")):
                    paths.append((Path(directory) / name).relative_to(ROOT).as_posix())
    files = sorted({p for p in paths if p and (ROOT / p).is_file()})
    for name in files:
        if any(part in {"__pycache__", "node_modules", ".src", ".worktrees"} for part in Path(name).parts):
            errors.append(f"generated directory tracked: {name}")
        if name.startswith("bench/llm/runs/") or name.endswith((".pyc", ".sqlite", ".vo")):
            errors.append(f"generated artifact tracked: {name}")

    spec = importlib.util.spec_from_file_location("example_catalog", ROOT / "examples/check.py")
    catalog = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(catalog)
    try:
        covered = catalog.inventory()
    except ValueError as error:
        errors.append(str(error))
        covered = set()

    project = (ROOT / "_CoqProject").read_text(encoding="utf-8").splitlines()
    declared = [line.strip() for line in project if line.strip().endswith(".v")]
    actual = {name for name in files if name.endswith(".v") and name.split("/")[0] in {"theories", "extraction", "tests"}}
    if set(declared) != actual or len(set(declared)) != len(declared):
        errors.append(f"_CoqProject mismatch: missing={sorted(actual - set(declared))}, stale={sorted(set(declared) - actual)}, duplicates={len(declared) - len(set(declared))}")

    library = (ROOT / "docs/library.md").read_text(encoding="utf-8")
    for module in (ROOT / "std").glob("*.ol"):
        if f"../std/{module.name}" not in library:
            errors.append(f"standard module absent from docs/library.md: {module.name}")

    # Enforce canonical release version across VERSION, dune-project, version.ml, and VS Code extension.
    version_file = ROOT / "VERSION"
    if not version_file.is_file():
        errors.append("missing root VERSION file")
    else:
        version = version_file.read_text(encoding="utf-8").strip()
        dune_proj = (ROOT / "runtime/dune-project").read_text(encoding="utf-8")
        if f"(version {version})" not in dune_proj:
            errors.append(f"runtime/dune-project version does not match VERSION ({version})")
        ver_ml = (ROOT / "runtime/artifact/version.ml").read_text(encoding="utf-8")
        if f'let current = "{version}"' not in ver_ml:
            errors.append(f"runtime/artifact/version.ml does not match VERSION ({version})")
        vs_pkg = (ROOT / "editors/vscode/package.json").read_text(encoding="utf-8")
        if f'"version": "{version}"' not in vs_pkg:
            errors.append(f"editors/vscode/package.json version does not match VERSION ({version})")
    if not (ROOT / "LICENSE").is_file():
        errors.append("missing root LICENSE file")
    if not (ROOT / "README.md").is_file():
        errors.append("missing root README.md file")

    # Fast static proof-hygiene scan (zero Admitted / Axiom / kernel bypass).
    hygiene = subprocess.run([sys.executable, str(ROOT / "scripts/check-assumptions.py"), "--static-only"],
                             cwd=ROOT, capture_output=True, text=True)
    if hygiene.returncode:
        errors.append(hygiene.stderr.strip() or "static proof hygiene check failed")

    # Markdown destinations may contain spaces when enclosed in angle brackets.
    markdown_link = re.compile(r"!?\[[^\]\n]*\]\((<[^>]+>|[^)\n]+)\)")
    count = 0
    for name in files:
        if name.startswith("docs/archive/") or not name.endswith((".md", ".html")):
            continue
        source = ROOT / name
        content = source.read_text(encoding="utf-8")
        # Code samples contain notation that looks like links, but isn't prose.
        prose = re.sub(r"```[^\n]*\n.*?```", "", content, flags=re.S)
        if name.endswith(".html"):
            content = re.sub(r"(<script\b[^>]*>).*?</script>", r"\1</script>", content, flags=re.S)
        targets = [m.group(1).strip("<>") for m in markdown_link.finditer(prose)] if name.endswith(".md") else re.findall(r'(?:href|src)="([^"\n]+)"', content)
        for target in targets:
            parts = urlsplit(target)
            if parts.scheme or parts.netloc or not parts.path or parts.path.startswith("/"):
                continue
            path = (source.parent / unquote(parts.path)).resolve()
            # Runtime-generated playground bundles are checked by docs/test.mjs.
            if name.startswith("docs/") and "/play/olplay.bc." in path.as_posix():
                continue
            if not path.exists():
                errors.append(f"{name}: missing link target {target}")
            count += 1

    for error in errors:
        print(f"FAIL {error}", file=sys.stderr)
    if errors:
        return 1
    print(f"Repository: {len(covered)} example sources, {len(declared)} Rocq sources, "
          f"{len(list((ROOT / 'std').glob('*.ol')))} standard modules, {count} local links checked.")
    return 0


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    raise SystemExit(main())
