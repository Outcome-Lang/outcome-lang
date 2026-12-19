#!/usr/bin/env python3
"""Enforce zero axioms, zero Admitted, and Closed-under-the-global-context across all
Rocq assumption audit files (extraction/*Assumptions.v) and source theories.

Usage:
  python3 scripts/check-assumptions.py --static-only   # fast source scan (no Rocq needed)
  python3 scripts/check-assumptions.py                 # static scan + run rocq compile on all *Assumptions.v
"""

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

# Forbidden axiom/proof-hole keywords at statement start (outside comments/strings).
FORBIDDEN_RE = re.compile(
    r"^\s*(Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Give_up|admit|give_up)\b",
    re.M,
)
KERNEL_BYPASS_RE = re.compile(
    r"\bUnset\s+(?:Guard|Positivity|Universe)\s+Checking\b|\bSet\s+Type\s+in\s+Type\b"
)
CLASSICAL_IMPORT_RE = re.compile(
    r"\bRequire\b[^\.\n]*\b(Classical|ClassicalChoice|FunctionalExtensionality|ProofIrrelevance|Eqdep|Choice)\b"
)


def strip_comments(text: str) -> str:
    out = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        if text[i : i + 2] == "(*":
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text[i : i + 2] == "*)":
            depth -= 1
            out.append("  ")
            i += 2
        else:
            if depth:
                out.append("\n" if text[i] == "\n" else " ")
            else:
                out.append(text[i])
            i += 1
    return "".join(out)


def static_scan() -> list[str]:
    errors = []
    project = (ROOT / "_CoqProject").read_text(encoding="utf-8").splitlines()
    vfiles = [line.strip() for line in project if line.strip().endswith(".v")]
    for rel in vfiles:
        path = ROOT / rel
        if not path.is_file():
            errors.append(f"missing .v file from _CoqProject: {rel}")
            continue
        clean = strip_comments(path.read_text(encoding="utf-8"))
        for m in FORBIDDEN_RE.finditer(clean):
            line_no = clean[: m.start()].count("\n") + 1
            errors.append(f"{rel}:{line_no}: forbidden proof-hole/axiom keyword '{m.group(1)}'")
        for m in KERNEL_BYPASS_RE.finditer(clean):
            line_no = clean[: m.start()].count("\n") + 1
            errors.append(f"{rel}:{line_no}: forbidden kernel bypass '{m.group(0)}'")
        for m in CLASSICAL_IMPORT_RE.finditer(clean):
            line_no = clean[: m.start()].count("\n") + 1
            errors.append(f"{rel}:{line_no}: forbidden classical/extensionality import '{m.group(1)}'")
    print(f"Static proof hygiene scan: {len(vfiles)} Rocq files checked, {len(errors)} violations.")
    return errors


def audit_assumptions() -> list[str]:
    errors = []
    audit_files = sorted((ROOT / "extraction").glob("*Assumptions.v"))
    if not audit_files:
        return ["no extraction/*Assumptions.v files found"]
    total_theorems = 0
    for path in audit_files:
        rel = path.relative_to(ROOT).as_posix()
        clean = strip_comments(path.read_text(encoding="utf-8"))
        expected = len(re.findall(r"^\s*Print\s+Assumptions\b", clean, re.M))
        if expected == 0:
            errors.append(f"{rel}: contains no Print Assumptions commands")
            continue
        proc = subprocess.run(
            [
                "rocq",
                "compile",
                "-Q", "theories", "OC",
                "-Q", "tests/rocq", "OC.Examples",
                "-Q", "extraction", "OC.Extraction",
                rel,
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        output = (proc.stdout or "") + "\n" + (proc.stderr or "")
        if proc.returncode != 0:
            errors.append(f"{rel}: rocq compile failed:\n{output.strip()}")
            continue
        closed = len(re.findall(r"^Closed under the global context$", output, re.M))
        axioms = re.findall(r"^Axioms:\s*$", output, re.M)
        if closed != expected or axioms:
            errors.append(
                f"{rel}: expected {expected} closed theorems, got {closed} closed"
                + (" (Axioms section detected!)" if axioms else "")
                + f"\n{output.strip()}"
            )
        else:
            print(f"Assumption audit OK: {rel} ({closed}/{expected} theorems closed under the global context)")
            total_theorems += closed
    if not errors:
        print(f"All {total_theorems} audited theorems across {len(audit_files)} files are Closed under the global context.")
    return errors


def main() -> int:
    static_only = "--static-only" in sys.argv[1:]
    errors = static_scan()
    if not static_only:
        errors.extend(audit_assumptions())
    for e in errors:
        print(f"FAIL: {e}", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    raise SystemExit(main())
