"""`ol check --fix` and `--fix --stopgap` on real files: the fix lands in the
file and the program then compiles, with the property proved.

usage: python3 fix_cli.py OL_EXE"""

import subprocess
import sys
import tempfile
from pathlib import Path

OL = sys.argv[1]

SRC = """input ev(rid: int, a: int, b: int)
view v(rid: int, n: int)
v(rid, a * 3 + b) :- ev(rid, a, b), a > 500, b > 2000, a + b == 3337.
always v(_, n) => n < 4000.
"""


def fail(msg):
    print("fix cli: " + msg)
    sys.exit(1)


def check(path, *args):
    return subprocess.run([OL, "check", str(path), *args], capture_output=True, text=True, timeout=300)


with tempfile.TemporaryDirectory() as d:
    # without --fix: an error, and the file as it was
    f = Path(d) / "plain.ol"
    f.write_text(SRC)
    r = check(f)
    if r.returncode == 0 or "cannot prove this property" not in r.stderr:
        fail("the property must fail without a fix:\n" + r.stdout + r.stderr)
    if "Stopgap" in r.stderr:
        fail("a stopgap without --stopgap:\n" + r.stderr)
    if f.read_text() != SRC:
        fail("check changed the file without --fix")

    # --fix: the rule gets the condition, and the program compiles
    f = Path(d) / "rule.ol"
    f.write_text(SRC)
    r = check(f, "--fix")
    text = f.read_text()
    if r.returncode != 0 or "fixed: added" not in r.stdout or "< 4000." not in text.splitlines()[2]:
        fail("--fix did not fix the rule:\n" + r.stdout + r.stderr + "\n" + text)
    if "checked" in text:
        fail("--fix without --stopgap added an input contract:\n" + text)

    # --fix --stopgap: an input contract, no rule changed, and the property proved
    f = Path(d) / "stopgap.ol"
    f.write_text(SRC)
    r = check(f, "--fix", "--stopgap")
    text = f.read_text()
    lines = text.splitlines()
    if r.returncode != 0 or not any(l.startswith("checked ev(a, b) => ") for l in lines):
        fail("--fix --stopgap did not add an input contract:\n" + r.stdout + r.stderr + "\n" + text)
    if [l for l in lines if not l.startswith("checked ")] != SRC.splitlines():
        fail("--fix --stopgap changed more than it added:\n" + text)
    if "proved for every run" not in r.stdout or "always v(_, n) => n < 4000." not in r.stdout:
        fail("the property is not proved with the stopgap:\n" + r.stdout)

print("fix cli: --fix fixes the rule; --fix --stopgap adds a proved input contract and changes no rule")
