"""`ol check --fix`, `--fix --allow-narrowing`, `--fix --stopgap`, and rollback
when narrowing breaks an `answers` obligation.

usage: python3 fix_cli.py OL_EXE"""

import os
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

ANSWERS_SRC = """input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
answers request(rid) by response(rid).
always response(_, s, _, _) => s == 200.
response(rid, 200, "text/plain", "ok") :- request(rid, "GET", "/").
response(rid, 404, "text/plain", "no") :- request(rid, m, p), (m != "GET" || p != "/").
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

    # --fix WITHOUT --allow-narrowing: MUST refuse silent domain narrowing and leave file untouched
    f = Path(d) / "refuse.ol"
    f.write_text(SRC)
    r = check(f, "--fix")
    if r.returncode == 0 or "--allow-narrowing" not in r.stderr:
        fail("--fix must refuse silent narrowing without --allow-narrowing:\n" + r.stdout + r.stderr)
    if f.read_text() != SRC:
        fail("--fix modified the file even though --allow-narrowing was not passed")

    # --fix --allow-narrowing: the rule gets the condition, and the program compiles
    f = Path(d) / "rule.ol"
    f.write_text(SRC)
    r = check(f, "--fix", "--allow-narrowing")
    text = f.read_text()
    if r.returncode != 0 or "fixed: added" not in r.stdout or "< 4000." not in text.splitlines()[2]:
        fail("--fix --allow-narrowing did not fix the rule:\n" + r.stdout + r.stderr + "\n" + text)
    if "checked" in text:
        fail("--fix without --stopgap added an input contract:\n" + text)

    # the fixed text is written beside the file and renamed, so a stop halfway cannot
    # leave half a program: another name of the old file still has the old text
    if os.name == "posix":
        f = Path(d) / "whole.ol"
        f.write_text(SRC)
        f.chmod(0o640)
        os.link(f, Path(d) / "whole.before")
        link = Path(d) / "whole.link.ol"
        link.symlink_to(f)
        r = check(link, "--fix", "--allow-narrowing")
        if r.returncode != 0 or f.read_text() == SRC or not link.is_symlink() or f.stat().st_mode & 0o777 != 0o640:
            fail("--fix through a link:\n" + r.stdout + r.stderr)
        if (Path(d) / "whole.before").read_text() != SRC:
            fail("--fix wrote into the source in place")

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

    # --fix --allow-narrowing rolls back if narrowing breaks answers totality
    f = Path(d) / "answers_rollback.ol"
    f.write_text(ANSWERS_SRC)
    r = check(f, "--fix", "--allow-narrowing")
    if r.returncode == 0:
        fail("narrowing a required response must fail answers totality:\n" + r.stdout + r.stderr)
    if f.read_text() != ANSWERS_SRC:
        fail("--fix --allow-narrowing did not roll back file after breaking answers totality:\n" + f.read_text())

print("fix cli: --fix refuses silent narrowing; --allow-narrowing fixes (and rolls back on answers breakage); --stopgap adds input contract")
