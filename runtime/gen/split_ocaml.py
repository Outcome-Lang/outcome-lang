#!/usr/bin/env python3
"""Split girprint's top-level helpers into typed OCaml compilation units.

Usage: split_ocaml.py INPUT.ml OUTPUT_PREFIX PARTS
INPUT must be generated with --slots, including its type-checking .mli.
Only whole helper definitions move. They are printed on individual lines,
in dependency order; the entry points and registrations stay in the main
module. Every module opens just the preceding modules it actually reads.
"""
from pathlib import Path
import re
import sys

source, prefix, count = Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3])
if not 1 <= count <= 100:
    raise ValueError("expected 1..100 parts")
definition = re.compile(r"^let(?:\[@[^]]*\])*\s+((?:typed_|expression_|definition_)\w+)\s")
identifier = re.compile(r"\b(?:typed_|expression_|definition_)\w+\b")
helpers, main = [], []
for line in source.read_text(encoding="utf-8").splitlines(keepends=True):
    match = definition.match(line)
    (helpers if match else main).append((match[1], line) if match else line)
if not helpers:
    raise ValueError("no generated helpers found")
width = (len(helpers) + count - 1) // count
modules = [prefix.name[0].upper() + prefix.name[1:] + f"_part{i:02d}" for i in range(count)]
owners = {name: i // width for i, (name, _) in enumerate(helpers)}
if len(owners) != len(helpers):
    raise ValueError("duplicate generated helper")
for part in range(count):
    group = helpers[part * width:(part + 1) * width]
    code = "".join(line for _, line in group)
    dependencies = {owners[name] for name in identifier.findall(re.sub(r'"(?:\\.|[^"\\])*"', '""', code)) if name in owners} - {part}
    if any(i >= part for i in dependencies):
        raise ValueError("forward helper dependency")
    opens = "".join(f"open {modules[i]}\n" for i in sorted(dependencies))
    prefix.with_name(prefix.name + f"_part{part:02d}.ml").write_text(
        '[@@@warning "-a"]\n' + opens + code, encoding="utf-8")
prefix.with_suffix(".ml").write_text(
    '[@@@warning "-a"]\n' + "".join(f"open {m}\n" for m in modules) + "".join(main), encoding="utf-8")

# The interface contains the fully typed entry-point witness.
prefix.with_suffix(".mli").write_bytes(source.with_suffix(".mli").read_bytes())
