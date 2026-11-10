"""Diagnostic compiler experiment, applied only to an exported scratch tree.

Caches each fold body's pure compilation by accumulator type, within that
fold's fixed lexical/compiler environment. This avoids recompiling the same
nested body during accumulator inference and final code emission.
Not a proved compiler change, and not applied to the repository's core.
"""
from pathlib import Path
import sys
import re

path = Path(sys.argv[1]).resolve()
root = Path(__file__).resolve().parents[3] / "scratch" / "cadence-wasm-bench"
if not path.is_relative_to(root.resolve()):
    raise SystemExit("Refusing to patch outside the isolated Wasm experiment")
text = path.read_text(encoding="utf-8")
needle = "let body0 = fun ta ->"
if text.count(needle) != 4:
    raise SystemExit("Expected four unchanged fold body compilation sites")
# The cache is allocated once per closure; inputs and results are immutable.
pattern = re.compile(r"^([ \t]*)let body0 = fun ta ->\n(.*?)^\1in$", re.M | re.S)
text, count = pattern.subn(lambda m: m[1] + "let body0 = cadence_memo (fun ta ->\n"
                         + m[2].rstrip() + ")\n" + m[1] + "in", text)
if count != 4:
    raise SystemExit("Could not identify all four complete fold body closures")
helper = """let cadence_memo f =
  let cache = ref [] in
  fun x -> match List.assoc_opt x !cache with
  | Some y -> y
  | None -> let y = f x in cache := (x, y) :: !cache; y

"""
text = text.replace("let rec cexp0 l0 db0 gs rs e c =", helper + "let rec cexp0 l0 db0 gs rs e c =", 1)
path.write_text(text, encoding="utf-8", newline="\n")
print("Applied four scratch-only fold compilation caches")
