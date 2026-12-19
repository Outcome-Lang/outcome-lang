"""Refresh Rocq compiler equations; their equivalence is checked by Rocq.

This is an untrusted source convenience, not an extraction override. A changed
definition must still pass the checked equivalence and refinement proofs.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def definition(path, name):
    text = (ROOT / path).read_text(encoding="utf-8")
    # Remove nested comments while preserving offsets.
    clean, depth, i = list(text), 0, 0
    while i < len(text):
        if text[i:i+2] == "(*":
            depth += 1
            clean[i:i+2] = "  "
            i += 2
        elif depth and text[i:i+2] == "*)":
            depth -= 1
            clean[i:i+2] = "  "
            i += 2
        else:
            if depth:
                clean[i] = "\n" if text[i] == "\n" else " "
            i += 1
    clean = "".join(clean)
    start = re.search(r"^(Definition|Fixpoint) " + name + r"\b", clean, re.M).start()
    end = re.search(r"\.(?=\s|$)", clean[start:]).end() + start
    return clean[start:end]


expr = ["cg_expr", "cg_ce", "cg_plan", "cg_rule"]
rules = ["cg_merge", "cg_head", "cg_heads", "sn_news", "cg_rec", "cg_stratum", "cg_strata", "cg_next", "gen",
         "cgh_next", "genh", "genh_checked"]
wasm = ["cexp", "cdefs", "ctick", "compile_tick", "cstep", "cload", "cdump", "compile_carried"]
out = ["""(** Mechanically copied defining equations. The generator is untrusted;
    CompilerEquationsProof proves refinement and agreement with the originals. *)
From Stdlib Require Import List String Bool ZArith NArith.
From OC Require Import Types Expr Rules Safety Plan Gir GirFacts GirGen WasmSub GirWasm.
Import ListNotations.
Local Notation length := List.length.
Local Notation seq := List.seq.
Local Notation cexp := Plan.cexp.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Local Notation "'do' x <- a ; b" := (GirGen.obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).
Definition expr_oracle := nat -> (nat -> nat) -> ctree -> option ge.
Definition rule_oracle := cctx -> rule -> option ge.
Definition wasm_oracle := list (gty * nat) -> list (gty * nat) -> ge -> GirWasm.cst ->
  option (gty * list instr * GirWasm.cst).
"""]
for group, oracle in [(expr, "expr_oracle"), (rules, "rule_oracle"), (wasm, "wasm_oracle")]:
    if group == wasm:
        out.append('''Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).
Local Open Scope N_scope.
''')
    for name in group:
        text = definition("theories/GirWasm.v" if group == wasm else "theories/GirGen.v", name)
        body_at = text.index(":=")
        header, body = text[:body_at], text[body_at:]
        helpers = []
        if name == "cexp":
            for helper, arg in [("cexps", "es"), ("chain", "e")]:
                begin = body.index("let " + helper + " := fix " + helper)
                finish = body.index("end in", begin) + len("end in")
                local = body[begin:finish]
                local = local.replace("let " + helper + " := fix " + helper,
                    "Fixpoint cert_" + helper, 1)
                local = local[:-len("end in")] + "end."
                local = re.sub(r"\bcexp\b", "call", local)
                local = re.sub(r"\b" + helper + r"\b", "cert_" + helper, local)
                helpers.append(local)
                body = body[:begin] + "let " + helper + " := cert_" + helper + " call Gs Rs in" + body[finish:]
            out.append("Section CertLocal.\nVariable call : wasm_oracle.\nVariables Gs Rs : list (gty * nat).")
            out.extend(helpers)
            out.append("End CertLocal.")
        if name in ["cg_expr", "cexp"]:
            header = header.replace("Fixpoint", "Definition").replace(" {struct e}", "")
        params = "(call : " + oracle + ") "
        if group == wasm and name not in ("compile_tick", "compile_carried"):
            params = "(L : prim_lib) (db : N) " + params
        header = re.sub(r"\b" + name + r"\b", "cert_" + name + " " + params, header, count=1)
        if group == expr:
            replacements = {n: ("call" if n == "cg_expr" else "(cert_" + n + " call)") for n in expr}
        elif group == rules:
            replacements = {n: "(cert_" + n + " call)" for n in rules}
            replacements["cg_rule"] = "call"
        else:
            replacements = {"cexp": "call", "cdefs": "(cert_cdefs L db call)",
                            "ctick": "cert_ctick", "cstep": "cert_cstep", "cload": "cert_cload", "cdump": "cert_cdump",
                            "cconst": "(cconst db)", "cprim": "(cprim L)"}
            if name == "compile_tick":
                body = body.replace("ctick L db", "ctick L db call")
            elif name == "compile_carried":
                body = body.replace("cstep L db", "cstep L db call")
                body = body.replace("cload L db", "cload L db call")
                body = body.replace("cdump L db", "cdump L db call")
        body = re.sub(r"\b(" + "|".join(replacements) + r")\b", lambda m: replacements[m[0]], body)
        out.append(header + body + "\n")
generated = "\n".join(line.rstrip() for line in "\n".join(out).splitlines()) + "\n"
target = ROOT / "theories/CompilerEquations.v"
if sys.argv[1:] == ["--check"]:
    if target.read_text(encoding="utf-8") != generated:
        raise SystemExit("Compiler equations are stale; run python scripts/compiler-equations.py and recheck the Rocq proofs.")
elif sys.argv[1:]:
    raise SystemExit("usage: compiler-equations.py [--check]")
else:
    target.write_text(generated, encoding="utf-8")
