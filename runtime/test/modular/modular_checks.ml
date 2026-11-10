module C = Oc_core

let fail fmt = Printf.ksprintf failwith fmt
let has s sub =
  let rec go i = i + String.length sub <= String.length s &&
    (String.sub s i (String.length sub) = sub || go (i + 1)) in
  go 0

let check name source =
  try Elab.compile ~browser:true ~file:(name ^ ".ol") source
  with Ast.Error (_, msg) -> fail "%s: %s" name msg

let reject name source =
  match Elab.compile ~browser:true ~file:(name ^ ".ol") source with
  | _ -> fail "%s: accepted a false or unsupported invariant" name
  | exception Ast.Error (_, msg) ->
      if not (has msg "always") then fail "%s: failed for the wrong reason: %s" name msg;
      msg

let program guard expression property = Printf.sprintf
  {|input ev(rid: int, n: int, k: int)
output result(rid: int, r: int)
result(rid, %s) :- ev(rid, n, k), %s.
always result(rid, r) => %s.
|} expression guard property

let () =
  Elab.proof_secs := 0.;
  let ch = open_in "even_counter.ol" in
  let source = really_input_string ch (in_channel_length ch) in close_in ch;
  let p = check "exact-even-counter" source in
  if p.Elab.keys <> [] then fail "counter key was not proved";
  List.iter (fun (name, guard, expression, property) ->
    ignore (check name (program guard expression property)))
    [ "add", "n % 2 == 0", "n + 2", "r % 2 == 0";
      "subtract", "n % 2 == 0", "n - 2", "r % 2 == 0";
      "multiply", "n % 2 == 0", "n * 2", "r % 2 == 0";
      "negate", "n % 5 == 2", "-n", "r % 5 == 3";
      "nonzero-residue", "n % 5 == 2", "n + 5", "r % 5 == 2";
      "negative-divisor", "n % -5 == -2", "n - 5", "r % -5 == -2";
      "constant-modulus-expression", "n % (2 + 3) == (1 + 1)", "n + 5", "r % 5 == 2";
      "nested", "n % 7 == 3", "(n + 7) * (n - 7)", "r % 7 == 2";
      "two-residues", "n % 5 == 2, k % 5 == 3", "n * k", "r % 5 == 1";
      "aliased-modulus", "k == 5, n % k == 2", "n + k", "r % 5 == 2";
      "bigint", "n % 2 == 0", "n + 1000000000 * 1000000000 * 100", "r % 2 == 0" ];
  List.iter (fun (name, guard, expression, property) ->
    ignore (reject name (program guard expression property)))
    [ "odd-step", "n % 2 == 0", "n + 1", "r % 2 == 0";
      "odd-subtract", "n % 2 == 0", "n - 1", "r % 2 == 0";
      "wrong-product", "n % 5 == 2", "n * 2", "r % 5 == 0";
      "unknown-input", "k == 0", "n", "r % 2 == 0";
      "zero-modulus", "n % 0 == 0", "n + 2", "r % 0 == 0";
      "wrong-negative-residue", "n % -5 == -2", "-n", "r % -5 == 2" ];
  let msg = reject "unsupported-division"
    (program "n % 2 == 0" "n / 2" "r % 2 == 0") in
  if has msg "most likely really happen: a bug" then fail "opaque arithmetic called a proven counterexample";
  print_endline "modular arithmetic: counter and residue operations prove; false invariants remain rejected"
