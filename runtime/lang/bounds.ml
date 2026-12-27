(* Static cost bounds of rules, for messages and for ol check --bounds. The
   bounds, and whether a program has them, come from the verified analysis
   (theories/Bound.v: [prog_bounded], [rule_poly], proved by
   [rule_bound_sound] and [rule_poly_sound]); this file only finds which fold
   to name in a message and prints a bound's polynomial. *)

module C = Oc_core

(* the fold, in a rule with no bound, that the message names: the innermost
   one the analysis cannot bound on its own (its free variables as symbols) *)
type failure = { acc : string option }

let alone e =
  let xs = C.fvs [] e in
  let rec gs k = function [] -> [] | x :: r -> (x, C.SL (C.BV k)) :: gs (k + 1) r in
  C.ebound (List.length xs) (gs 0 xs) e

let rec culprit (e : C.expr) : string option =
  let sub =
    match e with
    | C.EVar _ | C.EConst _ | C.ENil _ -> []
    | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> [ a ]
    | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) | C.ELet (_, a, b) -> [ a; b ]
    | C.EIf (c, a, b) | C.ECase (c, _, a, _, b) -> [ c; a; b ]
    | C.EFold (l, i, _, _, b) -> [ l; i; b ]
  in
  match List.find_map culprit sub with
  | Some _ as r -> r
  | None -> ( match e with C.EFold (_, _, _, ac, _) when alone e = None -> Some ac | _ -> None)

(* The bound of [let y = x ++ x in ...] names x's bound twice, so a chain of them
   has a polynomial no machine holds. The longest in a real program has 3e4 terms. *)
exception Too_long

let max_terms = 300_000

let check_length (r : C.rule) =
  let n = ref 0 in
  let rec go b =
    incr n;
    if !n > max_terms then raise Too_long;
    match b with
    | C.BC _ | C.BV _ -> ()
    | C.BW a | C.BDiv16 a | C.BShowC a -> go a
    | C.BAdd (a, b) | C.BMul (a, b) | C.BMax (a, b) -> go a; go b
  in
  Option.iter go (C.rule_bound r)

(* the bound of [r] (its polynomial, and the variable each symbol stands for),
   or why it has none; [Too_long] when it has one, too long to write out *)
let rule (r : C.rule) : (C.poly * string array, failure) result =
  check_length r;
  match C.rule_poly r with
  | Some p -> Ok (p, Array.of_list (C.rule_vars r))
  | None -> Error { acc = List.find_map culprit (C.rule_exprs r) }

(* the visible name of a variable (the compiler's own names carry a '#') *)
let visible x = match String.index_opt x '#' with Some i -> String.sub x 0 i | None -> x

let degree_of (p : C.poly) = List.fold_left (fun d (m, _) -> max d (List.length m)) 0 p

let show (p : C.poly) (names : string array) : string =
  let powers m =
    List.fold_left
      (fun acc i -> match acc with (j, k) :: r when j = i -> (j, k + 1) :: r | _ -> (i, 1) :: acc)
      [] m
    |> List.rev
  in
  let var (i, k) =
    let x = if i < Array.length names then "|" ^ visible names.(i) ^ "|" else "?" in
    if k = 1 then x else Printf.sprintf "%s^%d" x k
  in
  let term (m, c) =
    match m with
    | [] -> string_of_int c
    | _ -> (if c = 1 then "" else string_of_int c ^ "*") ^ String.concat "*" (List.map var (powers m))
  in
  let p = List.sort (fun (m1, _) (m2, _) -> compare (List.length m2, m2) (List.length m1, m1)) p in
  match p with [] -> "0" | _ -> String.concat " + " (List.map term p)
