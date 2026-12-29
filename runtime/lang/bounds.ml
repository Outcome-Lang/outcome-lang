(* Static cost bounds of rules, for messages and for ol check --bounds. The
   bounds, and whether a program has them, come from the verified analysis
   (theories/Bound.v: [prog_bounded], [rule_poly], proved by
   [rule_bound_sound] and [rule_poly_sound]); this file only finds which fold
   to name in a message and prints a bound's polynomial. *)

module C = Oc_core

(* the fold or unbounded builtin, in a rule with no bound, that the message names *)
type failure = { acc : string option; op : string option }

let unop_name = function
  | C.ORev -> "rev"
  | C.OSha256 -> "sha256"
  | C.ONeg -> "-"
  | C.ONot -> "!"
  | C.OStrLen -> "len"
  | C.OCharLen -> "length"
  | C.OShow -> "show"
  | C.OParseInt -> "int"
  | C.OChars -> "chars"
  | C.OJoin -> "join"
  | C.OEscape -> "escape"
  | C.OLower -> "lower"
  | C.OUpper -> "upper"
  | C.OFromByte -> "from_byte"

let binop_name = function
  | C.OFind -> "find"
  | C.OSplit -> "split"
  | C.ORepeat -> "repeat"
  | C.OSliceChars -> "slice_chars"
  | C.OHmac -> "hmac"
  | C.OPwHash -> "pwhash"
  | C.OSlice -> "slice"
  | C.OByte -> "byte"
  | C.OPrefix -> "starts_with"
  | C.OConcat -> "++"
  | C.OAdd -> "+"
  | C.OSub -> "-"
  | C.OMul -> "*"
  | C.ODiv -> "/"
  | C.OMod -> "%"
  | C.OLt -> "<"
  | C.OLe -> "<="
  | C.OEq -> "=="
  | C.OAnd -> "&&"
  | C.OOr -> "||"

let rec unbounded_op (e : C.expr) : string option =
  match e with
  | C.EVar _ | C.EConst _ | C.ENil _ -> None
  | C.EUn (o, a) ->
      (match unbounded_op a with Some _ as r -> r | None -> if not (C.uok o) then Some (unop_name o) else None)
  | C.EBin (o, a, b) ->
      (match unbounded_op a with
       | Some _ as r -> r
       | None -> (match unbounded_op b with Some _ as r -> r | None -> if not (C.bok o) then Some (binop_name o) else None))
  | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> unbounded_op a
  | C.EPair (a, b) | C.ECons (a, b) | C.ELet (_, a, b) ->
      (match unbounded_op a with Some _ as r -> r | None -> unbounded_op b)
  | C.EIf (c, a, b) | C.ECase (c, _, a, _, b) | C.EFold (c, a, _, _, b) ->
      List.find_map unbounded_op [ c; a; b ]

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
  | None ->
      let exprs = C.rule_exprs r in
      let op = List.find_map unbounded_op exprs in
      let acc = if op <> None then None else List.find_map culprit exprs in
      Error { acc; op }

(* the visible name of a variable (the compiler's own names carry '%' or '#') *)
let visible x =
  let x = match String.index_opt x '#' with Some i -> String.sub x 0 i | None -> x in
  let x = if String.starts_with ~prefix:"%." x then String.sub x 2 (String.length x - 2) else x in
  if String.length x > 0 && x.[0] = '%' then String.sub x 1 (String.length x - 1) else x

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
