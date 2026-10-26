(* Static cost bounds of rules, from the verified analysis [Bound.ebound]
   (theories/Bound.v, ebound_sound): for each expression a rule evaluates,
   a bound on its value's size (a shape: pairs keep a bound per side) and on
   what [eval_b] charges for it, as a polynomial in the sizes of the values
   the rule matched. The analysis has
   no bound for a fold whose body grows the accumulator by more than a fixed
   amount at each step (n * n, acc ++ acc, (acc, acc)): such a fold can take
   time exponential in its list's length. A sandbox refuses those (Elab).

   This file is glue, not trusted for the bounds themselves: it walks a
   rule's body in order, giving each variable a pattern binds a fresh
   symbol and each [x = e] the size bound of [e], and adds up the cost
   bounds of the rule's expressions for one solution of its body. *)

module C = Oc_core

(* the expression a rule cannot bound, and the fold in it that is to blame *)
type failure = { expr : C.expr; acc : string option }

(* free variables, in order of first use *)
let rec fv bound acc (e : C.expr) =
  match e with
  | C.EVar x -> if List.mem x bound || List.mem x acc then acc else acc @ [ x ]
  | C.EConst _ | C.ENil _ -> acc
  | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> fv bound acc a
  | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) -> fv bound (fv bound acc a) b
  | C.EIf (c, a, b) -> fv bound (fv bound (fv bound acc c) a) b
  | C.ECase (a, x, l, y, r) -> fv (y :: bound) (fv (x :: bound) (fv bound acc a) l) r
  | C.ELet (x, a, b) -> fv (x :: bound) (fv bound acc a) b
  | C.EFold (l, i, x, ac, b) -> fv (x :: ac :: bound) (fv bound (fv bound acc l) i) b

(* the analysis with every free variable a fresh symbol *)
let alone e =
  let xs = fv [] [] e in
  C.ebound (List.length xs) (List.mapi (fun i x -> (x, C.SL (C.BV i))) xs) e

(* the innermost fold of [e] that the analysis cannot bound *)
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

(* One solution of [r]'s body: the cost bound of everything it evaluates,
   with [names.(i)] the variable symbol [i] stands for. *)
let rule (r : C.rule) : (C.bexp * string array, failure) result =
  let names = ref [] and n = ref 0 and g = ref [] and cost = ref (C.BC 0) in
  let fresh x =
    if not (List.mem_assoc x !g) then begin
      g := (x, C.SL (C.BV !n)) :: !g;
      names := !names @ [ x ];
      incr n
    end
  in
  let expr e k =
    match C.ebound !n !g e with
    | Some (s, c) -> cost := C.BAdd (!cost, c); k s; Ok ()
    | None -> Error { expr = e; acc = culprit e }
  in
  let ( >>= ) a f = match a with Ok () -> f () | Error _ as e -> e in
  let rec body = function
    | [] -> Ok ()
    | C.LPos (_, ps) :: ls ->
        List.iter (function C.PVar x -> fresh x | _ -> ()) ps;
        body ls
    | C.LNeg _ :: ls -> body ls
    | C.LBind (x, e) :: ls -> expr e (fun s -> g := (x, s) :: !g) >>= fun () -> body ls
    | C.LGuard e :: ls -> expr e (fun _ -> ()) >>= fun () -> body ls
  in
  let rec all = function [] -> Ok () | e :: es -> expr e (fun _ -> ()) >>= fun () -> all es in
  match
    body r.C.body >>= fun () ->
    all r.C.head_args >>= fun () -> match r.C.ragg with Some e -> all [ e ] | None -> Ok ()
  with
  | Ok () -> Ok (!cost, Array.of_list !names)
  | Error f -> Error f

(* ---------- printing a bound as a polynomial ---------- *)

(* a monomial: symbols with their powers, sorted; a polynomial: monomials
   with their coefficients. A maximum is printed as the sum, a bound of it. *)
module M = Map.Make (struct
  type t = (int * int) list
  let compare = compare
end)

let add p q = M.union (fun _ a b -> Some (a + b)) p q

let mono_mul a b =
  let rec go a b =
    match (a, b) with
    | [], m | m, [] -> m
    | (i, k) :: a', (j, l) :: b' ->
        if i = j then (i, k + l) :: go a' b' else if i < j then (i, k) :: go a' b else (j, l) :: go a b'
  in
  go a b

let mul p q =
  M.fold (fun ma ca acc -> M.fold (fun mb cb acc -> add acc (M.singleton (mono_mul ma mb) (ca * cb))) q acc) p M.empty

let rec poly (b : C.bexp) =
  match b with
  | C.BC 0 -> M.empty
  | C.BC k -> M.singleton [] k
  | C.BV i -> M.singleton [ (i, 1) ] 1
  | C.BAdd (p, q) | C.BMax (p, q) -> add (poly p) (poly q)
  | C.BMul (p, q) -> mul (poly p) (poly q)

let degree m = List.fold_left (fun d (_, k) -> d + k) 0 m

(* the visible name of a variable (the compiler's own names carry a '#') *)
let visible x = match String.index_opt x '#' with Some i -> String.sub x 0 i | None -> x

let show (b : C.bexp) (names : string array) : string =
  let terms = M.bindings (poly b) |> List.filter (fun (_, c) -> c <> 0) in
  let terms = List.sort (fun (m1, _) (m2, _) -> compare (degree m2, m2) (degree m1, m1)) terms in
  let var (i, k) =
    let x = if i < Array.length names then "|" ^ visible names.(i) ^ "|" else "?" in
    if k = 1 then x else Printf.sprintf "%s^%d" x k
  in
  let term (m, c) =
    match m with
    | [] -> string_of_int c
    | _ -> (if c = 1 then "" else string_of_int c ^ "*") ^ String.concat "*" (List.map var m)
  in
  match terms with [] -> "0" | _ -> String.concat " + " (List.map term terms)

(* the highest power of the matched sizes in a bound *)
let degree_of (b : C.bexp) = M.fold (fun m _ d -> max d (degree m)) (poly b) 0
