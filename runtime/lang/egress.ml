(* Egress contracts: what an outbound message ([to net]) may depend on.

   Untrusted. For every relation it computes which sources each column, and
   the existence of each fact, can depend on: a sound over-approximation that
   follows the rules [Flow.rule_flow] checks, rule by rule, to a fixpoint. It
   uses that to say which sources a message needs that its contract does not
   allow. The verdict is the verified checker's: for each set of allowed
   sources, [Oc_core.flow_check] must accept the labeling built from it, and
   [Flow.flow_check_sound] (theories/Flow.v) says what that guarantees.

   A source can be one element of an input relation: the facts whose key
   column holds a constant (form.value[key = "q"] is the form field q). An
   atom that names the element with that constant reads only its facts; any
   other atom may read every element's. *)

module C = Oc_core

type tag =
  | Row of string * C.value option (* whether there are facts of an input relation (of one element) *)
  | Col of string * C.value option * int (* a column of an input relation (of one element) *)
  | Lit of string (* a string constant of the program *)

module S = Set.Make (struct
  type t = tag

  let compare = compare
end)

(* what nothing may depend on: a variable the rule never binds (only in a
   program the verified checker rejects anyway) *)
let unbound = Row ("%unbound", None)

(* How inputs are split into elements: each split relation's key column, and
   the elements the contracts name. *)
type elems = { keys : (string * int) list; parts : (string * C.value) list }

let parts_of el r = List.filter_map (fun (r', c) -> if r' = r then Some c else None) el.parts

type deps = {
  rows : (string, S.t) Hashtbl.t;
  cols : (string * int, S.t) Hashtbl.t;
  inputs : (string * string list) list; (* input relations and their column names *)
  el : elems;
}

let row_deps d r = Option.value ~default:S.empty (Hashtbl.find_opt d.rows r)
let col_deps d r i = Option.value ~default:S.empty (Hashtbl.find_opt d.cols (r, i))

(* What an atom reads of an input: the element it names with a constant in
   the key column, or else every element's facts and every other fact. An
   input's tick (a first column named rid) is public: it is the time; so is
   an element's own key. *)
let input_deps d x (ps : C.pat list) =
  let names = List.assoc x d.inputs in
  let key = List.assoc_opt x d.el.keys in
  let parts = parts_of d.el x in
  let sels =
    match key with
    | Some k -> (
        match List.nth_opt ps k with
        | Some (C.PConst c) when List.mem c parts -> [ Some c ]
        | _ -> None :: List.map Option.some parts)
    | None -> [ None ]
  in
  let row = S.of_list (List.map (fun e -> Row (x, e)) sels) in
  let col i =
    if i = 0 && (match names with "rid" :: _ -> true | _ -> false) then S.empty
    else S.of_list (List.filter_map (fun e -> if e <> None && key = Some i then None else Some (Col (x, e, i))) sels)
  in
  (row, col)

let rec lits_of (v : C.value) =
  match v with
  | C.VStr "" -> S.empty
  | C.VStr s -> S.singleton (Lit s)
  | C.VPair (a, b) | C.VCons (a, b) -> S.union (lits_of a) (lits_of b)
  | C.VInl a | C.VInr a -> lits_of a
  | _ -> S.empty

(* what an expression depends on, given what its variables do; a variable
   bound inside it depends on what its binding does, counted already *)
let rec expr_deps vd (e : C.expr) =
  let go = expr_deps vd in
  let local xs = expr_deps (List.map (fun x -> (x, S.empty)) xs @ vd) in
  match e with
  | C.EVar x -> ( match List.assoc_opt x vd with Some s -> s | None -> S.singleton unbound)
  | C.EConst (v, _) -> lits_of v
  | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> go a
  | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) -> S.union (go a) (go b)
  | C.ECase (a, x, l, y, r) -> S.union (go a) (S.union (local [ x ] l) (local [ y ] r))
  | C.EIf (c, a, b) -> S.union (go c) (S.union (go a) (go b))
  | C.ELet (x, a, b) -> S.union (go a) (local [ x ] b)
  | C.ENil _ -> S.empty
  | C.EFold (l, i, x, acc, b) -> S.union (go l) (S.union (go i) (local [ x; acc ] b))

let grow tbl key s =
  let old = Option.value ~default:S.empty (Hashtbl.find_opt tbl key) in
  if S.subset s old then false
  else begin
    Hashtbl.replace tbl key (S.union old s);
    true
  end

(* One rule's contribution; [true] if anything grew. A fact's existence
   depends on every relation the body reads and on everything it compares;
   a column on the expression that computes it. *)
let step d (r : C.rule) =
  let row = ref S.empty in
  let vd = ref [] in
  let add s = row := S.union !row s in
  let atom neg x ps =
    let xrow, xcol =
      if List.mem_assoc x d.inputs then input_deps d x ps else (row_deps d x, fun i -> col_deps d x i)
    in
    add xrow;
    List.iteri
      (fun i p ->
        let c = xcol i in
        match p with
        | C.PWild -> ()
        | C.PConst v -> add (S.union c (lits_of v))
        | C.PVar y -> (
            match List.assoc_opt y !vd with
            | Some s -> add (S.union c s)
            | None -> if neg then add (S.add unbound c) else vd := (y, c) :: !vd))
      ps
  in
  List.iter
    (function
      | C.LPos (x, ps) -> atom false x ps
      | C.LNeg (x, ps) -> atom true x ps
      | C.LBind (y, e) -> vd := (y, expr_deps !vd e) :: !vd
      | C.LGuard e -> add (expr_deps !vd e)
      (* an element of a list: its value comes from the list, and so does how
         many solutions there are *)
      | C.LIn (y, e) ->
          let ds = expr_deps !vd e in
          add ds;
          vd := (y, ds) :: !vd)
    r.C.body;
  let changed = ref (grow d.rows r.C.head !row) in
  let keys = List.map (expr_deps !vd) r.C.head_args in
  List.iteri (fun j s -> if grow d.cols (r.C.head, j) s then changed := true) keys;
  (match r.C.ragg with
   | Some e ->
       (* an aggregate's list depends on its whole group key *)
       let s = List.fold_left S.union (expr_deps !vd e) keys in
       if grow d.cols (r.C.head, List.length keys) s then changed := true
   | None -> ());
  !changed

(* Everything every relation can depend on. *)
let infer (prog : C.prog) (init : C.db) (inputs : (string * string list) list) (el : elems) : deps =
  let d = { rows = Hashtbl.create 64; cols = Hashtbl.create 256; inputs; el } in
  List.iter (fun (r, vs) -> List.iteri (fun i v -> ignore (grow d.cols (r, i) (lits_of v))) vs) init;
  let rules = List.concat prog.C.strata @ prog.C.next_rules in
  let rec loop () = if List.fold_left (fun ch r -> step d r || ch) false rules then loop () in
  loop ();
  d

(* The names of the elements a set of sources names: public to it alone, so
   an element one contract names is no free constant for another. *)
let named (a : S.t) =
  S.fold (fun t acc -> match t with Row (_, Some c) | Col (_, Some c, _) -> S.union (lits_of c) acc | _ -> acc) a S.empty

(* What [a] allows: a source for all of an input's facts allows each element's,
   and the names of the elements it names are public. *)
let allowed d (a : S.t) =
  let a = S.union (named a) a in
  S.fold
    (fun t acc ->
      match t with
      | Row (r, None) -> List.fold_left (fun acc c -> S.add (Row (r, Some c)) acc) acc (parts_of d.el r)
      | Col (r, None, i) -> List.fold_left (fun acc c -> S.add (Col (r, Some c, i)) acc) acc (parts_of d.el r)
      | _ -> acc)
    a a

(* A verified [Flow.flow_check] witness that an independent verifier
   ([olverify]) can re-check directly without trusting the compiler. *)
type verified_flow = {
  vf_sink : C.rel;
  vf_cols : int list;
  vf_lits : string list;
  vf_keys : (C.rel * int) list;
  vf_parts : (C.rel * C.value) list;
  vf_rows : (C.rel * C.value option) list;
  vf_colsrc : ((C.rel * C.value option) * int) list;
  vf_labeling : C.labeling;
}

(* The verified check for one set of allowed sources, and the columns [js]
   of the message [sink] that must be public. The names of the elements the
   sources name are public constants. *)
let verified_claim (prog : C.prog) (init : C.db) d (a : S.t) sink js : verified_flow option =
  let rows = List.filter_map (function Row (r, e) -> Some (r, e) | _ -> None) (S.elements a) in
  let colsrc =
    List.filter_map (function Col (r, e, i) -> Some ((r, e), i) | _ -> None) (S.elements a)
    @ List.filter_map (fun (r, cs) -> match cs with "rid" :: _ -> Some ((r, None), 0) | _ -> None) d.inputs
  in
  let lits =
    List.filter_map (function Lit s -> Some s | _ -> None) (S.elements a)
    @ List.filter_map (function Lit s -> Some s | _ -> None) (S.elements (named a))
  in
  let a' = allowed d a in
  let lab (dcl : C.reldecl) =
    let r = dcl.C.rname in
    if List.mem_assoc r d.inputs then C.src_plab d.el.keys d.el.parts rows colsrc dcl
    else
      { C.pkey = None; pparts = [];
        pdef = { C.lrow = S.subset (row_deps d r) a'; lcols = List.mapi (fun i _ -> S.subset (col_deps d r i) a') dcl.C.rcols } }
  in
  let labeling = List.map (fun dcl -> (dcl.C.rname, lab dcl)) prog.C.decls in
  if C.flow_check lits d.el.keys d.el.parts rows colsrc labeling prog init sink js then
    Some { vf_sink = sink; vf_cols = js; vf_lits = lits; vf_keys = d.el.keys;
           vf_parts = d.el.parts; vf_rows = rows; vf_colsrc = colsrc; vf_labeling = labeling }
  else None

let verified (prog : C.prog) (init : C.db) d (a : S.t) sink js =
  verified_claim prog init d a sink js <> None
