(* Elaboration: surface program -> core program.

   The compiler is untrusted: it type-checks and desugars rules, and computes
   the strata, but the result is only accepted if the verified checker
   [Oc_core.wf_prog] agrees. Everything proved in Rocq then applies. *)

open Ast
module C = Oc_core

type rel_info = { role : role; cols : (string * sty) list; rpos : pos }

(* An outbound request ([to net]): what the platform's net port needs to make
   it. The program only fills in [net_fields]; the method, URL, headers
   (secrets included) and fixed fields come from the contract. *)
type net_info = {
  net_name : string;
  net_method : string;
  net_url : string;
  net_headers : (string * net_part list) list;
  net_fixed : (string * C.value) list;
  net_fields : (string * sty) list;
  net_body : string option; (* a body template, {{field}} holes *)
  net_blob : string option; (* the str field whose file is the body *)
  net_stream : string option;
      (* a streamed reply, cut into server-sent events ("sse") or lines ("lines"):
         each piece comes in as NAME_chunk, and NAME_stop closes the stream *)
}

(* [--sandbox]: the program may be untrusted, so it may reach the network
   only through its [to net] contracts: no handler processes (extern, ports),
   no JavaScript of its own (widgets) *)
let sandbox = ref false

(* [ol run --secret NAME=HOST]: the secrets the operator gives a
   program, each for one host. None: ol check, which was given none. *)
let secret_grants : (string * string) list option ref = ref None

(* A URL's host (and port), as the net port connects to it. *)
let url_host (url : string) =
  let after = match String.index_opt url ':' with Some i when String.length url > i + 2 -> String.sub url (i + 3) (String.length url - i - 3) | _ -> url in
  let stop = String.length after in
  let stop = List.fold_left (fun s c -> match String.index_opt after c with Some j when j < s -> j | _ -> s) stop [ '/'; '?'; '#' ] in
  let auth = String.sub after 0 stop in
  let auth = match String.rindex_opt auth '@' with Some j -> String.sub auth (j + 1) (String.length auth - j - 1) | None -> auth in
  String.lowercase_ascii auth

(* What the verified checkers were handed, exactly as the compiler translated
   it (`ol check --show-core` prints it): the compiler is untrusted, so this
   is what was proved, whatever the source says. Each entry says where it
   came from. Without proving (dev mode), it has no inferred lemmas, proved
   keys, answers or eventually statements. *)
type core_spec = {
  cs_props : (string * (C.rel * C.prop)) list; (* every property props_ok checks or assumes *)
  cs_next : (string * (C.rel * C.prop)) list; (* always next (next_ok) *)
  cs_input_keys : (string * int list) list; (* keys of inputs and of copies, assumed (platform_keys_hold) *)
  cs_keys : (string * int list) list; (* keys proved: of state, then of views and outputs *)
  cs_answers : ((string * int) * (string * int) list) list; (* answers proved (answers_ok) *)
  cs_lives : (string * C.live) list; (* eventually, with its checked certificates *)
  cs_flows : Egress.verified_flow list; (* outbound data-flow proofs (Flow.flow_check) *)
}

type program = {
  prog : C.prog;
  core_spec : core_spec;
  init : C.db;
  rels : (string * rel_info) list;
  keys : (string * int list) list; (* keys still checked at run time (not proved) *)
  caps : (string * int) list; (* [limit r n.]: checked on what each tick commits *)
  transients : string list; (* [transient r.]: state relations never persisted to SQLite/disk *)
  answers : (string * int * (string * int) list) list;
  state_keys : (string * int list) list; (* proved by induction: a stored state must meet them *)
  imported_keys : (string * int list) list; (* a client's keys of its copies: the server must prove them *)
  nrules : int;
  props : C.props; (* the platform's proved properties, then the program's *)
  platform : C.props; (* the platform's, for this program's input relations *)
  prop_report : (prop_decl * int) list; (* each property, and how many rules prove it *)
  inferred : string list; (* what was inferred of views, and proved *)
  next_report : (prop_decl * int) list; (* [always next] properties, and how many rules prove each *)
  keys_report : string list; (* what was proved about keys, and what is left to run time *)
  div_report : string list; (* divisions whose divisor is not shown to be nonzero (Elab.div_warnings) *)
  overflow_report : string list; (* arithmetic ops not proved within Wasm in_range_62 [-2^62, 2^62 - 1] *)
  msgs_in : (string * C.ty list) list; (* messages received: name, field types *)
  msgs_out : (string * C.ty list) list; (* messages sent *)
  side : string; (* "server" (talks to clients), "client" (talks to a server), or "" *)
  client_file : (string * pos) option; (* [serve client "file.ol"] *)
  shares : (string * C.ty list) list; (* a server's [share]d state relations *)
  scopes : (string * (string * int)) list;
      (* shared relations seen by scope: the viewer relation, and the column it selects *)
  shared : (string * C.ty list) list; (* a client's copies *)
  imports : (prop_decl * (C.rel * C.prop)) list;
      (* a client's properties of its copies: proved from the server's by `ol check` *)
  rules_at : (C.rule * pos) list;
  externs : (string * string) list; (* port name, handler command *)
  ports_out : (string * string) list; (* output relation, its port *)
  ports_in : (string * string) list; (* input relation, its port *)
  exts : (string * C.ty list) list; (* what ports send: relation, columns after rid *)
  jsons : (string * (string * (C.jpath * C.jshape) list)) list;
      (* replies with JSON data: the reply's relation, its data's relation, the data's fields *)
  contracts : C.props; (* what a port's message must meet to be let in (Platform.contract_ok) *)
  contract_report : prop_decl list;
  input_contracts : C.props; (* checked conditions, validated before any rule runs *)
  input_keys : (string * int list) list; (* explicit checked keys of input batches *)
  input_report : prop_decl list;
  widgets : string list; (* a client's widget scripts, as written (relative to the client program) *)
  msg_decls : (bool * string * (string * sty) list) list; (* messages: incoming?, name, named fields *)
  live_report : string list; (* what is proved to happen eventually *)
  check_times : (string * float) list; (* each proof obligation and its CPU seconds, slowest first *)
  nets : net_info list; (* outbound requests *)
  enums : (string * string list) list; (* each enum and its cases *)
  nominal_tys : (string * sty) list; (* newtypes and refinements, and their base types *)
  union_tys : (string * (string * (string * sty) list) list) list; (* enums with values: cases and fields *)
  stored : (string * string) list;
      (* inputs that read a stored table when the database is migrated: input, table *)
  stored_keys : (string * int list) list; (* their keys: checked on the stored facts *)
  egress_report : string list; (* each request's contract, proved *)
  pspec : (string * int) list; (* partitioned relations and their partition columns (Partition.v) *)
  part_report : string list; (* what runs in parallel *)
  requirements : (bool * string) list;
      (* what the program says of each state relation and request, and what it leaves
         unsaid (true: undeclared); `ol check --report` (Elab.requirements_report) *)
  source_policies : string list; (* policies evaluated on this source tree, not runtime properties *)
}

(* The program's own types beyond enums, set by [compile] before it
   elaborates anything (and kept in the program record for storage and
   clients): newtypes and refinements, with their base type and the
   refinement's condition on [value]; and enums whose cases carry values. *)
let nominals : (string * (sty * expr option)) list ref = ref []
let unions : (string * (string * (string * sty) list) list) list ref = ref []

(* A type, a fn, an = name, a view or a page's part is written out where it is
   used, so a few dozen lines that each use the one before twice stand for more
   code than a machine holds. Each has a limit, ten times or more what the largest
   programs we have come to (a rule of 1e5 nodes, a program of 2.4e6). *)
let max_type_parts = 10_000
let max_rule_nodes = 1_000_000
let max_program_nodes = 25_000_000
let max_property_nodes = 20_000 (* the largest seen has 66 *)
let max_later_steps = 200_000_000 (* elaborating again, for properties and messages *)
let max_inlined_nodes = 20_000 (* inline_binds leaves a name that would make more *)
let max_unfolded_lits = 500 (* unfold_views leaves a body that would get longer *)
let max_not_views = 1_000

(* Per-rule / per-init refinement constructor obligations collected during [elab]:
   each entry is (ref_name, ctor_pos, bool_expr_that_must_hold). *)
let refine_obs_hook : (string * pos * C.expr) list ref option ref = ref None

let emit_refine_obs obs =
  match !refine_obs_hook with
  | Some r -> r := List.rev_append obs !r
  | None -> ()

let with_refine_obs f =
  let prev = !refine_obs_hook in
  let local = ref [] in
  refine_obs_hook := Some local;
  Fun.protect ~finally:(fun () -> refine_obs_hook := prev) (fun () ->
      let res = f () in
      (res, List.rev !local))

let without_refine_obs f =
  let prev = !refine_obs_hook in
  refine_obs_hook := None;
  Fun.protect ~finally:(fun () -> refine_obs_hook := prev) f

let nominal_of n = List.assoc_opt n !nominals
let union_of n = List.assoc_opt n !unions

(* the union and the position of a case of it *)
let union_case x =
  List.find_map
    (fun (n, cs) ->
      let rec go i = function [] -> None | (c, fs) :: r -> if c = x then Some (n, i, fs, cs) else go (i + 1) r in
      go 0 cs)
    !unions

let rec core_ty = function
  (* a newtype or refinement is its base type in the core: the distinction is
     the compiler's (and every column of a refinement is proved to meet it) *)
  | TyEnum n when nominal_of n <> None -> core_ty (fst (Option.get (nominal_of n)))
  (* a case with values: inl of the first case's values, inr of the rest *)
  | TyEnum n when union_of n <> None -> sum_ty (List.map (fun (_, fs) -> core_ty (TyRec fs)) (Option.get (union_of n)))
  | TyResult (a, b) -> C.TSum (core_ty a, core_ty b)
  | TyInt -> C.TInt
  | TyStr -> C.TStr
  | TyBool -> C.TBool
  | TyUnit -> C.TUnit
  | TyList t -> C.TList (core_ty t)
  | TyPair (a, b) -> C.TProd (core_ty a, core_ty b)
  (* a record nests like the tuple of its parts *)
  | TyRec fs ->
      let rec nest = function [] -> C.TUnit | [ (_, t) ] -> core_ty t | (_, t) :: r -> C.TProd (core_ty t, nest r) in
      nest fs
  (* an enum's value is its case's name *)
  | TyEnum _ -> C.TStr
  (* none is inl (), some(x) is inr x *)
  | TyOpt t -> C.TSum (C.TUnit, core_ty t)
  (* html is a string whose making the compiler watched *)
  | TyHtml -> C.TStr
  | TyVar v -> failwith ("uninstantiated type variable " ^ v)

and sum_ty = function [] -> C.TUnit | [ t ] -> t | t :: r -> C.TSum (t, sum_ty r)

(* [e], of type [have], can stand where [want] is expected: the same type, or
   text made only of string literals (joined, or chosen by if) where html is:
   that is the program's own text, so it
   is trusted as HTML (what came from elsewhere goes through text(s), which
   escapes it, or raw(s), which says it is trusted) *)
let rec literal_text (e : expr) =
  match e.e with
  | EStr _ -> true
  | EIf (_, a, b) -> literal_text a && literal_text b
  | EBin ("++", a, b) -> literal_text a && literal_text b
  | _ -> false

(* A refinement (refine T = base where P) is a subtype of its base type in
   read-only positions (including covariantly inside immutable containers);
   an opaque newtype (newtype T = base) still requires .value. *)
let rec fits_ty have want =
  have = want
  ||
  match (have, want) with
  | TyEnum n, _ -> ( match nominal_of n with Some (b, Some _) -> fits_ty b want | _ -> false)
  | TyList a, TyList b -> fits_ty a b
  | TyOpt a, TyOpt b -> fits_ty a b
  | TyPair (a1, a2), TyPair (b1, b2) -> fits_ty a1 b1 && fits_ty a2 b2
  | TyResult (a1, a2), TyResult (b1, b2) -> fits_ty a1 b1 && fits_ty a2 b2
  | TyRec fs1, TyRec fs2 ->
      List.length fs1 = List.length fs2 && List.for_all2 (fun (k1, t1) (k2, t2) -> k1 = k2 && fits_ty t1 t2) fs1 fs2
  | _ -> false

let fits (e : expr) have want =
  fits_ty have want || (want = TyHtml && have = TyStr && literal_text e)

(* what to say when a str stands where html is expected *)
let html_hint want have =
  if want = TyHtml && have = TyStr then
    ": write text(...) to put it in as text (escaped), or raw(...) to say it is HTML you trust"
  else
    match (want, have) with
    | _, TyEnum n when (match nominal_of n with Some (b, _) -> b = want | None -> false) ->
        Printf.sprintf ": a %s is not a %s; write x.value for the %s it holds" n (show_sty want) (show_sty want)
    | TyEnum n, _ when (match nominal_of n with Some (b, _) -> b = have | None -> false) ->
        Printf.sprintf ": write %s(x) to make a %s from a %s" n n (show_sty have)
    | _ -> ""

let core_role = function
  | RInput -> C.Input
  | RState -> C.State
  | RView -> C.Derived
  | ROutput -> C.Output

type ctx = {
  rels : (string * rel_info) list;
  shared_names : string list; (* a client's copies of server state *)
  fns : (string * (string list * (string * sty) list * expr * pos)) list;
  enums : (string * string list) list; (* each enum and its cases *)
  mutable fresh : int;
  mutable calling : string list; (* functions being expanded, to reject recursion *)
}

let rec subst_sty (m : (string * sty) list) = function
  | TyVar v -> ( match List.assoc_opt v m with Some t -> t | None -> TyVar v)
  | TyList t -> TyList (subst_sty m t)
  | TyOpt t -> TyOpt (subst_sty m t)
  | TyResult (a, b) -> TyResult (subst_sty m a, subst_sty m b)
  | TyPair (a, b) -> TyPair (subst_sty m a, subst_sty m b)
  | TyRec fs -> TyRec (List.map (fun (k, t) -> (k, subst_sty m t)) fs)
  | t -> t

let rec subst_expr_ty (m : (string * sty) list) (e : expr) : expr =
  let r = subst_expr_ty m in
  let d =
    match e.e with
    | ENil t -> ENil (subst_sty m t)
    | ENone t -> ENone (subst_sty m t)
    | ENoneInfer -> ENoneInfer
    | EOk (t, a) -> EOk (subst_sty m t, r a)
    | EErr (t, a) -> EErr (subst_sty m t, r a)
    | EOkInfer a -> EOkInfer (r a)
    | EErrInfer a -> EErrInfer (r a)
    | _ -> (map_expr_children r e).e
  in
  { e with e = d }

let rec unify_sty (acc : (string * sty) list) (pat : sty) (actual : sty) : (string * sty) list option =
  match (pat, actual) with
  | TyVar v, t -> (
      match List.assoc_opt v acc with
      | Some t0 -> if t0 = t then Some acc else None
      | None -> Some ((v, t) :: acc))
  | TyList a, TyList b | TyOpt a, TyOpt b -> unify_sty acc a b
  | TyResult (a1, a2), TyResult (b1, b2) | TyPair (a1, a2), TyPair (b1, b2) -> (
      match unify_sty acc a1 b1 with Some acc' -> unify_sty acc' a2 b2 | None -> None)
  | TyRec fa, TyRec fb when List.length fa = List.length fb && List.for_all2 (fun (k1, _) (k2, _) -> k1 = k2) fa fb ->
      List.fold_left2
        (fun st (_, a) (_, b) -> Option.bind st (fun s -> unify_sty s a b))
        (Some acc) fa fb
  | a, b ->
      if a = b then Some acc
      else
        (match b with
         | TyEnum n -> ( match nominal_of n with Some (base, Some _) when base = a -> Some acc | _ -> None)
         | _ -> None)

let instantiate_fn p f tparams params body (arg_tys : sty list) =
  if tparams = [] then (params, body)
  else
    let subst =
      List.fold_left2
        (fun acc (_, pt) at ->
          match unify_sty acc pt at with
          | Some acc' -> acc'
          | None ->
              error p "%s expects %s here, but got %s" f (show_sty (subst_sty acc pt)) (show_sty at))
        [] params arg_tys
    in
    List.iter
      (fun tv ->
        if not (List.mem_assoc tv subst) then
          error p "cannot infer type parameter %s in call to %s" tv f)
      tparams;
    (List.map (fun (x, t) -> (x, subst_sty subst t)) params, subst_expr_ty subst body)

let fresh c base =
  c.fresh <- c.fresh + 1;
  Printf.sprintf "%%%s%d" base c.fresh

(* Names an expression binds (let, fold, a function's parameters) are
   renamed [%.x], apart from every rule variable. The checkers count every
   name an expression mentions as one it reads, bound or not
   (Static.restrict), so a rule variable named like a binder inside a
   function would make "the same expression of equal variables is equal"
   (Static.same_bind_hyps) assume what it has to prove. The renaming is
   deterministic, so the same call in two rules is still the same
   expression. The compiler's own binders (%x, from a sum's expansion) are
   apart from rule variables already, and lemmas guessed about them name
   them as they are: they stay. *)
let bound_name x =
  if (String.length x > 0 && x.[0] = '%') || String.starts_with ~prefix:"$stack:" x then x else "%." ^ x

(* [x] free in [e] as [x'] ([e]'s own binders are already renamed, so every
   [EVar x] left in it is free) *)
let rec rename_free x x' (e : C.expr) : C.expr =
  let r = rename_free x x' in
  match e with
  | C.EVar y -> if y = x then C.EVar x' else e
  | C.EConst _ | C.ENil _ -> e
  | C.EUn (o, a) -> C.EUn (o, r a)
  | C.EBin (o, a, b) -> C.EBin (o, r a, r b)
  | C.EPair (a, b) -> C.EPair (r a, r b)
  | C.EFst a -> C.EFst (r a)
  | C.ESnd a -> C.ESnd (r a)
  | C.EInl (t, a) -> C.EInl (t, r a)
  | C.EInr (t, a) -> C.EInr (t, r a)
  | C.ECase (a, y, l, z, rr) -> C.ECase (r a, y, (if y = x then l else r l), z, if z = x then rr else r rr)
  | C.EIf (a, b, d) -> C.EIf (r a, r b, r d)
  | C.ELet (y, a, b) -> C.ELet (y, r a, if y = x then b else r b)
  | C.ECons (a, b) -> C.ECons (r a, r b)
  | C.EFold (l, i, y, acc, b) -> C.EFold (r l, r i, y, acc, if y = x || acc = x then b else r b)

(* What a fold's body has to prove of its element [x] and accumulator [acc] it
   has to prove of any: under names of its own, so nothing known of a value
   outside the fold that has the same name is taken for theirs. *)
let emit_fold_obs c x acc obs =
  let x' = fresh c x and acc' = fresh c acc in
  emit_refine_obs (List.map (fun (rn, rp, ob) -> (rn, rp, rename_free acc acc' (rename_free x x' ob))) obs)

(* [let x = a in b], with x renamed apart *)
let bind_let x a b = let x' = bound_name x in C.ELet (x', a, if x = x' then b else rename_free x x' b)

(* int(s): some(n) when s is n's decimal text, none otherwise *)
let int_of_str s =
  let n = C.EUn (C.OParseInt, s) in
  C.EIf (C.EBin (C.OEq, C.EUn (C.OShow, n), s), C.EInr (C.TUnit, n), C.EInl (C.TInt, C.EConst (C.VUnit, C.TUnit)))

(* What a text s must pass for int(s) to be read in a sandbox, whose Wasm holds
   the integers from -2^62 to 2^62 - 1 and stops the program at any other. The
   first condition, that no such integer is longer, also tells the cost bounds
   how short s is from there on. Reading s stops at its first character that is
   no digit, so fewer than 19 (after a -) are never too much; of 19, the first 10
   and the other 9 say; 20 always are, or no plain integer. Outside a sandbox integers have no such end. *)
let fits_int p (s : expr) =
  let e x = { e = x; pos = p } in
  let v x = e (EVar x) and call f args = e (ECall (f, args)) and int n = e (EInt (Zint.z_of_int n)) in
  let bin op a b = e (EBin (op, a, b)) in
  let read s = call "%parse_int" [ s ] in
  (* the limits, as texts: a cost bound counts an integer constant by its value *)
  let lim t = read (e (EStr t)) in
  [ bin "<=" (call "len" [ s ]) (int 20);
    e (ELet ("%neg", e (EIf (call "starts_with" [ s; e (EStr "-") ], int 1, int 0)),
         bin "||" (bin "<" (call "len" [ s ]) (bin "+" (int 19) (v "%neg")))
           (bin "&&" (bin "==" (call "len" [ s ]) (bin "+" (int 19) (v "%neg")))
              (e (ELet ("%head", read (call "slice" [ s; v "%neg"; int 10 ]),
                    bin "||" (bin "<" (v "%head") (lim "4611686018"))
                      (bin "&&" (bin "==" (v "%head") (lim "4611686018"))
                         (bin "<=" (read (call "slice" [ s; bin "+" (v "%neg") (int 10); int 9 ])) (bin "+" (lim "427387903") (v "%neg")))))))))) ]

(* A value of each type, for the branch of some(x) = e that its guard rules out. *)
let rec default_value c = function
  | TyInt -> C.VInt (Zint.z_of_int 0)
  | TyStr | TyHtml -> C.VStr ""
  | TyBool -> C.VBool false
  | TyUnit -> C.VUnit
  | TyList _ -> C.VNil
  | TyPair (a, b) -> C.VPair (default_value c a, default_value c b)
  | TyRec fs ->
      let rec go = function [] -> C.VUnit | [ (_, t) ] -> default_value c t | (_, t) :: r -> C.VPair (default_value c t, go r) in
      go fs
  | TyEnum n when nominal_of n <> None -> default_value c (fst (Option.get (nominal_of n)))
  | TyEnum n when union_of n <> None -> (
      match Option.get (union_of n) with
      | (_, fs) :: rest -> if rest = [] then default_value c (TyRec fs) else C.VInl (default_value c (TyRec fs))
      | [] -> C.VUnit)
  | TyEnum n -> C.VStr (match List.assoc_opt n c.enums with Some (x :: _) -> x | _ -> "")
  | TyOpt _ -> C.VInl C.VUnit
  | TyResult (a, _) -> C.VInl (default_value c a)
  | TyVar _ -> C.VUnit

(* the enum a case belongs to *)
let enum_of c x = List.find_map (fun (n, cs) -> if List.mem x cs then Some n else None) c.enums

(* a case of an enum, with values or without *)
let is_case c x = enum_of c x <> None || union_case x <> None

(* Capitalized names are enum cases, never variables, so a mistyped case
   is an error rather than a new variable that matches anything. *)
let not_a_case c p x =
  if x <> "" && x.[0] >= 'A' && x.[0] <= 'Z' && enum_of c x = None && union_case x = None then
    error p "%s is not a case of any enum%s (names that start with a capital letter are enum cases; variables start lower-case)" x
      (match List.find_opt (fun (_, cs) -> List.exists (fun y -> String.lowercase_ascii y = String.lowercase_ascii x) cs) c.enums with
       | Some (n, cs) -> Printf.sprintf "; %s has %s" n (String.concat ", " cs)
       | None -> "")

(* The parts of a type with its newtypes and enums written out, as the core has it
   ([core_ty]); one that contains itself would have no end. *)
let type_sizes : (string, int) Hashtbl.t = Hashtbl.create 16

let type_size p t =
  let rec go inside t =
    let sum ts = List.fold_left (fun n t -> let n = n + go inside t in if n > max_type_parts then too_big () else n) 1 ts in
    match t with
    | TyEnum n -> (
        match Hashtbl.find_opt type_sizes n with
        | Some k -> k
        | None ->
            if List.mem n inside then
              error p "the type %s contains itself (%s): a value has a fixed size here; keep its parts as facts, each with the id of what it is part of" n
                (String.concat " -> " (List.rev (n :: inside)));
            let k = go (n :: inside) (match (nominal_of n, union_of n) with
              | Some (b, _), _ -> b
              | None, Some cs -> TyRec (List.concat_map (fun (_, fs) -> ("", TyUnit) :: fs) cs)
              | None, None -> TyStr) in
            Hashtbl.replace type_sizes n k;
            k)
    | TyList t | TyOpt t -> sum [ t ]
    | TyPair (a, b) | TyResult (a, b) -> sum [ a; b ]
    | TyRec fs -> sum (List.map snd fs)
    | _ -> 1
  and too_big () = error p "this type has more than %d parts with the types it names written out" max_type_parts in
  go [] t

(* A type a program writes: its enums must be declared. *)
let rec check_sty c p t = ignore (type_size p t); check_sty_names c p t

and check_sty_names c p = function
  | TyEnum n when not (List.mem_assoc n c.enums) && nominal_of n = None && union_of n = None ->
      error p "unknown type %s (declare it: enum %s = A | B., or newtype %s = int.)" n n n
  | TyList t | TyOpt t -> check_sty_names c p t
  | TyResult (a, b) -> check_sty_names c p a; check_sty_names c p b
  | TyPair (a, b) -> check_sty_names c p a; check_sty_names c p b
  | TyRec fs -> List.iter (fun (_, t) -> check_sty_names c p t) fs
  | _ -> ()

(* [.f] of a record, as the projections of its nest of pairs *)
let field_proj fs f ce =
  let n = List.length fs in
  let rec index i = function [] -> None | (g, _) :: r -> if g = f then Some i else index (i + 1) r in
  match index 0 fs with
  | None -> None
  | Some i ->
      let rec snds k e = if k = 0 then e else snds (k - 1) (C.ESnd e) in
      Some ((if i = n - 1 then snds i ce else C.EFst (snds i ce)), snd (List.nth fs i), i)

(* ---------- cases: constructors and matches ----------

   Built twice, for the core ([elab]) and for the surface tree of the
   verified translation ([surf]), from one plan: [mk] says how to write each
   form in either. *)

type 'e mk = {
  mvar : string -> 'e;
  mlet : string -> 'e -> 'e -> 'e;
  mif : 'e -> 'e -> 'e -> 'e;
  meq_str : 'e -> string -> 'e;
  mcase : 'e -> string -> 'e -> string -> 'e -> 'e;
  mfst : 'e -> 'e;
  msnd : 'e -> 'e;
  minl : C.ty -> 'e -> 'e;
  minr : C.ty -> 'e -> 'e;
  mpair : 'e -> 'e -> 'e;
  munit : 'e;
}

let core_mk =
  { mvar = (fun x -> C.EVar x); mlet = (fun x a b -> C.ELet (x, a, b)); mif = (fun a b d -> C.EIf (a, b, d));
    meq_str = (fun a s -> C.EBin (C.OEq, a, C.EConst (C.VStr s, C.TStr)));
    mcase = (fun a x l y r -> C.ECase (a, x, l, y, r)); mfst = (fun a -> C.EFst a); msnd = (fun a -> C.ESnd a);
    minl = (fun t a -> C.EInl (t, a)); minr = (fun t a -> C.EInr (t, a)); mpair = (fun a b -> C.EPair (a, b));
    munit = C.EConst (C.VUnit, C.TUnit) }

let surf_mk =
  { mvar = (fun x -> C.SVar x); mlet = (fun x a b -> C.SLet (x, a, b)); mif = (fun a b d -> C.SIf (a, b, d));
    meq_str = (fun a s -> C.SBin (C.SEq, a, C.SConst (C.VStr s, C.TStr)));
    mcase = (fun a x l y r -> C.SCase (a, x, l, y, r)); mfst = (fun a -> C.SFst a); msnd = (fun a -> C.SSnd a);
    minl = (fun t a -> C.SInl (t, a)); minr = (fun t a -> C.SInr (t, a)); mpair = (fun a b -> C.SPair (a, b));
    munit = C.SConst (C.VUnit, C.TUnit) }

(* the values of a case, nested like a record's parts *)
let rec nest_parts mk = function [] -> mk.munit | [ a ] -> a | a :: r -> mk.mpair a (nest_parts mk r)

(* part [j] of [k], nested like a record's parts *)
let part mk k j e =
  let rec snds i e = if i = 0 then e else snds (i - 1) (mk.msnd e) in
  if j = k - 1 then snds j e else mk.mfst (snds j e)

(* case [i] of the cases [cs] with its values [parts] *)
let build_ctor mk (cs : (string * (string * sty) list) list) i parts =
  let tys = List.map (fun (_, fs) -> core_ty (TyRec fs)) cs in
  let rec inj tys i v =
    match tys with
    | [] | [ _ ] -> v
    | t :: rest -> if i = 0 then mk.minl (sum_ty rest) v else mk.minr t (inj rest (i - 1) v)
  in
  inj tys i (nest_parts mk parts)

(* What a match does, case by case, in the type's order: every case of the
   type gets its branch (the names it binds, with their types, and the
   body), the one written for it or the [_] one. *)
type plan =
  | PEnum of (string * ((string * sty) list * expr)) list
  | PUnion of (string * (string * sty) list * (string * string list * ((string * sty) list * expr))) list
      (* case, its fields, and the branch: the names bound to its values *)
  | PResult of string * string * ((string * sty) list * expr) * ((string * sty) list * expr) (* ok(x), err(e) *)
  | POpt of string * ((string * sty) list * expr) * ((string * sty) list * expr) (* none, some(x) *)

let plan_branches = function
  | PEnum l -> List.map snd l
  | PUnion l -> List.map (fun (_, _, (_, _, b)) -> b) l
  | PResult (_, _, a, b) | POpt (_, a, b) -> [ a; b ]

let match_plan c p (tx : sty) (cases : (string * string list * expr * pos) list) : plan =
  let what, names =
    match tx with
    | TyEnum n when List.mem_assoc n c.enums -> ("enum " ^ n, List.assoc n c.enums)
    | TyEnum n when union_of n <> None -> ("enum " ^ n, List.map fst (Option.get (union_of n)))
    | TyResult _ -> ("result", [ "ok"; "err" ])
    | TyOpt _ -> ("option", [ "none"; "some" ])
    | t -> error p "match by cases needs an enum, an option or a result, but this is a %s" (show_sty t)
  in
  (* every case once, nothing after _, and _ only for cases not written *)
  let seen = Hashtbl.create 8 in
  let rec check = function
    | [] -> ()
    | ("_", vs, _, q) :: rest ->
        if vs <> [] then error q "_ takes no values";
        if rest <> [] then (let _, _, _, q' = List.hd rest in error q' "this case is never reached: _ before it matches everything");
        if List.for_all (Hashtbl.mem seen) names then error q "_ is never reached: every case of %s is matched before it" what
    | (x, _, _, q) :: rest ->
        if not (List.mem x names) then
          error q "%s is not a case of %s (its cases: %s)" x what (String.concat ", " names);
        if Hashtbl.mem seen x then error q "%s is matched twice" x;
        Hashtbl.add seen x ();
        check rest
  in
  check cases;
  let wild = List.find_map (fun (x, _, b, _) -> if x = "_" then Some b else None) cases in
  let missing = List.filter (fun x -> not (Hashtbl.mem seen x)) names in
  if missing <> [] && wild = None then
    error p "this match on %s misses %s: match every case (or say what the rest do with _ => ...)" what
      (String.concat ", " missing);
  let branch x = List.find_map (fun (y, vs, b, q) -> if y = x then Some (vs, b, q) else None) cases in
  (* the names a case binds, with their types *)
  let bind x q vs tys =
    if List.length vs <> List.length tys then
      error q "%s has %d value%s, but %d name%s given" x (List.length tys) (if List.length tys = 1 then "" else "s")
        (List.length vs) (if List.length vs = 1 then " is" else "s are");
    List.filter (fun (v, _) -> v <> "_") (List.combine vs tys)
  in
  let pick x tys =
    match branch x with
    | Some (vs, b, q) -> (vs, (bind x q vs tys, b))
    | None -> (List.map (fun _ -> "_") tys, ([], Option.get wild))
  in
  match tx with
  | TyEnum n when List.mem_assoc n c.enums ->
      PEnum (List.map (fun x -> (x, snd (pick x []))) names)
  | TyEnum n ->
      PUnion (List.map (fun (x, fs) -> let vs, b = pick x (List.map snd fs) in (x, fs, (x, vs, b))) (Option.get (union_of n)))
  | TyResult (a, e) ->
      let xs, okb = pick "ok" [ a ] and es, errb = pick "err" [ e ] in
      PResult (List.hd xs, List.hd es, okb, errb)
  | TyOpt t ->
      let _, nb = pick "none" [] and xs, sb = pick "some" [ t ] in
      POpt (List.hd xs, nb, sb)
  | _ -> assert false

(* the match, given the scrutinee and each branch already built *)
let build_match mk c (scrut : 'e) (plan : plan) (bodies : 'e list) : 'e =
  let m = fresh c "m" in
  let sv = mk.mvar m in
  let name x = if x = "_" then fresh c "u" else x in
  let body =
    match plan with
    | PEnum l ->
        let rec chain = function
          | [ (_, b) ] -> b
          | (x, b) :: rest -> mk.mif (mk.meq_str sv x) b (chain rest)
          | [] -> mk.munit
        in
        chain (List.combine (List.map fst l) bodies)
    | PUnion l ->
        (* the values of a case: its names bound to the parts *)
        let bind_parts e (fs, vs) b =
          let k = List.length fs in
          List.fold_right
            (fun (j, v) acc -> if v = "_" then acc else mk.mlet v (part mk k j e) acc)
            (List.mapi (fun j v -> (j, v)) vs) b
        in
        let rec go e = function
          | [ ((_, fs, (_, vs, _)), b) ] -> bind_parts e (fs, vs) b
          | ((_, fs, (_, vs, _)), b) :: rest ->
              let px = fresh c "p" and py = fresh c "q" in
              mk.mcase e px (bind_parts (mk.mvar px) (fs, vs) b) py (go (mk.mvar py) rest)
          | [] -> mk.munit
        in
        go sv (List.combine l bodies)
    | PResult (x, e, _, _) -> (
        match bodies with [ a; b ] -> mk.mcase sv (name x) a (name e) b | _ -> assert false)
    | POpt (x, _, _) -> ( match bodies with [ a; b ] -> mk.mcase sv (fresh c "u") a (name x) b | _ -> assert false)
  in
  mk.mlet m scrut body

(* ---------- expressions ---------- *)

(* r with (f: e, ...), r of record type [t]: the record whose fields are r's,
   except those given (r is evaluated once) *)
let with_record p (t : sty) (a : expr) (ups : (string * expr) list) : expr =
  match t with
  | TyRec fs ->
      List.iter
        (fun (f, _) ->
          if not (List.mem_assoc f fs) then
            error p "%s has no field %s (its fields: %s)" (show_sty t) f (String.concat ", " (List.map fst fs)))
        ups;
      let w = { e = EVar "%with"; pos = p } in
      let field (f, _) = (f, match List.assoc_opt f ups with Some u -> u | None -> { e = EField (w, f); pos = p }) in
      { e = ELet ("%with", a, { e = ERecord (List.map field fs); pos = p }); pos = p }
  | _ -> error p "only a record can be changed with `with`, but this is a %s" (show_sty t)

(* the steps [elab] has taken since [start_steps], and may take *)
let steps = ref 0
let steps_limit = ref max_later_steps
let start_steps limit = steps := 0; steps_limit := limit

let too_much p =
  error p "with every fn call written out, this comes to more than %d expression nodes (a fn that calls another twice \
           doubles it at each level): keep the results of parts of it in views" max_rule_nodes

(* The nodes of an expression, as a tree; past [limit] it only says so. *)
let nodes_within limit (e : C.expr) =
  let n = ref 0 in
  let exception Over in
  let rec go e =
    incr n;
    if !n > limit then raise Over;
    match e with
    | C.EVar _ | C.EConst _ | C.ENil _ -> ()
    | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> go a
    | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) | C.ELet (_, a, b) -> go a; go b
    | C.EIf (a, b, c) | C.ECase (a, _, b, _, c) | C.EFold (a, b, _, _, c) -> go a; go b; go c
  in
  try go e; Some !n with Over -> None

(* The nodes with each let's value (so each fn's argument) written where it is
   named, as the checkers read a property; [limit] + 1 for any number past it. *)
let nodes_written_out limit (e : C.expr) =
  let sum = List.fold_left (fun n k -> min (limit + 1) (n + k)) 1 in
  let rec go env = function
    | C.EVar x -> Option.value ~default:1 (List.assoc_opt x env)
    | C.EConst _ | C.ENil _ -> 1
    | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> sum [ go env a ]
    | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) -> sum [ go env a; go env b ]
    | C.EIf (a, b, c) -> sum [ go env a; go env b; go env c ]
    | C.ELet (x, a, b) -> let n = go env a in go ((x, n) :: env) b
    | C.ECase (a, x, b, y, c) -> let n = go env a in sum [ n; go ((x, n) :: env) b; go ((y, n) :: env) c ]
    | C.EFold (l, i, x, acc, b) -> sum [ go env l; go env i; go ((x, 1) :: (acc, 1) :: env) b ]
  in
  go [] e

(* True when an expression needs an expected type from context (`[]`, `none`, `ok(x)`, `err(e)`). *)
let rec needs_expect (e : expr) =
  match e.e with
  | EList [] | ENoneInfer | EOkInfer _ | EErrInfer _ | ECall (("ok" | "err"), [ _ ]) -> true
  | EIf (_, a, b) -> needs_expect a && needs_expect b
  | ELet (_, _, b) -> needs_expect b
  | _ -> false

let rec elab ?(expect : sty option) (c : ctx) (env : (string * sty) list) (e : expr) : C.expr * sty =
  let p = e.pos in
  incr steps;
  if !steps > !steps_limit then too_much p;
  let want t (ce, t') (what : expr) =
    if not (fits what t' t) then
      error what.pos "expected %s here but this has type %s%s" (show_sty t) (show_sty t') (html_hint t t');
    ce
  in
  let unrefine = function
    | Some (TyEnum n) -> (match nominal_of n with Some (b, Some _) -> Some b | _ -> Some (TyEnum n))
    | x -> x
  in
  let exp = unrefine expect in
  match e.e with
  | EInt n -> (C.EConst (C.VInt n, C.TInt), TyInt)
  | EStr s -> (C.EConst (C.VStr s, C.TStr), TyStr)
  | EBool b -> (C.EConst (C.VBool b, C.TBool), TyBool)
  | EUnit -> (C.EConst (C.VUnit, C.TUnit), TyUnit)
  | EVar x when enum_of c x <> None -> (C.EConst (C.VStr x, C.TStr), TyEnum (Option.get (enum_of c x)))
  | EVar x when union_case x <> None -> elab ?expect c env { e with e = ECall (x, []) }
  | EVar x -> (
      match List.assoc_opt x env with
      | Some t -> (C.EVar x, t)
      | None ->
          not_a_case c p x;
          error p "unbound variable %s: in a rule, a name is bound by a fact (rel(..., %s, ...)) or by %s = expr \
                   before it is used in a condition, a not, or the head; in a fn, only its parameters and let \
                   names are bound" x x x)
  | EWild -> error p "_ can only be an argument of a relation"
  | ERecord fs ->
      let exp_fs = match exp with Some (TyRec efs) -> Some efs | _ -> None in
      let parts =
        List.map
          (fun (f, a) ->
            let fe = Option.bind exp_fs (List.assoc_opt f) in
            (f, elab ?expect:fe c env a))
          fs
      in
      let rec go = function
        | [ (_, (ca, _)) ] -> ca
        | (_, (ca, _)) :: r -> C.EPair (ca, go r)
        | [] -> C.EConst (C.VUnit, C.TUnit)
      in
      (go parts, TyRec (List.map (fun (f, (_, t)) -> (f, t)) parts))
  | EWith (a, ups) -> elab ?expect c env (with_record p (snd (without_refine_obs (fun () -> elab c env a))) a ups)
  | EField (a, "value") when (match snd (without_refine_obs (fun () -> elab c env a)) with TyEnum n -> nominal_of n <> None | _ -> false) -> (
      (* n.value: a newtype's or refinement's value, as its base type *)
      let ca, ta = elab c env a in
      match ta with TyEnum n -> (ca, fst (Option.get (nominal_of n))) | _ -> assert false)
  | EField (a, f) -> (
      let ca, ta = elab c env a in
      match ta with
      | TyRec fs -> (
          match field_proj fs f ca with
          | Some (ce, t, _) -> (ce, t)
          | None -> error p "%s has no field %s (its fields: %s)" (show_sty ta) f (String.concat ", " (List.map fst fs)))
      | _ -> error p "only records have fields, but this is a %s" (show_sty ta))
  | ENone t ->
      check_sty c p t;
      (C.EInl (core_ty t, C.EConst (C.VUnit, C.TUnit)), TyOpt t)
  | ENoneInfer -> (
      match exp with
      | Some (TyOpt t) ->
          check_sty c p t;
          (C.EInl (core_ty t, C.EConst (C.VUnit, C.TUnit)), TyOpt t)
      | _ -> error p "cannot infer the element type of none here; write none<T> (e.g. none<int> or none<str>)")
  | EMatch (x, a, y, b) -> (
      let cx, tx = elab c env x in
      match tx with
      | TyOpt t ->
          let (ca, ta), obs_a, (cb, tb), obs_b =
            if expect <> None || not (needs_expect a) then begin
              let (ca, ta), obs_a = with_refine_obs (fun () -> elab ?expect c env a) in
              let exp_b = match expect with Some _ -> expect | None -> Some ta in
              let (cb, tb), obs_b = with_refine_obs (fun () -> elab ?expect:exp_b c ((y, t) :: env) b) in
              ((ca, ta), obs_a, (cb, tb), obs_b)
            end
            else begin
              let (cb, tb), obs_b = with_refine_obs (fun () -> elab c ((y, t) :: env) b) in
              let (ca, ta), obs_a = with_refine_obs (fun () -> elab ~expect:tb c env a) in
              ((ca, ta), obs_a, (cb, tb), obs_b)
            end
          in
          let res_t = if fits b tb ta then ta else if fits a ta tb then tb else ta in
          if not (fits a ta res_t && fits b tb res_t) then
            error b.pos "the cases of a match must have one type, but none gives %s and some gives %s" (show_sty ta) (show_sty tb);
          let t_true = C.EConst (C.VBool true, C.TBool) in
          emit_refine_obs (List.map (fun (rn, rp, ob) -> (rn, rp, C.ECase (cx, "_", ob, y, t_true))) obs_a);
          emit_refine_obs (List.map (fun (rn, rp, ob) -> (rn, rp, C.ECase (cx, "_", t_true, y, ob))) obs_b);
          (C.ECase (cx, "_", ca, y, cb), res_t)
      | _ -> error x.pos "match needs an option, but this is a %s" (show_sty tx))
  | EOk (te, a) ->
      check_sty c p te;
      let exp_a = match exp with Some (TyResult (tt, _)) -> Some tt | _ -> None in
      let ca, ta = elab ?expect:exp_a c env a in
      (C.EInl (core_ty te, ca), TyResult (ta, te))
  | EErr (tt, a) ->
      check_sty c p tt;
      let exp_a = match exp with Some (TyResult (_, te)) -> Some te | _ -> None in
      let ca, ta = elab ?expect:exp_a c env a in
      (C.EInr (core_ty tt, ca), TyResult (tt, ta))
  | EOkInfer a -> (
      match exp with
      | Some (TyResult (tt, te)) ->
          check_sty c p te;
          let ca, ta = elab ~expect:tt c env a in
          let ca = want tt (ca, ta) a in
          (C.EInl (core_ty te, ca), TyResult (tt, te))
      | _ -> error p "cannot infer the error type of ok(...) here; write ok<E>(...) (e.g. ok<str>(x))")
  | EErrInfer a -> (
      match exp with
      | Some (TyResult (tt, te)) ->
          check_sty c p tt;
          let ca, ta = elab ~expect:te c env a in
          let ca = want te (ca, ta) a in
          (C.EInr (core_ty tt, ca), TyResult (tt, te))
      | _ -> error p "cannot infer the ok type of err(...) here; write err<T>(...) (e.g. err<int>(e))")
  | EMatchCases (x, cases) ->
      let cx, tx = elab c env x in
      let plan = match_plan c x.pos tx cases in
      let pbs = plan_branches plan in
      (* Infer branch type from context or the first branch that doesn't need expect *)
      let branch_exp =
        match expect with
        | Some _ as e -> e
        | None ->
            List.find_map
              (fun (vs, body) ->
                if needs_expect body then None
                else try Some (snd (without_refine_obs (fun () -> elab c (vs @ env) body))) with Ast.Error _ -> None)
              pbs
      in
      (* the branches have one type (a literal branch beside an html one is html) *)
      let branches_obs =
        List.map (fun (vs, body) -> let r, obs = with_refine_obs (fun () -> elab ?expect:branch_exp c (vs @ env) body) in (body, r, obs))
          pbs
      in
      let t =
        List.fold_left (fun t (b, (_, tb), _) -> if fits b tb t then t else tb)
          (let _, (_, tb0), _ = List.hd branches_obs in tb0)
          branches_obs
      in
      List.iter
        (fun ((b : expr), (_, tb), _) ->
          if not (fits b tb t) then error b.pos "the cases of a match must have one type, but this one is a %s and another a %s" (show_sty tb) (show_sty t))
        branches_obs;
      let t_true = C.EConst (C.VBool true, C.TBool) in
      let n_br = List.length branches_obs in
      List.iteri
        (fun idx (_, _, obs) ->
          emit_refine_obs
            (List.map
               (fun (rn, rp, ob) ->
                 let arms = List.init n_br (fun j -> if j = idx then ob else t_true) in
                 (rn, rp, build_match core_mk c cx plan arms))
               obs))
        branches_obs;
      (build_match core_mk c cx plan (List.map (fun (_, (cb, _), _) -> cb) branches_obs), t)
  | EUn ("!", a) -> (C.EUn (C.ONot, want TyBool (elab ~expect:TyBool c env a) a), TyBool)
  | EUn ("-", a) -> (C.EUn (C.ONeg, want TyInt (elab ~expect:TyInt c env a) a), TyInt)
  | EUn ("not", _) ->
      error p "not is for facts in a rule body (not fact(...), or not (a(x), b(x))); in an expression write !(condition)"
  | EUn (op, _) -> error p "unknown operator %s" op
  | EBin (op, a, b) -> (
      match op with
      | "==" | "!=" ->
          let ((ca, ta), (cb, tb)) =
            if needs_expect a && not (needs_expect b) then
              let rb = elab c env b in
              (elab ~expect:(snd rb) c env a, rb)
            else if needs_expect b && not (needs_expect a) then
              let ra = elab c env a in
              (ra, elab ~expect:(snd ra) c env b)
            else (elab c env a, elab c env b)
          in
          if ta <> tb && not (fits a ta tb || fits b tb ta) then
            error p "cannot compare a %s with a %s" (show_sty ta) (show_sty tb);
          let eq = C.EBin (C.OEq, ca, cb) in
          ((if op = "==" then eq else C.EUn (C.ONot, eq)), TyBool)
      | "::" ->
          let exp_elem = match exp with Some (TyList te) -> Some te | _ -> None in
          let ca, ta = elab ?expect:exp_elem c env a in
          let cb, tb = elab ~expect:(TyList ta) c env b in
          if not (fits_ty tb (TyList ta)) then
            error b.pos "the tail of :: must be a list<%s>, but this is a %s" (show_sty ta) (show_sty tb);
          (C.ECons (ca, cb), TyList ta)
      | _ ->
          let ((_, ta) as ra) = elab c env a and ((_, tb) as rb) = elab c env b in
          let both t = (want t ra a, want t rb b) in
          match op with
          | "+" | "-" | "*" | "/" | "%" ->
              if op = "+" && (ta = TyStr || tb = TyStr) then
                error p "+ adds numbers; join strings with ++ (and turn a number into a string with show(n))";
              let ca, cb = both TyInt in
              let o =
                match op with
                | "+" -> C.OAdd
                | "-" -> C.OSub
                | "*" -> C.OMul
                | "/" -> C.ODiv
                | _ -> C.OMod
              in
              (C.EBin (o, ca, cb), TyInt)
          | "++" when ta = TyHtml || tb = TyHtml ->
              let side (ce, t) (x : expr) =
                if not (fits x t TyHtml) then
                  error x.pos
                    "this is a %s, joined to html: write text(...) to put it in as text (escaped), or raw(...) to say it is HTML you trust"
                    (show_sty t);
                ce
              in
              (C.EBin (C.OConcat, side ra a, side rb b), TyHtml)
          | "++" ->
              let ca, cb = both TyStr in
              (C.EBin (C.OConcat, ca, cb), TyStr)
          | "&&" | "||" ->
              let ca, cb = both TyBool in
              (C.EBin ((if op = "&&" then C.OAnd else C.OOr), ca, cb), TyBool)
          | "<" | "<=" | ">" | ">=" ->
              let ca, cb = both TyInt in
              let r =
                match op with
                | "<" -> C.EBin (C.OLt, ca, cb)
                | "<=" -> C.EBin (C.OLe, ca, cb)
                | ">" -> C.EBin (C.OLt, cb, ca)
                | _ -> C.EBin (C.OLe, cb, ca)
              in
              (r, TyBool)
          | _ -> error p "unknown operator %s" op)
  | ETuple es ->
      let rec go exp_t = function
        | [ a ] -> elab ?expect:exp_t c env a
        | a :: rest ->
            let ea, er = match exp_t with Some (TyPair (t1, t2)) -> (Some t1, Some t2) | _ -> (None, None) in
            let ca, ta = elab ?expect:ea c env a in
            let cr, tr = go er rest in
            (C.EPair (ca, cr), TyPair (ta, tr))
        | [] -> assert false
      in
      go exp es
  | EProj (a, n) -> (
      let ca, ta = elab c env a in
      match (ta, n) with
      | TyPair (t1, _), 0 -> (C.EFst ca, t1)
      | TyPair (_, t2), 1 -> (C.ESnd ca, t2)
      | TyPair _, _ -> error p "pairs only have .0 and .1 (tuples nest: (a, b, c) is (a, (b, c)))"
      | _ -> error p "only pairs have .%d, but this is a %s" n (show_sty ta))
  | EList [] -> (
      match exp with
      | Some (TyList t) ->
          ignore (type_size p t);
          (C.ENil (core_ty t), TyList t)
      | _ -> error p "write an empty list as nil<T> (or use [] where its list type is known)")
  | EList es ->
      let exp_elem = match exp with Some (TyList t) -> Some t | _ -> None in
      let elem_ty =
        match exp_elem with
        | Some _ as t -> t
        | None ->
            List.find_map
              (fun a -> if needs_expect a then None else Some (snd (without_refine_obs (fun () -> elab c env a))))
              es
      in
      let ces = List.map (elab ?expect:elem_ty c env) es in
      let t = snd (List.hd ces) in
      List.iter2
        (fun (_, t') (a : expr) ->
          if not (fits a t' t) then
            error a.pos "list elements must all be %s, but this one is %s" (show_sty t)
              (show_sty t'))
        ces es;
      ( List.fold_right (fun (ce, _) acc -> C.ECons (ce, acc)) ces (C.ENil (core_ty t)),
        TyList t )
  | ENil t -> ignore (type_size p t); (C.ENil (core_ty t), TyList t)
  | EIf (cnd, a, b) ->
      let cc = want TyBool (elab ~expect:TyBool c env cnd) cnd in
      let (ca, ta), obs_a, (cb, tb), obs_b =
        if expect <> None || not (needs_expect a) then begin
          let (ca, ta), obs_a = with_refine_obs (fun () -> elab ?expect c env a) in
          let exp_b = match expect with Some _ -> expect | None -> Some ta in
          let (cb, tb), obs_b = with_refine_obs (fun () -> elab ?expect:exp_b c env b) in
          ((ca, ta), obs_a, (cb, tb), obs_b)
        end
        else if not (needs_expect b) then begin
          let (cb, tb), obs_b = with_refine_obs (fun () -> elab c env b) in
          let (ca, ta), obs_a = with_refine_obs (fun () -> elab ~expect:tb c env a) in
          ((ca, ta), obs_a, (cb, tb), obs_b)
        end
        else
          (* Handle e.g. `if c then ok(x) else err("e")` when neither side alone knows both halves *)
          match (a.e, b.e) with
          | (EOkInfer x | ECall ("ok", [ x ])), (EErrInfer y | ECall ("err", [ y ]))
            when not (List.mem_assoc "ok" c.fns || List.mem_assoc "err" c.fns) ->
              let (_, tx) = without_refine_obs (fun () -> elab c env x) in
              let (_, ty) = without_refine_obs (fun () -> elab c env y) in
              let rt = TyResult (tx, ty) in
              let ra, oa = with_refine_obs (fun () -> elab ~expect:rt c env a) in
              let rb, ob = with_refine_obs (fun () -> elab ~expect:rt c env b) in
              (ra, oa, rb, ob)
          | (EErrInfer y | ECall ("err", [ y ])), (EOkInfer x | ECall ("ok", [ x ]))
            when not (List.mem_assoc "ok" c.fns || List.mem_assoc "err" c.fns) ->
              let (_, tx) = without_refine_obs (fun () -> elab c env x) in
              let (_, ty) = without_refine_obs (fun () -> elab c env y) in
              let rt = TyResult (tx, ty) in
              let ra, oa = with_refine_obs (fun () -> elab ~expect:rt c env a) in
              let rb, ob = with_refine_obs (fun () -> elab ~expect:rt c env b) in
              (ra, oa, rb, ob)
          | _ ->
              let ra, oa = with_refine_obs (fun () -> elab ?expect c env a) in
              let rb, ob = with_refine_obs (fun () -> elab ?expect c env b) in
              (ra, oa, rb, ob)
      in
      (* the branches have one type; a literal branch beside an html one is html *)
      let t = if fits b tb ta then ta else if fits a ta tb then tb else ta in
      ignore (want t (cb, tb) b);
      ignore (want t (ca, ta) a);
      let t_true = C.EConst (C.VBool true, C.TBool) in
      emit_refine_obs (List.map (fun (rn, rp, ob) -> (rn, rp, C.EIf (cc, ob, t_true))) obs_a);
      emit_refine_obs (List.map (fun (rn, rp, ob) -> (rn, rp, C.EIf (cc, t_true, ob))) obs_b);
      (C.EIf (cc, ca, cb), t)
  | ELet (x, a, b) ->
      let ca, ta = elab c env a in
      let (cb, tb), obs_b = with_refine_obs (fun () -> elab ?expect c ((x, ta) :: env) b) in
      emit_refine_obs (List.map (fun (rn, rp, ob) -> (rn, rp, bind_let x ca ob)) obs_b);
      (bind_let x ca cb, tb)
  | EFold (l, i, x, acc, b) ->
      let cl, tl = elab c env l in
      let te =
        match tl with
        | TyList te -> te
        | _ -> error l.pos "fold needs a list, but this is a %s" (show_sty tl)
      in
      let ci, ti = elab ?expect c env i in
      let cb, obs_b = with_refine_obs (fun () -> want ti (elab ~expect:ti c ((x, te) :: (acc, ti) :: env) b) b) in
      emit_fold_obs c x acc obs_b;
      let x' = bound_name x and acc' = bound_name acc in
      (C.EFold (cl, ci, x', acc', rename_free acc acc' (rename_free x x' cb)), ti)
  | EFoldl (l, i, x, acc, b) ->
      let cl, tl = elab c env l in
      let te =
        match tl with
        | TyList te -> te
        | _ -> error l.pos "foldl needs a list, but this is a %s" (show_sty tl)
      in
      let ci, ti = elab ?expect c env i in
      let cb, obs_b = with_refine_obs (fun () -> want ti (elab ~expect:ti c ((x, te) :: (acc, ti) :: env) b) b) in
      emit_fold_obs c x acc obs_b;
      let x' = bound_name x and acc' = bound_name acc in
      (C.EFold (C.EUn (C.ORev, cl), ci, x', acc', rename_free acc acc' (rename_free x x' cb)), ti)
  | ECall (f, args) -> elab_call ?expect c env p f args
  | ENamed _ | ERest -> error p "col: e and .. are only arguments of an atom of a declared relation"

and elab_call ?(expect : sty option) c env p f args =
  let arity n =
    if List.length args <> n then
      error p "%s takes %d argument%s but %d were given" f n (if n = 1 then "" else "s")
        (List.length args)
  in
  let arg i t =
    let a = List.nth args i in
    let ca, ta = elab ~expect:t c env a in
    if not (fits a ta t) then error a.pos "%s expects a %s here but this is a %s%s" f (show_sty t) (show_sty ta) (html_hint t ta);
    ca
  in
  match f with
  | _ when union_case f <> None ->
      (* Rect(2, 3): a case with its values *)
      let n, i, fs, cs = Option.get (union_case f) in
      if List.length args <> List.length fs then
        error p "%s has %d value%s (%s) but %d %s given" f (List.length fs) (if List.length fs = 1 then "" else "s")
          (String.concat ", " (List.map fst fs)) (List.length args) (if List.length args = 1 then "was" else "were");
      let parts = List.mapi (fun j (_, t) -> arg j t) fs in
      (build_ctor core_mk cs i parts, TyEnum n)
  | _ when nominal_of f <> None ->
      (* UserId(5), Title(t): a value of the base type, as the newtype; a
         refinement's condition is proved at every construction site (including
         inside option<T>, list<T>, result<T, E>, tuples, records, and fns)
         and on every direct column that holds one. *)
      arity 1;
      let base, pred_opt = Option.get (nominal_of f) in
      let ca = arg 0 base in
      (match pred_opt with
       | Some pred when !refine_obs_hook <> None ->
           let cpred, _ = without_refine_obs (fun () -> elab c [ ("value", base) ] pred) in
           emit_refine_obs [ (f, p, bind_let "value" ca cpred) ]
       | _ -> ());
      (ca, TyEnum f)
  | "%stack_int" ->
      let a = List.hd args in
      let value, ty = elab c env a in
      if not (fits a ty TyInt) then error a.pos "this scratch access expects an integer, but this expression has type %s" (show_sty ty);
      (value, TyInt)
  | "show" -> arity 1; (C.EUn (C.OShow, arg 0 TyInt), TyStr)
  | "escape" -> arity 1; (C.EUn (C.OEscape, arg 0 TyStr), TyStr)
  | "len" -> (
      arity 1;
      let a = List.hd args in
      let ca, ta = elab c env a in
      match ta with
      | TyList _ ->
          (* Overloaded len(xs) for lists: counts elements via fold *)
          let zero = C.EConst (C.VInt (Zint.z_of_int 0), C.TInt) in
          let one = C.EConst (C.VInt (Zint.z_of_int 1), C.TInt) in
          (C.EFold (ca, zero, "%len_x", "%len_n", C.EBin (C.OAdd, C.EVar "%len_n", one)), TyInt)
      | _ ->
          if not (fits a ta TyStr) then
            error a.pos "len expects a str or list<T> here but this is a %s" (show_sty ta);
          (C.EUn (C.OStrLen, ca), TyInt))
  | "join" -> (
      arity 1;
      (* a list of html joins into html *)
      match snd (without_refine_obs (fun () -> elab c env (List.hd args))) with
      | TyList TyHtml -> (C.EUn (C.OJoin, arg 0 (TyList TyHtml)), TyHtml)
      | _ -> (C.EUn (C.OJoin, arg 0 (TyList TyStr)), TyStr))
  | "text" -> arity 1; (C.EUn (C.OEscape, arg 0 TyStr), TyHtml)
  | "raw" -> arity 1; (arg 0 TyStr, TyHtml)
  | "int" ->
      (* some(n) only for n's own decimal text (show(n) == s): "12x", "007",
         "-0" and "" are none, not a number made up from part of them *)
      arity 1;
      let s = arg 0 TyStr in
      if not !sandbox then (int_of_str s, TyOpt TyInt)
      else
        let text = "%int" in
        let fits = List.map (fun g -> fst (elab c ((text, TyStr) :: env) g)) (fits_int p { e = EVar text; pos = p }) in
        let none = C.EInl (C.TInt, C.EConst (C.VUnit, C.TUnit)) in
        (bind_let text s (List.fold_right (fun g rest -> C.EIf (g, rest, none)) fits (int_of_str (C.EVar text))), TyOpt TyInt)
  | "some" ->
      arity 1;
      let exp_inner = match expect with Some (TyOpt t) -> Some t | _ -> None in
      let ca, ta = elab ?expect:exp_inner c env (List.hd args) in
      (C.EInr (C.TUnit, ca), TyOpt ta)
  | "ok" when not (List.mem_assoc "ok" c.fns) -> (
      arity 1;
      let a = List.hd args in
      match expect with
      | Some (TyResult (tt, te)) ->
          check_sty c p te;
          let ca, ta = elab ~expect:tt c env a in
          if not (fits a ta tt) then
            error a.pos "expected %s here but this has type %s%s" (show_sty tt) (show_sty ta) (html_hint tt ta);
          (C.EInl (core_ty te, ca), TyResult (tt, te))
      | _ -> error p "cannot infer the error type of ok(...) here; write ok<E>(...) (e.g. ok<str>(x))")
  | "err" when not (List.mem_assoc "err" c.fns) -> (
      arity 1;
      let a = List.hd args in
      match expect with
      | Some (TyResult (tt, te)) ->
          check_sty c p tt;
          let ca, ta = elab ~expect:te c env a in
          if not (fits a ta te) then
            error a.pos "expected %s here but this has type %s%s" (show_sty te) (show_sty ta) (html_hint te ta);
          (C.EInr (core_ty tt, ca), TyResult (tt, te))
      | _ -> error p "cannot infer the ok type of err(...) here; write err<T>(...) (e.g. err<int>(e))")
  | "chars" -> arity 1; (C.EUn (C.OChars, arg 0 TyStr), TyList TyStr)
  | "lower" -> arity 1; (C.EUn (C.OLower, arg 0 TyStr), TyStr)
  | "upper" -> arity 1; (C.EUn (C.OUpper, arg 0 TyStr), TyStr)
  | "sha256" -> arity 1; (C.EUn (C.OSha256, arg 0 TyStr), TyStr)
  | "hmac_sha256" ->
      arity 2;
      let key = arg 0 TyStr in
      (C.EBin (C.OHmac, key, arg 1 TyStr), TyStr)
  | "password_hash" ->
      arity 2;
      let pw = arg 0 TyStr in
      (C.EBin (C.OPwHash, pw, arg 1 TyStr), TyStr)
  | "length" -> arity 1; (C.EUn (C.OCharLen, arg 0 TyStr), TyInt)
  | "%parse_int" -> arity 1; (C.EUn (C.OParseInt, arg 0 TyStr), TyInt)
  | ("safe_div" | "safe_mod") as f ->
      (* none for a divisor of 0, which x / d and x % d give a value for (0, and x) *)
      arity 2;
      let a = arg 0 TyInt and d = arg 1 TyInt in
      let zero = C.EConst (C.VInt (Zint.z_of_int 0), C.TInt) in
      ( C.EIf
          ( C.EBin (C.OEq, d, zero),
            C.EInl (C.TInt, C.EConst (C.VUnit, C.TUnit)),
            C.EInr (C.TUnit, C.EBin ((if f = "safe_div" then C.ODiv else C.OMod), a, d)) ),
        TyOpt TyInt )
  | ("checked_add" | "checked_sub") as f ->
      (* none<int> when the result leaves in_range_62, [-2^62, 2^62 - 1]. Wasm
         stops at an operation whose result does, so there is room for it
         before it is done: a + b <= hi is asked as a <= hi - b (b > 0). *)
      arity 2;
      let a = arg 0 TyInt and b = arg 1 TyInt in
      let z n = C.EConst (C.VInt (Z.of_string n), C.TInt) in
      let lo = z "-4611686018427387904" and hi = z "4611686018427387903" and zero = z "0" in
      let va = C.EVar "%chk_a" and vb = C.EVar "%chk_b" and vr = C.EVar "%chk_r" in
      let bin o x y = C.EBin (o, x, y) in
      let op, room =
        if f = "checked_add" then
          (C.OAdd, C.EIf (bin C.OLt zero vb, bin C.OLe va (bin C.OSub hi vb), bin C.OLe (bin C.OSub lo vb) va))
        else (C.OSub, C.EIf (bin C.OLt vb zero, bin C.OLe va (bin C.OAdd hi vb), bin C.OLe (bin C.OAdd lo vb) va))
      in
      let none_i = C.EInl (C.TInt, C.EConst (C.VUnit, C.TUnit)) in
      let in_bounds = bin C.OAnd (bin C.OLe lo vr) (bin C.OLe vr hi) in
      ( C.ELet
          ( "%chk_a", a,
            C.ELet
              ( "%chk_b", b,
                C.EIf (room, C.ELet ("%chk_r", bin op va vb, C.EIf (in_bounds, C.EInr (C.TUnit, vr), none_i)), none_i) ) ),
        TyOpt TyInt )
  | "checked_neg" ->
      arity 1;
      let a = arg 0 TyInt in
      let lo = C.EConst (C.VInt (Z.of_string "-4611686018427387904"), C.TInt) in
      let va = C.EVar "%chk_a" and vr = C.EVar "%chk_r" in
      let none_i = C.EInl (C.TInt, C.EConst (C.VUnit, C.TUnit)) in
      ( C.ELet
          ( "%chk_a", a,
            C.EIf
              ( C.EBin (C.OLt, lo, va),
                C.ELet ("%chk_r", C.EUn (C.ONeg, va), C.EIf (C.EBin (C.OLe, lo, vr), C.EInr (C.TUnit, vr), none_i)),
                none_i ) ),
        TyOpt TyInt )
  | "checked_mul" ->
      (* Overflow-safe even in Wasm i64: tests magnitude via division before multiplying.
         All constants lie strictly inside in_range_62 [-2^62, 2^62 - 1]. *)
      arity 2;
      let a = arg 0 TyInt and b = arg 1 TyInt in
      let z n = C.EConst (C.VInt (Z.of_string n), C.TInt) in
      let zero = z "0" and one = z "1" in
      let lo = z "-4611686018427387904" and hi = z "4611686018427387903" in
      let none_i = C.EInl (C.TInt, C.EConst (C.VUnit, C.TUnit)) in
      let some_i e = C.EInr (C.TUnit, e) in
      let va = C.EVar "%chk_a" and vb = C.EVar "%chk_b" in
      let vaa = C.EVar "%chk_aa" and vab = C.EVar "%chk_ab" and vq = C.EVar "%chk_q" in
      let is_neg =
        C.EBin
          ( C.OOr,
            C.EBin (C.OAnd, C.EBin (C.OLt, va, zero), C.EBin (C.OLt, zero, vb)),
            C.EBin (C.OAnd, C.EBin (C.OLt, zero, va), C.EBin (C.OLt, vb, zero)) )
      in
      (* |a| |b| <= hi, or one more where the product is negative: asked of
         |a| - 1, since the limit itself can be 2^62 (b = -1) *)
      let fits =
        C.EBin
          ( C.OOr,
            C.EBin (C.OLe, vaa, vq),
            C.EBin
              ( C.OAnd,
                is_neg,
                C.EBin
                  ( C.OAnd,
                    C.EBin (C.OEq, C.EBin (C.OMod, hi, vab), C.EBin (C.OSub, vab, one)),
                    C.EBin (C.OLe, C.EBin (C.OSub, vaa, one), vq) ) ) )
      in
      let body =
        C.EIf
          ( C.EBin (C.OOr, C.EBin (C.OEq, va, zero), C.EBin (C.OEq, vb, zero)),
            some_i zero,
            C.EIf
              ( C.EBin (C.OEq, va, one),
                some_i vb,
                C.EIf
                  ( C.EBin (C.OEq, vb, one),
                    some_i va,
                    C.EIf
                      ( C.EBin (C.OOr, C.EBin (C.OEq, va, lo), C.EBin (C.OEq, vb, lo)),
                        none_i,
                        C.ELet
                          ( "%chk_aa",
                            C.EIf (C.EBin (C.OLt, va, zero), C.EUn (C.ONeg, va), va),
                            C.ELet
                              ( "%chk_ab",
                                C.EIf (C.EBin (C.OLt, vb, zero), C.EUn (C.ONeg, vb), vb),
                                C.ELet
                                  ( "%chk_q",
                                    C.EBin (C.ODiv, hi, vab),
                                    C.EIf
                                      ( fits,
                                        some_i (C.EBin (C.OMul, va, vb)),
                                        none_i ) ) ) ) ) ) ) )
      in
      (C.ELet ("%chk_a", a, C.ELet ("%chk_b", b, body)), TyOpt TyInt)
  | "starts_with" ->
      arity 2;
      let s = arg 0 TyStr in
      (C.EBin (C.OPrefix, arg 1 TyStr, s), TyBool)
  (* byte strings: positions count bytes from 0 (Expr.v, "Byte strings") *)
  | "slice" ->
      arity 3;
      let s = arg 0 TyStr in
      let i = arg 1 TyInt in
      let n = arg 2 TyInt in
      (C.EBin (C.OSlice, s, C.EPair (i, n)), TyStr)
  | "slice_chars" ->
      arity 3;
      let s = arg 0 TyStr in
      let i = arg 1 TyInt in
      let n = arg 2 TyInt in
      (C.EBin (C.OSliceChars, s, C.EPair (i, n)), TyStr)
  | "byte" ->
      arity 2;
      let s = arg 0 TyStr in
      (C.EBin (C.OByte, s, arg 1 TyInt), TyInt)
  | "from_byte" -> arity 1; (C.EUn (C.OFromByte, arg 0 TyInt), TyStr)
  | "find" ->
      (* find(s, sub) is find(s, sub, 0) *)
      if List.length args <> 2 && List.length args <> 3 then
        error p "find takes 2 or 3 arguments but %d were given" (List.length args);
      let s = arg 0 TyStr in
      let sub = arg 1 TyStr in
      let from = if List.length args = 3 then arg 2 TyInt else C.EConst (C.VInt (Z.of_int 0), C.TInt) in
      (C.EBin (C.OFind, s, C.EPair (sub, from)), TyInt)
  | "split" ->
      arity 2;
      let s = arg 0 TyStr in
      (C.EBin (C.OSplit, s, arg 1 TyStr), TyList TyStr)
  | "repeat" ->
      arity 2;
      let s = arg 0 TyStr in
      (C.EBin (C.ORepeat, s, arg 1 TyInt), TyStr)
  | "rev" -> (
      arity 1;
      let cl, tl = elab c env (List.hd args) in
      match tl with
      | TyList _ -> (C.EUn (C.ORev, cl), tl)
      | _ -> error p "rev takes a list, but this is a %s" (show_sty tl))
  | "collect" -> error p "collect(...) can only be the last argument of a rule head"
  | "enumerate" -> (
      (* enumerate(l): l's elements with their positions from 0, [(0, a), (1, b)],
         as two folds (fold takes a list from its last element). The key
         checker knows this shape (Static.enum_shape: positions are unique,
         so a position determines its element). Its names are always the
         same, so enumerate of the same list in two rules is the same
         expression; none of them can capture a name of the list's
         expression (user names and fresh ones never are these, and an
         inner enumerate binds its own). *)
      arity 1;
      let cl, tl = elab c env (List.hd args) in
      match tl with
      | TyList te ->
          let n = "%en" and x = "%ex" and a = "%ea" in
          let int k = C.EConst (C.VInt (Z.of_int k), C.TInt) in
          let count = C.EFold (cl, int 0, x, a, C.EBin (C.OAdd, C.EVar a, int 1)) in
          let pairs =
            C.EFold
              ( cl,
                C.EPair (C.EBin (C.OSub, C.EVar n, int 1), C.ENil (C.TProd (C.TInt, core_ty te))),
                x,
                a,
                C.EPair
                  ( C.EBin (C.OSub, C.EFst (C.EVar a), int 1),
                    C.ECons (C.EPair (C.EFst (C.EVar a), C.EVar x), C.ESnd (C.EVar a)) ) )
          in
          (C.ELet (n, count, C.ESnd pairs), TyList (TyPair (TyInt, te)))
      | _ -> error p "enumerate takes a list, but this is a %s" (show_sty tl))
  | _ -> (
      if List.mem_assoc f c.rels then
        error p "%s is a relation; relations can only appear as literals in a rule body" f;
      match List.assoc_opt f c.fns with
      | None ->
          error p "unknown function %s: no fn, builtin or declared relation has this name \
                   (a relation must be declared, e.g. view %s(rid: int, x: str), and is used only as a \
                   literal in a rule body, never inside an expression)" f f
      | Some (tparams, params, body, _) ->
          if List.mem f c.calling then error p "function %s calls itself; functions cannot recurse" f;
          arity (List.length params);
          let elabed_args = List.map (elab c env) args in
          let params, body = instantiate_fn p f tparams params body (List.map snd elabed_args) in
          (* Check argument compatibility against instantiated parameter types *)
          let cargs =
            List.mapi
              (fun i (_, t) ->
                let a = List.nth args i in
                let ca, ta = List.nth elabed_args i in
                if not (fits a ta t) then
                  error a.pos "%s expects a %s here but this is a %s%s" f (show_sty t) (show_sty ta) (html_hint t ta);
                ca)
              params
          in
          c.calling <- f :: c.calling;
          let (cbody, tbody), obs_b = with_refine_obs (fun () -> elab c params body) in
          c.calling <- List.tl c.calling;
          let pname x = "%." ^ f ^ "." ^ x in
          let wrap_fn_expr e =
            let e' = List.fold_left (fun b (x, _) -> rename_free x (pname x) b) e params in
            List.fold_right2 (fun (x, _) ca acc -> C.ELet (pname x, ca, acc)) params cargs e'
          in
          emit_refine_obs (List.map (fun (rn, rp, ob) -> (rn, rp, wrap_fn_expr ob)) obs_b);
          (wrap_fn_expr cbody, tbody))



(* A value worked out by the compiler: a few lines can ask for more text than a machine holds. *)
let max_constant_steps = 100_000_000
let eval_constant ce = match C.eval_b [] ce max_constant_steps with C.ROk (v, _) -> Some v | _ -> None

let constant_value c (e : expr) (t : sty) : C.value =
  let (ce, t'), obs = with_refine_obs (fun () -> elab c [] e) in
  if not (fits e t' t) then error e.pos "expected %s here but this has type %s" (show_sty t) (show_sty t');
  List.iter
    (fun (rn, rp, ob) ->
      match eval_constant ob with
      | Some (C.VBool true) -> ()
      | _ -> error rp "initial value violates refinement %s" rn)
    obs;
  match eval_constant ce with
  | Some v -> v
  | None -> error e.pos "this constant does not evaluate (or takes more than %d steps or bytes)" max_constant_steps

(* ---------- the surface tree, for the verified translation ----------

   A property's conditions go to the checkers through Surface.sxtr, proved to
   mean what the surface language says (Surface.tr_eval): [surf] only copies
   the program's tree, with the operators as written and calls not inlined.
   [elab] has type-checked the expression already; types are only needed for
   the annotations of constants and empty lists (which the verified checker
   checks again, with the rest). *)
let surf_bin = function
  | "+" -> C.SAdd | "-" -> C.SSub | "*" -> C.SMul | "/" -> C.SDiv | "%" -> C.SMod
  | "<" -> C.SLt | "<=" -> C.SLe | ">" -> C.SGt | ">=" -> C.SGe | "==" -> C.SEq | "!=" -> C.SNe
  | "&&" -> C.SAnd | "||" -> C.SOr | "++" -> C.SConcat
  | op -> failwith ("surf: operator " ^ op)

(* the names [elab_call] takes as built-ins, before the program's functions *)
let builtin_names =
  [ "show"; "escape"; "len"; "join"; "text"; "raw"; "int"; "some"; "chars"; "lower"; "upper"; "length";
    "starts_with"; "collect"; "collect0"; "count0"; "sum0"; "enumerate"; "slice"; "slice_chars"; "byte"; "u8_at";
    "bounded_iter"; "from_byte"; "find"; "split"; "repeat"; "rev"; "sha256"; "hmac_sha256"; "password_hash";
    "checked_add"; "checked_sub"; "checked_mul"; "checked_neg" ]

let builtin_un = function
  | "show" -> Some C.OShow | "escape" -> Some C.OEscape | "len" -> Some C.OStrLen | "join" -> Some C.OJoin
  | "chars" -> Some C.OChars | "lower" -> Some C.OLower | "upper" -> Some C.OUpper | "length" -> Some C.OCharLen
  | "from_byte" -> Some C.OFromByte | "rev" -> Some C.ORev | "sha256" -> Some C.OSha256
  | _ -> None

let rec surf ?(expect : sty option) (c : ctx) (env : (string * sty) list) (e : expr) : C.sexpr =
  let s = surf c env in
  let exp = match expect with
    | Some (TyEnum n) -> (match nominal_of n with Some (b, Some _) -> Some b | _ -> Some (TyEnum n))
    | x -> x
  in
  match e.e with
  | EInt n -> C.SConst (C.VInt n, C.TInt)
  | EStr x -> C.SConst (C.VStr x, C.TStr)
  | EBool b -> C.SConst (C.VBool b, C.TBool)
  | EUnit -> C.SConst (C.VUnit, C.TUnit)
  | EVar x when enum_of c x <> None -> C.SConst (C.VStr x, C.TStr)
  | EVar x when union_case x <> None -> surf ?expect c env { e with e = ECall (x, []) }
  | EVar x -> C.SVar x
  | ERecord fs ->
      let rec go = function [ (_, a) ] -> s a | (_, a) :: r -> C.SPair (s a, go r) | [] -> C.SConst (C.VUnit, C.TUnit) in
      go fs
  | EWith (a, ups) -> surf ?expect c env (with_record e.pos (snd (elab c env a)) a ups)
  | ECall (f, args) when union_case f <> None ->
      let _, i, fs, cs = Option.get (union_case f) in
      build_ctor surf_mk cs i (List.map2 (fun (_, t) a -> surf ~expect:t c env a) fs args)
  | ECall (f, [ a ]) when nominal_of f <> None ->
      let base, _ = Option.get (nominal_of f) in
      surf ~expect:base c env a
  | EField (a, "value") when (match snd (elab c env a) with TyEnum n -> nominal_of n <> None | _ -> false) -> s a
  | EOk (te, a) -> C.SInl (core_ty te, s a)
  | EErr (tt, a) -> C.SInr (core_ty tt, s a)
  | EOkInfer a -> (
      match exp with
      | Some (TyResult (tt, te)) -> C.SInl (core_ty te, surf ~expect:tt c env a)
      | _ -> assert false)
  | EErrInfer a -> (
      match exp with
      | Some (TyResult (tt, te)) -> C.SInr (core_ty tt, surf ~expect:te c env a)
      | _ -> assert false)
  | ECall ("ok", [ a ]) when not (List.mem_assoc "ok" c.fns) -> (
      match exp with
      | Some (TyResult (tt, te)) -> C.SInl (core_ty te, surf ~expect:tt c env a)
      | _ -> assert false)
  | ECall ("err", [ a ]) when not (List.mem_assoc "err" c.fns) -> (
      match exp with
      | Some (TyResult (tt, te)) -> C.SInr (core_ty tt, surf ~expect:te c env a)
      | _ -> assert false)
  | EMatchCases (x, cases) ->
      let _, tx = elab c env x in
      let plan = match_plan c x.pos tx cases in
      let _, res_ty = elab ?expect c env e in
      build_match surf_mk c (s x) plan (List.map (fun (vs, body) -> surf ~expect:res_ty c (vs @ env) body) (plan_branches plan))
  | EField (a, f) -> (
      match snd (elab c env a) with
      | TyRec fs ->
          let n = List.length fs in
          let i = let rec go k = function (g, _) :: r -> if g = f then k else go (k + 1) r | [] -> assert false in go 0 fs in
          let rec snds k e = if k = 0 then e else snds (k - 1) (C.SSnd e) in
          if i = n - 1 then snds i (s a) else C.SFst (snds i (s a))
      | _ -> assert false)
  | ENone t -> C.SInl (core_ty t, C.SConst (C.VUnit, C.TUnit))
  | ENoneInfer -> (
      match exp with
      | Some (TyOpt t) -> C.SInl (core_ty t, C.SConst (C.VUnit, C.TUnit))
      | _ -> assert false)
  | EMatch (x, a, y, b) -> (
      match snd (elab c env x) with
      | TyOpt t ->
          let _, res_ty = elab ?expect c env e in
          C.SCase (s x, "_", surf ~expect:res_ty c env a, y, surf ~expect:res_ty c ((y, t) :: env) b)
      | _ -> assert false)
  | ECall ("len", [ a ]) -> (
      match snd (elab c env a) with
      | TyList _ ->
          let zero = C.SConst (C.VInt (Zint.z_of_int 0), C.TInt) in
          let one = C.SConst (C.VInt (Zint.z_of_int 1), C.TInt) in
          C.SFold (s a, zero, "%len_x", "%len_n", C.SBin (C.SAdd, C.SVar "%len_n", one))
      | _ -> C.SUn (C.OStrLen, s a))
  | ECall ("int", [ a ]) ->
      let none = C.SInl (C.TInt, C.SConst (C.VUnit, C.TUnit)) in
      let exact a =
        let n = C.SUn (C.OParseInt, a) in
        C.SIf (C.SBin (C.SEq, C.SUn (C.OShow, n), a), C.SInr (C.TUnit, n), none)
      in
      if not !sandbox then exact (s a)
      else
        let text = "%int" in
        let fits = List.map (surf c ((text, TyStr) :: env)) (fits_int e.pos { e with e = EVar text }) in
        C.SLet (text, s a, List.fold_right (fun g rest -> C.SIf (g, rest, none)) fits (exact (C.SVar text)))
  | ECall ("%parse_int", [ a ]) -> C.SUn (C.OParseInt, s a)
  | ECall ("some", [ a ]) ->
      let exp_i = match exp with Some (TyOpt t) -> Some t | _ -> None in
      C.SInr (C.TUnit, surf ?expect:exp_i c env a)
  | ECall ("text", [ a ]) -> C.SUn (C.OEscape, s a)
  | ECall (("raw" | "%stack_int"), [ a ]) -> s a
  | EUn ("!", a) -> C.SUn (C.ONot, s a)
  | EUn (_, a) -> C.SUn (C.ONeg, s a)
  | EBin ("::", a, b) ->
      let _, ta = elab c env a in
      C.SCons (s a, surf ~expect:(TyList ta) c env b)
  | EBin ((("==" | "!=") as op), a, b) ->
      let sa, sb =
        if needs_expect a && not (needs_expect b) then
          let _, tb = elab c env b in
          (surf ~expect:tb c env a, s b)
        else if needs_expect b && not (needs_expect a) then
          let _, ta = elab c env a in
          (s a, surf ~expect:ta c env b)
        else (s a, s b)
      in
      C.SBin (surf_bin op, sa, sb)
  | EBin (op, a, b) -> C.SBin (surf_bin op, s a, s b)
  | ETuple es ->
      let rec go = function [ a ] -> s a | a :: r -> C.SPair (s a, go r) | [] -> assert false in
      go es
  | EProj (a, 0) -> C.SFst (s a)
  | EProj (a, _) -> C.SSnd (s a)
  | EList [] -> (
      match exp with
      | Some (TyList t) -> C.SNil (core_ty t)
      | _ -> assert false)
  | EList es ->
      let _, tl = elab ?expect c env e in
      let elem_ty = match tl with TyList t -> t | _ -> assert false in
      List.fold_right (fun a acc -> C.SCons (surf ~expect:elem_ty c env a, acc)) es (C.SNil (core_ty elem_ty))
  | ENil t -> C.SNil (core_ty t)
  | EIf (x, a, b) ->
      let _, rt = elab ?expect c env e in
      C.SIf (s x, surf ~expect:rt c env a, surf ~expect:rt c env b)
  | ELet (x, a, b) ->
      let _, ta = elab c env a in
      C.SLet (x, s a, surf ?expect c ((x, ta) :: env) b)
  | EFold (l, i, x, acc, b) ->
      let _, tl = elab c env l and _, ti = elab ?expect c env i in
      let te = match tl with TyList te -> te | _ -> assert false in
      C.SFold (s l, surf ~expect:ti c env i, x, acc, surf ~expect:ti c ((x, te) :: (acc, ti) :: env) b)
  | EFoldl (l, i, x, acc, b) ->
      let _, tl = elab c env l and _, ti = elab ?expect c env i in
      let te = match tl with TyList te -> te | _ -> assert false in
      C.SFold (C.SUn (C.ORev, s l), surf ~expect:ti c env i, x, acc, surf ~expect:ti c ((x, te) :: (acc, ti) :: env) b)
  | ECall ("starts_with", [ a; p ]) -> C.SStarts (s a, s p)
  | ECall ("slice", [ a; i; n ]) -> C.SBin (C.SOp C.OSlice, s a, C.SPair (s i, s n))
  | ECall ("slice_chars", [ a; i; n ]) -> C.SBin (C.SOp C.OSliceChars, s a, C.SPair (s i, s n))
  | ECall ("byte", [ a; i ]) -> C.SBin (C.SOp C.OByte, s a, s i)
  | ECall ("find", [ a; b ]) -> C.SBin (C.SOp C.OFind, s a, C.SPair (s b, C.SConst (C.VInt (Zint.z_of_int 0), C.TInt)))
  | ECall ("find", [ a; b; f ]) -> C.SBin (C.SOp C.OFind, s a, C.SPair (s b, s f))
  | ECall ("split", [ a; b ]) -> C.SBin (C.SOp C.OSplit, s a, s b)
  | ECall ("repeat", [ a; n ]) -> C.SBin (C.SOp C.ORepeat, s a, s n)
  | ECall ("hmac_sha256", [ k; m ]) -> C.SBin (C.SOp C.OHmac, s k, s m)
  | ECall ("password_hash", [ pw; salt ]) -> C.SBin (C.SOp C.OPwHash, s pw, s salt)
  | ECall ((("safe_div" | "safe_mod") as f), [ a; d ]) ->
      let zero = C.SConst (C.VInt (Zint.z_of_int 0), C.TInt) in
      C.SIf
        ( C.SBin (C.SEq, s d, zero),
          C.SInl (C.TInt, C.SConst (C.VUnit, C.TUnit)),
          C.SInr (C.TUnit, C.SBin ((if f = "safe_div" then C.SDiv else C.SMod), s a, s d)) )
  | ECall ((("checked_add" | "checked_sub") as f), [ a; b ]) ->
      let z n = C.SConst (C.VInt (Z.of_string n), C.TInt) in
      let lo = z "-4611686018427387904" and hi = z "4611686018427387903" and zero = z "0" in
      let va = C.SVar "%chk_a" and vb = C.SVar "%chk_b" and vr = C.SVar "%chk_r" in
      let bin o x y = C.SBin (o, x, y) in
      let op, room =
        if f = "checked_add" then
          (C.SAdd, C.SIf (bin C.SLt zero vb, bin C.SLe va (bin C.SSub hi vb), bin C.SLe (bin C.SSub lo vb) va))
        else (C.SSub, C.SIf (bin C.SLt vb zero, bin C.SLe va (bin C.SAdd hi vb), bin C.SLe (bin C.SAdd lo vb) va))
      in
      let none_i = C.SInl (C.TInt, C.SConst (C.VUnit, C.TUnit)) in
      let in_bounds = bin C.SAnd (bin C.SLe lo vr) (bin C.SLe vr hi) in
      C.SLet
        ( "%chk_a", s a,
          C.SLet
            ( "%chk_b", s b,
              C.SIf (room, C.SLet ("%chk_r", bin op va vb, C.SIf (in_bounds, C.SInr (C.TUnit, vr), none_i)), none_i) ) )
  | ECall ("checked_neg", [ a ]) ->
      let lo = C.SConst (C.VInt (Z.of_string "-4611686018427387904"), C.TInt) in
      let va = C.SVar "%chk_a" and vr = C.SVar "%chk_r" in
      let none_i = C.SInl (C.TInt, C.SConst (C.VUnit, C.TUnit)) in
      C.SLet
        ( "%chk_a", s a,
          C.SIf
            ( C.SBin (C.SLt, lo, va),
              C.SLet ("%chk_r", C.SUn (C.ONeg, va), C.SIf (C.SBin (C.SLe, lo, vr), C.SInr (C.TUnit, vr), none_i)),
              none_i ) )
  | ECall ("checked_mul", [ a; b ]) ->
      let z n = C.SConst (C.VInt (Z.of_string n), C.TInt) in
      let zero = z "0" and one = z "1" in
      let lo = z "-4611686018427387904" and hi = z "4611686018427387903" in
      let none_i = C.SInl (C.TInt, C.SConst (C.VUnit, C.TUnit)) in
      let some_i x = C.SInr (C.TUnit, x) in
      let va = C.SVar "%chk_a" and vb = C.SVar "%chk_b" in
      let vaa = C.SVar "%chk_aa" and vab = C.SVar "%chk_ab" and vq = C.SVar "%chk_q" in
      let is_neg =
        C.SBin
          ( C.SOr,
            C.SBin (C.SAnd, C.SBin (C.SLt, va, zero), C.SBin (C.SLt, zero, vb)),
            C.SBin (C.SAnd, C.SBin (C.SLt, zero, va), C.SBin (C.SLt, vb, zero)) )
      in
      (* |a| |b| <= hi, or one more where the product is negative: asked of
         |a| - 1, since the limit itself can be 2^62 (b = -1) *)
      let fits =
        C.SBin
          ( C.SOr,
            C.SBin (C.SLe, vaa, vq),
            C.SBin
              ( C.SAnd,
                is_neg,
                C.SBin
                  ( C.SAnd,
                    C.SBin (C.SEq, C.SBin (C.SMod, hi, vab), C.SBin (C.SSub, vab, one)),
                    C.SBin (C.SLe, C.SBin (C.SSub, vaa, one), vq) ) ) )
      in
      let body =
        C.SIf
          ( C.SBin (C.SOr, C.SBin (C.SEq, va, zero), C.SBin (C.SEq, vb, zero)),
            some_i zero,
            C.SIf
              ( C.SBin (C.SEq, va, one),
                some_i vb,
                C.SIf
                  ( C.SBin (C.SEq, vb, one),
                    some_i va,
                    C.SIf
                      ( C.SBin (C.SOr, C.SBin (C.SEq, va, lo), C.SBin (C.SEq, vb, lo)),
                        none_i,
                        C.SLet
                          ( "%chk_aa",
                            C.SIf (C.SBin (C.SLt, va, zero), C.SUn (C.ONeg, va), va),
                            C.SLet
                              ( "%chk_ab",
                                C.SIf (C.SBin (C.SLt, vb, zero), C.SUn (C.ONeg, vb), vb),
                                C.SLet
                                  ( "%chk_q",
                                    C.SBin (C.SDiv, hi, vab),
                                    C.SIf
                                      ( fits,
                                        some_i (C.SBin (C.SMul, va, vb)),
                                        none_i ) ) ) ) ) ) ) )
      in
      C.SLet ("%chk_a", s a, C.SLet ("%chk_b", s b, body))
  | ECall (f, [ a ]) when builtin_un f <> None -> C.SUn (Option.get (builtin_un f), s a)
  | ECall (f, args) -> (
      match List.assoc_opt f c.fns with
      | Some ((_ :: _ as tparams), params, body, _) ->
          let arg_tys = List.map (fun a -> snd (elab c env a)) args in
          let params, body = instantiate_fn e.pos f tparams params body arg_tys in
          let sargs = List.map s args in
          let sbody = surf c params body in
          List.fold_right2 (fun (x, _) sa acc -> C.SLet (x, sa, acc)) params sargs sbody
      | _ -> C.SCall (f, List.fold_right (fun a acc -> C.SACons (s a, acc)) args C.SANil))
  | EWild | ENamed _ | ERest -> assert false

(* the program's monomorphic functions, as the surface language has them *)
let surf_fns (c : ctx) : C.sfns =
  List.filter_map
    (fun (f, (tparams, params, body, _)) ->
      if tparams <> [] then None else Some (f, (List.map fst params, surf c params body)))
    c.fns

(* fuel for the verified translation: it spends one unit per node of the
   inlined tree, and is never short with this much (max_int where ints are
   narrower: 2^30 does not fit WebAssembly's 31-bit ints) *)
let surf_fuel = if Sys.int_size > 31 then 1 lsl 30 else max_int

(* ---------- rule bodies ---------- *)

(* the HTTP platform's relations, as a program declares them (docs/language.md, The HTTP platform) *)
let platform_decls =
  [ ("request", "input  request(rid: int, method: str, path: str)");
    ("segment", "input  segment(rid: int, pos: int, seg: str)");
    ("form", "input  form(rid: int, key: str, value: str)");
    ("header", "input  header(rid: int, name: str, value: str)");
    ("cookie", "input  cookie(rid: int, name: str, value: str)");
    ("random", "input  random(rid: int, hex: str)");
    ("tick", "input  tick(rid: int)");
    ("response", "output response(rid: int, status: int, ctype: str, body: str)");
    ("redirect", "output redirect(rid: int, location: str)");
    ("response_header", "output response_header(rid: int, name: str, value: str)") ]

let unknown_relation p name =
  match List.assoc_opt name platform_decls with
  | Some d -> error p "unknown relation %s: the platform's relations are used only when the program declares them; add\n  %s" name d
  | None -> error p "unknown relation %s: declare it first, e.g. view %s(rid: int, x: str)" name name

let rel_info c name p =
  match List.assoc_opt name c.rels with
  | Some ri -> ri
  | None ->
      if List.mem_assoc name c.fns then
        error p "%s is a fn, not a relation: use it as a condition, %s(x), or negate it with !%s(x) \
                 (not is only for relations)" name name name
      else unknown_relation p name

let elab_body c (lits : literal list) : C.literal list * (string * sty) list =
  let env = ref [] and out = ref [] in
  let emit l = out := l :: !out in
  (* A case with values in an atom, as a pattern (win(w, Project(p))): the
     column, the case's name and fields, and what is written for each, taken
     apart once the atom is in place (case_tests) *)
  let pending = ref [] in
  let atom_args name (args : expr list) p ~negated =
    let ri = rel_info c name p in
    if List.length ri.cols <> List.length args then
      error p "%s has %d column%s but %d argument%s given" name (List.length ri.cols)
        (if List.length ri.cols = 1 then "" else "s")
        (List.length args)
        (if List.length args = 1 then " was" else "s were");
    let env0 = !env in
    List.map2
      (fun (cname, t) (a : expr) ->
        match a.e with
        | EWild -> C.PWild
        (* a case, of an enum or of one whose cases carry values (Home in
           enum screen = Home | Project(id: int)): a constant, never a variable *)
        | EVar x when enum_of c x <> None || union_case x <> None -> C.PConst (constant_value c a t)
        | EVar x -> (
            match List.assoc_opt x !env with
            | Some t' ->
                if t' <> t then
                  error a.pos "%s is a %s, but column %s of %s is a %s" x (show_sty t') cname
                    name (show_sty t);
                C.PVar x
            | None ->
                not_a_case c a.pos x;
                if negated then
                  error a.pos
                    "%s must be bound by an earlier literal before it is used under 'not' (use _ for \"any value\")"
                    x;
                env := (x, t) :: !env;
                C.PVar x)
        | EInt _ | EStr _ | EBool _ | EUnit | EUn ("-", { e = EInt _; _ }) -> C.PConst (constant_value c a t)
        | ECall (k, subs)
          when (match t with
                | TyEnum u -> (match union_of u with Some cs -> (match List.assoc_opt k cs with Some (_ :: _) -> true | _ -> false) | None -> false)
                | _ -> false)
               && List.exists
                    (fun (x : expr) -> match x.e with EWild -> true | EVar y -> not (is_case c y) && not (List.mem_assoc y !env) | _ -> false)
                    subs ->
            (* A pattern: only facts with this case, its values bound (or compared,
               when a name is already bound, or a constant) *)
            let fields = match t with TyEnum u -> List.assoc k (Option.get (union_of u)) | _ -> assert false in
            if List.length fields <> List.length subs then
              error a.pos "%s has %d value%s but %d %s given" k (List.length fields)
                (if List.length fields = 1 then "" else "s") (List.length subs)
                (if List.length subs = 1 then "is" else "are");
            if negated then
              error a.pos
                "under 'not', a case gives every value, each bound already (not %s(..., %s(x), ...) with x bound):                  to say no fact has the case at all, use a view" name k;
            let v = fresh c "case" in
            env := (v, t) :: !env;
            pending := !pending @ [ (v, k, fields, subs, a.pos) ];
            C.PVar v
        | _ ->
            (* An expression argument: compute it first, then join on it. *)
            let ca, ta = elab c env0 a in
            if not (fits a ta t) then
              error a.pos "column %s of %s is a %s, but this is a %s%s" cname name (show_sty t)
                (show_sty ta) (html_hint t ta);
            let v = fresh c "arg" in
            emit (C.LBind (v, ca));
            env := (v, t) :: !env;
            C.PVar v)
      ri.cols args
  in
  let rec lit = function
      | LNot (r, args, p) ->
          let pats = atom_args r args p ~negated:true in
          emit (C.LNeg (r, pats))
      | LBind (x, e, p) -> (
          let ce, t = elab c !env e in
          match List.assoc_opt x !env with
          | Some t' ->
              if t <> t' then error p "%s is a %s but is compared with a %s" x (show_sty t') (show_sty t);
              emit (C.LGuard (C.EBin (C.OEq, C.EVar x, ce)))
          | None ->
              not_a_case c p x;
              emit (C.LBind (x, ce));
              env := (x, t) :: !env)
      | LSome ([ x ], ({ e = ECall ("int", [ a ]); _ } as e), p) when x <> "_" && not (List.mem_assoc x !env) && (match elab c !env e with _, TyOpt TyInt -> true | _ -> false) ->
          not_a_case c p x;
          (* some(x) = int(s): bound as the route decoder does, x = %parse_int(s) and
             show(x) == s (the same solutions), so x is a function of s and two rules
             reading one s read one x; the option form hides that from the checkers *)
          let cx, _ = elab c !env { e with e = ECall ("%parse_int", [ a ]) } in
          let ca, _ = elab c !env a in
          if !sandbox then List.iter (fun g -> emit (C.LGuard (fst (elab c !env g)))) (fits_int p a);
          emit (C.LBind (x, cx));
          emit (C.LGuard (C.EBin (C.OEq, C.EUn (C.OShow, C.EVar x), ca)));
          env := (x, TyInt) :: !env
      | (LSome (xs, e, p) | LOk (xs, e, p) | LErr (xs, e, p)) as ul -> (
          let kind_name = match ul with LSome _ -> "some" | LOk _ -> "ok" | LErr _ -> "err" | _ -> assert false in
          let ce, t = elab c !env e in
          let check_var x =
            if x <> "_" then begin
              not_a_case c p x;
              if List.mem_assoc x !env then error p "%s is already bound; %s(...) = e names new variables" x kind_name
            end
          in
          List.iter check_var xs;
          let t', is_left =
            match (ul, t) with
            | LSome _, TyOpt t' -> (t', false)
            | LSome _, _ -> error p "some(...) = e needs an option, but this is a %s" (show_sty t)
            | LOk _, TyResult (t', _) -> (t', true)
            | LOk _, _ -> error p "ok(...) = e needs a result, but this is a %s" (show_sty t)
            | LErr _, TyResult (_, t') -> (t', false)
            | LErr _, _ -> error p "err(...) = e needs a result, but this is a %s" (show_sty t)
            | _ -> assert false
          in
          let o = fresh c "o" and y = fresh c "v" in
          let fls = C.EConst (C.VBool false, C.TBool) and tru = C.EConst (C.VBool true, C.TBool) in
          let dflt = C.EConst (default_value c t', core_ty t') in
          emit (C.LBind (o, ce));
          emit (C.LGuard (if is_left then C.ECase (C.EVar o, "_", tru, "_", fls) else C.ECase (C.EVar o, "_", fls, "_", tru)));
          let extract =
            if is_left then C.ECase (C.EVar o, y, C.EVar y, "_", dflt)
            else C.ECase (C.EVar o, "_", dflt, y, C.EVar y)
          in
          match xs with
          | [ "_" ] -> ()
          | [ x ] ->
              emit (C.LBind (x, extract));
              (match (ul, e.e) with
               | LSome _, ECall ("int", [ a ]) ->
                   let ca, _ = elab c !env a in
                   emit (C.LGuard (C.EBin (C.OEq, C.EUn (C.OShow, C.EVar x), ca)))
               | _ -> ());
              env := (x, t') :: !env
          | _ ->
              let rec parts ty = function
                | [ _ ] -> [ ty ]
                | _ :: rest -> (
                    match ty with
                    | TyPair (a, b) -> a :: parts b rest
                    | TyRec ((_, a) :: (_ :: _ as fs)) -> a :: parts (match fs with [ (_, b) ] -> b | _ -> TyRec fs) rest
                    | _ -> error p "%s has %d parts, but the value is %s" (String.concat ", " xs) (List.length xs) (show_sty t'))
                | [] -> []
              in
              let ts = parts t' xs in
              let v = fresh c "uv" in
              emit (C.LBind (v, extract));
              let rec bind path = function
                | [ x ], [ tx ] -> if x <> "_" then (emit (C.LBind (x, path)); env := (x, tx) :: !env)
                | x :: xs, tx :: txs ->
                    if x <> "_" then (emit (C.LBind (x, C.EFst path)); env := (x, tx) :: !env);
                    bind (C.ESnd path) (xs, txs)
                | _ -> ()
              in
              bind (C.EVar v) (xs, ts))
      | LIn (xs, e, p) -> (
          (* one solution per element of a list (Rules.LIn): not recursion,
             so there is nothing to prove about stopping, a list being
             finite; a rule with it makes values, so it is not recursive *)
          let ce, t = elab c !env e in
          let fresh_name x =
            if x = "_" then ()
            else begin
              not_a_case c p x;
              if List.mem_assoc x !env then error p "%s is already bound; x in e names a new variable" x
            end
          in
          match (t, xs) with
          | TyList te, [ x ] ->
              fresh_name x;
              let v = if x = "_" then fresh c "ign" else x in
              emit (C.LIn (v, ce));
              if x <> "_" then env := (x, te) :: !env
          | TyList te, _ ->
              List.iter fresh_name xs;
              (* the parts of a tuple (or record), which nest to the right *)
              let rec parts t = function
                | [ _ ] -> [ t ]
                | _ :: rest -> (
                    match t with
                    | TyPair (a, b) -> a :: parts b rest
                    | TyRec ((_, a) :: (_ :: _ as fs)) -> a :: parts (match fs with [ (_, b) ] -> b | _ -> TyRec fs) rest
                    | _ -> error p "%s has %d parts, but the elements are %s" (String.concat ", " xs) (List.length xs) (show_sty te))
                | [] -> []
              in
              let ts = parts te xs in
              let v = fresh c "el" in
              emit (C.LIn (v, ce));
              let rec bind path = function
                | [ x ], [ tx ] ->
                    if x <> "_" then (emit (C.LBind (x, path)); env := (x, tx) :: !env)
                | x :: xs, tx :: txs ->
                    if x <> "_" then (emit (C.LBind (x, C.EFst path)); env := (x, tx) :: !env);
                    bind (C.ESnd path) (xs, txs)
                | _ -> ()
              in
              bind (C.EVar v) (xs, ts)
          | _ -> error p "x in e needs a list, but this is a %s" (show_sty t))
      | LExpr ({ e = ECall (r, args); pos } : expr) when List.mem_assoc r c.rels ->
          let pats = atom_args r args pos ~negated:false in
          emit (C.LPos (r, pats));
          case_tests ()
      | LExpr e ->
          let ce, t = elab c !env e in
          if t <> TyBool then error e.pos "a condition must be a bool, but this is a %s" (show_sty t);
          emit (C.LGuard ce)
  (* each case pattern of the atom just placed: some(t) = match col with K(a, b) =>
     some((a, b)) | _ => none, then each value is t's part: bound, compared, or
     (for _) left *)
  and case_tests () =
    let ps = !pending in
    pending := [];
    List.iter
      (fun (v, k, fields, subs, (p : pos)) ->
        let ex e = { e; pos = p } in
        let ys = List.map (fun _ -> fresh c "f") fields in
        (* the other cases of its type, which the match must also cover *)
        let others =
          match List.assoc_opt v !env with
          | Some (TyEnum u) -> (match union_of u with Some cs -> List.length cs > 1 | None -> true)
          | _ -> true
        in
        (* a value of each type, for the match's other cases, which the guard
           before it leaves out: when every field has one, each value is a
           match of the column alone (the checker sees two such matches of
           equal columns as equal), not a part of an option *)
        let rec dflt (t : sty) : expr option =
          match t with
          | TyInt -> Some (ex (EInt Z.zero))
          | TyStr -> Some (ex (EStr ""))
          | TyBool -> Some (ex (EBool false))
          | TyUnit -> Some (ex EUnit)
          | TyList a -> Some (ex (ENil a))
          | TyOpt a -> Some (ex (ENone a))
          | TyPair (a, b) -> (match (dflt a, dflt b) with Some x, Some y -> Some (ex (ETuple [ x; y ])) | _ -> None)
          | TyEnum n when nominal_of n = None && union_of n = None -> (
              match List.assoc_opt n c.enums with Some (x :: _) -> Some (ex (EVar x)) | _ -> None)
          | _ -> None
        in
        let direct = List.map (fun (_, t) -> dflt t) fields in
        if List.for_all Option.is_some direct then begin
          if others then
            lit (LExpr (ex (EMatchCases (ex (EVar v), [ (k, ys, ex (EBool true), p); ("_", [], ex (EBool false), p) ]))));
          List.iteri
            (fun i (sub : expr) ->
              let value () =
                let arms = [ (k, ys, ex (EVar (List.nth ys i)), p) ] in
                let arms = if others then arms @ [ ("_", [], Option.get (List.nth direct i), p) ] else arms in
                ex (EMatchCases (ex (EVar v), arms))
              in
              match sub.e with
              | EWild -> ()
              | EVar y when not (is_case c y) -> lit (LBind (y, value (), sub.pos))
              | _ -> lit (LExpr { e = EBin ("==", value (), sub); pos = sub.pos }))
            subs
        end
        else
        let rec tuple = function [ y ] -> ex (EVar y) | y :: r -> ex (ETuple [ ex (EVar y); tuple r ]) | [] -> assert false in
        let rec tty = function [ (_, t) ] -> t | (_, t) :: r -> TyPair (t, tty r) | [] -> assert false in
        let some = ex (ECall ("some", [ tuple ys ])) in
        let m = ex (EMatchCases (ex (EVar v), [ (k, ys, some, p); ("_", [], ex (ENone (tty fields)), p) ])) in
        let tv = fresh c "cv" in
        lit (LSome ([ tv ], m, p));
        let n = List.length fields in
        List.iteri
          (fun i (sub : expr) ->
            let rec part j e = if j = 0 then (if i = n - 1 then e else ex (EProj (e, 0))) else part (j - 1) (ex (EProj (e, 1))) in
            let value = if n = 1 then ex (EVar tv) else part i (ex (EVar tv)) in
            match sub.e with
            | EWild -> ()
            | EVar y when not (is_case c y) -> lit (LBind (y, value, sub.pos))
            | _ -> lit (LExpr { e = EBin ("==", value, sub); pos = sub.pos }))
          subs)
      ps
  in
  List.iter lit lits;
  (List.rev !out, !env)

(* [e] with every occurrence of [t] replaced by [EVar v] *)
let rec replace_sub (t : C.expr) v (e : C.expr) : C.expr =
  if e = t then C.EVar v
  else
    let r = replace_sub t v in
    match e with
    | C.EVar _ | C.EConst _ | C.ENil _ -> e
    | C.EUn (o, a) -> C.EUn (o, r a)
    | C.EBin (o, a, b) -> C.EBin (o, r a, r b)
    | C.EPair (a, b) -> C.EPair (r a, r b)
    | C.EFst a -> C.EFst (r a)
    | C.ESnd a -> C.ESnd (r a)
    | C.EInl (ty, a) -> C.EInl (ty, r a)
    | C.EInr (ty, a) -> C.EInr (ty, r a)
    | C.ECase (a, x, l, y, rr) -> C.ECase (r a, x, r l, y, r rr)
    | C.EIf (a, b, d) -> C.EIf (r a, r b, r d)
    | C.ELet (x, a, b) -> C.ELet (x, r a, r b)
    | C.ECons (a, b) -> C.ECons (r a, r b)
    | C.EFold (l, i, x, acc, b) -> C.EFold (r l, r i, x, acc, r b)

let has_sub (t : C.expr) (e : C.expr) = replace_sub t "%" e <> e

(* A head column computed by an expression that a condition of the rule also
   tests ([p(f(x)) :- ..., f(x) != ""]) is bound once, before that condition,
   and both use the name: the checkers then know the column meets the
   condition even when [f] is opaque to them (an opaque expression is a new
   unknown each time it appears, a name the same one). *)
let share_head_exprs c (body : C.literal list) (args : C.expr list) : C.literal list * C.expr list =
  List.fold_left
    (fun (body, args) a ->
      match a with
      | C.EVar _ | C.EConst _ | C.ENil _ -> (body, args)
      | _ when List.exists (function C.LGuard g -> has_sub a g | _ -> false) body ->
          let v = fresh c "h" in
          let rec go seen = function
            | C.LGuard g :: rest when not seen && has_sub a g ->
                C.LBind (v, a) :: C.LGuard (replace_sub a v g) :: go true rest
            | C.LGuard g :: rest when seen -> C.LGuard (replace_sub a v g) :: go seen rest
            | l :: rest -> l :: go seen rest
            | [] -> []
          in
          (go false body, List.map (replace_sub a v) args)
      | _ -> (body, args))
    (body, args) args

let elab_rule c next (h : head) lits : C.rule =
  let ri = rel_info c h.hname h.hpos in
  (match (next, ri.role) with
   | false, (RView | ROutput) | true, RState -> ()
   | false, RState ->
       error h.hpos "%s is state; rules that change it start with 'next'" h.hname
   | _, RInput -> error h.hpos "%s is an input; only the platform provides its facts" h.hname
   | true, _ -> error h.hpos "'next' rules can only write state, and %s is not state" h.hname);
  let body, env = elab_body c lits in
  let ncols = List.length ri.cols in
  let args cols (hargs : expr list) =
    List.map2
      (fun (cname, t) (a : expr) ->
        let ca, ta = elab ~expect:t c env a in
        if not (fits a ta t) then
          error a.pos "column %s of %s is a %s, but this is a %s%s" cname h.hname (show_sty t)
            (show_sty ta) (html_hint t ta);
        ca)
      cols hargs
  in
  let rwhen = if next then C.Next else C.Now in
  match h.hagg with
  | None ->
      if List.length h.hargs <> ncols then
        error h.hpos "%s has %d columns but the head gives %d" h.hname ncols (List.length h.hargs);
      let body, head_args = share_head_exprs c body (args ri.cols h.hargs) in
      { C.head = h.hname; head_args; rwhen; body; ragg = None }

  | Some ae ->
      if List.length h.hargs + 1 <> ncols then
        error h.hpos "%s has %d columns but the head gives %d" h.hname ncols
          (List.length h.hargs + 1);
      let keys = List.filteri (fun i _ -> i < ncols - 1) ri.cols in
      let lname, lty = List.nth ri.cols (ncols - 1) in
      let ca, ta = elab c env ae in
      if not (fits_ty (TyList ta) lty) then
        error ae.pos "collect gives a list<%s>, but column %s of %s is a %s" (show_sty ta) lname
          h.hname (show_sty lty);
      { C.head = h.hname; head_args = args keys h.hargs; rwhen; body; ragg = Some ca }

(* ---------- strata ---------- *)

let body_rels (r : C.rule) =
  List.filter_map
    (function C.LPos (x, _) -> Some (x, false) | C.LNeg (x, _) -> Some (x, true) | _ -> None)
    r.C.body

(* Groups the [@now] rules into strata: strongly connected components of the
   dependency graph, in dependency order. Recursion is fine, except through
   negation, aggregation or rules that compute new values. *)
let stratify (rules : (C.rule * pos) list) : C.rule list list =
  let defined = List.sort_uniq compare (List.map (fun (r, _) -> r.C.head) rules) in
  let idx = Hashtbl.create 16 in
  List.iteri (fun i x -> Hashtbl.replace idx x i) defined;
  let n = List.length defined in
  let name = Array.of_list defined in
  let edges = ref [] in
  List.iter
    (fun ((r : C.rule), p) ->
      let h = Hashtbl.find idx r.C.head in
      List.iter
        (fun (x, neg) ->
          match Hashtbl.find_opt idx x with
          | Some xi ->
              let why =
                if neg then Some "negation"
                else if r.C.ragg <> None then Some "aggregation"
                else if C.generative r then Some "a computed value"
                else None
              in
              edges := (xi, h, why, p) :: !edges
          | None -> ())
        (body_rels r))
    rules;
  let succ = Array.make n [] in
  List.iter (fun (a, b, _, _) -> succ.(a) <- b :: succ.(a)) !edges;
  (* Tarjan's algorithm. *)
  let index = Array.make n (-1) and low = Array.make n 0 and on = Array.make n false in
  let comp = Array.make n (-1) and counter = ref 0 and ncomp = ref 0 and stack = ref [] in
  let rec visit v =
    index.(v) <- !counter;
    low.(v) <- !counter;
    incr counter;
    stack := v :: !stack;
    on.(v) <- true;
    List.iter
      (fun w ->
        if index.(w) < 0 then (visit w; low.(v) <- min low.(v) low.(w))
        else if on.(w) then low.(v) <- min low.(v) index.(w))
      succ.(v);
    if low.(v) = index.(v) then begin
      let rec pop () =
        match !stack with
        | w :: rest ->
            stack := rest;
            on.(w) <- false;
            comp.(w) <- !ncomp;
            if w <> v then pop ()
        | [] -> ()
      in
      pop ();
      incr ncomp
    end
  in
  for v = 0 to n - 1 do if index.(v) < 0 then visit v done;
  List.iter
    (fun (a, b, why, p) ->
      match why with
      | Some why when comp.(a) = comp.(b) ->
          let members =
            List.filter (fun x -> comp.(Hashtbl.find idx x) = comp.(b)) defined
          in
          error p "%s depends on itself through %s (cycle: %s); that has no well-defined meaning"
            name.(b) why (String.concat ", " members)
      | _ -> ())
    !edges;
  (* Order components so that every dependency comes first (Kahn). *)
  let k = !ncomp in
  let indeg = Array.make k 0 and csucc = Array.make k [] in
  List.iter
    (fun (a, b, _, _) ->
      let ca = comp.(a) and cb = comp.(b) in
      if ca <> cb && not (List.mem cb csucc.(ca)) then begin
        csucc.(ca) <- cb :: csucc.(ca);
        indeg.(cb) <- indeg.(cb) + 1
      end)
    !edges;
  let ready = ref (List.filter (fun i -> indeg.(i) = 0) (List.init k Fun.id)) in
  let order = ref [] in
  while !ready <> [] do
    let i = List.hd !ready in
    ready := List.tl !ready;
    order := i :: !order;
    List.iter
      (fun j ->
        indeg.(j) <- indeg.(j) - 1;
        if indeg.(j) = 0 then ready := !ready @ [ j ])
      csucc.(i)
  done;
  List.filter_map
    (fun ci ->
      match List.filter (fun ((r : C.rule), _) -> comp.(Hashtbl.find idx r.C.head) = ci) rules with
      | [] -> None
      | rs -> Some (List.map fst rs))
    (List.rev !order)

(* ---------- properties ---------- *)

let rec mentions_rel c (e : expr) =
  match e.e with
  | ECall (r, args) -> List.mem_assoc r c.rels || List.exists (mentions_rel c) args
  | EBin (_, a, b) | ELet (_, a, b) -> mentions_rel c a || mentions_rel c b
  | EUn (_, a) | EProj (a, _) -> mentions_rel c a
  | ETuple es | EList es -> List.exists (mentions_rel c) es
  | EIf (a, b, d) | EFold (a, b, _, _, d) | EFoldl (a, b, _, _, d) -> mentions_rel c a || mentions_rel c b || mentions_rel c d
  | _ -> false

(* [always R(x, ...) => rhs]: the columns are named, and the right-hand side
   is conditions on them combined (with && and ||) with facts that must exist. *)
let elab_prop ?(contracts = []) c (d : prop_decl) : C.rel * C.prop =
  let ri = rel_info c d.prel d.ppos in
  if ri.role = RInput && not (List.mem d.prel c.shared_names) && not (List.mem d.prel contracts) then
    error d.ppos
      "%s is an input: the platform produces it, and what is known about it is what the platform proves (ol check lists it); a program cannot add assumptions"
      d.prel;
  if List.length d.pargs <> List.length ri.cols then
    error d.ppos "%s has %d columns but the property names %d" d.prel (List.length ri.cols)
      (List.length d.pargs);
  let used_vars =
    List.filter_map (fun (a : expr) -> match a.e with EVar x when enum_of c x = None -> Some x | _ -> None) d.pargs
  in
  let const_idx = ref 0 in
  let fresh_user_var () =
    let rec pick () =
      let v = Printf.sprintf "__c%d" !const_idx in
      incr const_idx;
      if List.mem v used_vars then pick () else v
    in
    pick ()
  in
  let lhs_guards = ref [] in
  let pargs_out = ref [] in
  let names =
    List.map2
      (fun (_, col_ty) (a : expr) ->
        match a.e with
        | EVar x when enum_of c x <> None ->
            let v = fresh_user_var () in
            ignore (constant_value c a col_ty);
            lhs_guards := { e = EBin ("!=", { e = EVar v; pos = a.pos }, a); pos = a.pos } :: !lhs_guards;
            pargs_out := { e = EVar v; pos = a.pos } :: !pargs_out;
            v
        | EVar x ->
            pargs_out := a :: !pargs_out;
            x
        | EWild ->
            pargs_out := a :: !pargs_out;
            fresh c "w"
        | EInt _ | EStr _ | EBool _ | EUnit | EUn ("-", { e = EInt _; _ }) ->
            let v = fresh_user_var () in
            ignore (constant_value c a col_ty);
            lhs_guards := { e = EBin ("!=", { e = EVar v; pos = a.pos }, a); pos = a.pos } :: !lhs_guards;
            pargs_out := { e = EVar v; pos = a.pos } :: !pargs_out;
            v
        | _ -> error a.pos "name the columns of %s with variables, constants, or _; general conditions go after =>" d.prel)
      ri.cols d.pargs
  in
  let prhs =
    List.fold_left (fun acc g -> { e = EBin ("||", g, acc); pos = d.ppos }) d.prhs !lhs_guards
  in
  let d = { d with pargs = List.rev !pargs_out; prhs } in
  List.iteri
    (fun i x ->
      if List.mem x (List.filteri (fun j _ -> j < i) names) then
        error d.ppos "%s names two columns; use a condition (x == y) to say they are equal" x)
    names;
  let env = List.combine names (List.map snd ri.cols) in
  let rec to_pf (e : expr) : C.pf =
    match e.e with
    | EBin ("&&", a, b) when mentions_rel c e -> C.PfAnd (to_pf a, to_pf b)
    | EBin ("||", a, b) when mentions_rel c e -> C.PfOr (to_pf a, to_pf b)
    | ECall (r, args) when List.mem_assoc r c.rels ->
        let ri' = rel_info c r e.pos in
        if List.length args <> List.length ri'.cols then
          error e.pos "%s has %d columns but %d are given" r (List.length ri'.cols) (List.length args);
        C.PfAtom
          ( r,
            List.map2
              (fun (cn, t) (a : expr) ->
                match a.e with
                | EWild -> C.PWild
                | EVar x when enum_of c x <> None -> C.PConst (constant_value c a t)
                | EVar x -> (
                    match List.assoc_opt x env with
                    | Some t' ->
                        if t' <> t then
                          error a.pos "%s is a %s, but column %s of %s is a %s" x (show_sty t') cn r
                            (show_sty t);
                        C.PVar x
                    | None -> error a.pos "%s is not a column of %s here; use _ for any value" x d.prel)
                | EInt _ | EStr _ | EBool _ | EUnit | EUn ("-", { e = EInt _; _ }) -> C.PConst (constant_value c a t)
                | _ ->
                    error a.pos
                      "the arguments of a required fact are columns of the property, constants or _")
              ri'.cols args )
    | _ when mentions_rel c e ->
        error e.pos "facts in a property can only be combined with && and || (not negated or computed with)"
    | _ ->
        let ce, t = elab c env e in
        if t <> TyBool then
          error e.pos "a property's condition must be a bool, but this is a %s" (show_sty t);
        if nodes_written_out max_property_nodes ce > max_property_nodes then
          error e.pos "with every fn and let written out, this property comes to more than %d expression nodes: say it of a view's column instead"
            max_property_nodes;
        C.PfGuard ce
  in
  if d.pnext && ri.role <> RState then
    error d.ppos "always next is about the next state; %s is not state" d.prel;
  if ri.role = RState && (not d.pnext) && mentions_rel c d.prhs then
    error d.ppos
      "a property of state can only constrain its own columns: state carries over to the next tick, the other facts of this tick do not";
  (* [to_pf] checks the property and says what is wrong with it; what the
     checkers get is the verified translation of its surface tree
     (Surface.tr_sprop_ok: it holds of a fact exactly when the property as
     written does) *)
  ignore (to_pf d.prhs);
  let rec to_spf (e : expr) : C.spf =
    match e.e with
    | EBin ("&&", a, b) when mentions_rel c e -> C.SPAnd (to_spf a, to_spf b)
    | EBin ("||", a, b) when mentions_rel c e -> C.SPOr (to_spf a, to_spf b)
    | ECall (r, args) when List.mem_assoc r c.rels ->
        let ri' = rel_info c r e.pos in
        C.SPAtom
          ( r,
            List.map2
              (fun (_, t) (a : expr) ->
                match a.e with
                | EWild -> C.SAWild
                | EVar x when enum_of c x <> None -> C.SAConst (constant_value c a t)
                | EVar x -> C.SAVar x
                | _ -> C.SAConst (constant_value c a t))
              ri'.cols args )
    | _ -> C.SPGuard (surf c env e)
  in
  let cols = List.map (fun (a : expr) -> match a.e with EVar x -> Some x | _ -> None) d.pargs in
  match C.tr_sprop (surf_fns c) surf_fuel (cols, to_spf d.prhs) with
  | Some pr -> (d.prel, pr)
  | None -> error d.ppos "internal compiler error: the verified translation (Surface.v) refuses this property"

(* ---------- explaining a property the checker could not prove ---------- *)

let clean x = if String.length x > 0 && x.[0] = '%' then String.sub x 1 (String.length x - 1) else x

(* Names for the checker's atoms in rule [r]: its variables, the columns of the
   facts it reads ("edit.y", or "player#2.conn" when it reads player twice),
   and the columns of the fact it produces ("cell.y"). *)
let atom_name c (r : C.rule) : C.atom -> string =
  let insts = List.filter_map (function C.LPos (x, _) -> Some x | _ -> None) r.C.body in
  let col rel i =
    match List.assoc_opt rel c.rels with
    | Some ri -> ( match List.nth_opt ri.cols i with Some (n, _) -> n | None -> string_of_int i)
    | None -> string_of_int i
  in
  function
  | C.AV x -> clean x
  | C.AF (j, i) ->
      let rel = List.nth insts j in
      let tag =
        if List.length (List.filter (( = ) rel) insts) > 1 || rel = r.C.head then
          let k = List.length (List.filter (( = ) rel) (List.filteri (fun j' _ -> j' < j) insts)) + 1 in
          Printf.sprintf "%s#%d" rel k
        else rel
      in
      tag ^ "." ^ col rel i
  | C.AH i -> r.C.head ^ "." ^ col r.C.head i
  | C.AW x -> clean x ^ "'"
  | C.AE k -> Printf.sprintf "exists#%d" k

let binop_str = function
  | C.OAdd -> "+" | C.OSub -> "-" | C.OMul -> "*" | C.ODiv -> "/" | C.OMod -> "%"
  | C.OLt -> "<" | C.OLe -> "<=" | C.OEq -> "==" | C.OAnd -> "&&" | C.OOr -> "||"
  | C.OConcat -> "++" | C.OPrefix -> "starts_with" | C.OHmac -> "hmac_sha256" | C.OPwHash -> "password_hash"
  | C.OSlice -> "slice" | C.OByte -> "byte" | C.OFind -> "find" | C.OSplit -> "split" | C.ORepeat -> "repeat"
  | C.OSliceChars -> "slice_chars"

let rec show_tm name (t : C.tm) : string =
  let call f a = f ^ "(" ^ show_tm name a ^ ")" in
  match t with
  | C.TA a -> name a
  | C.TC v -> Zint.show_value v
  | C.TUn (C.ONot, a) -> "!" ^ show_tm_p name a
  | C.TUn (C.ONeg, a) -> "-" ^ show_tm_p name a
  | C.TUn (C.OStrLen, a) -> call "len" a
  | C.TUn (C.OShow, a) -> call "show" a
  | C.TUn (C.OEscape, a) -> call "escape" a
  | C.TUn (C.OJoin, a) -> call "join" a
  | C.TUn (C.OParseInt, a) -> call "int" a
  | C.TUn (C.OChars, a) -> call "chars" a
  | C.TUn (C.OLower, a) -> call "lower" a
  | C.TUn (C.OUpper, a) -> call "upper" a
  | C.TUn (C.OSha256, a) -> call "sha256" a
  | C.TBin ((C.OHmac | C.OPwHash) as o, a, b) -> binop_str o ^ "(" ^ show_tm name a ^ ", " ^ show_tm name b ^ ")"
  | C.TUn (C.OCharLen, a) -> call "length" a
  | C.TUn (C.OFromByte, a) -> call "from_byte" a
  | C.TUn (C.ORev, a) -> call "rev" a
  | C.TBin (C.OPrefix, a, b) -> "starts_with(" ^ show_tm name b ^ ", " ^ show_tm name a ^ ")"
  | C.TBin ((C.OSlice | C.OSliceChars | C.OByte | C.OFind | C.OSplit | C.ORepeat) as o, a, b) ->
      binop_str o ^ "(" ^ show_tm name a ^ ", " ^ show_tm name b ^ ")"
  | C.TBin (o, a, b) -> show_tm_p name a ^ " " ^ binop_str o ^ " " ^ show_tm_p name b
  | C.TIf (x, a, b) ->
      "if " ^ show_tm name x ^ " then " ^ show_tm name a ^ " else " ^ show_tm name b
  | C.TPr (a, b) -> "(" ^ show_tm name a ^ ", " ^ show_tm name b ^ ")"
  | C.TE (_, e, a) -> Coreshow.te_show (show_tm name) e a

and show_tm_p name t =
  match t with C.TA _ | C.TC _ | C.TUn _ -> show_tm name t | _ -> "(" ^ show_tm name t ^ ")"

(* A condition of the core language, for listing the platform's properties. *)
let rec show_cexpr (e : C.expr) : string =
  let p e = match e with C.EVar _ | C.EConst _ -> show_cexpr e | _ -> "(" ^ show_cexpr e ^ ")" in
  match e with
  | C.EVar x -> x
  | C.EConst (v, _) -> Zint.show_value v
  | C.EUn (C.ONot, C.EBin (C.OEq, a, b)) -> p a ^ " != " ^ p b
  | C.EUn (C.ONot, a) -> "!" ^ p a
  | C.EBin (C.OAnd, a, b) -> show_cexpr a ^ " && " ^ show_cexpr b
  | C.EBin (C.OLe, (C.EConst _ as a), b) -> p b ^ " >= " ^ p a
  | C.EBin (o, a, b) -> p a ^ " " ^ binop_str o ^ " " ^ p b
  | _ -> "..."

let rec show_pf (f : C.pf) : string =
  match f with
  | C.PfGuard e -> show_cexpr e
  | C.PfAnd (a, b) -> show_pf a ^ " && " ^ show_pf b
  | C.PfOr (a, b) -> "(" ^ show_pf a ^ " || " ^ show_pf b ^ ")"
  | C.PfAtom (r, _) -> r ^ "(...)"

let show_prop ((r, pr) : C.rel * C.prop) : string =
  Printf.sprintf "%s(%s) => %s" r (String.concat ", " pr.C.pvars0) (show_pf pr.C.pbody)

let show_lit name = function
  | C.LTrue t -> show_tm name t
  | C.LFalse (C.TBin (C.OEq, a, b)) -> show_tm_p name a ^ " != " ^ show_tm_p name b
  | C.LFalse (C.TBin (C.OLt, a, b)) -> show_tm_p name a ^ " >= " ^ show_tm_p name b
  | C.LFalse (C.TBin (C.OLe, a, b)) -> show_tm_p name a ^ " > " ^ show_tm_p name b
  | C.LFalse t -> "!" ^ show_tm_p name t

let rec tm_atoms (t : C.tm) : C.atom list =
  match t with
  | C.TA a -> [ a ]
  | C.TC _ -> []
  | C.TUn (_, a) -> tm_atoms a
  | C.TBin (_, a, b) -> tm_atoms a @ tm_atoms b
  | C.TIf (x, a, b) -> tm_atoms x @ tm_atoms a @ tm_atoms b
  | C.TPr (a, b) -> tm_atoms a @ tm_atoms b
  | C.TE (_, _, a) -> tm_atoms a

let lit_atoms = function C.LTrue t | C.LFalse t -> tm_atoms t

(* The part of a failing case that matters: what the head fact would be
   (conditions on its columns alone), and the facts linked to those columns
   through shared terms. Everything else the rule knows is left out. *)
let relevant (lits : C.lit list) : C.lit list =
  let head_only l =
    let ats = lit_atoms l in
    ats <> [] && List.for_all (function C.AH _ -> true | _ -> false) ats
  in
  match List.filter head_only lits with
  | [] -> lits
  | seed ->
      let rec grow known =
        let more =
          List.filter
            (fun l ->
              (not (List.memq l known)) && List.exists (fun a -> List.mem a (List.concat_map lit_atoms known)) (lit_atoms l))
            lits
        in
        if more = [] then known else grow (known @ more)
      in
      let keep = grow seed in
      List.filter (fun l -> List.memq l keep) lits

(* OL_TRACE=1: say on stderr what the checker is working on, and what is slow. *)
let trace = Sys.getenv_opt "OL_TRACE" <> None

(* Views whose inferred lemma was dropped because the checker ran out of
   steps (not because it is false): a later failure may come from that. *)
let inference_gave_up : string list ref = ref []
let infer_budget = ref 5000

let inference_note () =
  match List.sort_uniq compare !inference_gave_up with
  | [] -> ""
  | vs ->
      Printf.sprintf "\n  Note: the checker gave up inferring what is true of %s (budget %d steps), which may be why;\n  raise OL_INFER_BUDGET (or state the property you need)."
        (String.concat ", " vs) !infer_budget

(* What the checker cannot see into, in the rules behind a failing case:
   expressions it cannot translate, aggregates, and multiplication of two
   variables, and division or remainders not resolved by constant/residue
   reasoning. With none of these, the case only uses what it reasons about
   completely, so it can most likely really happen. *)
(* Set by the CLI when [--strict] is active so hints never suggest `checked ...`. *)
let strict_mode = ref false

let opaque_parts ?(skip_col = fun _ -> false) ~(col : string -> int -> string) (rules : (C.rule * pos) list)
    (lits : C.lit list) : string list =
  (* what the checker does not reason about completely: opaque [TE] terms,
     string/list/byte operators beyond equalities and linear arithmetic, and
     [LIn] membership literals. *)
  let opaque_unop = function
    | C.ONot | C.ONeg -> false
    | C.OStrLen | C.OCharLen | C.OShow | C.OParseInt | C.OChars | C.OJoin | C.OEscape
    | C.OLower | C.OUpper | C.ORev | C.OFromByte | C.OSha256 -> true
  in
  let opaque_binop = function
    | C.OAdd | C.OSub | C.OMul | C.ODiv | C.OMod | C.OLt | C.OLe | C.OEq | C.OAnd | C.OOr -> false
    | C.OConcat | C.OPrefix | C.OSlice | C.OByte | C.OFind | C.OSplit | C.ORepeat
    | C.OSliceChars | C.OHmac | C.OPwHash -> true
  in
  let rec has_te (t : C.tm) =
    match t with
    | C.TE _ -> true
    | C.TA _ | C.TC _ -> false
    | C.TUn (o, a) -> opaque_unop o || has_te a
    | C.TBin (o, a, b) -> opaque_binop o || has_te a || has_te b
    | C.TPr (a, b) -> has_te a || has_te b
    | C.TIf (x, a, b) -> has_te x || has_te a || has_te b
  in
  let opaque e = match C.tr (fun x -> Some (C.TA (C.AV x))) e with None -> true | Some t -> has_te t in
  (* an opaque head column matters only if the case is about it *)
  let mentioned i = List.exists (fun l -> List.mem (C.AH i) (lit_atoms l)) lits in
  let per ((r : C.rule), (rp : pos)) =
    List.concat
      (List.mapi
         (fun i e ->
           if opaque e && mentioned i && not (skip_col i) then
             [ Printf.sprintf "%s.%s, computed by an expression it cannot reason about completely (line %s)" r.C.head
                 (col r.C.head i) (show_line rp) ]
           else [])
         r.C.head_args)
    @ List.filter_map
        (function
          | C.LGuard e when opaque e -> Some (Printf.sprintf "a condition at line %s" (show_line rp))
          | C.LBind (x, e) when opaque e -> Some (Printf.sprintf "%s = ... at line %s" (clean x) (show_line rp))
          | C.LIn (x, _) -> Some (Printf.sprintf "%s in ... (list membership) at line %s" (clean x) (show_line rp))
          | _ -> None)
        r.C.body
    @ match r.C.ragg with Some _ -> [ Printf.sprintf "the aggregate at line %s" (show_line rp) ] | None -> []
  in
  let is_const = function C.TC _ -> true | _ -> false in
  let rec nl (t : C.tm) =
    match t with
    | C.TBin (C.OMul, a, b) -> ((not (is_const a)) && not (is_const b)) || nl a || nl b
    | C.TBin ((C.ODiv | C.OMod), a, b) -> not (is_const a && is_const b) || nl a || nl b
    | C.TBin (_, a, b) -> nl a || nl b
    | C.TUn (_, a) -> nl a
    | C.TIf (x, a, b) -> nl x || nl a || nl b
    | C.TPr (a, b) -> nl a || nl b
    | C.TE (_, _, a) -> nl a
    | _ -> false
  in
  let rec tm_opaque (t : C.tm) =
    match t with
    | C.TE _ -> true
    | C.TA _ | C.TC _ -> false
    | C.TUn (o, a) -> opaque_unop o || tm_opaque a
    | C.TBin (o, a, b) -> opaque_binop o || tm_opaque a || tm_opaque b
    | C.TPr (a, b) -> tm_opaque a || tm_opaque b
    | C.TIf (x, a, b) -> tm_opaque x || tm_opaque a || tm_opaque b
  in
  let nonlinear = List.exists (function C.LTrue t | C.LFalse t -> nl t) lits in
  let lits_opaque = List.exists (function C.LTrue t | C.LFalse t -> tm_opaque t) lits in
  List.fold_left
    (fun acc x -> if List.mem x acc then acc else acc @ [ x ])
    []
    (List.concat_map per rules
     @ (if nonlinear then [ "nonlinear multiplication, division, or unresolved remainders" ] else [])
     @ (if lits_opaque && List.concat_map per rules = [] then [ "string, list, or byte operations in the goal" ] else []))

let hint ?(outcome = "") (parts : string list) : string =
  match parts with
  | [] when !inference_gave_up <> [] -> ""
  | [] ->
      "\n  This case only involves what the checker reasons about completely (equalities, constants,\n  facts present or absent, linear arithmetic), so it can most likely really happen: a bug."
  | ps ->
      Printf.sprintf "\n  The checker cannot see into: %s.\n  If this case cannot happen, state a property that rules it out%s"
        (String.concat "; " ps)
        (if outcome = "" || !strict_mode || !sandbox then "." else Printf.sprintf ", or mark it `checked %s`." outcome)

let explain_failure ?(example = "") ?(fix = "") ?(stopgap = "") c (d : prop_decl) (r : C.rule) (rp : pos) (lits : C.lit list) =
  let name = atom_name c r in
  let shown =
    List.fold_left
      (fun acc l -> let s = show_lit name l in if List.mem s acc then acc else acc @ [ s ])
      [] (relevant (List.rev lits))
  in
  let rule_text = match span_of rp with Some t -> t | None -> "(rule)" in
  let col rel i =
    match List.assoc_opt rel c.rels with
    | Some ri -> ( match List.nth_opt ri.cols i with Some (n, _) -> n | None -> string_of_int i)
    | None -> string_of_int i
  in
  (* a concrete case confirmed by running the rule says more than the
     checker's conditions, so it replaces them *)
  let case = if example <> "" then example else "\n  and nothing rules out a case where:\n    " ^ String.concat "\n    " shown ^ "\n" in
  error d.ppos
    "cannot prove this property:\n    %s\n  The rule at line %s produces %s facts:\n    %s%s%s  Add a condition to the rule, or state a property of a fact it reads (always ... => ...).%s"
    d.ptext (show_line rp) r.C.head rule_text case (fix ^ stopgap)
    (let parts = opaque_parts ~col [ (r, rp) ] lits in
     if example <> "" && parts = [] then "" else hint parts ^ inference_note ())

(* ---------- inferring what is true of views ---------- *)

let rec fv (e : C.expr) : string list =
  match e with
  | C.EVar x -> [ x ]
  | C.EConst _ | C.ENil _ -> []
  | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> fv a
  | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) -> fv a @ fv b
  | C.EIf (a, b, d) -> fv a @ fv b @ fv d
  | C.ELet (x, a, b) -> fv a @ List.filter (( <> ) x) (fv b)
  | C.ECase (a, x, l, y, r) -> fv a @ List.filter (( <> ) x) (fv l) @ List.filter (( <> ) y) (fv r)
  | C.EFold (l, i, x, acc, b) -> fv l @ fv i @ List.filter (fun v -> v <> x && v <> acc) (fv b)

(* The conjuncts of a condition (looking through [let]s) that the checker
   can translate; the others are opaque to it. *)
let rec conjuncts (e : C.expr) : C.expr list =
  match e with
  | C.EBin (C.OAnd, a, b) -> conjuncts a @ conjuncts b
  | C.ELet (x, a, b) -> List.map (fun c -> C.ELet (x, a, c)) (conjuncts b)
  | e -> [ e ]

let readable_conjuncts (e : C.expr) : C.expr list =
  List.filter (fun g -> C.tr (fun x -> Some (C.TA (C.AV x))) g <> None) (conjuncts e)

(* Simplifies a candidate: constants substituted for the names [let] binds
   them to, closed expressions evaluated, and [&&], [||], [if] with a constant
   side reduced. Candidates translated through constant patterns are full of
   ["start" == "cancel"]; without this they grow with every view they pass
   through, and every proof that reads the view pays for it. (Only a guess is
   changed: the verified checker still proves whatever comes out.) *)
let rec simp (env : (string * C.expr) list) (e : C.expr) : C.expr =
  let fold_const e =
    if fv e <> [] then e
    else
      match C.typeof [] e with
      | Some t -> ( match eval_constant e with Some v -> C.EConst (v, t) | None -> e)
      | None -> e
  in
  let tt = C.EConst (C.VBool true, C.TBool) and ff = C.EConst (C.VBool false, C.TBool) in
  match e with
  | C.EVar x -> ( match List.assoc_opt x env with Some c -> c | None -> e)
  | C.ELet (x, a, b) -> (
      match simp env a with
      | (C.EConst _ | C.EVar _) as c -> simp ((x, c) :: env) b
      | a' -> C.ELet (x, a', simp (List.remove_assoc x env) b))
  | C.EBin (C.OAnd, _, _) ->
      (* a set of conjuncts: no repeats *)
      let rec parts e = match e with C.EBin (C.OAnd, a, b) -> parts a @ parts b | e -> [ e ] in
      let ps = List.concat_map (fun x -> parts (simp env x)) (parts e) in
      if List.mem ff ps then ff
      else (
        match List.sort_uniq compare (List.filter (fun x -> x <> tt) ps) with
        | [] -> tt
        | c :: cs -> List.fold_left (fun a b -> C.EBin (C.OAnd, a, b)) c cs)
  | C.EBin (C.OOr, _, _) ->
      (* a set of disjuncts; one whose conjuncts include another's adds nothing *)
      let rec parts e = match e with C.EBin (C.OOr, a, b) -> parts a @ parts b | e -> [ e ] in
      let rec conj e = match e with C.EBin (C.OAnd, a, b) -> conj a @ conj b | e -> [ e ] in
      let ds = List.concat_map (fun x -> parts (simp env x)) (parts e) in
      if List.mem tt ds then tt
      else
        let ds = List.sort_uniq compare (List.filter (fun x -> x <> ff) ds) in
        let weaker d d' = d <> d' && List.for_all (fun c -> List.mem c (conj d)) (conj d') in
        let ds = List.filter (fun d -> not (List.exists (fun d' -> weaker d d') ds)) ds in
        (match ds with
        | [] -> ff
        | c :: cs -> List.fold_left (fun a b -> C.EBin (C.OOr, a, b)) c cs)
  | C.EBin (o, a, b) -> fold_const (C.EBin (o, simp env a, simp env b))
  | C.EUn (o, a) -> fold_const (C.EUn (o, simp env a))
  | C.EIf (c, a, b) -> (
      match simp env c with
      | C.EConst (C.VBool true, _) -> simp env a
      | C.EConst (C.VBool false, _) -> simp env b
      | c' -> C.EIf (c', simp env a, simp env b))
  | _ -> e

(* A candidate property for each view: for every rule, the conditions it puts
   on the head's columns (its guards over head variables, constant head
   arguments, repeated head variables) and what is known of the facts it
   reads, translated through their patterns; a view's candidate is the
   disjunction over its rules. These are only candidates: [settle] keeps the
   ones the verified checker proves. *)
(* An enum column holds one of its cases: a guess for each enum column of a
   state relation, view or output (for state, by induction over ticks), so
   the checker can split on the cases. Like every
   guess it is kept only if the verified checker proves it. *)
let enum_candidates (rels : (string * rel_info) list) (enums : (string * string list) list) : (string * C.prop) list =
  List.concat_map
    (fun (h, ri) ->
      if ri.role = RInput then []
      else
        let ps = List.mapi (fun i _ -> Printf.sprintf "%%%s.%d" h i) ri.cols in
        List.concat
          (List.mapi
             (fun i (_, t) ->
               match t with
               | TyEnum n -> (
                   match List.assoc_opt n enums with
                   | Some (x :: xs) ->
                       let is y = C.EBin (C.OEq, C.EVar (List.nth ps i), C.EConst (C.VStr y, C.TStr)) in
                       let body = List.fold_left (fun acc y -> C.EBin (C.OOr, acc, is y)) (is x) xs in
                       [ (h, { C.pvars0 = ps; pbody = C.PfGuard body }) ]
                   | _ -> [])
               | _ -> [])
             ri.cols))
    rels

(* ---------- inferring relational postconditions of views ----------

   A view whose every rule positively requires a fact of relation T (e.g.
   [wt_go(w, f) :- ..., wt_state(w, Removing, _), wt_idle(w).] or
   [cli_send(i, t) :- ..., tab(i, ..).]) implies [always V(...) => T(...)].
   Each inferred relational lemma is verified by the Rocq-extracted [C.prove_prop]
   and propagated bottom-up across strata only into downstream rules whose head
   has a relational property (or [own] owner check) mentioning T. Because [V => T]
   is proved, adding the redundant witness [LPos (T, ...)] preserves tick semantics
   identically while letting [Props.v]'s [wit] verify the property with zero changes
   to the verified core. *)

let rec pf_atoms (acc : string list) : C.pf -> string list = function
  | C.PfGuard _ -> acc
  | C.PfAtom (r, _) -> if List.mem r acc then acc else r :: acc
  | C.PfAnd (a, b) | C.PfOr (a, b) -> pf_atoms (pf_atoms acc a) b

let pat_subsumes (existing : C.pat list) (want : C.pat list) : bool =
  List.length existing = List.length want
  && List.for_all2 (fun e w -> w = C.PWild || e = w) existing want

let pat_lgg (p1 : C.pat list) (p2 : C.pat list) : C.pat list option =
  if List.length p1 <> List.length p2 then None
  else Some (List.map2 (fun a b -> if a = b then a else C.PWild) p1 p2)

let subst_pf_pats (pvars : string list) (v_pats : C.pat list) (t_pats : C.pat list) : C.pat list =
  let find x =
    let rec go ps vs =
      match (ps, vs) with
      | p :: ps', v :: vs' -> if p = x then v else go ps' vs'
      | _ -> C.PWild
    in
    go pvars v_pats
  in
  List.map (function C.PVar x -> find x | C.PConst c -> C.PConst c | C.PWild -> C.PWild) t_pats

let materialize_witnesses (cdecls : C.reldecl list) (rel_inferred : (string * C.prop) list)
    (want_rels : string list) (stratum_of : string -> int) (cur_stratum : int) (r : C.rule) : C.rule =
  if want_rels = [] || rel_inferred = [] then r
  else
    let extra = ref [] in
    let already body t pats =
      List.exists (function C.LPos (t', ps) when t' = t -> pat_subsumes ps pats | _ -> false) (body @ !extra)
    in
    List.iter
      (function
        | C.LPos (v, v_pats) ->
            List.iter
              (fun (v', (pr : C.prop)) ->
                match pr.C.pbody with
                | C.PfAtom (t, t_pats)
                  when v' = v && t <> r.C.head && List.mem t want_rels
                       && (r.C.rwhen = C.Next || stratum_of t < cur_stratum) ->
                    let inst = subst_pf_pats pr.C.pvars0 v_pats t_pats in
                    if not (already r.C.body t inst) then
                      let trial = { r with C.body = r.C.body @ !extra @ [ C.LPos (t, inst) ] } in
                      if C.check_rule cdecls trial then extra := !extra @ [ C.LPos (t, inst) ]
                | _ -> ())
              rel_inferred
        | _ -> ())
      r.C.body;
    if !extra = [] then r else { r with C.body = r.C.body @ !extra }

let infer_relational_views (cdecls : C.reldecl list) (rels : (string * rel_info) list)
    (strata : C.rule list list) (next_rules : C.rule list)
    (initial_needs : (string * string list) list) :
    C.rule list list * C.rule list * (string * C.prop) list * (C.rule * C.rule) list =
  if initial_needs = [] then (strata, next_rules, [], [])
  else
    let needs_tbl : (string, string list) Hashtbl.t = Hashtbl.create 32 in
    let add_need h t =
      let cur = Option.value ~default:[] (Hashtbl.find_opt needs_tbl h) in
      if not (List.mem t cur) then (Hashtbl.replace needs_tbl h (t :: cur); true) else false
    in
    List.iter (fun (h, ts) -> List.iter (fun t -> ignore (add_need h t)) ts) initial_needs;
    (* Propagate needed target relations backwards along positive reads of views *)
    let is_view n = match List.assoc_opt n rels with Some ri -> ri.role = RView | None -> false in
    let all_rules = List.concat strata @ next_rules in
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter
        (fun (r : C.rule) ->
          match Hashtbl.find_opt needs_tbl r.C.head with
          | None -> ()
          | Some ts ->
              List.iter
                (function
                  | C.LPos (v, _) when is_view v ->
                      List.iter (fun t -> if t <> v && add_need v t then changed := true) ts
                  | _ -> ())
                r.C.body)
        all_rules
    done;
    let needs_of h = Option.value ~default:[] (Hashtbl.find_opt needs_tbl h) in
    (* Map each relation to its stratum index (-1 for input/state) *)
    let st_tbl : (string, int) Hashtbl.t = Hashtbl.create 64 in
    List.iteri
      (fun si st -> List.iter (fun (r : C.rule) -> Hashtbl.replace st_tbl r.C.head si) st)
      strata;
    let stratum_of n = Option.value ~default:(-1) (Hashtbl.find_opt st_tbl n) in
    let rel_inferred = ref [] in
    let replacements = ref [] in
    let strata' =
      List.mapi
        (fun si st ->
          (* 1. Materialize already-proved relational witnesses into rules in this stratum *)
          let st1 =
            List.map
              (fun r ->
                let r' = materialize_witnesses cdecls !rel_inferred (needs_of r.C.head) stratum_of si r in
                if r' != r then replacements := (r, r') :: !replacements;
                r')
              st
          in
          (* 2. Infer relational postconditions for non-recursive, non-aggregate views in this stratum *)
          let heads = List.sort_uniq compare (List.map (fun (r : C.rule) -> r.C.head) st1) in
          let recursive_heads =
            List.filter
              (fun h ->
                List.exists
                  (fun (r : C.rule) ->
                    r.C.head = h
                    && List.exists
                         (function C.LPos (s, _) | C.LNeg (s, _) -> List.mem s heads | _ -> false)
                         r.C.body)
                  st1)
              heads
          in
          List.iter
            (fun h ->
              let want = needs_of h in
              match List.assoc_opt h rels with
              | Some ri when ri.role = RView && want <> [] && not (List.mem h recursive_heads) ->
                  let rs = List.filter (fun (r : C.rule) -> r.C.head = h) st1 in
                  if rs <> [] && List.for_all (fun (r : C.rule) -> r.C.ragg = None) rs then begin
                    let ps = List.mapi (fun i _ -> Printf.sprintf "%%%s.%d" h i) ri.cols in
                    let rule_atoms (r : C.rule) =
                      let vmap = ref [] in
                      List.iteri
                        (fun i a ->
                          match a with
                          | C.EVar x when not (List.mem_assoc x !vmap) -> vmap := (x, List.nth ps i) :: !vmap
                          | _ -> ())
                        r.C.head_args;
                      List.filter_map
                        (function
                          | C.LPos (t, pats) when t <> h && List.mem t want && stratum_of t < si ->
                              let proj =
                                List.map
                                  (function
                                    | C.PVar x -> (match List.assoc_opt x !vmap with Some p -> C.PVar p | None -> C.PWild)
                                    | C.PConst c -> C.PConst c
                                    | C.PWild -> C.PWild)
                                  pats
                              in
                              if pats = [] || List.exists (function C.PVar _ -> true | _ -> false) proj then
                                Some (t, proj)
                              else None
                          | _ -> None)
                        r.C.body
                    in
                    let per_rule = List.map rule_atoms rs in
                    (* Intersect across all rules of [h], generalizing differing constants via [pat_lgg] *)
                    let common =
                      match per_rule with
                      | [] -> []
                      | first :: rest ->
                          List.fold_left
                            (fun acc cur ->
                              List.filter_map
                                (fun (t, p1) ->
                                  let matching =
                                    List.filter_map
                                      (fun (t', p2) ->
                                        if t' <> t then None
                                        else
                                          match pat_lgg p1 p2 with
                                          | Some g when g = [] || List.exists (function C.PVar _ -> true | _ -> false) g ->
                                              Some g
                                          | _ -> None)
                                      cur
                                  in
                                  (* Prefer most specific common pattern (fewest wildcards) *)
                                  let score l = List.length (List.filter (fun p -> p <> C.PWild) l) in
                                  match List.sort (fun a b -> compare (score b) (score a)) matching with
                                  | best :: _ -> Some (t, best)
                                  | [] -> None)
                                acc)
                            first rest
                    in
                    let common = List.sort_uniq compare common in
                    List.iter
                      (fun (t, pats) ->
                        let pr = { C.pvars0 = ps; pbody = C.PfAtom (t, pats) } in
                        if
                          C.prop_wf cdecls (h, pr)
                          && List.for_all
                               (fun (ru : C.rule) ->
                                 match C.check_body cdecls [] ru.C.body with
                                 | Some g -> C.prove_prop cdecls [] ru g pr = None
                                 | None -> false)
                               rs
                        then rel_inferred := !rel_inferred @ [ (h, pr) ])
                      common
                  end
              | _ -> ())
            heads;
          st1)
        strata
    in
    (* 3. Materialize witnesses into next_rules whose head needs them *)
    let max_st = List.length strata' in
    let next_rules' =
      List.map
        (fun r ->
          let r' = materialize_witnesses cdecls !rel_inferred (needs_of r.C.head) stratum_of max_st r in
          if r' != r then replacements := (r, r') :: !replacements;
          r')
        next_rules
    in
    (strata', next_rules', !rel_inferred, !replacements)

let infer_candidates (rels : (string * rel_info) list) (strata : C.rule list list)
    (known : (string * C.prop) list) : (string * C.prop) list =
  let inferred = ref [] in
  List.iter
    (fun stratum ->
      let heads = List.sort_uniq compare (List.map (fun (r : C.rule) -> r.C.head) stratum) in
      List.iter
        (fun h ->
          match List.assoc_opt h rels with
          | Some ri when ri.role = RView ->
              let rs = List.filter (fun (r : C.rule) -> r.C.head = h) stratum in
              if List.for_all (fun (r : C.rule) -> r.C.ragg = None) rs then begin
                let ps = List.mapi (fun i _ -> Printf.sprintf "%%%s.%d" h i) ri.cols in
                let per_rule (r : C.rule) =
                  let map = ref [] and conds = ref [] in
                  List.iteri
                    (fun i a ->
                      let p = List.nth ps i in
                      match a with
                      | C.EVar x -> (
                          match List.assoc_opt x !map with
                          | None -> map := !map @ [ (x, p) ]
                          | Some q -> conds := C.EBin (C.OEq, C.EVar q, C.EVar p) :: !conds)
                      | C.EConst (v, t) -> conds := C.EBin (C.OEq, C.EVar p, C.EConst (v, t)) :: !conds
                      | _ -> ())
                    r.C.head_args;
                  let bind e =
                    let used = fv e in
                    List.fold_right (fun (x, p) acc -> if List.mem x used then C.ELet (x, C.EVar p, acc) else acc) !map e
                  in
                  let mapped e = List.for_all (fun v -> List.mem_assoc v !map) (fv e) in
                  List.iter
                    (function
                      | C.LGuard e when mapped e ->
                          (* only the parts the checker can read: a candidate with an opaque
                             part could never be proved *)
                          List.iter (fun g -> conds := bind g :: !conds) (readable_conjuncts e)
                      | C.LPos (s, pats) when s <> h -> (
                          match List.assoc_opt s rels with
                          | None -> ()
                          | Some si ->
                              List.iter
                                (fun (s', (pr : C.prop)) ->
                                  match pr.C.pbody with
                                  | C.PfGuard g when s' = s && List.length pr.C.pvars0 = List.length pats ->
                                      let avail =
                                        List.concat
                                          (List.map2
                                             (fun (pv, (_, t)) pat ->
                                               match pat with
                                               | C.PVar y -> (
                                                   match List.assoc_opt y !map with
                                                   | Some p -> [ (pv, C.EVar p) ]
                                                   | None -> [])
                                               | C.PConst c -> [ (pv, C.EConst (c, core_ty t)) ]
                                               | C.PWild -> [])
                                             (List.combine pr.C.pvars0 si.cols) pats)
                                      in
                                      List.iter
                                        (fun g ->
                                          if List.for_all (fun v -> List.mem_assoc v avail) (fv g) then
                                            let used = fv g in
                                            conds :=
                                              List.fold_right
                                                (fun (pv, e) acc -> if List.mem pv used then C.ELet (pv, e, acc) else acc)
                                                avail g
                                              :: !conds)
                                        (conjuncts g)
                                  | _ -> ())
                                (known @ !inferred))
                      | _ -> ())
                    r.C.body;
                  let conds = List.filter (fun c -> c <> C.EConst (C.VBool true, C.TBool)) (List.map (simp []) (List.rev !conds)) in
                  match conds with
                  | [] -> None
                  | c :: cs -> Some (simp [] (List.fold_left (fun a b -> C.EBin (C.OAnd, a, b)) c cs))
                in
                let per = List.map per_rule rs in
                if per <> [] && List.for_all Option.is_some per then
                  match List.filter_map Fun.id per with
                  | c :: cs -> (
                      (* rules whose conditions are impossible add nothing; repeated ones once *)
                      let cs = List.sort_uniq compare (List.filter (fun x -> x <> C.EConst (C.VBool false, C.TBool)) (c :: cs)) in
                      match cs with
                      | [] -> ()
                      | c :: cs ->
                          inferred :=
                            !inferred
                            @ [ (h, { C.pvars0 = ps; pbody = C.PfGuard (simp [] (List.fold_left (fun a b -> C.EBin (C.OOr, a, b)) c cs)) }) ])
                  | [] -> ()
              end
          | _ -> ())
        heads)
    strata;
  !inferred

(* Keep the candidates the verified checker proves, given each other and the
   other properties: drop the failures and try again until none fail. After a
   round, only candidates whose rules read a relation that lost its candidate
   are tried again (a proof only uses the properties of what its rule reads,
   so the others would be proved exactly as before). *)
(* [C.prove_prop] through the proof cache: a property the cache knows a rule
   keeps is not proved again, and one proved here is remembered (the
   obligation then holds by Cache.prop_ob_ok, since [g] is the rule's
   checked context). *)
(* the properties that are conditions on a fact's own columns (an example
   built for a failing proof has only the facts the proof is about, so it
   can only be held to these) *)
let pure_props (props : C.props) = List.filter (fun (_, (pr : C.prop)) -> C.pf_pure pr.C.pbody) props

(* ... or, for an aggregate's sum or count, the verified Props.alt_ok *)
let rec prove_prop_c ?(need_lits = false) cdecls props (r : C.rule) g pr =
  match prove_prop_c0 ~need_lits cdecls props r g pr with
  | Some _ when C.alt_ok cdecls props r pr -> None
  | res -> res

and prove_prop_c0 ?(need_lits = false) cdecls props (r : C.rule) g pr =
  let o = C.prop_ob cdecls props r pr in
  match Proofcache.known o with
  | _, Some Proofcache.Holds -> None
  | _, Some (Proofcache.Fails (_, gave)) when not need_lits ->
      Some (if gave then [ C.gave_up ] else [])
  | k, _ ->
      let res = C.prove_prop cdecls props r g pr in
      (if C.check_body cdecls [] r.C.body = Some g then
         Proofcache.remember k
           (match res with
            | None -> Proofcache.Holds
            | Some l -> Proofcache.Fails (!Ol_budget.steps, List.mem C.gave_up l)));
      res

let settle cdecls (rules : (C.rule * pos) list) (others : C.props) (cands : C.props) : C.props =
  let proved props (h, pr) =
    C.prop_wf cdecls (h, pr)
    && List.for_all
         (fun ((r : C.rule), _) ->
           r.C.head <> h
           ||
           match C.check_body cdecls [] r.C.body with
           | Some g -> (
               match prove_prop_c cdecls props r g pr with
               | None -> true
               | Some lits ->
                   if List.mem C.gave_up lits then inference_gave_up := h :: !inference_gave_up;
                   false)
           | None -> false)
         rules
  in
  let proved props c =
    if not trace then proved props c
    else begin
      let t0 = Sys.time () in
      Printf.eprintf "      lemma about %s ...\n%!" (fst c);
      let ok = proved props c in
      let dt = Sys.time () -. t0 in
      if dt >= 0.2 then Printf.eprintf "      lemma about %s: %s in %.1fs
%!" (fst c) (if ok then "proved" else "dropped") dt;
      ok
    end
  in
  let reads h =
    List.concat_map
      (fun ((r : C.rule), _) ->
        if r.C.head <> h then [] else List.filter_map (function C.LPos (s, _) | C.LNeg (s, _) -> Some s | _ -> None) r.C.body)
      rules
  in
  let rec go cands todo =
    let props = others @ cands in
    let dropped = List.filter (fun c -> List.memq c todo && not (proved props c)) cands in
    if dropped = [] then cands
    else
      let names = List.map fst dropped in
      let cands = List.filter (fun c -> not (List.memq c dropped)) cands in
      go cands (List.filter (fun (h, _) -> List.exists (fun s -> List.mem s names) (reads h)) cands)
  in
  go cands cands

(* Shows an inferred condition with the view's column names. *)
let rec pp_expr (env : (string * string) list) (e : C.expr) : string =
  let p e = match e with C.EVar _ | C.EConst _ | C.EUn _ -> pp_expr env e | _ -> "(" ^ pp_expr env e ^ ")" in
  match e with
  | C.EVar x -> ( match List.assoc_opt x env with Some s -> s | None -> x)
  | C.EConst (v, _) -> Zint.show_value v
  | C.ELet (x, C.EVar y, b) -> pp_expr ((x, pp_expr env (C.EVar y)) :: env) b
  | C.ELet (x, C.EConst (v, _), b) -> pp_expr ((x, Zint.show_value v) :: env) b
  | C.ELet (x, a, b) -> "let " ^ x ^ " = " ^ pp_expr env a ^ " in " ^ pp_expr env b
  | C.EUn (C.ONot, C.EBin (C.OEq, a, b)) -> p a ^ " != " ^ p b
  | C.EUn (C.ONot, a) -> "!" ^ p a
  | C.EUn (C.ONeg, a) -> "-" ^ p a
  | C.EUn (C.OStrLen, a) -> "len(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OShow, a) -> "show(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OParseInt, a) -> "int(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OChars, a) -> "chars(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OLower, a) -> "lower(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OUpper, a) -> "upper(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OSha256, a) -> "sha256(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OCharLen, a) -> "length(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OEscape, a) -> "escape(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OJoin, a) -> "join(" ^ pp_expr env a ^ ")"
  | C.EUn (C.OFromByte, a) -> "from_byte(" ^ pp_expr env a ^ ")"
  | C.EUn (C.ORev, a) -> "rev(" ^ pp_expr env a ^ ")"
  | C.EBin (((C.OSlice | C.OSliceChars | C.OFind) as o), a, C.EPair (b, c)) ->
      binop_str o ^ "(" ^ pp_expr env a ^ ", " ^ pp_expr env b ^ ", " ^ pp_expr env c ^ ")"
  | C.EBin (((C.OByte | C.OSplit | C.ORepeat) as o), a, b) -> binop_str o ^ "(" ^ pp_expr env a ^ ", " ^ pp_expr env b ^ ")"
  | C.EBin (C.OAnd, a, b) -> pp_and env a ^ " && " ^ pp_and env b
  | C.EBin (C.OOr, a, b) -> p a ^ " || " ^ p b
  | C.EBin (C.OPrefix, a, b) -> "starts_with(" ^ pp_expr env b ^ ", " ^ pp_expr env a ^ ")"
  | C.EBin (C.OHmac, a, b) -> "hmac_sha256(" ^ pp_expr env a ^ ", " ^ pp_expr env b ^ ")"
  | C.EBin (C.OPwHash, a, b) -> "password_hash(" ^ pp_expr env a ^ ", " ^ pp_expr env b ^ ")"
  | C.EBin (o, a, b) ->
      let op = match o with
        | C.OAdd -> "+" | C.OSub -> "-" | C.OMul -> "*" | C.ODiv -> "/" | C.OMod -> "%"
        | C.OLt -> "<" | C.OLe -> "<=" | C.OEq -> "==" | C.OConcat -> "++" | _ -> "?" in
      p a ^ " " ^ op ^ " " ^ p b
  | C.EIf (c, a, b) -> "if " ^ pp_expr env c ^ " then " ^ pp_expr env a ^ " else " ^ pp_expr env b
  | _ -> "..."

and pp_and env e = match e with C.EBin (C.OAnd, _, _) -> pp_expr env e | _ -> pp_expr env e

let rec pp_pf (env : (string * string) list) : C.pf -> string = function
  | C.PfGuard g -> pp_expr env g
  | C.PfAtom (r, ps) ->
      let pp_pat = function
        | C.PVar x -> (match List.assoc_opt x env with Some s -> s | None -> x)
        | C.PWild -> "_"
        | C.PConst v -> Zint.show_value v
      in
      Printf.sprintf "%s(%s)" r (String.concat ", " (List.map pp_pat ps))
  | C.PfAnd (a, b) -> pp_pf env a ^ " && " ^ pp_pf env b
  | C.PfOr (a, b) -> "(" ^ pp_pf env a ^ " || " ^ pp_pf env b ^ ")"

let show_inferred (rels : (string * rel_info) list) ((h, (pr : C.prop)) : string * C.prop) : string =
  let cols = match List.assoc_opt h rels with Some ri -> List.map fst ri.cols | None -> pr.C.pvars0 in
  let env = List.combine pr.C.pvars0 cols in
  Printf.sprintf "%s(%s) => %s" h (String.concat ", " cols) (pp_pf env pr.C.pbody)

(* ---------- suggested fixes ---------- *)

type fix_kind = FixNarrowing | FixStopgap

(* Fixes found while explaining failures: text to insert, with its kind so
   `ol check --fix` refuses silent domain-narrowing edits unless the user
   explicitly passes `--allow-narrowing`. *)
let fixes : (pos * string * fix_kind) list ref = ref []

let show_pat = function
  | C.PVar x -> clean x
  | C.PWild -> "_"
  | C.PConst v -> Zint.show_value v

let show_literal = function
  | C.LPos (r, ps) -> r ^ "(" ^ String.concat ", " (List.map show_pat ps) ^ ")"
  | C.LNeg (r, ps) -> "not " ^ r ^ "(" ^ String.concat ", " (List.map show_pat ps) ^ ")"
  | C.LGuard e -> pp_expr [] e
  | C.LBind (x, e) -> clean x ^ " = " ^ pp_expr [] e
  | C.LIn (x, e) -> clean x ^ " in " ^ pp_expr [] e

let has_gensym_name (s : string) =
  let n = String.length s in
  let rec go i =
    if i >= n then false
    else
      match s.[i] with
      | '%' -> true
      | '!' when i + 1 < n && ((s.[i + 1] >= 'a' && s.[i + 1] <= 'z') || (s.[i + 1] >= 'A' && s.[i + 1] <= 'Z')) ->
          i > 0 && ((s.[i - 1] >= 'a' && s.[i - 1] <= 'z') || (s.[i - 1] >= '0' && s.[i - 1] <= '9'))
      | '#' when i + 1 < n && (s.[i + 1] = 'f' || s.[i + 1] = 'a' || s.[i + 1] = 'n') ->
          (* skip compiler-generated internal views like #agg1, #ne1, #f0 *)
          String.starts_with ~prefix:"#agg" (String.sub s i (n - i))
          || String.starts_with ~prefix:"#ne" (String.sub s i (n - i))
          || (i + 2 < n && s.[i + 1] = 'f' && s.[i + 2] >= '0' && s.[i + 2] <= '9')
      | _ -> go (i + 1)
  in
  go 0

(* Records a narrowing fix for the rule at [rp] and says what it is. *)
let fix_text ?(record = true) (rp : pos) (lits : C.literal list) (why : string) : string =
  let text = String.concat ", " (List.map show_literal lits) in
  if has_gensym_name text then ""
  else begin
    (match Hashtbl.find_opt rule_ends (rp.line, rp.col) with
     | Some (dot, has_body) when record ->
         let entry = (dot, (if has_body then ", " else " :- ") ^ text, FixNarrowing) in
         if not (List.mem entry !fixes) then fixes := !fixes @ [ entry ]
     | _ -> ());
    Printf.sprintf "  Suggested fix (%s; narrows this rule's domain -- `ol check --fix --allow-narrowing` applies it):\n    line %s: add `%s`\n" why (show_line rp) text
  end

(* the relations [r] reads, directly or through the views it reads *)
let depends (defs : C.rule list) (r : string) : string list =
  let rec go seen = function
    | [] -> seen
    | x :: rest when List.mem x seen -> go seen rest
    | x :: rest ->
        let reads =
          List.concat_map
            (fun (ru : C.rule) ->
              if ru.C.head = x && ru.C.rwhen = C.Now then
                List.filter_map (function C.LPos (y, _) | C.LNeg (y, _) -> Some y | _ -> None) ru.C.body
              else [])
            defs
        in
        go (x :: seen) (reads @ rest)
  in
  go [] [ r ]

(* [not rel(ps)] contradicts a positive literal of the body it joins *)
let contradicts (body : C.literal list) (rel, ps) =
  List.exists
    (function
      | C.LPos (r', ps') when r' = rel && List.length ps = List.length ps' ->
          List.for_all2 (fun p p' -> p = C.PWild || p = p') ps ps'
      | _ -> false)
    body

(* Literals that might keep rule [y] from making a fact [x] also makes:
   [not R(key, _)] when [y] creates [R] facts without reading them, and the
   negation of each of [x]'s positive literals, with [x]'s key variables
   renamed to [y]'s (other variables become wildcards). *)
let key_fix_candidates (defs : C.rule list) (ks : int list) (x : C.rule) (y : C.rule) : C.literal list list =
  let r = y.C.head in
  let var e = match e with C.EVar v -> Some v | _ -> None in
  let ren =
    List.filter_map
      (fun i ->
        match (Option.bind (List.nth_opt x.C.head_args i) var, Option.bind (List.nth_opt y.C.head_args i) var) with
        | Some a, Some b -> Some (a, b)
        | _ -> None)
      ks
  in
  let reads_r = List.exists (function C.LPos (r', _) -> r' = r | _ -> false) y.C.body in
  (* a key column computed by an expression is named first, so the
     [not] can say which fact must not exist yet *)
  let used =
    List.concat_map
      (function
        | C.LPos (_, ps) | C.LNeg (_, ps) -> List.filter_map (function C.PVar v -> Some v | _ -> None) ps
        | C.LBind (v, _) | C.LIn (v, _) -> [ v ]
        | C.LGuard _ -> [])
      y.C.body
  in
  let rec fresh i = let v = "k" ^ string_of_int i in if List.mem v used then fresh (i + 1) else v in
  let existing =
    if reads_r || y.C.rwhen = C.Now then []
    else
      let binds, pats =
        List.fold_left
          (fun (bs, ps) (i, e) ->
            if not (List.mem i ks) then (bs, ps @ [ C.PWild ])
            else
              match var e with
              | Some v -> (bs, ps @ [ C.PVar v ])
              | None -> (
                  match e with
                  | C.EConst (v, _) -> (bs, ps @ [ C.PConst v ])
                  | _ ->
                      let k = fresh (List.length bs + 1) in
                      (bs @ [ C.LBind (k, e) ], ps @ [ C.PVar k ])))
          ([], [])
          (List.mapi (fun i e -> (i, e)) y.C.head_args)
      in
      [ binds @ [ C.LNeg (r, pats) ] ]
  in
  let from_x =
    List.filter_map
      (function
        | C.LPos (rel, ps) ->
            let ps' =
              List.map
                (function C.PVar v -> (match List.assoc_opt v ren with Some b -> C.PVar b | None -> C.PWild) | p -> p)
                ps
            in
            let mapped = List.length (List.filter (function C.PVar _ -> true | _ -> false) ps') in
            if mapped = 0 then None else Some (mapped, [ C.LNeg (rel, ps') ])
        | _ -> None)
      x.C.body
  in
  let from_x = List.map snd (List.stable_sort (fun (a, _) (b, _) -> compare b a) from_x) in
  List.filter
    (List.for_all (function
      | C.LNeg (rel, ps) ->
          (not (contradicts y.C.body (rel, ps)))
          && (y.C.rwhen = C.Next || not (List.mem r (depends defs rel)))
          && not (List.mem (C.LNeg (rel, ps)) y.C.body)
      | _ -> true))
    (existing @ from_x)

(* A literal that, added to one of the two rules, lets the checker prove
   they agree on the key, with the rule it goes in. *)
let key_fix cdecls props kctx (defs : C.rule list) (ks : int list) (r1 : C.rule) (r2 : C.rule) :
    (C.rule * C.literal list) option =
  let ok a b = C.key_pair cdecls props kctx defs ks a b = None && C.key_pair cdecls props kctx defs ks b a = None in
  let full = !Ol_budget.steps in
  Ol_budget.steps := min full 20_000;
  Fun.protect ~finally:(fun () -> Ol_budget.steps := full) (fun () ->
      let try_on (x : C.rule) (y : C.rule) =
        List.find_map
          (fun lit ->
            let y' = { y with C.body = y.C.body @ lit } in
            match C.check_body cdecls [] y'.C.body with
            | None -> None
            | Some _ ->
                let good = if r1 == r2 || r1 = r2 then ok y' y' else ok x y' in
                if good then Some (y, lit) else None)
          (List.filteri (fun i _ -> i < 8) (key_fix_candidates defs ks x y))
      in
      match try_on r1 r2 with Some f -> Some f | None -> if r1 == r2 || r1 = r2 then None else try_on r2 r1)

(* substitute expressions for variables (the property's column names) *)
let rec subst (m : (string * C.expr) list) (e : C.expr) : C.expr =
  let s = subst m in
  let without xs = List.filter (fun (v, _) -> not (List.mem v xs)) m in
  match e with
  | C.EVar x -> ( match List.assoc_opt x m with Some e' -> e' | None -> e)
  | C.EConst _ | C.ENil _ -> e
  | C.EUn (o, a) -> C.EUn (o, s a)
  | C.EBin (o, a, b) -> C.EBin (o, s a, s b)
  | C.EPair (a, b) -> C.EPair (s a, s b)
  | C.EFst a -> C.EFst (s a)
  | C.ESnd a -> C.ESnd (s a)
  | C.EInl (t, a) -> C.EInl (t, s a)
  | C.EInr (t, a) -> C.EInr (t, s a)
  | C.ECase (a, x, l, y, r) -> C.ECase (s a, x, subst (without [ x ]) l, y, subst (without [ y ]) r)
  | C.EIf (a, b, c) -> C.EIf (s a, s b, s c)
  | C.ELet (x, a, b) -> C.ELet (x, s a, subst (without [ x ]) b)
  | C.ECons (a, b) -> C.ECons (s a, s b)
  | C.EFold (l, i, x, acc, b) -> C.EFold (s l, s i, x, acc, subst (without [ x; acc ]) b)

let rec guard_conjuncts (f : C.pf) : C.expr list =
  match f with
  | C.PfGuard e ->
      let rec split = function C.EBin (C.OAnd, a, b) -> split a @ split b | e -> [ e ] in
      split e
  | C.PfAnd (a, b) -> guard_conjuncts a @ guard_conjuncts b
  | _ -> []

(* A condition that, added to the rule, makes it keep the property: the
   failing part of the property, about the fact the rule makes. *)
let prop_fix cdecls props (r : C.rule) (g : C.ctx) (pr : C.prop) : C.literal option =
  let m = List.combine pr.C.pvars0 r.C.head_args in
  let full = !Ol_budget.steps in
  Ol_budget.steps := min full 20_000;
  ignore g;
  Fun.protect ~finally:(fun () -> Ol_budget.steps := full) (fun () ->
      let cs = guard_conjuncts pr.C.pbody in
      let all = match cs with [] -> [] | c :: rest -> [ List.fold_left (fun a b -> C.EBin (C.OAnd, a, b)) c rest ] in
      (* one part of the property first: usually only one part fails *)
      List.find_map
        (fun c ->
          let lit = C.LGuard (subst m c) in
          let r' = { r with C.body = r.C.body @ [ lit ] } in
          match C.check_body cdecls [] r'.C.body with
          | Some g' when C.prove_prop cdecls props r' g' pr = None -> Some lit
          | _ -> None)
        (cs @ all))

(* --stopgap: also suggest an input contract that rules a failing case out.
   Off by default: it is a patch for a running program (it changes no rule
   or state, only which events are accepted), not the fix, and a default
   that offered it would invite the cheapest edit that compiles. *)
let stopgap = ref false

(* An input contract under which rule [r] keeps property [pr]: the failing
   part of the property, as a condition on the columns of one input fact
   the rule reads, guarded by the rule's own conditions on that fact (so it
   rejects only events the rule fires on with a fact that breaks it). The
   verified checker must prove the property with it: input contracts are
   premises of the proofs (input_contracts_ok_sound). The input relation
   and the contract's text. *)
let prop_stopgap cdecls props ~(cols_of : string -> string list) (r : C.rule) (pr : C.prop) : (string * string) option =
  let m = List.combine pr.C.pvars0 r.C.head_args in
  let full = !Ol_budget.steps in
  Ol_budget.steps := min full 20_000;
  Fun.protect ~finally:(fun () -> Ol_budget.steps := full) (fun () ->
      let binds = List.filter_map (function C.LBind (x, e) -> Some (x, e) | _ -> None) r.C.body in
      (* through [x = e] to what the facts give *)
      let rec inline k e = if k = 0 then e else inline (k - 1) (subst binds e) in
      let inputs =
        List.filter_map
          (function C.LPos (rel, ps) when C.role_of cdecls rel = Some C.Input -> Some (rel, ps) | _ -> None)
          r.C.body
      in
      let cs = guard_conjuncts pr.C.pbody in
      let all = match cs with [] | [ _ ] -> [] | c :: rest -> [ List.fold_left (fun a b -> C.EBin (C.OAnd, a, b)) c rest ] in
      let conj = function [] -> None | g :: gs -> Some (List.fold_left (fun a b -> C.EBin (C.OAnd, a, b)) g gs) in
      List.find_map
        (fun c ->
          let c = inline 4 (subst m c) in
          List.find_map
            (fun (rel, ps) ->
              let names = cols_of rel in
              let tys = match C.cols cdecls rel with Some ts -> ts | None -> [] in
              if List.length names <> List.length ps || List.length tys <> List.length ps then None
              else
                (* the fact's variables, as its columns' names (the first column of each) *)
                let ren =
                  List.fold_left
                    (fun acc (p, n) -> match p with C.PVar x when not (List.mem_assoc x acc) -> acc @ [ (x, n) ] | _ -> acc)
                    [] (List.combine ps names)
                in
                let over e = fv e <> [] && List.for_all (fun x -> List.mem_assoc x ren) (fv e) in
                if not (over c) then None
                else
                  let cols e = subst (List.map (fun (x, n) -> (x, C.EVar n)) ren) e in
                  let own =
                    List.filter_map
                      (function C.LGuard g -> let g = inline 4 g in if over g then Some (cols g) else None | _ -> None)
                      r.C.body
                    @ List.concat
                        (List.map2
                           (fun (p, n) t -> match p with C.PConst v -> [ C.EBin (C.OEq, C.EVar n, C.EConst (v, t)) ] | _ -> [])
                           (List.combine ps names) tys)
                  in
                  let cond = match conj own with None -> cols c | Some g -> C.EBin (C.OOr, C.EUn (C.ONot, g), cols c) in
                  let contract = (rel, { C.pvars0 = names; pbody = C.PfGuard cond }) in
                  if not (C.prop_wf cdecls contract && C.pf_pure (snd contract).C.pbody) then None
                  else
                    match C.check_body cdecls [] r.C.body with
                    | Some g when C.prove_prop cdecls (props @ [ contract ]) r g pr = None ->
                        let used = List.filter (fun n -> List.mem n (fv cond)) names in
                        Some (rel, Printf.sprintf "checked %s(%s) => %s." rel (String.concat ", " used) (pp_expr [] cond))
                    | _ -> None)
            inputs)
        (cs @ all))

(* The stopgap's message, recorded for `ol check --fix --stopgap`: a
   top-level line before the declaration at [at]. *)
let stopgap_text (at : pos) (rel, text) =
  let pos = { line = at.line; col = 1 } in
  let entry = (pos, text ^ "\n", FixStopgap) in
  if not (List.mem entry !fixes) then fixes := !fixes @ [ entry ];
  Printf.sprintf
    "  Stopgap (with it, the checker proves the property for this rule; `ol check --fix --stopgap` adds it):\n\
    \    line %s: add `%s`\n\
    \  An input contract: the host rejects every event whose %s fact breaks it, before any rule runs.\n\
    \  It changes no rule or state, only which events are accepted, so it can patch a running\n\
    \  program; then fix the rule or state what it reads, and remove it.\n"
    (show_line at) text rel

(* ---------- programs ---------- *)

(* ---------- the page: a client's DOM as relations ---------- *)

(* A client program draws its page by deriving these facts each tick; the
   trusted renderer (runtime/web/ol-dom.js) makes the DOM match them, and
   turns clicks and form submissions into the input facts. An element is
   named by (kind, key): a constant kind per rule keeps keys easy to prove. *)
let dom_rels : (string * (role * sty list)) list =
  [ ("node", (ROutput, [ TyStr; TyInt; TyStr; TyInt; TyInt; TyStr ]));
    ("text", (ROutput, [ TyStr; TyInt; TyStr ]));
    ("attr", (ROutput, [ TyStr; TyInt; TyStr; TyStr ]));
    ("click", (RInput, [ TyInt; TyStr; TyInt ]));
    ("submitted", (RInput, [ TyInt; TyStr; TyInt ]));
    ("field", (RInput, [ TyInt; TyStr; TyStr ])) ]

let dom_signature = function
  | "node" -> "output node(kind: str, key: int, parent: str, pkey: int, pos: int, tag: str)"
  | "text" -> "output text(kind: str, key: int, value: str)"
  | "attr" -> "output attr(kind: str, key: int, name: str, value: str)"
  | "click" -> "input click(rid: int, kind: str, key: int)"
  | "submitted" -> "input submitted(rid: int, kind: str, key: int)"
  | _ -> "input field(rid: int, name: str, value: str)"

(* the keys that make the page well defined: one element, one text, one value per attribute *)
let dom_keys = [ ("node", [ 0; 1 ]); ("text", [ 0; 1 ]); ("attr", [ 0; 1; 2 ]) ]

(* What the browser runtime gives a client program, by construction (ol.js
   and ol-dom.js, trusted like the server's I/O): each tick has one id, at
   most one click, one form submission, one clock reading, one connection
   event and one batch of random bits, one value per URL parameter, per
   stored key and per form field (the first, as for a server's form), and at
   most one edited field, key press and file. *)
let browser_keys = Olart.browser_keys

(* ---------- the cost of proving ---------- *)

(* How long each proof obligation took, in CPU seconds; one label may add up
   several checks (a key retried as more keys are proved). *)
let timings : (string, float) Hashtbl.t = Hashtbl.create 16

(* what the compiler is working on, for the message when it runs out of memory *)
let doing = ref "reading the program"

let timed label f =
  doing := label;
  let t0 = Sys.time () in
  if trace then Printf.eprintf "[%7.1fs] %s ...\n%!" t0 label;
  let r = f () in
  let dt = Sys.time () -. t0 in
  if trace && dt >= 0.5 then Printf.eprintf "[%7.1fs] %s took %.1fs\n%!" (Sys.time ()) label dt;
  Hashtbl.replace timings label (dt +. Option.value ~default:0. (Hashtbl.find_opt timings label));
  r

(* ---------- a time limit per proof ----------

   The step budget bounds a proof's case split, but one step can be costly
   (large rules, many facts read, big inlined functions), so a proof could
   still run for many minutes. So each proof, and each search for an example
   that explains a failed one, also gets a wall-clock limit: OL_PROOF_SECS or
   --proof-secs N (60 s by default; 0 turns it off). Running out never proves
   anything: like running out of steps, the proof is not proved (it gave up),
   and the message says so. *)
exception Out_of_time

let proof_secs =
  ref (match Option.bind (Sys.getenv_opt "OL_PROOF_SECS") float_of_string_opt with Some f -> f | None -> 60.)

let in_limit = ref false

(* ---------- a memory limit ----------

   One proof can also run out of memory long before its time is up: a case
   split or an elimination that doubles at each step fills gigabytes in
   seconds, and the system then kills the compiler with no message. So the
   heap is checked as it grows (a sampled allocation callback, which runs in
   the domain that allocates): over OL_CHECK_MB or --check-mb N megabytes
   (3072 by default; 0 turns it off) it raises [Out_of_memory_limit]. Inside
   a proof that is like running out of time: not proved, and the message says
   which proof; anywhere else the check stops and says what it was doing. *)
exception Out_of_memory_limit

let check_mb =
  ref (match Option.bind (Sys.getenv_opt "OL_CHECK_MB") int_of_string_opt with Some n -> n | None -> 3072)

let heap_mb () = (Gc.quick_stat ()).Gc.heap_words / (1048576 / (Sys.word_size / 8))

let proof_deadline = ref 0.

let mem_check () =
  if !proof_deadline > 0. && Unix.gettimeofday () > !proof_deadline then raise Out_of_time;
  if !check_mb > 0 && heap_mb () > !check_mb then begin
    (* the heap may be mostly garbage, say from a proof that gave up *)
    Gc.full_major ();
    if heap_mb () > !check_mb then raise Out_of_memory_limit
  end

(* [f] with the memory limit (and Windows cooperative wall-clock deadline) checked as it allocates *)
let with_mem_limit (f : unit -> 'a) : 'a =
  if !check_mb <= 0 && not (Sys.win32 && !proof_secs > 0.) then f ()
  else
    match
      Gc.Memprof.start ~sampling_rate:1e-5 ~callstack_size:0
        { Gc.Memprof.null_tracker with
          alloc_minor = (fun _ -> mem_check (); None);
          alloc_major = (fun _ -> mem_check (); None) }
    with
    | exception _ -> f () (* a profile is already running: it checks *)
    | prof -> Fun.protect ~finally:(fun () -> Gc.Memprof.stop (); Gc.Memprof.discard prof) f

(* the last [within] gave up for memory, not time *)
let mem_hit = ref false

let within (f : unit -> 'a) : 'a option =
  mem_hit := false;
  if !in_limit then Some (f ())
  else if !proof_secs <= 0. then (
    in_limit := true;
    match f () with
    | r -> in_limit := false; Some r
    | exception Out_of_memory_limit -> in_limit := false; mem_hit := true; None
    | exception e -> in_limit := false; raise e)
  else if Sys.win32 then (
    (* Windows has no SIGALRM: enforce --proof-secs cooperatively via Memprof allocation checks *)
    in_limit := true;
    proof_deadline := Unix.gettimeofday () +. !proof_secs;
    let stop () = proof_deadline := 0.; in_limit := false in
    match f () with
    | r -> stop (); Some r
    | exception Out_of_time -> stop (); None
    | exception Out_of_memory_limit -> stop (); mem_hit := true; None
    | exception e -> stop (); raise e)
  else begin
    in_limit := true;
    let old = Sys.signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Out_of_time)) in
    let arm secs = ignore (Unix.setitimer Unix.ITIMER_REAL { Unix.it_interval = 0.; it_value = secs }) in
    let stop () = arm 0.; Sys.set_signal Sys.sigalrm old; in_limit := false in
    arm !proof_secs;
    match f () with
    | r -> stop (); Some r
    | exception Out_of_time -> stop (); None
    | exception Out_of_memory_limit -> stop (); mem_hit := true; None
    | exception e -> stop (); raise e
  end

let out_of_time what =
  if !mem_hit then
    Printf.sprintf "gave up %s: it needed more than %d MB (the memory limit; OL_CHECK_MB or --check-mb N allows more)"
      what !check_mb
  else
    Printf.sprintf "gave up %s after %.0f s (the time limit; OL_PROOF_SECS or --proof-secs N gives it longer)" what !proof_secs

(* A proof under the limit: running out of time means not proved. *)
let timed_proof label (f : unit -> bool) : bool =
  timed label (fun () ->
      match within f with
      | Some b -> b
      | None -> Printf.eprintf "%s\n%!" (out_of_time ("proving " ^ label)); false)

(* [refute] marks a case it returns only because it ran out of steps *)
let gave_up lits = List.mem C.gave_up lits

(* What makes a case split large, for the rules behind a proof: relations
   written by many rules, properties with || of the facts read, many [not]s. *)
let blowup_sources (all_rules : (C.rule * pos) list) (props : C.props) (rs : C.rule list) : string list =
  let read = List.sort_uniq compare (List.concat_map (fun (r : C.rule) -> List.map fst (C.insts r.C.body)) rs) in
  let heads = List.sort_uniq compare (List.map (fun (r : C.rule) -> r.C.head) rs) in
  let writers rel = List.length (List.filter (fun ((r : C.rule), _) -> r.C.head = rel) all_rules) in
  let rec ors = function C.PfOr _ -> true | C.PfAnd (a, b) -> ors a || ors b | _ -> false in
  let many =
    List.filter_map
      (fun rel -> let n = writers rel in if n >= 4 then Some (Printf.sprintf "%d rules write %s" n rel) else None)
      (List.sort_uniq compare (heads @ read))
  in
  let disj =
    List.filter_map
      (fun rel ->
        let n = List.length (List.filter (fun (r, (pr : C.prop)) -> r = rel && ors pr.C.pbody) props) in
        if n > 0 then Some (Printf.sprintf "%d propert%s of %s with ||" n (if n = 1 then "y" else "ies") rel) else None)
      read
  in
  let negs =
    List.fold_left (fun a (r : C.rule) -> a + List.length (List.filter (function C.LNeg _ -> true | _ -> false) r.C.body)) 0 rs
  in
  many @ disj @ if negs >= 3 then [ Printf.sprintf "%d not literals" negs ] else []

(* ---------- predicting what a proof costs ----------

   Before any proof runs, each one's case split is estimated from the
   program's shape, the things [blowup_sources] names after a proof gave
   up: a rule weighs (1 + its [not] literals) times the number of
   alternatives (|| cases) of the properties of each relation it reads; a key
   proof takes every pair of the rules that write the relation, so it costs
   the sum, over those pairs, of the product of their weights; a property
   proof, each writer's weight times the property's own alternatives. Steps
   also get slow when a rule is large (big page templates, inlined
   functions), so the size of each rule, in expression nodes, is counted
   too. This only predicts: nothing proved depends on it. *)

type estimate = {
  e_label : string; (* as Elab.check_times labels the proof *)
  e_secs : float; (* the predicted CPU time *)
  e_cases : float;
  e_nodes : int; (* the largest rule's size *)
  e_why : string list;
  e_pos : pos;
}

(* || in a guard is a case split too *)
let rec guard_alts = function
  | C.EBin (C.OOr, a, b) -> guard_alts a +. guard_alts b
  | C.EBin (C.OAnd, a, b) -> guard_alts a *. guard_alts b
  | _ -> 1.

let rec pf_alts = function
  | C.PfOr (a, b) -> pf_alts a +. pf_alts b
  | C.PfAnd (a, b) -> pf_alts a *. pf_alts b
  | C.PfGuard e -> guard_alts e
  | _ -> 1.

(* Alternatives that are all comparisons ([x == 1 || x == 2], [x < 0 || x >
   9], [y == z || y == z + 2]) cost the checker little: it takes in the
   bounds they imply, of a value or of a difference of two, before splitting
   (Props.new_bounds), which usually settles the arithmetic without a
   split. The others still split. *)
let rec bound_leaf = function
  | C.EBin ((C.OEq | C.OLe | C.OLt), _, _) -> true
  | C.EUn (C.ONot, a) -> bound_leaf a
  | _ -> false

let rec all_bounds = function C.EBin ((C.OOr | C.OAnd), a, b) -> all_bounds a && all_bounds b | e -> bound_leaf e

let rec pf_all_bounds = function
  | C.PfOr (a, b) | C.PfAnd (a, b) -> pf_all_bounds a && pf_all_bounds b
  | C.PfGuard e -> all_bounds e
  | _ -> false

let hard_alts p = if pf_all_bounds p then 1. else pf_alts p

let rec expr_nodes = function
  | C.EVar _ | C.EConst _ | C.ENil _ -> 1
  | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> 1 + expr_nodes a
  | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) | C.ELet (_, a, b) -> 1 + expr_nodes a + expr_nodes b
  | C.EIf (a, b, c) | C.ECase (a, _, b, _, c) -> 1 + expr_nodes a + expr_nodes b + expr_nodes c
  | C.EFold (l, i, _, _, b) -> 1 + expr_nodes l + expr_nodes i + expr_nodes b

let rule_nodes (r : C.rule) =
  List.fold_left (fun n e -> n + expr_nodes e) 0 r.C.head_args
  + (match r.C.ragg with Some e -> expr_nodes e | None -> 0)
  + List.fold_left
      (fun n l -> n + match l with C.LBind (_, e) | C.LGuard e | C.LIn (_, e) -> expr_nodes e | C.LPos (_, ps) | C.LNeg (_, ps) -> List.length ps)
      0 r.C.body

let cap x = Float.min x 1e15

let rec expr_vars = function
  | C.EVar x -> [ x ]
  | C.EConst _ | C.ENil _ -> []
  | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> expr_vars a
  | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) | C.ELet (_, a, b) -> expr_vars a @ expr_vars b
  | C.EIf (a, b, c) | C.ECase (a, _, b, _, c) -> expr_vars a @ expr_vars b @ expr_vars c
  | C.EFold (l, i, _, _, b) -> expr_vars l @ expr_vars i @ expr_vars b

(* The arithmetic of a rule: one expression (a head argument, a condition)
   that ties together w variables, each read from a relation whose
   properties have || the checker must split (a alternatives), makes it
   search the combinations, at a cost measured (on programs made to grow
   it) as about the product of the alternatives times w. A rule's score is
   its costliest expression's. *)
let arith_score (alts : string -> float) (r : C.rule) : float * int =
  let from_atom = Hashtbl.create 16 in
  List.iter
    (function
      | C.LPos (x, ps) ->
          List.iter (function C.PVar v -> Hashtbl.replace from_atom v (Float.max (alts x) (Option.value ~default:1. (Hashtbl.find_opt from_atom v))) | _ -> ()) ps
      | _ -> ())
    r.C.body;
  let binds = List.filter_map (function C.LBind (x, e) -> Some (x, e) | _ -> None) r.C.body in
  (* a bound variable stands for the variables of its expression *)
  let rec base seen v =
    if List.mem v seen then []
    else match List.assoc_opt v binds with Some e -> List.concat_map (base (v :: seen)) (expr_vars e) | None -> [ v ]
  in
  let exprs =
    r.C.head_args @ Option.to_list r.C.ragg
    @ List.filter_map (function C.LGuard e | C.LBind (_, e) -> Some e | _ -> None) r.C.body
  in
  List.fold_left
    (fun (best, bw) e ->
      let vs = List.sort_uniq compare (List.concat_map (base []) (expr_vars e)) in
      let branching = List.filter_map (fun v -> match Hashtbl.find_opt from_atom v with Some a when a > 1. -> Some a | _ -> None) vs in
      let w = List.length branching in
      let s = cap (List.fold_left ( *. ) 1. branching *. float w) in
      if s > best then (s, w) else (best, bw))
    (1., 0) exprs

(* measured costs, per case of a split and per unit of [arith_score] *)
let secs_per_case = 5e-7
let secs_per_pair = 2.6e-5
let secs_per_arith = 2.5e-4

let estimate_costs ~(label : string * int list -> string) ~(rules : (C.rule * pos) list) ~(props : C.props)
    ~(keys : (string * int list) list) ~(stated : (prop_decl * (string * C.prop)) list)
    ~(answers : (string * int * (string * int) list) list) : estimate list =
  let alts rel =
    List.fold_left (fun a (r, (pr : C.prop)) -> if r = rel then a *. pf_alts pr.C.pbody else a) 1. props
  in
  let hard rel =
    List.fold_left (fun a (r, (pr : C.prop)) -> if r = rel then a *. hard_alts pr.C.pbody else a) 1. props
  in
  let negs (r : C.rule) = List.length (List.filter (function C.LNeg _ -> true | _ -> false) r.C.body) in
  let weight (r : C.rule) =
    cap
      (float (1 + negs r)
      *. List.fold_left (fun a l -> match l with C.LPos (x, _) -> a *. alts x | _ -> a) 1. r.C.body)
  in
  let writers rel = List.filter (fun ((r : C.rule), _) -> r.C.head = rel) rules in
  let why (rs : (C.rule * pos) list) =
    let heads = List.sort_uniq compare (List.map (fun ((r : C.rule), _) -> r.C.head) rs) in
    let many =
      List.filter_map
        (fun h -> let n = List.length (writers h) in if n >= 4 then Some (Printf.sprintf "%d rules write %s" n h) else None)
        heads
    in
    let read = List.sort_uniq compare (List.concat_map (fun ((r : C.rule), _) -> List.filter_map (function C.LPos (x, _) -> Some x | _ -> None) r.C.body) rs) in
    let disj =
      List.filter_map (fun x -> let a = alts x in if a > 1. then Some (Printf.sprintf "properties of %s with %.0f cases (||)" x a) else None) read
    in
    let n = List.fold_left (fun a (r, _) -> a + negs r) 0 rs in
    let big =
      List.filter_map
        (fun ((r : C.rule), rp) -> let k = rule_nodes r in if k >= 2000 then Some (Printf.sprintf "a rule of %d expression nodes (line %s)" k (show_line rp)) else None)
        rs
    in
    let arith =
      List.filter_map
        (fun ((r : C.rule), rp) ->
          let _, w = arith_score hard r in
          if w >= 3 then Some (Printf.sprintf "arithmetic over %d values with || properties (line %s)" w (show_line rp)) else None)
        rs
    in
    many @ disj @ (if n >= 6 then [ Printf.sprintf "%d not literals" n ] else []) @ arith @ big
  in
  let arith r = fst (arith_score hard r) in
  let nodes rs = List.fold_left (fun a ((r : C.rule), _) -> max a (rule_nodes r)) 0 rs in
  let first_pos rs = match rs with (_, p) :: _ -> p | [] -> { line = 1; col = 1 } in
  let mk ?(per = secs_per_case) label cases ar rs pos =
    { e_label = label; e_secs = (per *. cases) +. (secs_per_arith *. ar); e_cases = cases; e_nodes = nodes rs;
      e_why = why rs; e_pos = pos }
  in
  let key_est ((rel, _) as k) =
    let ws = writers rel in
    (* a key proof compares two heads: it splits on their [not]s, and on the
       properties of what they read only as far as the heads need, so (as
       measured) the pairs of rules count, not the || of what they read *)
    let w = Array.of_list (List.map (fun ((r : C.rule), _) -> float (1 + negs r)) ws) in
    let s = ref 0. in
    Array.iteri (fun i a -> for j = i to Array.length w - 1 do s := cap (!s +. (a *. w.(j))) done) w;
    mk ~per:secs_per_pair (label k) !s 0. ws (first_pos ws)
  in
  let prop_ests =
    List.concat_map
      (fun ((d : prop_decl), (rel, (pr : C.prop))) ->
        List.map
          (fun ((r, rp) as w) ->
            mk (Printf.sprintf "property at line %s (rule at line %s)" (show_line d.ppos) (show_line rp))
              (cap (weight r *. pf_alts pr.C.pbody)) (cap (arith r *. hard_alts pr.C.pbody)) [ w ] d.ppos)
          (writers rel))
      stated
  in
  let ans_ests =
    List.map
      (fun (src, _, targets) ->
        let ws = List.concat_map (fun (t, _) -> writers t) targets in
        mk (Printf.sprintf "answers for %s" src)
          (List.fold_left (fun a (r, _) -> cap (a +. weight r)) 0. ws)
          (List.fold_left (fun a (r, _) -> cap (a +. arith r)) 0. ws)
          ws (first_pos ws))
      answers
  in
  List.sort (fun a b -> compare b.e_secs a.e_secs) (List.map key_est keys @ prop_ests @ ans_ests)

(* the last compile's estimates (ol check --estimate prints them) *)
let last_estimates : estimate list ref = ref []

(* a proof predicted to take this many seconds, or with a rule this large, is
   warned about before it runs (OL_WARN_SECS, OL_WARN_NODES) *)
let env_num name dflt = match Option.bind (Sys.getenv_opt name) float_of_string_opt with Some x -> x | None -> dflt
let warn_secs = ref (env_num "OL_WARN_SECS" 2.)
let warn_nodes = ref (int_of_float (env_num "OL_WARN_NODES" 5000.))

let show_secs x =
  if x >= 1e9 then "far longer than any limit"
  else if x >= 3600. then Printf.sprintf "%.0f h" (x /. 3600.)
  else if x >= 10. then Printf.sprintf "%.0f s" x
  else if x >= 0.01 then Printf.sprintf "%.2f s" x
  else "< 0.01 s"

let gave_up_msg what sources =
  Printf.sprintf
    "gave up proving %s after %d steps: the case split grew too large%s.\n  Raise the budget with --check-budget N, or make the proof smaller: split the relation, or state narrower properties of what it reads."
    what (Ol_budget.fuel ())
    (match sources with [] -> "" | l -> " (largest sources: " ^ String.concat "; " l ^ ")")

(* Dev mode (`ol run --dev`) compiles without proving, to start at once:
   every declared key and [answers] is then checked on every tick, and the
   proofs run in the background. *)
let proving = ref true

(* ---------- modules ---------- *)

(* The standard modules: OL_STD, or std/ beside a released ol (bin/../std),
   or std/ in the outcome-lang checkout the compiler was built in; [std_path]
   when set (the browser playground, whose std/ is in memory) comes first. *)
let std_path : string option ref = ref None

let std_dir () =
  match (!std_path, Sys.getenv_opt "OL_STD") with
  | Some d, _ | None, Some d when d <> "" -> d
  | _ ->
      let exe =
        try Unix.realpath Sys.executable_name with _ -> Sys.executable_name
      in
      let dir = Filename.dirname exe in
      let has_std d = Sys.file_exists (Filename.concat d "lists.ol") in
      let candidates =
        [
          Filename.concat dir "std";
          Filename.concat (Filename.dirname dir) "share/outcome-lang/std";
          Filename.concat (Filename.dirname dir) "std";
          Filename.concat (Filename.dirname (Filename.dirname dir)) "std";
        ]
      in
      (match List.find_opt has_std candidates with
       | Some d -> d
       | None ->
           let rec walk d n =
             let c = Filename.concat d "std" in
             if has_std c then Some c
             else
               let p = Filename.dirname d in
               if n <= 0 || p = d then None else walk p (n - 1)
           in
           (match walk dir 6 with
            | Some d -> d
            | None -> if has_std "std" then "std" else Filename.concat (Filename.dirname dir) "share/outcome-lang/std"))

(* module files by path, numbered (their positions are offset by the number) *)
let module_index : (string, int) Hashtbl.t = Hashtbl.create 8

(* the module files the last compile used (dev mode watches them) *)
let modules_used : string list ref = ref []

let read_text f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

(* ---------- module instances ---------- *)

(* Every relation and function name in a declaration, through [f]. *)
let rec rename_expr f (e : expr) : expr =
  let r = rename_expr f in
  let d =
    match e.e with
    | ECall (n, args) -> ECall (f n, List.map r args)
    | EBin (o, a, b) -> EBin (o, r a, r b)
    | EUn (o, a) -> EUn (o, r a)
    | ENamed (k, a) -> ENamed (k, r a)
    | ETuple es -> ETuple (List.map r es)
    | EProj (a, i) -> EProj (r a, i)
    | EList es -> EList (List.map r es)
    | EIf (a, b, c) -> EIf (r a, r b, r c)
    | ELet (x, a, b) -> ELet (x, r a, r b)
    | EFold (l, i, x, acc, b) -> EFold (r l, r i, x, acc, r b)
    | EFoldl (l, i, x, acc, b) -> EFoldl (r l, r i, x, acc, r b)
    | ERecord fs -> ERecord (List.map (fun (k, v) -> (k, r v)) fs)
    | EField (a, k) -> EField (r a, k)
    | EWith (a, fs) -> EWith (r a, List.map (fun (k, v) -> (k, r v)) fs)
    | EMatch (a, b, x, c) -> EMatch (r a, r b, x, r c)
    | EMatchCases (a, cs) -> EMatchCases (r a, List.map (fun (k, vs, b, q) -> (k, vs, r b, q)) cs)
    | EOk (t, a) -> EOk (t, r a)
    | EErr (t, a) -> EErr (t, r a)
    | EOkInfer a -> EOkInfer (r a)
    | EErrInfer a -> EErrInfer (r a)
    | (EInt _ | EStr _ | EBool _ | EUnit | EVar _ | EWild | ERest | ENil _ | ENone _ | ENoneInfer) as x -> x
  in
  { e with e = d }

let rename_lit f = function
  | LNot (n, args, p) -> LNot (f n, List.map (rename_expr f) args, p)
  | LBind (x, e, p) -> LBind (x, rename_expr f e, p)
  | LSome (xs, e, p) -> LSome (xs, rename_expr f e, p)
  | LOk (xs, e, p) -> LOk (xs, rename_expr f e, p)
  | LErr (xs, e, p) -> LErr (xs, rename_expr f e, p)
  | LIn (xs, e, p) -> LIn (xs, rename_expr f e, p)
  | LExpr e -> LExpr (rename_expr f e)

let rename_head f h =
  { h with hname = f h.hname; hargs = List.map (rename_expr f) h.hargs; hagg = Option.map (rename_expr f) h.hagg }

let rec rename_decl f (d : decl) : decl =
  (* todo#missing is one of todo's views: it follows todo's name *)
  let f n = match String.index_opt n '#' with Some i -> f (String.sub n 0 i) ^ String.sub n i (String.length n - i) | None -> f n in
  let r = rename_expr f in
  match d with
  | DRel (role, n, cols, p) -> DRel (role, f n, cols, p)
  | DRule (nx, h, lits) -> DRule (nx, rename_head f h, List.map (rename_lit f) lits)
  | DUpdate (k, h, lits) -> DUpdate (k, rename_head f h, List.map (rename_lit f) lits)
  | DInit (n, es, p) -> DInit (f n, List.map r es, p)
  | DFn (n, tps, ps, body, p) -> DFn (f n, tps, ps, r body, p)
  | DKeep (n, p) -> DKeep (f n, p)
  | DRebuild (n, p) -> DRebuild (f n, p)
  | DTransient (n, p) -> DTransient (f n, p)
  | DPrefer (k, n, p) -> DPrefer (k, f n, p)
  | DOwn (n, cs, o, ocs, t, p) -> DOwn (f n, cs, f o, ocs, t, p)
  | DFirst (opt_r, ds, p) -> DFirst (Option.map f opt_r, List.map (rename_decl f) ds, p)
  | DClear (n, trig, t, p) -> DClear (f n, r trig, t, p)
  | DTtl (n, ms, col, clk, p) -> DTtl (f n, ms, col, Option.map f clk, p)
  | DKey (n, cols, p) -> DKey (f n, cols, p)
  | DLimit (n, k, p) -> DLimit (f n, k, p)
  | DAnswers (s, k, ts, p) -> DAnswers (f s, k, List.map (fun (t, c) -> (f t, c)) ts, p)
  | DChecked (d, p) -> DChecked (rename_decl f d, p)
  | DProp pd -> DProp { pd with prel = f pd.prel; pargs = List.map r pd.pargs; prhs = r pd.prhs }
  | DPartition (ns, c, p) -> DPartition (List.map (fun (n, q) -> (f n, q)) ns, c, p)
  | DEventually ld ->
      DEventually
        { ld with
          lrel = f ld.lrel;
          largs = List.map r ld.largs;
          lconds = List.map r ld.lconds;
          lgoals = List.map (fun (g, es, q) -> (f g, List.map r es, q)) ld.lgoals;
          ldeadline = r ld.ldeadline;
          ltrig = f ld.ltrig }
  | DParam (n, cols, p) -> DParam (f n, cols, p)
  | d -> d

let decl_pos = function
  | DPage (_, p) | DPart (_, _, _, p) -> p
  | DRel (_, _, _, p) | DInit (_, _, p) | DFn (_, _, _, _, p) | DKeep (_, p) | DRebuild (_, p) | DTransient (_, p) | DPrefer (_, _, p)
  | DKey (_, _, p) | DLimit (_, _, p) | DAnswers (_, _, _, p) | DAnswersElse (_, _, _, _, p)
  | DChecked (_, p) | DPartition (_, _, p) | DUse (_, p) | DUseAs (_, _, _, p) | DParam (_, _, p)
  | DParamConst (_, _, _, p) | DExport (_, p) | DEnum (_, _, p) | DStored (_, _, p) | DMsg (_, _, _, _, p)
  | DServeClient (_, p) | DShare (_, _, p) | DShared (_, _, p) | DExtern (_, _, p) | DWidget (_, p) | DPort (_, _, _, p)
  | DUnion (_, _, p) | DNominal (_, _, _, p) | DRoute (_, _, _, _, p) | DType (_, _, p) | DOwn (_, _, _, _, _, p)
  | DFirst (_, _, p) | DClear (_, _, _, p) | DTtl (_, _, _, _, p) ->
      p
  | DTest td -> td.test_pos
  | DRule (_, h, _) | DUpdate (_, h, _) -> h.hpos
  | DProp pd -> pd.ppos
  | DEventually ld -> ld.lpos
  | DNet n -> n.npos

(* The value of a function without parameters ([fn admin() = "admin"], or a
   module's value parameter) is read as [admin()]. The bare name is a new name:
   [role(u, admin)] would match every role, where the constant was meant, and a
   guard written so lets everyone through. So in a rule or a property such a
   name is an error, unless the rule gives it the constant ([admin = admin()])
   or an expression names a value of its own with it (let, fold, match). *)
let no_constant_names (constants : string list) (decls : decl list) : unit =
  let name env p x =
    if List.mem x constants && not (List.mem x env) then
      error p "%s is a constant here (a function without parameters, or a value the module is given): write %s() for its value, or call the value named here something else" x x
  in
  let rec ex env (e : expr) : unit =
    let see = ex env in
    match e.e with
    | EVar x -> name env e.pos x
    | ELet (x, a, b) -> see a; ex (x :: env) b
    | EFold (l, i, x, acc, b) | EFoldl (l, i, x, acc, b) -> see l; see i; ex (x :: acc :: env) b
    | EMatch (a, b, x, k) -> see a; see b; ex (x :: env) k
    | EMatchCases (a, cs) -> see a; List.iter (fun (_, xs, b, _) -> ex (xs @ env) b) cs
    | _ -> ignore (map_expr_children (fun a -> see a; a) e)
  in
  let rule heads lits =
    let env =
      List.filter_map (function LBind (x, { e = ECall (f, []); _ }, _) when f = x -> Some x | _ -> None) lits in
    List.iter
      (function
        | LNot (_, args, _) -> List.iter (ex env) args
        | LBind (x, e, p) -> name env p x; ex env e
        | LSome (xs, e, p) | LOk (xs, e, p) | LErr (xs, e, p) | LIn (xs, e, p) -> List.iter (name env p) xs; ex env e
        | LExpr e -> ex env e)
      lits;
    List.iter (ex env) heads
  in
  let rec check = function
    | DRule (_, h, lits) | DUpdate (_, h, lits) -> rule (h.hargs @ Option.to_list h.hagg) lits
    | DFirst (_, ds, _) -> List.iter check ds
    | DClear (_, trig, _, _) -> ex [] trig
    | DProp pd -> List.iter (ex []) pd.pargs; ex [] pd.prhs
    | DEventually ld ->
        List.iter (ex []) (ld.largs @ ld.lconds @ [ ld.ldeadline ]);
        List.iter (fun (_, es, _) -> List.iter (ex []) es) ld.lgoals
    | DChecked (d, _) -> check d
    | _ -> ()
  in
  if constants <> [] then List.iter check decls

let constant_fns decls = List.filter_map (function DFn (n, _, [], _, _) -> Some n | _ -> None) decls

(* An instance [m] of a module: its state, views and functions are named
   [m.NAME] (so two instances are two copies, and neither clashes with the
   program's own names); its relation parameters become the relations the
   user gives, and its constant parameters functions [m.NAME()] of the
   values given; its inputs and outputs keep their names (they are the
   program's, from the platform or to it). Returns the declarations, and the
   qualified names the module does not export. *)
let instantiate m (args : (string * expr * pos) list) p (mdecls : decl list) : decl list * string list =
  List.iter
    (fun d ->
      let no what = error (decl_pos d) "a module used as an instance (%s) cannot declare %s" m what in
      match d with
      | DMsg _ -> no "messages"
      | DServeClient _ -> no "a client"
      | DShare _ | DShared _ -> no "shared state"
      | DNet _ -> no "requests to the network"
      | DExtern _ | DPort _ -> no "ports"
      | DWidget _ -> no "widgets"
      | DStored _ -> no "inputs from stored tables"
      | DEnum _ | DUnion _ -> no "enums (declare them in the program)"
      | DNominal _ -> no "newtypes and refinements (declare them in the program)"
      | DRoute _ -> no "routes (declare them in the program)"
      | _ -> ())
    mdecls;
  let params = List.filter_map (function DParam (n, _, _) -> Some n | _ -> None) mdecls in
  let consts = List.filter_map (function DParamConst (n, t, dflt, q) -> Some (n, (t, dflt, q)) | _ -> None) mdecls in
  let owned =
    List.filter_map
      (function DRel ((RState | RView), n, _, _) -> Some n | DFn (n, _, _, _, _) -> Some n | _ -> None)
      mdecls
    @ List.map fst consts
  in
  no_constant_names (List.map fst consts @ constant_fns mdecls) mdecls;
  List.iter
    (fun (n, _, q) ->
      if not (List.mem n params || List.mem_assoc n consts) then
        error q "module %s has no parameter %s (its parameters: %s)" m n
          (match params @ List.map fst consts with [] -> "none" | ps -> String.concat ", " ps))
    args;
  let given n = List.find_map (fun (n', e, q) -> if n' = n then Some (e, q) else None) args in
  let rels =
    List.map
      (fun n ->
        match given n with
        | Some ({ e = EVar r; _ }, _) -> (n, r)
        | Some (_, q) -> error q "parameter %s of %s is a relation: give its name" n m
        | None -> error p "%s needs %s = RELATION (a relation of the program with the columns of param %s)" m n n)
      params
  in
  let const_fns =
    List.map
      (fun (n, (_, dflt, q)) ->
        match (given n, dflt) with
        | Some (e, _), _ | None, Some e -> DFn (m ^ "." ^ n, [], [], e, q)
        | None, None -> error p "%s needs %s = VALUE (param %s has no default)" m n n)
      consts
  in
  let exports = List.concat_map (function DExport (ns, _) -> ns | _ -> []) mdecls in
  List.iter
    (fun d ->
      match d with
      | DExport (ns, q) ->
          List.iter (fun n -> if not (List.mem n owned) then error q "%s exports %s, which it does not declare (a state, a view or a function)" m n) ns
      | _ -> ())
    mdecls;
  let f n = match List.assoc_opt n rels with Some r -> r | None -> if List.mem n owned then m ^ "." ^ n else n in
  let decls =
    List.filter_map
      (function DExport _ | DParamConst _ -> None | d -> Some (rename_decl f d))
      mdecls
  in
  (decls @ const_fns, List.filter_map (fun n -> if List.mem n exports then None else Some (m ^ "." ^ n)) owned)

(* The declarations of a program with its [use]d modules in their place
   (each once). A module may declare a relation or function the program also
   declares, if exactly the same. An instance ([use ... as m]) is a copy of
   its module each time, named [m.NAME]. *)
(* [type name = T.] across files: a module's names for types are its users'
   too. The parser resolves a name declared earlier in the same file; what
   is left (a name from a module) is resolved here, in every declaration's
   types and the types written in expressions (nil<T>, none<T>). *)
let resolve_types (decls : decl list) : decl list =
  let aliases = List.filter_map (function DType (n, t, _) -> Some (n, t) | _ -> None) decls in
  if aliases = [] then decls
  else
    let ty_at p t =
      let parts = ref 0 in
      let rec ty inside t =
        incr parts;
        if !parts > max_type_parts then
          error p "this type has more than %d parts with the types it names written out" max_type_parts;
        match t with
        | TyEnum n -> (
            if List.mem n inside then error p "the type %s contains itself (%s)" n (String.concat " -> " (List.rev (n :: inside)));
            match List.assoc_opt n aliases with Some t' -> ty (n :: inside) t' | None -> t)
        | TyList t -> TyList (ty inside t)
        | TyOpt t -> TyOpt (ty inside t)
        | TyResult (a, b) -> let a = ty inside a in TyResult (a, ty inside b)
        | TyPair (a, b) -> let a = ty inside a in TyPair (a, ty inside b)
        | TyRec fs -> TyRec (List.map (fun (f, t) -> (f, ty inside t)) fs)
        | t -> t
      in
      ty [] t
    in
    List.iter (function DType (n, _, p) -> ignore (ty_at p (TyEnum n)) | _ -> ()) decls;
    let rec ex (e : expr) : expr =
      let d =
        match e.e with
        | ECall (n, args) -> ECall (n, List.map ex args)
        | EBin (o, a, b) -> EBin (o, ex a, ex b)
        | EUn (o, a) -> EUn (o, ex a)
        | ENamed (f, a) -> ENamed (f, ex a)
        | ETuple es -> ETuple (List.map ex es)
        | EProj (a, i) -> EProj (ex a, i)
        | EList es -> EList (List.map ex es)
        | ENil t -> ENil (ty_at e.pos t)
        | ENone t -> ENone (ty_at e.pos t)
        | EIf (a, b, c) -> EIf (ex a, ex b, ex c)
        | ELet (x, a, b) -> ELet (x, ex a, ex b)
        | EFold (l, i, x, acc, b) -> EFold (ex l, ex i, x, acc, ex b)
        | EFoldl (l, i, x, acc, b) -> EFoldl (ex l, ex i, x, acc, ex b)
        | ERecord fs -> ERecord (List.map (fun (k, v) -> (k, ex v)) fs)
        | EWith (a, fs) -> EWith (ex a, List.map (fun (k, v) -> (k, ex v)) fs)
        | EField (a, k) -> EField (ex a, k)
        | EMatch (a, b, x, c) -> EMatch (ex a, ex b, x, ex c)
        | EMatchCases (a, cs) -> EMatchCases (ex a, List.map (fun (k, xs, b, p) -> (k, xs, ex b, p)) cs)
        | EOk (t, a) -> EOk (ty_at e.pos t, ex a)
        | EErr (t, a) -> EErr (ty_at e.pos t, ex a)
        | EOkInfer a -> EOkInfer (ex a)
        | EErrInfer a -> EErrInfer (ex a)
        | (EInt _ | EStr _ | EBool _ | EUnit | EVar _ | EWild | ERest | ENoneInfer) as x -> x
      in
      { e with e = d }
    in
    let lit = function
      | LNot (n, args, p) -> LNot (n, List.map ex args, p)
      | LBind (x, e, p) -> LBind (x, ex e, p)
      | LSome (xs, e, p) -> LSome (xs, ex e, p)
      | LOk (xs, e, p) -> LOk (xs, ex e, p)
      | LErr (xs, e, p) -> LErr (xs, ex e, p)
      | LIn (xs, e, p) -> LIn (xs, ex e, p)
      | LExpr e -> LExpr (ex e)
    in
    let head h = { h with hargs = List.map ex h.hargs; hagg = Option.map ex h.hagg } in
    let cols p = List.map (fun (n, t) -> (n, ty_at p t)) in
    let rec map_decl = function
      | DRel (r, n, cs, p) -> DRel (r, n, cols p cs, p)
      | DRule (nx, h, b) -> DRule (nx, head h, List.map lit b)
      | DUpdate (k, h, b) -> DUpdate (k, head h, List.map lit b)
      | DFirst (opt_r, ds, p) -> DFirst (opt_r, List.map map_decl ds, p)
      | DClear (n, trig, t, p) -> DClear (n, ex trig, t, p)
      | DInit (n, es, p) -> DInit (n, List.map ex es, p)
      | DFn (n, tps, ps, e, p) -> DFn (n, tps, cols p ps, ex e, p)
      | DMsg (i, c, n, cs, p) -> DMsg (i, c, n, cols p cs, p)
      | DShared (n, cs, p) -> DShared (n, cols p cs, p)
      | DParam (n, cs, p) -> DParam (n, cols p cs, p)
      | DParamConst (n, t, e, p) -> DParamConst (n, ty_at p t, Option.map ex e, p)
      | DType (n, t, p) -> DType (n, ty_at p t, p)
      | DUnion (n, cs, p) -> DUnion (n, List.map (fun (k, fs) -> (k, cols p fs)) cs, p)
      | DNominal (n, t, w, p) -> DNominal (n, ty_at p t, Option.map ex w, p)
      | DRoute (m, segs, fs, v, p) -> DRoute (m, segs, cols p fs, v, p)
      | d -> d
    in
    List.map map_decl decls

(* The directory a sandboxed compile may take files from, besides std/: the entry
   program's own, or the one set here ([ol] sets the server's, so the client it
   serves shares its modules). *)
let sandbox_dir : string option ref = ref None

(* [full], every symbolic link followed, is a regular file under [dir] *)
let file_under dir full =
  match (Unix.realpath dir, Unix.realpath full) with
  | d, f ->
      let d = if String.ends_with ~suffix:Filename.dir_sep d then d else d ^ Filename.dir_sep in
      String.starts_with ~prefix:d f && (Unix.stat f).Unix.st_kind = Unix.S_REG
  | exception (Unix.Unix_error _ | Sys_error _) -> false

(* The source of a sandboxed program is untrusted, and an error message shows a
   part of the file it is about: so the paths it names never reach the files of
   another program, or the builder's own. *)
let sandbox_readable ~entry full =
  file_under (Option.value ~default:(Filename.dirname entry) !sandbox_dir) full || file_under (std_dir ()) full

(* The file [path] names in a [use] of a file in [dir] *)
let module_file ~entry dir path p =
  let full =
    if String.length path > 4 && String.sub path 0 4 = "std/" then
      Filename.concat (std_dir ()) (String.sub path 4 (String.length path - 4))
    else if Filename.is_relative path then Filename.concat dir path
    else path
  in
  (* one answer for "not there" and "not allowed", without a path of the host *)
  if !sandbox && not (sandbox_readable ~entry full) then
    error p "no module %s (a sandboxed program uses modules under its own directory and std/)" path;
  if not (Sys.file_exists full) then error p "no module %s (looked for %s)" path full;
  full

let expand_uses (file : string) (decls : decl list) : decl list =
  let instances = Hashtbl.create 8 in
  (* [seen]: the files used so far. What an instance uses first is part of its copy, so
     it is not there for the program, or the next instance, to share. *)
  let rec go seen dir ~top decls =
    let locate path p =
      let full = module_file ~entry:file dir path p in
      if not (List.mem full !modules_used) then modules_used := !modules_used @ [ full ];
      let k =
        match Hashtbl.find_opt module_index full with
        | Some k -> k
        | None ->
            let k = Hashtbl.length module_index + 1 in
            Hashtbl.replace module_index full k;
            k
      in
      Hashtbl.replace files k path;
      (full, k)
    in
    let hidden = ref [] in
    let out =
      List.concat_map
        (function
          | DUse (path, p) ->
              let full, k = locate path p in
              if Hashtbl.mem seen full then []
              else begin
                Hashtbl.replace seen full ();
                let ds = go seen (Filename.dirname full) ~top:false (Parser.parse_program ~base:(k * module_lines) (read_text full)) in
                if List.exists (function DParam _ | DParamConst _ | DExport _ -> true | _ -> false) ds then
                  error p "%s has parameters: use it as an instance (use %S as NAME with ...)" path path;
                ds
              end
          | DUseAs (path, m, args, p) ->
              if Hashtbl.mem instances m then error p "there is already an instance called %s" m;
              Hashtbl.replace instances m ();
              let full, k = locate path p in
              let mdecls = go (Hashtbl.copy seen) (Filename.dirname full) ~top:false (Parser.parse_program ~base:(k * module_lines) (read_text full)) in
              let ds, priv = instantiate m args p mdecls in
              hidden := !hidden @ priv;
              ds
          | (DParam (_, _, p) | DParamConst (_, _, _, p) | DExport (_, p)) when top ->
              error p "param and export belong in a module, which a program uses as an instance (use \"FILE\" as NAME)"
          | d -> [ d ])
        decls
    in
    (* what a module does not export, only the module itself names *)
    List.iter
      (fun d ->
        match d with
        | DUse _ | DUseAs _ -> ()
        | d ->
            ignore
              (rename_decl
                 (fun n ->
                   if List.mem n !hidden then
                     error (decl_pos d) "%s is private to its module (it exports only what it lists in export ...)" n;
                   n)
                 d))
      decls;
    out
  in
  let all = go (Hashtbl.create 8) (Filename.dirname file) ~top:true decls in
  (* The same declaration again is one declaration (a module declares the relations it
     reads), positions aside. Two that differ are an error that names both: keeping one
     of them would give the other file's rules and properties a meaning that file does
     not say. *)
  let rec bare (e : expr) =
    let e = map_expr_children bare e in
    let nowhere = { line = 0; col = 0 } in
    match e.e with
    | EMatchCases (a, cs) -> { e = EMatchCases (a, List.map (fun (k, xs, b, _) -> (k, xs, b, nowhere)) cs); pos = nowhere }
    | _ -> { e with pos = nowhere }
  in
  (* what two declarations of one name are called, and whether they say the same *)
  let repeats a b =
    match (a, b) with
    | DRel (r1, n1, c1, _), DRel (r2, n2, c2, _) when n1 = n2 -> Some (n1, r1 = r2 && c1 = c2)
    | DFn (n1, t1, a1, b1, _), DFn (n2, t2, a2, b2, _) when n1 = n2 -> Some ("fn " ^ n1, t1 = t2 && a1 = a2 && bare b1 = bare b2)
    | DType (n1, t1, _), DType (n2, t2, _) when n1 = n2 -> Some ("type " ^ n1, t1 = t2)
    | DExtern (n1, c1, _), DExtern (n2, c2, _) when n1 = n2 -> Some ("extern " ^ n1, c1 = c2)
    | DPort (r1, _, p1, _), DPort (r2, _, p2, _) when r1 = r2 -> Some ("the port of " ^ r1, p1 = p2)
    | DShare (n1, s1, _), DShare (n2, s2, _) when n1 = n2 -> Some ("share " ^ n1, s1 = s2)
    | DPrefer (k1, r1, _), DPrefer (k2, r2, _) when r1 = r2 -> Some ("prefer for " ^ r1, k1 = k2)
    | DTransient (r1, _), DTransient (r2, _) when r1 = r2 -> Some ("transient " ^ r1, true)
    | DLimit (r1, k1, _), DLimit (r2, k2, _) when r1 = r2 -> Some ("limit " ^ r1, k1 = k2)
    | _ -> None
  in
  let rec dedup acc = function
    | [] -> List.rev acc
    | d :: rest -> (
        match List.find_map (fun d' -> Option.map (fun r -> (d', r)) (repeats d' d)) acc with
        | None -> dedup (d :: acc) rest
        | Some (_, (_, true)) -> dedup acc rest
        | Some (d', (what, false)) ->
            error (decl_pos d) "%s is declared twice, and the two differ (the other is at %s): give one of them another name" what
              (show_pos (decl_pos d')))
  in
  dedup [] all

(* A name with a # is a view the compiler makes: todo#missing, tab#next, a route's
   toggle#bad. What it proves with one ([own]: every new fact has its owner,
   tab#next) is about the rules it writes for that view, so a fact of any other rule
   would make the proof say something the program does not do. A program reads these
   views and never writes them: it cannot declare one, start one, or write a rule for
   one, whether by its name or as the parameter of a module. Asked of the program as
   written, its modules in place, before the compiler's own are added. *)
let no_made_names (decls : decl list) : decl list =
  let own p n =
    if String.contains n '#' then
      error p
        "%s is a view the compiler makes, and only the compiler's rules say what is in it: read it in a rule's body, but \
         do not declare it, write a rule for it or name anything else with a #"
        n
  in
  let rec check = function
    | DRel (_, n, _, p) | DInit (n, _, p) | DFn (n, _, _, _, p) | DMsg (_, _, n, _, p) | DShared (n, _, p) | DType (n, _, p)
    | DExtern (n, _, p) | DRoute (_, _, _, n, p) | DNominal (n, _, _, p) ->
        own p n
    | DRule (_, h, _) | DUpdate (_, h, _) | DAnswersElse (_, _, _, h, _) -> own h.hpos h.hname
    | DFirst (opt_r, ds, p) -> Option.iter (own p) opt_r; List.iter check ds
    | DEnum (n, cs, p) -> List.iter (own p) (n :: cs)
    | DUnion (n, cs, p) -> List.iter (own p) (n :: List.map fst cs)
    | DNet n -> own n.npos n.nname
    | DChecked (d, _) -> check d
    | _ -> ()
  in
  List.iter check decls;
  decls

(* [answers SRC(k) by T1(c1), ... else D(...).] as ordinary declarations. Every rule
   for a target T makes a fact of the view answer_T instead, T copies answer_T, and the
   default D holds for a SRC fact that no answer_T has. Then [answers] holds by
   construction (each request has an answer or the default), and a declared
   [key T(...)] reduces to the same key of answer_T, which is declared too: what is left
   to prove is that no two of the program's own rules answer one request differently.
   Nothing here is trusted: the verified checker proves the outcomes of the result. *)
let answers_else (decls : decl list) : decl list =
  let defaults =
    List.filter_map
      (function
        | DAnswersElse (src, k, ts, d, p) | DChecked (DAnswersElse (src, k, ts, d, p), _) -> Some (src, k, ts, d, p)
        | _ -> None)
      decls
  in
  match defaults with
  | [] -> decls
  | _ :: (_, _, _, _, p) :: _ -> error p "only one answers ... else ... per program"
  | [ (src, k, targets, d, p) ] ->
      let cols name =
        match List.find_map (function DRel (_, n, c, _) when n = name -> Some c | _ -> None) decls with
        | Some c -> c
        | None -> unknown_relation p name
      in
      let view t = "answer_" ^ t in
      List.iter
        (fun (t, _) ->
          if List.exists (function DRel (_, n, _, _) -> n = view t | _ -> false) decls then
            error p "answers ... else ... names its answers view %s, but the program declares %s too" (view t) (view t))
        targets;
      List.iter
        (function
          | DRule (_, h, _) when List.exists (fun (t, _) -> h.hname = view t) targets ->
              error h.hpos "%s is the view answers ... else makes: write a rule for its target instead" h.hname
          | _ -> ())
        decls;
      if not (List.mem_assoc d.hname targets) then
        error d.hpos "the default answer must be a fact of one of the targets (%s)" (String.concat ", " (List.map fst targets));
      let index name c =
        let rec go i = function [] -> error p "%s has no column %s" name c | (n, _) :: r -> if n = c then i else go (i + 1) r in
        go 0 (cols name)
      in
      (* the request's key, as the default answer names it *)
      let kvar =
        match List.nth_opt d.hargs (index d.hname (List.assoc d.hname targets)) with
        | Some { e = EVar x; _ } -> x
        | _ -> error d.hpos "the default answer's %s must be a name, like the request's" (List.assoc d.hname targets)
      in
      let var x pos = { e = EVar x; pos } in
      let wild pos = { e = EWild; pos } in
      let rewritten =
        List.concat_map
          (function
            | DRule (false, h, body) when List.mem_assoc h.hname targets -> [ DRule (false, { h with hname = view h.hname }, body) ]
            | DRel (role, n, c, rp) when List.mem_assoc n targets ->
                [ DRel (role, n, c, rp); DRel (RView, view n, c, rp) ]
            | DKey (n, kc, kp) when List.mem_assoc n targets -> [ DKey (n, kc, kp); DKey (view n, kc, kp) ]
            | DChecked (DKey (n, kc, kp), cp) when List.mem_assoc n targets ->
                [ DChecked (DKey (n, kc, kp), cp); DChecked (DKey (view n, kc, kp), cp) ]
            (* other answers by these targets (a route's, say) are answered by the program's
               own rules, now the answer_ views: ask that, which is stronger (each answer_
               fact is copied to its target) and what the checker can see *)
            | DAnswers (s, kk, ts, ap) when List.exists (fun (t, _) -> List.mem_assoc t targets) ts ->
                [ DAnswers (s, kk, List.map (fun (t, c) -> if List.mem_assoc t targets then (view t, c) else (t, c)) ts, ap) ]
            | DChecked (DAnswers (s, kk, ts, ap), cp) when List.exists (fun (t, _) -> List.mem_assoc t targets) ts ->
                [ DChecked (DAnswers (s, kk, List.map (fun (t, c) -> if List.mem_assoc t targets then (view t, c) else (t, c)) ts, ap), cp) ]
            | DAnswersElse (s, kk, ts, _, ap) -> [ DAnswers (s, kk, ts, ap) ]
            | DChecked (DAnswersElse (s, kk, ts, _, ap), cp) -> [ DChecked (DAnswers (s, kk, ts, ap), cp) ]
            | dd -> [ dd ])
          decls
      in
      let copies =
        List.map
          (fun (t, _) ->
            let names = List.mapi (fun i _ -> Printf.sprintf "a%d" i) (cols t) in
            let args = List.map (fun x -> var x p) names in
            DRule (false, { hname = t; hargs = args; hagg = None; hpos = p }, [ LExpr { e = ECall (view t, args); pos = p } ]))
          targets
      in
      let default =
        let src_args = List.map (fun (c, _) -> if c = k then var kvar d.hpos else wild d.hpos) (cols src) in
        let nots =
          List.map
            (fun (t, tk) -> LNot (view t, List.map (fun (c, _) -> if c = tk then var kvar d.hpos else wild d.hpos) (cols t), d.hpos))
            targets
        in
        DRule (false, d, LExpr { e = ECall (src, src_args); pos = d.hpos } :: nots)
      in
      (* what messages show for the rules made here, which have no text of their own *)
      let say (q : pos) text = if span_of q = None then Hashtbl.replace spans (q.line, q.col) text in
      say p
        (Printf.sprintf "%s :- answer_%s(...)  (made by answers ... else: your %s rules are the answer_%s rules, so look at those)"
           (String.concat ", " (List.map (fun (t, _) -> t ^ "(...)") targets)) (fst (List.hd targets))
           (String.concat " and " (List.map fst targets)) (fst (List.hd targets)));
      say d.hpos (Printf.sprintf "the default answer of answers ... else, for a %s no rule answers" src);
      rewritten @ copies @ [ default ]

(* Views made of one rule, unfolded where a rule reads them. A rule that reads a view
   sees only the view's columns, so a reply rule that reads [adding(rid)] does not know
   that the request was a POST to /notes, and cannot be told apart from a rule for GET /.
   Unfolding puts the view's body in its place: [adding(rid), not add(rid, _)] becomes
   [request(rid, "POST", "/notes"), not add(rid, _)], which says the same thing (the
   view holds exactly when its one body does) in a form the checker sees through.

   Only a view with exactly one rule, without collect, whose head arguments are distinct
   names, that does not read itself, is unfolded; and only where it is read positively,
   with names or _ as arguments. The view stays declared and computed, for [not v(...)]
   and every other use. The body's own names are renamed apart (name~N cannot clash with
   a name in the source). Nothing here is trusted: the checker proves the result. *)
let unfold_views (decls : decl list) : decl list =
  let counter = ref 0 in
  (* a view whose body uses records, matches, results or [some(x) = e] / [x in e] is
     not unfolded (renaming their bound names apart is not written yet) *)
  let exception Unsupported in
  (* A let or fold inside the body that names its value like a column ([cols]) is not
     unfolded either: read as v(x, x), its x would hide the other column's. *)
  let rec expr_names cols acc (e : expr) =
    let expr_names = expr_names cols in
    let own x = if List.mem x cols then raise Unsupported in
    match e.e with
    | EVar x -> x :: acc
    | ECall (_, a) | ETuple a | EList a -> List.fold_left expr_names acc a
    | EBin (_, a, b) -> expr_names (expr_names acc a) b
    | EUn (_, a) | EProj (a, _) -> expr_names acc a
    | EIf (a, b, c) -> expr_names (expr_names (expr_names acc a) b) c
    | ELet (x, a, b) -> own x; expr_names (expr_names (x :: acc) a) b
    | EFold (a, b, x, y, c) | EFoldl (a, b, x, y, c) -> own x; own y; expr_names (expr_names (expr_names (x :: y :: acc) a) b) c
    | EInt _ | EStr _ | EBool _ | EUnit | EWild | ENil _ -> acc
    | _ -> raise Unsupported
  in
  let rec rename m (e : expr) =
    let r = rename m in
    let n x = match List.assoc_opt x m with Some y -> y | None -> x in
    let d =
      match e.e with
      | EVar x -> EVar (n x)
      | ECall (f, a) -> ECall (f, List.map r a)
      | ETuple a -> ETuple (List.map r a)
      | EList a -> EList (List.map r a)
      | EBin (o, a, b) -> EBin (o, r a, r b)
      | EUn (o, a) -> EUn (o, r a)
      | EProj (a, i) -> EProj (r a, i)
      | EIf (a, b, c) -> EIf (r a, r b, r c)
      | ELet (x, a, b) -> ELet (n x, r a, r b)
      | EFold (a, b, x, y, c) -> EFold (r a, r b, n x, n y, r c)
      | EFoldl (a, b, x, y, c) -> EFoldl (r a, r b, n x, n y, r c)
      | (EInt _ | EStr _ | EBool _ | EUnit | EWild | ENil _) as d -> d
      | _ -> raise Unsupported
    in
    { e with e = d }
  in
  let lit_names cols acc = function
    | LNot (_, a, _) -> List.fold_left (expr_names cols) acc a
    | LBind (x, e, _) -> expr_names cols (x :: acc) e
    | LExpr e -> expr_names cols acc e
    | LSome _ | LOk _ | LErr _ | LIn _ -> raise Unsupported
  in
  (* enum cases (capitalized) are constants, not names *)
  let is_name x = x <> "" && Char.lowercase_ascii x.[0] = x.[0] in
  let rename_lit m = function
    | LNot (r, a, p) -> LNot (r, List.map (rename m) a, p)
    | LBind (x, e, p) -> (
        match List.assoc_opt x m with
        (* read as v(Admin): the column [x = e] has to be Admin, not to be called so *)
        | Some y when not (is_name y) -> LExpr { e = EBin ("==", { e = EVar y; pos = p }, rename m e); pos = p }
        | Some y -> LBind (y, rename m e, p)
        | None -> LBind (x, rename m e, p))
    | LExpr e -> LExpr (rename m e)
    | LSome _ | LOk _ | LErr _ | LIn _ -> raise Unsupported
  in
  let mentions v body =
    List.exists
      (function
        | LNot (r, _, _) -> r = v
        | LExpr { e = ECall (r, _); _ } -> r = v
        | _ -> false)
      body
  in
  let candidates decls =
    let views = List.filter_map (function DRel (RView, n, _, _) -> Some n | _ -> None) decls in
    List.filter_map
      (fun v ->
        match List.filter_map (function DRule (_, h, b) when h.hname = v -> Some (h, b) | _ -> None) decls with
        | [ (h, body) ]
          when h.hagg = None
               && List.for_all (function { e = EVar _; _ } -> true | _ -> false) h.hargs
               && (let xs = List.map (function { e = EVar x; _ } -> x | _ -> "") h.hargs in
                   List.length (List.sort_uniq compare xs) = List.length xs)
               && not (mentions v body)
               && (let cols = List.map (function { e = EVar x; _ } -> x | _ -> "") h.hargs in
                   try ignore (List.fold_left (lit_names cols) [] body); true with Unsupported -> false) ->
            Some (v, (List.map (function { e = EVar x; _ } -> x | _ -> "") h.hargs, body))
        | _ -> None)
      views
  in
  let unfold_body cands body =
    List.concat_map
      (function
        | LExpr { e = ECall (v, args); _ } as lit when List.mem_assoc v cands ->
            if List.for_all (function { e = EVar _ | EWild; _ } -> true | _ -> false) args then begin
              let hvars, vbody = List.assoc v cands in
              incr counter;
              let fresh x = Printf.sprintf "%s~%d" x !counter in
              let own = List.sort_uniq compare (List.fold_left (lit_names []) [] vbody) in
              let own = List.filter is_name own in
              let m =
                List.map
                  (fun x ->
                    match List.find_index (( = ) x) hvars with
                    | Some i -> (match (List.nth args i).e with EVar y -> (x, y) | _ -> (x, fresh x))
                    | None -> (x, fresh x))
                  own
              in
              List.map (rename_lit m) vbody
            end
            else [ lit ]
        | lit -> [ lit ])
      body
  in
  (* The checker relates [v(x)] in one rule and [not v(x)] in another by the view's name
     (that is how a keep rule and a change rule are told apart), so a view read under
     [not] anywhere is left alone; so are the bodies of other views, whose links to the
     views they read the checker uses the same way. What is unfolded is a view read by
     replies (outputs and the answers views of answers ... else) and next rules. *)
  (* views read under [not], or named by a property or an [eventually] (which speak of
     the view's facts, so the rules that make them must still read them) *)
  let negated decls =
    let rec calls acc (e : expr) =
      match e.e with
      | ECall (f, a) -> List.fold_left calls (f :: acc) a
      | ETuple a | EList a -> List.fold_left calls acc a
      | EBin (_, a, b) -> calls (calls acc a) b
      | EUn (_, a) | EProj (a, _) -> calls acc a
      | EIf (a, b, c) -> calls (calls (calls acc a) b) c
      | ELet (_, a, b) -> calls (calls acc a) b
      | EFold (a, b, _, _, c) | EFoldl (a, b, _, _, c) -> calls (calls (calls acc a) b) c
      | _ -> acc
    in
    List.concat_map
      (function
        | DRule (_, _, b) -> List.filter_map (function LNot (r, _, _) -> Some r | _ -> None) b
        | DProp pd -> pd.prel :: calls [] pd.prhs
        (* views that are themselves a key's or an answers' subject (routes declare
           these for their command views): the obligation is about the view's facts *)
        | DKey (r, _, _) | DChecked (DKey (r, _, _), _) -> [ r ]
        | DAnswers (src, _, ts, _) | DChecked (DAnswers (src, _, ts, _), _) -> src :: List.map fst ts
        | DEventually ld -> ld.lrel :: ld.ltrig :: List.map (fun (g, _, _) -> g) ld.lgoals @ List.fold_left calls [] ld.lconds
        | _ -> [])
      decls
  in
  let views decls = List.filter_map (function DRel (RView, n, _, _) -> Some n | _ -> None) decls in
  let is_answers_view n = String.length n > 7 && String.sub n 0 7 = "answer_" in
  let pass decls =
    let neg = negated decls and vs = views decls in
    let cands = List.filter (fun (v, _) -> not (List.mem v neg)) (candidates decls) in
    if cands = [] then decls
    else
      List.map
        (function
          | DRule (nx, h, body) when nx || not (List.mem h.hname vs) || is_answers_view h.hname ->
              let body' = unfold_body cands body in
              DRule (nx, h, if List.compare_length_with body' max_unfolded_lits > 0 then body else body')
          | d -> d)
        decls
  in
  (* views that read views: a few passes unfold them too *)
  let rec go n decls = if n = 0 then decls else let d' = pass decls in if d' = decls then d' else go (n - 1) d' in
  go 4 decls

(* Names bound with = in the rules that answer requests, written in where they are used.
   The answer checker (Answers.v, fire) cannot use a target rule that binds a name with =,
   and replies often do ([nq = q + k], [page = render(rows)]). Expressions are pure and
   total, so [x = e, ... x ...] says what [... e ...] says; the bind is dropped and [e]
   written in each place [x] was (a relation's argument becomes an expression argument,
   computed and then joined on). Only a bind that names a new name (not used before it)
   is written in, and none whose name or whose expression's names a let, fold or match
   inside the rule binds again. Nothing here is trusted: the checker proves the result. *)
let inline_binds (decls : decl list) : decl list =
  let outputs = List.filter_map (function DRel (ROutput, n, _, _) -> Some n | _ -> None) decls in
  let is_target n = List.mem n outputs || (String.length n > 7 && String.sub n 0 7 = "answer_") in
  let exception Skip in
  let rec names acc (e : expr) =
    match e.e with
    | EVar y -> y :: acc
    | ECall (_, a) | ETuple a | EList a -> List.fold_left names acc a
    | EBin (_, a, b) -> names (names acc a) b
    | EUn (_, a) | EProj (a, _) | EField (a, _) | EOk (_, a) | EErr (_, a) | EOkInfer a | EErrInfer a | ENamed (_, a) -> names acc a
    | EIf (a, b, c) -> names (names (names acc a) b) c
    | ELet (y, a, b) -> names (names (y :: acc) a) b
    | EFold (a, b, y, z, c) | EFoldl (a, b, y, z, c) -> names (names (names (y :: z :: acc) a) b) c
    | ERecord fs -> List.fold_left (fun acc (_, v) -> names acc v) acc fs
    | EWith (a, fs) -> List.fold_left (fun acc (_, v) -> names acc v) (names acc a) fs
    | EMatch (a, b, y, c) -> names (names (names (y :: acc) a) b) c
    | EMatchCases (a, cs) -> List.fold_left (fun acc (_, vs, b, _) -> names (vs @ acc) b) (names acc a) cs
    | EInt _ | EStr _ | EBool _ | EUnit | EWild | ERest | ENil _ | ENone _ | ENoneInfer -> acc
  in
  (* [by] in place of [x]; Skip where a binder inside would capture or shadow *)
  let made = ref 0 in
  let count n = made := !made + n; if !made > max_inlined_nodes then raise Skip in
  let rec size (e : expr) = count 1; ignore (map_expr_children (fun a -> size a; a) e) in
  let subst x (by : expr) =
    let fv = names [] by in
    let binder y = if y = x || List.mem y fv then raise Skip in
    let rec s (e : expr) =
      count 1;
      (match e.e with EVar y when y = x -> size by | _ -> ());
      let d =
        match e.e with
        | EVar y when y = x -> by.e
        | EVar _ | EInt _ | EStr _ | EBool _ | EUnit | EWild | ERest | ENil _ | ENone _ | ENoneInfer -> e.e
        | ECall (f, a) -> ECall (f, List.map s a)
        | EBin (o, a, b) -> EBin (o, s a, s b)
        | EUn (o, a) -> EUn (o, s a)
        | ENamed (f, a) -> ENamed (f, s a)
        | ETuple a -> ETuple (List.map s a)
        | EProj (a, i) -> EProj (s a, i)
        | EList a -> EList (List.map s a)
        | EIf (a, b, c) -> EIf (s a, s b, s c)
        | ELet (y, a, b) -> binder y; ELet (y, s a, s b)
        | EFold (a, b, y, z, c) -> binder y; binder z; EFold (s a, s b, y, z, s c)
        | EFoldl (a, b, y, z, c) -> binder y; binder z; EFoldl (s a, s b, y, z, s c)
        | ERecord fs -> ERecord (List.map (fun (n, v) -> (n, s v)) fs)
        | EField (a, f) -> EField (s a, f)
        | EMatch (a, b, y, c) -> binder y; EMatch (s a, s b, y, s c)
        | EMatchCases (a, cs) ->
            List.iter (fun (_, vs, _, _) -> List.iter binder vs) cs;
            EMatchCases (s a, List.map (fun (n, vs, b, p) -> (n, vs, s b, p)) cs)
        | EOk (t, a) -> EOk (t, s a)
        | EErr (t, a) -> EErr (t, s a)
        | EOkInfer a -> EOkInfer (s a)
        | EErrInfer a -> EErrInfer (s a)
        | EWith (a, fs) -> EWith (s a, List.map (fun (n, v) -> (n, s v)) fs)
      in
      { e with e = d }
    in
    s
  in
  let lit_names acc = function
    | LNot (_, a, _) -> List.fold_left names acc a
    | LBind (y, e, _) -> names (y :: acc) e
    | LSome (ys, e, _) | LOk (ys, e, _) | LErr (ys, e, _) | LIn (ys, e, _) -> names (ys @ acc) e
    | LExpr e -> names acc e
  in
  let subst_lit x by = function
    | LNot (r, a, p) -> LNot (r, List.map (subst x by) a, p)
    | LBind (y, e, p) -> if y = x then raise Skip else LBind (y, subst x by e, p)
    | LSome (ys, e, p) -> if List.mem x ys then raise Skip else LSome (ys, subst x by e, p)
    | LOk (ys, e, p) -> if List.mem x ys then raise Skip else LOk (ys, subst x by e, p)
    | LErr (ys, e, p) -> if List.mem x ys then raise Skip else LErr (ys, subst x by e, p)
    | LIn (ys, e, p) -> if List.mem x ys then raise Skip else LIn (ys, subst x by e, p)
    | LExpr e -> LExpr (subst x by e)
  in
  (* write in the first bind that can be, then the rest *)
  let rec inline (h : head) body =
    let rec go before = function
      | [] -> None
      | (LBind (x, by, _) as l) :: after when not (List.mem x (List.fold_left lit_names [] (List.rev before))) -> (
          try
            made := 0;
            let after' = List.map (subst_lit x by) after in
            let h' = { h with hargs = List.map (subst x by) h.hargs; hagg = Option.map (subst x by) h.hagg } in
            Some (h', List.rev before @ after')
          with Skip -> go (l :: before) after)
      | l :: after -> go (l :: before) after
    in
    match go [] body with Some (h', body') -> inline h' body' | None -> (h, body)
  in
  List.map
    (function
      | DRule (false, h, body) when is_target h.hname && List.exists (function LBind _ -> true | _ -> false) body ->
          let h', body' = inline h body in
          DRule (false, h', body')
      | d -> d)
    decls

(* One request per tick, said where the checker can use it. The platform makes
   [request], [segment] and [form] facts with the event's id, the same id [tick] gets
   (Platform.expand_event, ev_rid), and [tick] has one fact per tick (a proved platform
   key). So next to a literal [request(x, ...)], [segment(x, ...)] or [form(x, ...)],
   [tick(x)] holds and adding it changes nothing; but with it, two rules that read
   requests are known to read the same one, which keys of views and state need
   ([key newq(n)] for two requests that would change one item). [tick] is declared
   if the program reads requests and does not declare it. *)
let tie_ticks (decls : decl list) : decl list =
  let reads_requests = List.exists (function DRel (RInput, "request", _, _) -> true | _ -> false) decls in
  let tick_decl = List.find_map (function DRel (_, "tick", c, _) -> Some c | _ -> None) decls in
  (* A program with [to net] contracts is left as written: its contracts list what each
     request may depend on, and a tick literal would be one more thing. *)
  let has_net = List.exists (function DNet _ -> true | _ -> false) decls in
  match tick_decl with
  | Some c when List.map snd c <> [ TyInt ] -> decls
  | _ when not reads_requests || has_net -> decls
  | _ ->
      let platform = [ "request"; "segment"; "form" ] in
      let tie body =
        let tied = ref [] in
        List.concat_map
          (function
            | LExpr { e = ECall (r, { e = EVar x; pos } :: _); _ } as lit when List.mem r platform && not (List.mem x !tied) ->
                tied := x :: !tied;
                [ lit; LExpr { e = ECall ("tick", [ { e = EVar x; pos } ]); pos } ]
            | lit -> [ lit ])
          body
      in
      (* not in rules for outputs: the answers checker uses those only when they read
         nothing beyond the request *)
      let outputs = List.filter_map (function DRel (ROutput, n, _, _) -> Some n | _ -> None) decls in
      let decls =
        List.map (function DRule (nx, h, b) when not (List.mem h.hname outputs) -> DRule (nx, h, tie b) | d -> d) decls
      in
      if tick_decl = None then
        let p = List.find_map (function DRel (RInput, "request", _, p) -> Some p | _ -> None) decls in
        DRel (RInput, "tick", [ ("rid", TyInt) ], Option.get p) :: decls
      else decls

(* ---------- outbound requests ---------- *)

let rec value_mentions s (v : C.value) =
  match v with
  | C.VStr x -> x = s
  | C.VPair (a, b) | C.VCons (a, b) -> value_mentions s a || value_mentions s b
  | C.VInl a | C.VInr a -> value_mentions s a
  | _ -> false

let rec expr_mentions s (e : C.expr) =
  let go = expr_mentions s in
  match e with
  | C.EConst (v, _) -> value_mentions s v
  | C.EVar _ | C.ENil _ -> false
  | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> go a
  | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) | C.ELet (_, a, b) -> go a || go b
  | C.ECase (a, _, l, _, r) | C.EIf (a, l, r) | C.EFold (a, l, _, _, r) -> go a || go l || go r

let rule_mentions s (r : C.rule) =
  List.exists (expr_mentions s) r.C.head_args
  || (match r.C.ragg with Some e -> expr_mentions s e | None -> false)
  || List.exists
       (function
         | C.LPos (_, ps) | C.LNeg (_, ps) -> List.exists (function C.PConst v -> value_mentions s v | _ -> false) ps
         | C.LBind (_, e) | C.LGuard e | C.LIn (_, e) -> expr_mentions s e)
       r.C.body

(* Inputs that bundle many elements: requests to different paths, a form's fields,
   a path's segments, a message's words. A contract must say which element a source is
   ([form.value[key = "q"]]); the whole column would allow them all. *)
let element_keys = [ ("request", "path"); ("form", "key"); ("segment", "pos"); ("ws_arg", "pos"); ("header", "name"); ("cookie", "name") ]

(* The elements the contracts name: each split input's key column, and the
   constants that name its elements. *)
let net_elems c rels (net_decls : net_decl list) : Egress.elems =
  let keyed = ref [] and parts = ref [] in
  let key r k p =
    match List.assoc_opt r rels with
    | Some ri when ri.role = RInput ->
        let rec index i = function
          | [] -> error p "%s has no column %s" r k
          | (x, t) :: rest -> if x = k then (i, t) else index (i + 1) rest
        in
        let i, t = index 0 ri.cols in
        (match t with
         | TyStr | TyInt -> ()
         | _ -> error p "an element is named by a string or integer column; %s.%s is a %s" r k (show_sty t));
        (match List.assoc_opt r !keyed with
         | Some (j, _) when j <> i -> error p "%s's elements are named by one column; the contracts use two" r
         | Some _ -> ()
         | None -> keyed := (r, (i, t)) :: !keyed);
        (i, t)
    | _ -> (0, TyInt)
  in
  List.iter
    (fun (r, k) -> if List.mem_assoc r rels then ignore (key r k { line = 1; col = 1 }))
    element_keys;
  let src (s, p) =
    match s with
    | SRow (r, Some (k, e)) | SCol (r, _, Some (k, e)) ->
        let _, t = key r k p in
        let v = constant_value c e t in
        if not (List.mem (r, v) !parts) then parts := !parts @ [ (r, v) ]
    | _ -> ()
  in
  List.iter
    (fun n ->
      List.iter (fun (_, srcs, _) -> List.iter src srcs) n.nfrom;
      Option.iter (List.iter src) n.nwhen;
      Option.iter (List.iter src) n.nstop)
    net_decls;
  { Egress.keys = List.map (fun (r, (i, _)) -> (r, i)) !keyed; parts = !parts }

(* A request's contract: its sources resolved, what its requests can depend
   on compared with what the contract allows (with the sources to add, if
   they need more), then the verified checker's verdict for the request's
   existence, each field, and the whole request. *)
let net_contract c rels (rules : (C.rule * pos) list) prog init (deps : Egress.deps) (client_inputs, client_visible) net_decls (n : net_decl) : net_info * string * Egress.verified_flow list =
  let module S = Egress.S in
  let s = n.nname in
  let input r p =
    match List.assoc_opt r rels with
    | Some ri when ri.role = RInput -> ri
    | Some _ -> error p "a contract's sources are inputs, what comes into the program; %s is not an input" r
    | None -> unknown_relation p r
  in
  let col_name r i = match List.assoc_opt r rels with Some ri -> fst (List.nth ri.cols i) | None -> string_of_int i in
  let elem r p = function
    | Some (k, e) ->
        let ri = input r p in
        Some (constant_value c e (List.assoc k ri.cols))
    | None ->
        (match List.assoc_opt r element_keys with
         | Some k ->
             error p "%s holds many elements; say which: %s[%s = ...] (for example %s[%s = \"q\"])" r r k r k
         | None -> ());
        None
  in
  let tag (src, p) =
    match src with
    | SRow (r, e) ->
        ignore (input r p);
        Egress.Row (r, elem r p e)
    | SCol (r, cn, e) ->
        let ri = input r p in
        let rec index i = function
          | [] -> error p "%s has no column %s" r cn
          | (x, _) :: rest -> if x = cn then i else index (i + 1) rest
        in
        let i = index 0 ri.cols in
        if r = "ws_msg" && cn = "text" then
          error p "ws_msg.text is every message a client sends, whatever it is; name what may leave with a typed message (from client m(...)) or one word, ws_arg.arg[pos = n]";
        (* a tick's id is public: it needs no element *)
        Egress.Col (r, (if i = 0 && cn = "rid" then None else elem r p e), i)
    | SLit l -> Egress.Lit l
  in
  let free = List.filter_map (fun (f, nf, _) -> match nf with NFree t -> Some (f, t) | NFixed _ -> None) n.nfields in
  let fixed =
    List.filter_map
      (fun (f, nf, fp) ->
        match nf with
        | NFree _ -> None
        | NFixed e -> (
            match e.e with
            | EStr _ -> Some (f, constant_value c e TyStr)
            | EInt _ -> Some (f, constant_value c e TyInt)
            | EBool _ -> Some (f, constant_value c e TyBool)
            | _ -> error fp "a fixed field is a constant: a string, a number, true or false"))
      n.nfields
  in
  let has_prefix pre t = String.length t >= String.length pre && String.sub t 0 (String.length pre) = pre in
  let control t = String.exists (fun ch -> Char.code ch < 32 || Char.code ch = 127) t in
  if not (has_prefix "https://" n.nurl || has_prefix "http://" n.nurl) || control n.nurl || String.contains n.nurl ' '
  then error n.npos "a request's URL starts with https:// (or http://) and has no spaces or control characters";
  if String.contains n.nurl '@' || String.contains n.nurl '\\' then
    error n.npos "a request's URL has no @ or backslash (so its host reads the same to everyone)";
  (* a secret the operator gives for a host goes to that host only, and a
     sandboxed program uses no others *)
  let host = url_host n.nurl in
  List.iter
    (fun (_, parts) ->
      List.iter
        (function
          | NSecret k -> (
              match !secret_grants with
              | Some g -> (
                  match List.assoc_opt k g with
                  | None when not !sandbox -> ()
                  | None -> error n.npos "a sandboxed program gets only the secrets it is given; %s is not (ol run --secret %s=%s)" k k host
                  | Some h when String.lowercase_ascii h <> host -> error n.npos "the secret %s is given for %s, not for %s" k h host
                  | Some _ -> ())
              | None -> ())
          | _ -> ())
        parts)
    n.nheaders;
  (* a secret crosses the network over https only. Plain http is for a service on
     this machine; the operator can allow it elsewhere, as for the net port: to the
     hosts of a list (a private address the platform itself answers), or to any *)
  let allowed_http =
    match Sys.getenv_opt "OL_NET_ALLOW_HTTP_SECRETS" with
    | Some "1" -> true
    | Some hosts -> List.mem host (List.map (fun h -> String.lowercase_ascii (String.trim h)) (String.split_on_char ',' hosts))
    | None -> false
  in
  let this_machine =
    let name =
      match String.rindex_opt host ':' with
      | Some i when String.for_all (fun ch -> ch >= '0' && ch <= '9') (String.sub host (i + 1) (String.length host - i - 1)) ->
          String.sub host 0 i
      | _ -> host
    in
    List.mem name [ "localhost"; "127.0.0.1"; "[::1]" ]
  in
  if has_prefix "http://" n.nurl && (not this_machine)
     && List.exists (fun (_, parts) -> List.exists (function NSecret _ -> true | NLit _ -> false) parts) n.nheaders
     && not allowed_http
  then
    error n.npos
      "a request that carries a secret goes over https:// (http:// is for this machine: localhost). If %s is a private \
       address that never crosses a network, say so with OL_NET_ALLOW_HTTP_SECRETS=%s"
      host host;
  (* The net port sets the headers that frame and route a request. With Host, a
     request (and its secret) would reach another site behind the same address.
     Some servers read a _ in a name as a -. *)
  let reserved h =
    let h = String.map (function '_' -> '-' | ch -> ch) (String.lowercase_ascii h) in
    has_prefix "proxy-" h
    || List.mem h
         [ "host"; "content-length"; "transfer-encoding"; "connection"; "keep-alive"; "upgrade"; "te"; "trailer"; "expect";
           "forwarded"; "x-forwarded-for"; "x-forwarded-host"; "x-forwarded-proto"; "x-real-ip" ]
  in
  List.iter
    (fun (h, parts) ->
      if reserved h then error n.npos "a contract does not set the header %s: the platform frames and routes the request" h;
      let token_char ch = ch = '-' || ch = '_' || (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') in
      if h = "" || not (String.for_all token_char h) then error n.npos "a header's name is letters, digits, - and _: %S" h;
      List.iter
        (function
          | NLit t -> if control t then error n.npos "a header's value has no control characters"
          | NSecret k ->
              if k = "" || not (String.for_all (fun ch -> ch = '_' || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9')) k)
              then error n.npos "a secret is named by an environment variable: capital letters, digits and _ (not %s)" k)
        parts)
    n.nheaders;
  List.iter (fun (f, _, fp) -> if not (List.mem_assoc f free) then error fp "%s is not a field the program fills in" f) n.nfrom;
  let from_of f = List.concat_map (fun (g, srcs, _) -> if g = f then List.map tag srcs else []) n.nfrom in
  (* with no when clause, a request may be sent whenever the inputs its fields
     come from are there *)
  let w =
    match n.nwhen with
    | Some srcs -> List.map tag srcs
    | None ->
        List.sort_uniq compare
          (List.concat_map
             (fun (_, srcs, _) ->
               List.filter_map
                 (function
                   | Egress.Col (r, None, 0) when col_name r 0 = "rid" -> None (* the tick: no element *)
                   | Egress.Row (r, e) | Egress.Col (r, e, _) -> Some (Egress.Row (r, e))
                   | Egress.Lit _ -> None)
                 (List.map tag srcs))
             n.nfrom)
  in
  let wset = S.of_list w in
  (* the rules a request can depend on: those of the relations it reads, transitively *)
  let reads (r : C.rule) = List.filter_map (function C.LPos (x, _) | C.LNeg (x, _) -> Some x | _ -> None) r.C.body in
  let rec closure seen =
    let more =
      List.sort_uniq compare
        (seen @ List.concat_map (fun ((r : C.rule), _) -> if List.mem r.C.head seen then reads r else []) rules)
    in
    if List.length more = List.length seen then seen else closure more
  in
  let stop_rel = s ^ "_stop" in
  let relevant = closure (s :: (if n.nstream <> None then [ stop_rel ] else [])) in
  let key_name r = match List.assoc_opt r deps.Egress.el.keys with Some k -> col_name r k | None -> "?" in
  let keyed r = List.mem_assoc r deps.Egress.el.keys in
  let elem_syntax r = function
    | Some v -> Printf.sprintf "[%s = %s]" (key_name r) (Zint.show_value v)
    | None -> ""
  in
  let syntax = function
    | Egress.Row (r, e) -> r ^ elem_syntax r e
    | Egress.Col (r, e, i) -> r ^ "." ^ col_name r i ^ elem_syntax r e
    | Egress.Lit l -> Printf.sprintf "%S" l
  in
  let explain = function
    | Egress.Row ("%unbound", _) -> "a variable no rule binds"
    | Egress.Row (r, None) when keyed r -> Printf.sprintf "whether there is a %s element the contract does not name" r
    | Egress.Col (r, None, i) when keyed r && Some i = List.assoc_opt r deps.Egress.el.keys ->
        Printf.sprintf "the %s of %s elements the contract does not name" (key_name r) r
    | Egress.Col (r, None, i) when keyed r ->
        Printf.sprintf "%s.%s of a %s element the contract does not name" r (col_name r i) r
    | Egress.Row (r, e) -> "whether there is " ^ r ^ elem_syntax r e
    | Egress.Col (r, e, i) -> r ^ "." ^ col_name r i ^ elem_syntax r e
    | Egress.Lit l ->
        let lines =
          List.sort_uniq compare
            (List.filter_map
               (fun ((r : C.rule), (p : pos)) ->
                 if List.mem r.C.head relevant && rule_mentions l r then Some (show_line p) else None)
               rules)
        in
        Printf.sprintf "the constant %s%s" (Zint.show_value (C.VStr l))
          (match lines with
           | [] -> ""
           | [ l ] -> Printf.sprintf " (line %s)" l
           | ls -> " (lines " ^ String.concat ", " ls ^ ")")
  in
  (* For a suggestion, an element the contract does not name is one the rules
     name with a constant in the key column; a rule that names none (reads
     the relation with a variable key) cannot be allowed element by element. *)
  let unnamed_reads = ref [] in
  let named_in_rules r =
    match List.assoc_opt r deps.Egress.el.keys with
    | None -> []
    | Some k ->
        List.sort_uniq compare
          (List.concat_map
             (fun ((ru : C.rule), (p : pos)) ->
               if not (List.mem ru.C.head relevant) then []
               else
                 List.concat_map
                   (function
                     | C.LPos (x, ps) | C.LNeg (x, ps) when x = r -> (
                         match List.nth_opt ps k with
                         | Some (C.PConst v) when not (List.mem (r, v) deps.Egress.el.parts) -> [ v ]
                         | Some (C.PConst _) -> []
                         | _ ->
                             if not (List.mem (r, show_line p) !unnamed_reads) then unnamed_reads := (r, show_line p) :: !unnamed_reads;
                             [])
                     | _ -> [])
                   ru.C.body)
             rules)
  in
  let concrete = function
    | Egress.Row (r, None) when keyed r -> List.map (fun v -> Egress.Row (r, Some v)) (named_in_rules r)
    | Egress.Col (r, None, i) when keyed r ->
        if Some i = List.assoc_opt r deps.Egress.el.keys then [] else List.map (fun v -> Egress.Col (r, Some v, i)) (named_in_rules r)
    | t -> [ t ]
  in
  let suggest srcs =
    let srcs = List.sort_uniq compare (List.concat_map concrete srcs) in
    (* an element's name is public once the contract names the element *)
    let names = List.filter_map (function Egress.Row (_, Some (C.VStr v)) | Egress.Col (_, Some (C.VStr v), _) -> Some v | _ -> None) srcs in
    String.concat ", " (List.map syntax (List.filter (function Egress.Lit l -> not (List.mem l names) | _ -> true) srcs))
  in
  let problems = ref [] in
  (* A client can echo any data the server shows it, in either the contents
     or the presence of an HTTP request or WebSocket event. Declaring that
     input as a source does not make the server's data fresh user input.
     Require the dependencies of all client-visible relations too, and
     verify those sinks below. *)
  let has_client_source a =
    S.exists (function Egress.Row (r, _) | Egress.Col (r, _, _) -> List.mem r client_inputs | _ -> false) a
  in
  let client_deps =
    List.fold_left
      (fun acc (r, arity) ->
        List.fold_left S.union (S.union acc (Egress.row_deps deps r))
          (List.init arity (Egress.col_deps deps r)))
      S.empty client_visible
  in
  (* A reply repeats the fields of its request, and is there only if one was sent: a
     contract that names NAME_reply (or _data, _chunk, _event) passes on what NAME was
     sent with. So it must cover that too: the request behind each source, with the
     field a column repeats. *)
  let sent_with a =
    List.concat_map
      (fun (m : net_decl) ->
        let of_reply r = List.exists (fun x -> r = m.nname ^ x) [ "_reply"; "_data"; "_chunk"; "_event" ] in
        let fields = List.length (List.filter (fun (_, nf, _) -> match nf with NFree _ -> true | NFixed _ -> false) m.nfields) in
        match
          S.fold
            (fun t acc ->
              match t with
              | Egress.Row (r, _) when of_reply r -> 0 :: acc
              | Egress.Col (r, _, i) when of_reply r -> 0 :: (if i <= fields then i :: acc else acc)
              | _ -> acc)
            a []
        with
        | [] -> []
        | cols -> [ (m.nname, List.sort_uniq compare cols) ])
      net_decls
  in
  let feedback a =
    List.fold_left
      (fun acc (m, cols) -> List.fold_left (fun acc i -> S.union acc (Egress.col_deps deps m i)) (S.union acc (Egress.row_deps deps m)) cols)
      (if has_client_source a then client_deps else S.empty)
      (sent_with a)
  in
  let extra = S.diff (S.union (feedback wset) (S.union (Egress.row_deps deps s) (Egress.col_deps deps s 0))) (Egress.allowed deps wset) in
  if not (S.is_empty extra) then
    problems :=
      Printf.sprintf "whether a request is sent can depend on %s\n    (to allow that: when %s)"
        (String.concat ", " (List.map explain (S.elements extra)))
        (suggest (S.elements (S.union wset extra)))
      :: !problems;
  List.iteri
    (fun j (f, _) ->
      let allowed = S.of_list (from_of f) in
      let a = S.union wset allowed in
      let extra = S.diff (S.union (feedback a) (Egress.col_deps deps s (j + 1))) (Egress.allowed deps a) in
      if not (S.is_empty extra) then
        problems :=
          Printf.sprintf "%s can depend on %s\n    (to allow that: %s from %s)" f
            (String.concat ", " (List.map explain (S.elements extra)))
            f (suggest (S.elements (S.union allowed extra)))
          :: !problems)
    free;
  (* Closing a stream is something the service sees, as a request is: whether
     and when NAME_stop has a fact, and which stream it names, may depend only
     on what the request itself may depend on (the service was sent that
     already) and on the [stop when] sources. *)
  (match (n.nstop, n.nstream) with
   | Some _, None ->
       error n.npos "%s has a stop when clause, but its reply is not a stream (reply stream sse, or reply stream lines)" s
   | _ -> ());
  let stop_cols = List.init (1 + List.length free) Fun.id in
  let stop_listed = match n.nstop with Some srcs -> List.map tag srcs | None -> [] in
  let stop_set =
    S.union (S.of_list stop_listed) (S.union wset (S.of_list (List.concat_map (fun (f, _) -> from_of f) free)))
  in
  if n.nstream <> None then begin
    let d = List.fold_left (fun acc j -> S.union acc (Egress.col_deps deps stop_rel j)) (Egress.row_deps deps stop_rel) stop_cols in
    let extra = S.diff (S.union (feedback stop_set) d) (Egress.allowed deps stop_set) in
    if not (S.is_empty extra) then
      problems :=
        Printf.sprintf "whether a stream is closed (%s) can depend on %s\n    (to allow that: stop when %s)" stop_rel
          (String.concat ", " (List.map explain (S.elements extra)))
          (suggest (S.elements (S.union (S.of_list stop_listed) (S.diff extra stop_set))))
        :: !problems
  end;
  List.iter
    (fun (r, l) ->
      problems :=
        Printf.sprintf "the rule at line %s reads %s without naming the element (a constant in its %s column), so it may read any of them"
          l r (key_name r)
        :: !problems)
    (List.rev !unnamed_reads);
  if !problems <> [] then begin
    if has_client_source (S.union (if n.nstream <> None then stop_set else S.empty) (S.union wset (S.of_list (List.concat_map (fun (f, _) -> from_of f) free)))) then
      problems := "client input (an HTTP request or WebSocket event) may repeat anything sent to the client; its contract must also cover that data's sources" :: !problems;
    List.iter
      (fun (m, _) ->
        problems := Printf.sprintf "a reply repeats what its request was sent with: a contract that names %s's must also cover the sources of %s" m m :: !problems)
      (List.filter (fun (m, _) -> m <> s) (sent_with (S.union wset (S.of_list (List.concat_map (fun (f, _) -> from_of f) free)))));
    let writers = List.filter_map (fun ((r : C.rule), (p : pos)) -> if r.C.head = s then Some (show_line p) else None) rules in
    error n.npos
      "the contract of %s does not cover what its requests can depend on:\n  %s\n  The requests are made by %s. A request carries only what its contract lists, and a string constant the contract does not list counts as a secret."
      s (String.concat "\n  " (List.rev !problems))
      (match writers with
       | [] -> "no rule"
       | [ l ] -> Printf.sprintf "the rule at line %s" l
       | ls -> "the rules at lines " ^ String.concat ", " ls)
  end;
  (* the verified verdict: whether a request is sent, each field, the whole request *)
  let all_from = S.union wset (S.of_list (List.concat_map (fun (f, _) -> from_of f) free)) in
  let verified_flows = ref [] in
  let check_flow a sink js err_msg =
    match Egress.verified_claim prog init deps a sink js with
    | Some vf -> if not (List.mem vf !verified_flows) then verified_flows := vf :: !verified_flows
    | None -> error n.npos "%s" err_msg
  in
  List.iter
    (fun (a, sink, js) ->
      check_flow a sink js (Printf.sprintf "internal compiler error: the verified checker rejects the contract of %s (%s)" s sink);
      if has_client_source a then
        List.iter
          (fun (r, arity) ->
            check_flow a r (List.init arity Fun.id)
              (Printf.sprintf "the verified checker cannot cover client-visible %s with the sources of %s" r s))
          client_visible;
      List.iter
        (fun (m, cols) ->
          check_flow a m cols
            (Printf.sprintf "the verified checker cannot cover what %s was sent with, which its reply repeats, with the sources of %s" m s))
        (sent_with a))
    (((wset, s, [ 0 ]) :: List.mapi (fun j (f, _) -> (S.union wset (S.of_list (from_of f)), s, [ 0; j + 1 ])) free)
     @ [ (all_from, s, List.init (1 + List.length free) Fun.id) ]
     @ if n.nstream <> None then [ (stop_set, stop_rel, stop_cols) ] else []);
  let srcs l = match l with [] -> "nothing" | _ -> String.concat ", " (List.map syntax l) in
  let header_text (h, parts) =
    h ^ " = " ^ String.concat " ++ " (List.map (function NLit t -> Printf.sprintf "%S" t | NSecret k -> "secret " ^ k) parts)
  in
  let streamed_text =
    match n.nstream with
    | None -> ""
    | Some k ->
        Printf.sprintf "; a 2xx reply is a stream: each %s comes in as %s_chunk; closed by %s when %s"
          (if k = "sse" then "server-sent event" else "line") s stop_rel
          (match stop_listed with [] -> "what a request may depend on" | l -> srcs l ^ ", and what a request may depend on")
  in
  let report =
    Printf.sprintf "%s: %s %s; %s; sent when %s%s%s" s n.nmethod n.nurl
      (String.concat "; "
         (List.map (fun (f, _) -> f ^ " from " ^ srcs (from_of f)) free
          @ List.map (fun (f, v) -> f ^ " = " ^ Zint.show_value v) fixed))
      (srcs w)
      ((match n.nheaders with [] -> "" | hs -> "; header " ^ String.concat "; header " (List.map header_text hs))
      ^ (match n.nbody with Some _ -> "; body: a template of the fields" | None -> "")
      ^ (match n.nblob with Some f -> "; body: the file " ^ f ^ " names (blobs port)" | None -> ""))
      (match n.nreply with
       | None -> streamed_text
       | Some (fs, _) ->
           Printf.sprintf
             (if n.nstream = None then format_of_string "%s; a 2xx reply's JSON %s comes in as %s_data (theories/Json.v)"
              else format_of_string "%s; the JSON %s of each comes in as %s_event (theories/Json.v)")
             streamed_text
             (String.concat ", "
                (List.map
                   (fun jf ->
                     jf.jname ^ ": " ^ show_sty jf.jty
                     ^
                     match jf.jparts with
                     | None -> if jf.jpath = [ JSKey jf.jname ] then "" else " from " ^ show_jpath jf.jpath
                     | Some ps ->
                         " from " ^ show_jpath jf.jpath ^ "[]"
                         ^ (match ps with [ [] ] -> "" | _ -> " (" ^ String.concat ", " (List.map show_jpath ps) ^ ")"))
                   fs))
             s)
  in
  (* a body template names only the request's fields; a blob body is a str field *)
  (match n.nbody with
   | Some t ->
       let names = List.map fst free @ List.map fst fixed in
       (* the holes the platform fills, read as it reads them: {{, a name, }}. Any
          other {{ is the template's own text, and a hole may follow it. *)
       let len = String.length t in
       let first ch = ch = '_' || (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') in
       let rec holes i acc =
         match String.index_from_opt t i '{' with
         | Some a when a + 2 < len && t.[a + 1] = '{' && first t.[a + 2] ->
             let b = ref (a + 3) in
             while !b < len && (first t.[!b] || (t.[!b] >= '0' && t.[!b] <= '9')) do incr b done;
             if !b + 1 < len && t.[!b] = '}' && t.[!b + 1] = '}' then holes (!b + 2) (String.sub t (a + 2) (!b - a - 2) :: acc)
             else holes (a + 1) acc
         | Some a -> holes (a + 1) acc
         | None -> acc
       in
       List.iter
         (fun h -> if not (List.mem h names) then error n.npos "the body template of %s has {{%s}}, which is not one of its fields" s h)
         (holes 0 []);
       if n.nmethod = "GET" || n.nmethod = "DELETE" then error n.npos "%s is a %s request, which has no body" s n.nmethod
   | None -> ());
  (match n.nblob with
   | Some f -> (
       match List.assoc_opt f free with
       | Some TyStr -> ()
       | Some t -> error n.npos "the blob body of %s is its field %s, which is a %s; a file id is a str" s f (show_sty t)
       | None -> error n.npos "the blob body of %s names %s, which is not one of its fields" s f)
   | None -> ());
  ({ net_name = s; net_method = n.nmethod; net_url = n.nurl; net_headers = n.nheaders; net_fixed = fixed; net_fields = free;
     net_body = n.nbody; net_blob = n.nblob; net_stream = n.nstream },
   report,
   List.rev !verified_flows)

(* ---------- partitions ----------

   [partition lobby, stage by l.]: those state relations are partitioned by
   their column [l]. The core gets a partition spec (theories/Partition.v):
   each partitioned relation with its partition column. The named state
   relations are the start; a view or output whose rules read partitioned
   facts with one partition variable, and keep it in one of its columns,
   follows them. This is untrusted guessing: the verified [rule_local] and
   [tick_local] decide what may run in parallel. A rule that reads across
   partitions is fine when it reacts to an event (it needs an input fact that
   only some ticks have); those ticks run alone. One that can fire in every
   tick is an error, since then no tick could run in parallel. *)

let show_pat = function
  | C.PVar x when String.length x > 0 && x.[0] = '%' -> "(an expression)"
  | C.PVar x -> x
  | C.PWild -> "_"
  | C.PConst v -> Zint.show_value v

let show_atom (x, ps) = x ^ "(" ^ String.concat ", " (List.map show_pat ps) ^ ")"

let show_var x = if String.length x > 0 && x.[0] = '%' then "an expression" else x

(* Why a rule is not local (Partition.rule_local), for the message. *)
let cross_reason (spec : (string * int) list) (rels : (string * rel_info) list) (r : C.rule) : string =
  let col_name rel i =
    match List.assoc_opt rel rels with
    | Some ri -> (match List.nth_opt ri.cols i with Some (cn, _) -> cn | None -> string_of_int i)
    | None -> string_of_int i
  in
  let atoms =
    List.filter_map
      (fun l ->
        match l with
        | C.LPos (x, ps) | C.LNeg (x, ps) -> (
            match List.assoc_opt x spec with
            | Some i -> Some ((x, ps), i, (match l with C.LNeg _ -> "not " | _ -> ""))
            | None -> None)
        | _ -> None)
      r.C.body
  in
  match List.find_opt (fun (( _, ps), i, _) -> match List.nth_opt ps i with Some (C.PVar _) -> false | _ -> true) atoms with
  | Some (((x, ps) as a), i, neg) ->
      Printf.sprintf "it reads %s%s without naming one partition: its partition column %s is %s there" neg (show_atom a)
        (col_name x i)
        (match List.nth_opt ps i with Some C.PWild -> "_" | Some (C.PConst _) -> "a constant" | _ -> "missing")
  | None -> (
      let var (((_, ps), i, _) : (string * C.pat list) * int * string) =
        match List.nth_opt ps i with Some (C.PVar y) -> y | _ -> ""
      in
      match List.sort_uniq compare (List.map var atoms) with
      | a :: b :: _ ->
          let at v = List.find (fun x -> var x = v) atoms in
          let (aa, _, na) = at a and (ab, _, nb) = at b in
          Printf.sprintf "it reads %s%s and %s%s, which are in two partitions (%s and %s)" na (show_atom aa) nb
            (show_atom ab) (show_var a) (show_var b)
      | [ x ] -> (
          let (a, _, _) = List.hd atoms in
          match List.assoc_opt r.C.head spec with
          | None ->
              Printf.sprintf
                "it makes %s facts from facts of one partition (%s, partition %s), but %s has no column for the partition: give %s one that holds %s"
                r.C.head (show_atom a) (show_var x) r.C.head r.C.head (show_var x)
          | Some i ->
              Printf.sprintf "its head does not put the partition variable %s in %s's partition column %s" (show_var x)
                r.C.head (col_name r.C.head i))
      | [] -> "it reads across partitions")

let partitioning (decls : decl list) (rels : (string * rel_info) list) (rules : (C.rule * pos) list) (prog : C.prog)
    (jsons : (string * (string * (C.jpath * C.jshape) list)) list)
    : (string * int) list * string list =
  match List.filter_map (function DPartition (rs, col, p) -> Some (rs, col, p) | _ -> None) decls with
  | [] -> ([], [])
  | parts ->
      (* Several declarations partition independent groups of relations
         (lobbies by lobby, players by player). They share one spec: a fact's
         partition is its partition column's value, whichever group it is in,
         so a lobby and a player with equal ids count as one partition. That
         only costs parallelism (their ticks take turns), never correctness:
         the verified checks decide on the spec as it is. *)
      let all_names = List.concat_map (fun (names, _, _) -> names) parts in
      let named =
        List.concat_map
          (fun (names, col, _) ->
            let ty = ref None in
            List.map
              (fun (n, q) ->
                if List.length (List.filter (fun (m, _) -> m = n) all_names) > 1 then error q "%s is named twice (in partition declarations)" n;
                match List.assoc_opt n rels with
                | None -> unknown_relation q n
                | Some ri when ri.role <> RState ->
                    error q "only state relations are partitioned; %s is not state (views and outputs follow from their rules)" n
                | Some ri ->
                    let rec idx i = function
                      | [] -> error q "%s has no column %s to partition it by" n col
                      | (cn, t) :: rest -> if cn = col then (i, t) else idx (i + 1) rest
                    in
                    let i, t = idx 0 ri.cols in
                    (match !ty with
                     | None -> ty := Some (n, t)
                     | Some (m, t0) when t0 <> t ->
                         error q "%s's column %s is %s, but %s's is %s: the relations of one partition declaration have one partition type" n col (show_sty t)
                           m (show_sty t0)
                     | Some _ -> ());
                    (n, i))
              names)
          parts
      in
      let col = String.concat " / " (List.map (fun (_, c, _) -> c) parts) in
      (* views and outputs that follow the partitioned relations *)
      let spec = ref named in
      let derived = List.filter_map (fun (n, ri) -> if ri.role = RView || ri.role = ROutput then Some n else None) rels in
      let changed = ref true in
      while !changed do
        changed := false;
        List.iter
          (fun n ->
            if not (List.mem_assoc n !spec) then
              let cols =
                List.filter_map
                  (fun ((r : C.rule), _) ->
                    if r.C.head <> n then None
                    else
                      match C.body_var !spec r.C.body with
                      | Some (Some x) ->
                          let rec find i = function
                            | [] -> Some (-1)
                            | C.EVar y :: _ when y = x -> Some i
                            | _ :: rest -> find (i + 1) rest
                          in
                          find 0 r.C.head_args
                      | _ -> None)
                  rules
              in
              match cols with
              | j :: rest when j >= 0 && List.for_all (( = ) j) rest ->
                  spec := !spec @ [ (n, j) ];
                  changed := true
              | _ -> ())
          derived
      done;
      let spec = !spec in
      (* what every tick has, whatever its event (Platform.event_facts) *)
      let tick_names = List.filter (fun n -> List.mem_assoc n rels) [ "tick"; "time" ] in
      let fake names = List.map (fun n -> (n, [])) names in
      (* a rule making an output from one partition without naming it
         (Partition.proj_head): local too *)
      let proj_rule (r : C.rule) = C.proj_head spec prog r.C.head && C.body_var spec r.C.body <> None in
      (* a rule that reads across partitions and can fire in every tick *)
      let always = C.live0 prog (fake tick_names) in
      List.iter
        (fun ((r : C.rule), rp) ->
          if (not (C.rule_local spec r)) && (not (proj_rule r)) && not (C.blocked always r) then
            error rp
              "this rule reads more than one partition (partition by %s), and it can fire in every tick:\n    %s\n  %s.\n  Give it one partition variable, or make it react to an event (an input fact only some ticks have, such as a message): those ticks run alone, the others in parallel."
              col (Option.value ~default:"" (span_of rp)) (cross_reason spec rels r))
        rules;
      (* which kinds of tick run alone *)
      let has n = List.mem_assoc n rels in
      let inputs_of_role f = List.filter_map (fun (n, ri) -> if ri.role = RInput && f n then Some n else None) rels in
      (* the facts one HTTP request comes with (Platform.expand_event) *)
      let http = [ "request"; "segment"; "form"; "header"; "cookie"; "random" ] in
      let platform = http @ [ "tick"; "time"; "boot"; "clock"; "ws_open"; "ws_msg"; "ws_arg"; "ws_close" ] in
      let msgs = List.filter_map (function DMsg (true, _, name, _, _) -> Some name | _ -> None) decls in
      let others = inputs_of_role (fun n -> not (List.mem n platform) && not (List.mem n msgs) && not (List.exists (fun (_, (d, _)) -> d = n) jsons)) in
      let ws = List.filter has [ "ws_msg"; "ws_arg" ] in
      let events =
        (if List.exists has http then [ ("HTTP requests", List.filter has http) ] else [])
        @ List.map (fun m -> (m, ws @ [ m ])) msgs
        @ (if ws <> [] then [ ("other messages", ws) ] else [])
        @ List.filter_map
            (fun (n, what) -> if has n then Some (what, [ n ]) else None)
            [ ("ws_open", "connections opening"); ("ws_close", "connections closing"); ("boot", "boot"); ("clock", "clock") ]
        (* a port's message, with the values read from its JSON (Platform.ext_facts) *)
        @ List.map (fun n -> (n, n :: (match List.assoc_opt n jsons with Some (d, _) -> [ d ] | None -> []))) others
      in
      let alone, parallel =
        List.partition_map
          (fun (what, names) ->
            let inp = fake (tick_names @ names) in
            if C.tick_local spec prog inp then Right what
            else
              let l = C.live0 prog inp in
              let lines =
                List.sort_uniq compare
                  (List.filter_map
                     (fun ((r : C.rule), rp) ->
                       if (not (C.rule_local spec r)) && (not (proj_rule r)) && not (C.blocked l r)
                       then Some (show_line rp) else None)
                     rules)
              in
              Left (Printf.sprintf "%s (line%s %s)" what (if List.length lines = 1 then "" else "s")
                      (String.concat ", " lines)))
          events
      in
      let followers = List.length spec - List.length named in
      let groups =
        String.concat " and "
          (List.map
             (fun (names, c, _) -> Printf.sprintf "%s by %s" (String.concat ", " (List.map fst names)) c)
             parts)
      in
      let report =
        [ Printf.sprintf "partitioned (theories/Partition.v): %s; %d view%s and outputs follow them"
            groups followers (if followers = 1 then "" else "s") ]
        @ (if parallel <> [] then [ "  ticks of different partitions run in parallel: " ^ String.concat ", " parallel ] else [])
        @ (if alone <> [] then [ "  ticks that read across partitions, and run alone: " ^ String.concat ", " alone ] else [])
        @ if parallel = [] then [ "WARNING: no kind of tick can run in parallel with another" ] else []
      in
      (spec, report)

(* update, upsert, delete, add, keep and rebuild: the usual next rules of a
   state relation with a key, written as what they do. For R with key
   columns K:

     update R(args) :- body.   R#updated(K) :- body, R(K, _ ...).
                               next R(args) :- body, R(K, _ ...), R#updated(K).
     upsert R(args) :- body.   R#updated(K) :- body.
                               next R(args) :- body, R#updated(K).
     delete R(args) :- body.   R#deleted(K) :- body.
     add R(args) :- body.      next R(args) :- body, not R(K, _ ...), not R#updated(K).
     keep R.                   next R(xs) :- R(xs), not R#updated(K xs), not R#deleted(K xs).
     rebuild R.                (nothing: R's next state is only what its rules make)

   A relation written this way must say what happens to the facts nothing
   touches: [keep R.] carries them over (proved: Keep.tick_keeps, found in
   the compiled program by the verified Keep.keep_rule), [rebuild R.] drops
   them. It may not also have [next R] rules of its own, except a
   migration's (from an input [from stored R], when [keep] carries over
   only while that input is empty).

   An update and a delete of one key in one tick must not both apply: the
   compiler proves they cannot, as the key of a view [R#op(K, o)] made from
   both bodies, unless the program says which wins ([prefer delete R.]: the
   update does not apply; [prefer update R.]: the delete does not).

   The program may read what was accepted, and what was not, for its
   answers: [R#updated(K)], [R#deleted(K)], [R#missing(K)] (an update or a
   delete of a key with no fact), [R#exists(K)] (an add of a key that has
   one). The last two are made only when the program reads them.

   So no fact is both carried over and changed, an added fact has a new key,
   and the key's proof follows from the rules' shape: only two updates of
   one key, or two adds, can still clash. The expansion is ordinary rules,
   proved like any. *)
(* [keep R.] of the last program desugared: R and the relations its rule's
   [not] literals are on, for Keep.keep_rule *)
(* [first [R] { rule1. rule2. ... }]: ordered priority rules.
   Each branch i writes an internal branch view R#fK_bI (which carries R's key
   so a non-deterministic branch is still caught). For i > 1, branch i is guarded
   by [not R#fK_s(i-1)(key)], where each shadow view R#fK_sJ has one single-atom
   rule [R#fK_sJ(key) :- R#fK_bM(all).] per earlier branch M <= J. Because each
   shadow rule has a single positive atom and no join, Static.v's [closure_of]
   proves pairwise disjointness on R's key in O(1) refutation steps without any
   change to the verified checker. *)
let expand_first (decls : decl list) : decl list =
  if not (List.exists (function DFirst _ -> true | _ -> false) decls) then decls
  else
    let counter = ref 0 in
    let rel_cols r =
      List.find_map (function DRel (_, n, cols, _) when n = r -> Some cols | _ -> None) decls
    in
    let rel_key r =
      List.find_map
        (function
          | DKey (n, ks, _) when n = r -> Some (ks, false)
          | DChecked (DKey (n, ks, _), _) when n = r -> Some (ks, true)
          | _ -> None)
        decls
    in
    let branch_info = function
      | DRule (nx, h, body) -> (if nx then `Next else `Now), h, body
      | DUpdate (k, h, body) -> `Upd k, h, body
      | _ -> assert false
    in
    let expand_one opt_target branches p =
      let first_kind, first_h, _ = branch_info (List.hd branches) in
      let r =
        match opt_target with
        | Some t -> t
        | None -> first_h.hname
      in
      let cols =
        match rel_cols r with
        | Some cs -> cs
        | None -> error p "first block targets unknown relation %s (declare %s first)" r r
      in
      let ks, key_checked =
        match rel_key r with
        | Some k -> k
        | None ->
            error p
              "first block on %s needs a key (declare `key %s(...).` so the compiler knows which facts compete)"
              r r
      in
      let is_state_write = function `Next | `Upd _ -> true | `Now -> false in
      let expect_state = is_state_write first_kind in
      List.iter
        (fun d ->
          let kind, h, _ = branch_info d in
          if h.hname <> r then
            error h.hpos "every rule in this first block must target %s (found %s)" r h.hname;
          if h.hagg <> None then
            error h.hpos "rules inside a first block cannot aggregate";
          if is_state_write kind <> expect_state then
            error h.hpos "cannot mix current-tick rules and next/update rules in one first block on %s" r;
          if List.length h.hargs <> List.length cols then
            error h.hpos "%s has %d columns" r (List.length cols))
        branches;
      if List.length branches = 1 then branches
      else begin
        incr counter;
        let pre = Printf.sprintf "%s#f%d_" r !counter in
        let key_tys =
          List.map
            (fun k ->
              match List.assoc_opt k cols with
              | Some t -> (k, t)
              | None -> error p "%s has no column %s" r k)
            ks
        in
        let key_vars q = List.mapi (fun i _ -> { e = EVar (Printf.sprintf "%%fk%d" i); pos = q }) key_tys in
        let pick_keys q args =
          List.map
            (fun k ->
              let rec find i = function
                | [] -> error q "%s has no column %s" r k
                | (c, _) :: rest -> if c = k then List.nth args i else find (i + 1) rest
              in
              find 0 cols)
            ks
        in
        let key_atom_with_wilds q args =
          List.map2 (fun (c, _) a -> if List.mem c ks then a else { e = EWild; pos = q }) cols args
        in
        let n = List.length branches in
        let bname i = pre ^ "b" ^ string_of_int i in
        let sname i = pre ^ "s" ^ string_of_int i in
        let branch_decls =
          List.concat
            (List.mapi
               (fun idx d ->
                 let i = idx + 1 in
                 let kind, h, body = branch_info d in
                 let q = h.hpos in
                 let bn = bname i in
                 let kargs = pick_keys q h.hargs in
                 (* For update/add branches, match their firing condition inside the branch view
                    so an update on a missing key or add on an existing key does not shadow later branches. *)
                 let bbody =
                   match kind with
                   | `Upd "update" ->
                       body @ [ LExpr { e = ECall (r, key_atom_with_wilds q h.hargs); pos = q } ]
                   | `Upd "add" ->
                       body @ [ LNot (r, key_atom_with_wilds q h.hargs, q) ]
                   | _ -> body
                 in
                 let helper_decls =
                   if i = n then []
                   else
                     let kd = DKey (bn, ks, q) in
                     let kd = if key_checked then DChecked (kd, q) else kd in
                     let view_decl = DRel (RView, bn, key_tys, q) in
                     let view_rule = DRule (false, { hname = bn; hargs = kargs; hagg = None; hpos = q }, bbody) in
                     let sn = sname i in
                     let kxs = key_vars q in
                     let shadow_decls =
                       DRel (RView, sn, key_tys, q)
                       :: List.init i (fun j ->
                              let bj = bname (j + 1) in
                              DRule
                                ( false,
                                  { hname = sn; hargs = kxs; hagg = None; hpos = q },
                                  [ LExpr { e = ECall (bj, kxs); pos = q } ] ))
                     in
                     [ view_decl; kd; view_rule ] @ shadow_decls
                 in
                 let out_body =
                   body
                   @ (if i < n then [ LExpr { e = ECall (bn, kargs); pos = q } ] else [])
                   @ (if i = 1 then [] else [ LNot (sname (i - 1), kargs, q) ])
                 in
                 let out_rule =
                   match kind with
                   | `Now -> DRule (false, h, out_body)
                   | `Next -> DRule (true, h, out_body)
                   | `Upd k -> DUpdate (k, h, out_body)
                 in
                 helper_decls @ [ out_rule ])
               branches)
        in
        branch_decls
      end
    in
    List.concat_map
      (function
        | DFirst (opt_r, bs, p) -> expand_one opt_r bs p
        | d -> [ d ])
      decls

let last_kept : (string * string list) list ref = ref []

(* [own R(...) by O(...).] of the last program desugared, by position: O, and
   the positions of R's columns that hold O's key (for the fix a failed proof
   suggests) *)
let last_owned : ((int * int) * (string * int list)) list ref = ref []

(* Ownership metadata of the last program desugared: (child_rel, child_fk_cols, owner_rel, owner_key_cols) *)
let last_own_meta : (string * string list * string * string list) list ref = ref []

(* Pending compile-time owner-establishment checks for add/upsert rules on owned
   relations whose body did not explicitly name O#next(...). Checked after
   inter-view relational inference so view chains (e.g. dlg -> here -> win) work. *)
let last_own_checks : (string * string * expr list * head * literal list * string * pos) list ref = ref []

(* State is kept by default: any state relation not marked [keep R.] or
   [rebuild R.] and not written with manual [next R] rules automatically keeps
   its untouched facts across ticks (consistent with stored-only / b7357e8). *)
let default_keeps (decls : decl list) : decl list =
  let said = Hashtbl.create 16 and updated = Hashtbl.create 16 in
  List.iter
    (function
      | DKeep (r, _) | DRebuild (r, _) -> Hashtbl.replace said r ()
      | DUpdate (_, h, _) -> Hashtbl.replace updated h.hname ()
      | DClear (r, _, _, _) | DTtl (r, _, _, _, _) -> Hashtbl.replace updated r ()
      | _ -> ())
    decls;
  List.iter
    (function
      | DRule (true, h, _) when not (Hashtbl.mem updated h.hname) -> Hashtbl.replace said h.hname ()
      | _ -> ())
    decls;
  List.concat_map
    (function
      | DRel (RState, r, _, p) as d when not (Hashtbl.mem said r) ->
          Hashtbl.replace said r ();
          [ d; DKeep (r, p) ]
      | d -> [ d ])
    decls

let desugar_updates (decls : decl list) : decl list =
  last_kept := [];
  last_owned := [];
  last_own_meta := [];
  last_own_checks := [];
  (* First expand declarative state lifetimes ([clear R on fact.], [ttl R ms by col.])
     into ordinary [delete] rules so they integrate cleanly with keep, prefer, key and #op. *)
  let clears = List.filter_map (function DClear (r, trig, t, p) -> Some (r, trig, t, p) | _ -> None) decls in
  let ttls = List.filter_map (function DTtl (r, ms, col, clk, p) -> Some (r, ms, col, clk, p) | _ -> None) decls in
  let cols_of_any r =
    List.find_map (function DRel (_, n, cols, _) when n = r -> Some cols | _ -> None) decls
  in
  let state_cols_of r =
    List.find_map (function DRel (RState, n, cols, _) when n = r -> Some cols | _ -> None) decls
  in
  let key_of_raw r p =
    match List.find_map (function DKey (n, ks, _) | DChecked (DKey (n, ks, _), _) when n = r -> Some ks | _ -> None) decls with
    | Some ks -> ks
    | None -> error p "clear and ttl need a key of %s: declare one (key %s(...).)" r r
  in
  let lifetime_deletes =
    List.map
      (fun (r, trig, _, p) ->
        let cols =
          match state_cols_of r with
          | Some cs -> cs
          | None -> error p "clear %s: %s is not a state relation" r r
        in
        let ks = key_of_raw r p in
        let pat =
          List.map
            (fun (c, _) -> if List.mem c ks then { e = EVar ("%cl_" ^ c); pos = p } else { e = EWild; pos = p })
            cols
        in
        DUpdate
          ( "delete",
            { hname = r; hargs = pat; hagg = None; hpos = p },
            [ LExpr trig; LExpr { e = ECall (r, pat); pos = p } ] ))
      clears
    @ List.map
        (fun (r, ms, col, clk_opt, p) ->
          let cols =
            match state_cols_of r with
            | Some cs -> cs
            | None -> error p "ttl %s: %s is not a state relation" r r
          in
          if Z.leq ms Z.zero then error p "ttl %s: timeout must be positive (got %s)" r (Z.to_string ms);
          (match List.assoc_opt col cols with
           | Some TyInt -> ()
           | Some t -> error p "ttl %s by %s: %s must be an int timestamp column (it is %s)" r col col (show_sty t)
           | None -> error p "ttl %s by %s: %s has no column %s" r col r col);
          let ks = key_of_raw r p in
          let clk_name, clk_cols =
            match clk_opt with
            | Some cn -> (
                match cols_of_any cn with
                | Some cs -> (cn, cs)
                | None -> error p "ttl %s on %s: there is no relation %s" r cn cn)
            | None -> (
                match cols_of_any "clock" with
                | Some cs -> ("clock", cs)
                | None -> (
                    match cols_of_any "now" with
                    | Some cs -> ("now", cs)
                    | None ->
                        error p
                          "ttl %s needs a clock(ms), clock(rid, ms), or now(rid, ms) relation (or specify `ttl %s by %s on <clock_rel>.`)"
                          r (Z.to_string ms) col))
          in
          let clk_args =
            match clk_cols with
            | [ (_, TyInt) ] -> [ { e = EVar "%ttl_now"; pos = p } ]
            | [ (_, _); (_, TyInt) ] -> [ { e = EWild; pos = p }; { e = EVar "%ttl_now"; pos = p } ]
            | _ ->
                error p "ttl %s on %s: %s must have 1 int column (ms) or 2 columns ending in int (rid, ms)"
                  r clk_name clk_name
          in
          let head_pat =
            List.map
              (fun (c, _) -> if List.mem c ks then { e = EVar ("%tl_" ^ c); pos = p } else { e = EWild; pos = p })
              cols
          in
          let ts_var = if List.mem col ks then "%tl_" ^ col else "%ttl_ts" in
          let body_pat =
            List.map
              (fun (c, _) ->
                if List.mem c ks then { e = EVar ("%tl_" ^ c); pos = p }
                else if c = col then { e = EVar ts_var; pos = p }
                else { e = EWild; pos = p })
              cols
          in
          let cmp =
            { e = EBin (">", { e = EBin ("-", { e = EVar "%ttl_now"; pos = p }, { e = EVar ts_var; pos = p }); pos = p }, { e = EInt ms; pos = p });
              pos = p }
          in
          DUpdate
            ( "delete",
              { hname = r; hargs = head_pat; hagg = None; hpos = p },
              [ LExpr { e = ECall (r, body_pat); pos = p };
                LExpr { e = ECall (clk_name, clk_args); pos = p };
                LExpr cmp ] ))
        ttls
  in
  let decls = List.filter (function DClear _ | DTtl _ -> false | _ -> true) decls @ lifetime_deletes in
  let uses = List.filter_map (function DUpdate (k, h, _) -> Some (k, h.hname) | _ -> None) decls in
  let kept = List.filter_map (function DKeep (r, p) -> Some (r, p) | _ -> None) decls in
  let rebuilt = List.filter_map (function DRebuild (r, p) -> Some (r, p) | _ -> None) decls in
  let prefers = List.filter_map (function DPrefer (k, r, p) -> Some (r, (k, p)) | _ -> None) decls in
  let owns = List.filter_map (function DOwn (r, cs, o, ocs, t, p) -> Some (r, cs, o, ocs, t, p) | _ -> None) decls in
  if uses = [] && kept = [] && rebuilt = [] && prefers = [] && owns = [] then decls
  else
    let cols_of r = List.find_map (function DRel (RState, n, cols, _) when n = r -> Some cols | _ -> None) decls in
    let key_of r p =
      match List.find_map (function DKey (n, ks, _) | DChecked (DKey (n, ks, _), _) when n = r -> Some ks | _ -> None) decls with
      | Some ks -> ks
      | None -> error p "update, upsert, delete, add and keep need a key of %s: declare one (key %s(...).)" r r
    in
    let cols_or p r = match cols_of r with Some c -> c | None -> error p "%s is not a state relation" r in
    let key_args p r (args : expr list) =
      let cols = cols_or p r in
      if List.length args <> List.length cols then error p "%s has %d columns" r (List.length cols);
      let ks = key_of r p in
      List.map
        (fun k ->
          let rec find i = function
            | [] -> error p "%s has no column %s" r k
            | (c, _) :: rest -> if c = k then List.nth args i else find (i + 1) rest
          in
          find 0 cols)
        ks
    in
    let key_tys p r = let cols = cols_or p r in List.map (fun k -> (k, List.assoc k cols)) (key_of r p) in
    let has kind r = List.mem (kind, r) uses in
    let updates r = has "update" r || has "upsert" r in
    let wild p = { e = EWild; pos = p } in
    (* R(K args, _ ...): the key has a fact *)
    let key_atom p r (args : expr list) =
      let ks = key_of r p in
      let cols = cols_or p r in
      List.map2 (fun (c, _) a -> if List.mem c ks then a else wild p) cols args
    in
    (* the names the program's rules read *)
    let read = Hashtbl.create 16 in
    let rec read_expr (x : expr) =
      match x.e with
      | ECall (n, args) -> Hashtbl.replace read n (); List.iter read_expr args
      | _ -> ()
    in
    List.iter
      (function
        | DRule (_, _, lits) | DUpdate (_, _, lits) ->
            List.iter (function LExpr x -> read_expr x | LNot (n, _, _) -> Hashtbl.replace read n () | _ -> ()) lits
        | _ -> ())
      decls;
    let reads n = Hashtbl.mem read n in
    let rels = List.sort_uniq compare (List.map snd uses @ List.map fst kept @ List.map fst rebuilt @ List.map fst prefers) in
    (* each relation written this way says what happens to untouched facts, once *)
    List.iter
      (fun r ->
        let pos = match List.assoc_opt r kept with Some p -> Some p | None -> List.assoc_opt r rebuilt in
        let p = match pos with Some p -> p | None -> { line = 1; col = 1 } in
        ignore (cols_or p r);
        (match (List.filter (fun (r', _) -> r' = r) kept, List.filter (fun (r', _) -> r' = r) rebuilt) with
         | [ _ ], [] | [], [ _ ] | [], [] -> ()
         | _ -> error p "%s says what happens to its untouched facts more than once (keep or rebuild, once)" r);
        (* no next rules of its own beside these, except a migration's *)
        List.iter
          (function
            | DRule (true, h, lits) when h.hname = r ->
                let migration =
                  List.exists
                    (function
                      | LExpr { e = ECall (n, _); _ } ->
                          List.exists (function DStored (n', t, _) -> n' = n && t = r | _ -> false) decls
                      | _ -> false)
                    lits
                in
                if not migration then
                  error h.hpos
                    "%s is written with update, upsert, delete and add, so it cannot also have `next %s` rules: use those (or drop them for next rules only)"
                    r r
            | _ -> ())
          decls;
        match List.assoc_opt r prefers with
        | Some (kind, p) when not (updates r && has "delete" r) ->
            warn p "prefer %s %s has no effect because %s does not have both an update (or upsert) and a delete" kind r r
        | _ -> ())
      rels;
    let prefer r =
      if updates r && has "delete" r then Option.map fst (List.assoc_opt r prefers)
      else None
    in
    (* [own R(cs) by O(ks).]: R's columns cs name a key of O, column by column *)
    let has_key r = List.exists (function DKey (n, _, _) | DChecked (DKey (n, _, _), _) -> n = r | _ -> false) decls in
    List.iter
      (fun (r, cs, o, ocs, _, p) ->
        let rc = match cols_of r with Some c -> c | None -> error p "own %s: %s is not a state relation (only state is owned)" r r in
        let oc =
          match cols_of o with
          | Some c -> c
          | None ->
              if List.exists (function DRel (_, n, _, _) -> n = o | _ -> false) decls then
                error p "own %s by %s: the owner must be a state relation, and %s is not" r o o
              else error p "own %s by %s: there is no relation %s" r o o
        in
        if r = o then error p "%s cannot own itself" r;
        if not (has_key o) then error p "own %s by %s: the owner needs a key (key %s(...).), and own names it" r o o;
        let oks = key_of o p in
        if cs = [] || List.length cs <> List.length ocs then
          error p "own %s(...) by %s(...): name as many columns of %s as of %s's key, at least one" r o r o;
        if List.sort compare ocs <> List.sort compare oks || List.length (List.sort_uniq compare ocs) <> List.length ocs then
          error p "own %s by %s(%s): the owner's columns must be its key, %s(%s)" r o (String.concat ", " ocs) o (String.concat ", " oks);
        if List.length (List.sort_uniq compare cs) <> List.length cs then error p "own %s(%s): a column is named twice" r (String.concat ", " cs);
        List.iter2
          (fun c k ->
            let t = match List.assoc_opt c rc with Some t -> t | None -> error p "own %s: %s has no column %s" r r c in
            let t' = List.assoc k oc in
            if t <> t' then
              error p "own %s(%s) by %s(%s): %s is a %s but %s.%s is a %s" r c o k c (show_sty t) o k (show_sty t'))
          cs ocs;
        if not (List.mem_assoc r kept || List.mem_assoc r rebuilt) then
          error p
            "own %s: %s must be written with add, update, upsert and delete (and keep %s. or rebuild %s.), so its facts can go with their owner's"
            r r r r)
      owns;
    (* the owners of R, each as (owner_rel, R's columns holding O's key in O's key order, decl_text, decl_pos) *)
    let owners_full r =
      List.filter_map
        (fun (r', cs, o, ocs, text, p) ->
          if r' <> r then None
          else Some (o, List.map (fun k -> List.assoc k (List.combine ocs cs)) (key_of o p), text, p))
        owns
    in
    let owners r = List.map (fun (o, cs, _, _) -> (o, cs)) (owners_full r) in
    last_own_meta :=
      List.map
        (fun (r, cs, o, ocs, _, p) ->
          let fk = List.map (fun k -> List.assoc k (List.combine ocs cs)) (key_of o p) in
          (r, fk, o, key_of o p))
        owns;
    (* O#next(K): O's key K has a fact in the next state (the bodies of O's next rules) *)
    let owner_lits p r (args : expr list) =
      let cols = cols_or p r in
      List.map
        (fun (o, cs) ->
          LExpr
            { e = ECall (o ^ "#next", List.map (fun c -> List.assoc c (List.combine (List.map fst cols) args)) cs); pos = p })
        (owners r)
    in
    let has_owner_next body o =
      List.exists
        (function LExpr { e = ECall (n, _); _ } when n = o ^ "#next" -> true | _ -> false)
        body
    in
    (* For add/upsert of an owned relation R: when the rule does not explicitly
       name O#next(...), imply O#next(fk) so owner deletion wins on the same tick,
       and record a compile-time obligation verifying that the rule still establishes
       owner O exists or is created in this tick (catching bogus foreign keys). *)
    let auto_own_lits p r h body =
      let cols = cols_or p r in
      let col_names = List.map fst cols in
      List.filter_map
        (fun (o, cs, text, op) ->
          if has_owner_next body o then None
          else
            let fk_exprs = List.map (fun c -> List.assoc c (List.combine col_names h.hargs)) cs in
            last_own_checks := (r, o, fk_exprs, h, body, text, op) :: !last_own_checks;
            Some (LExpr { e = ECall (o ^ "#next", fk_exprs); pos = p }))
        (owners_full r)
    in
    let pos_of r = match List.assoc_opt r kept with Some p -> p | None -> { line = 1; col = 1 } in
    let extra =
      (* the views that say which keys are updated, deleted, missing or taken *)
      List.concat_map
        (fun r ->
          let p = pos_of r in
          (if updates r then [ DRel (RView, r ^ "#updated", key_tys p r, p) ] else [])
          @ (if has "delete" r then [ DRel (RView, r ^ "#deleted", key_tys p r, p) ] else [])
          @ (if reads (r ^ "#missing") && (has "update" r || has "delete" r) then [ DRel (RView, r ^ "#missing", key_tys p r, p) ] else [])
          @ (if reads (r ^ "#exists") && has "add" r then [ DRel (RView, r ^ "#exists", key_tys p r, p) ] else [])
          @
          (* an update and a delete of one key: proved not to meet, as a key *)
          if updates r && has "delete" r && prefer r = None then
            [ DRel (RView, r ^ "#op", key_tys p r @ [ ("op", TyInt) ], p); DKey (r ^ "#op", key_of r p, p) ]
          else [])
        rels
    in
    let not_lit p n ks = LNot (n, ks, p) in
    let pos_lit p n args = LExpr { e = ECall (n, args); pos = p } in
    let op_rule p r ks body o =
      DRule (false, { hname = r ^ "#op"; hargs = ks @ [ { e = EInt (Z.of_int o); pos = p } ]; hagg = None; hpos = p }, body)
    in
    let conflict r = updates r && has "delete" r && prefer r = None in
    let expand = function
      | DUpdate ((("update" | "upsert") as kind), h, body) ->
          let p = h.hpos in
          let r = h.hname in
          let ks = key_args p r h.hargs in
          (* an update or upsert of an owned fact applies only while its owner stays: owner deletion wins *)
          let body =
            if kind = "update" then body @ owner_lits p r h.hargs
            else body @ auto_own_lits p r h body
          in
          let body =
            (if kind = "update" then body @ [ pos_lit p r (key_atom p r h.hargs) ] else body)
            @ if prefer r = Some "delete" then [ not_lit p (r ^ "#deleted") ks ] else []
          in
          [ DRule (true, h, body @ [ pos_lit p (r ^ "#updated") ks ]);
            DRule (false, { h with hname = r ^ "#updated"; hargs = ks; hagg = None }, body) ]
          @ (if kind = "update" && reads (r ^ "#missing") then
               [ DRule
                   ( false,
                     { h with hname = r ^ "#missing"; hargs = ks; hagg = None },
                     List.filter (function LExpr { e = ECall (n, _); _ } when n = r -> false | _ -> true) body
                     @ [ LNot (r, key_atom p r h.hargs, p) ] ) ]
             else [])
          @ if conflict r then [ op_rule p r ks body 1 ] else []
      | DUpdate ("delete", h, body) ->
          let p = h.hpos in
          let r = h.hname in
          let ks = key_args p r h.hargs in
          let body' = body @ if prefer r = Some "update" then [ not_lit p (r ^ "#updated") ks ] else [] in
          [ DRule (false, { h with hname = r ^ "#deleted"; hargs = ks; hagg = None }, body') ]
          @ (if reads (r ^ "#missing") then
               [ DRule (false, { h with hname = r ^ "#missing"; hargs = ks; hagg = None }, body @ [ LNot (r, key_atom p r h.hargs, p) ]) ]
             else [])
          @ if conflict r then [ op_rule p r ks body 2 ] else []
      | DUpdate (_, h, body) ->
          (* add: only for a key no fact has; if owned, owner deletion wins in the same tick *)
          let p = h.hpos in
          let r = h.hname in
          let ks = key_args p r h.hargs in
          let body = body @ auto_own_lits p r h body in
          [ DRule
              ( true,
                h,
                body @ [ LNot (r, key_atom p r h.hargs, p) ]
                @ if updates r then [ not_lit p (r ^ "#updated") ks ] else [] ) ]
          @
          if reads (r ^ "#exists") then
            [ DRule (false, { h with hname = r ^ "#exists"; hargs = ks; hagg = None }, body @ [ pos_lit p r (key_atom p r h.hargs) ]) ]
          else []
      | DKeep (r, p) ->
          let cols = cols_or p r in
          let xs = List.map (fun (c, _) -> { e = EVar ("%k" ^ c); pos = p }) cols in
          (* the key is named only by the updates and deletes kept facts must miss *)
          let keys = if updates r || has "delete" r then key_args p r xs else [] in
          let head = { hname = r; hargs = xs; hagg = None; hpos = p } in
          (* while a migration's input of R's old facts has any, the old facts make R *)
          let migrations =
            List.filter_map
              (function
                | DStored (n, t, _) when t = r ->
                    let ncols =
                      List.find_map (function DRel (RInput, n', c, _) when n' = n -> Some (List.length c) | _ -> None) decls
                    in
                    Option.map (fun k -> LNot (n, List.init k (fun _ -> wild p), p)) ncols
                | _ -> None)
              decls
          in
          let negs =
            (if updates r then [ not_lit p (r ^ "#updated") keys ] else [])
            @ (if has "delete" r then [ not_lit p (r ^ "#deleted") keys ] else [])
            @ migrations
          in
          (* an owned fact is carried over only while its owner is: it goes with it *)
          if owners r = [] then begin
            last_kept := (r, List.map (function LNot (n, _, _) -> n | _ -> "") negs) :: !last_kept;
            [ DRule (true, head, pos_lit p r xs :: negs) ]
          end
          else [ DRule (true, head, (pos_lit p r xs :: negs) @ owner_lits p r xs) ]
      | DRebuild _ | DPrefer _ | DOwn _ -> []
      | d -> [ d ]
    in
    let expanded = List.concat_map expand decls @ extra in
    if owns = [] then expanded
    else
      (* O#next: one rule for each of O's next rules, with its body, that names the key it makes *)
      let owner_rels = List.sort_uniq compare (List.map (fun (_, _, o, _, _, _) -> o) owns) in
      let next_views =
        List.concat_map
          (fun o ->
            let p = List.find_map (fun (_, _, o', _, _, p) -> if o' = o then Some p else None) owns |> Option.get in
            DRel (RView, o ^ "#next", key_tys p o, p)
            :: List.filter_map
                 (function
                   | DRule (true, h, body) when h.hname = o ->
                       if h.hagg <> None then
                         error h.hpos "%s is an owner (own ... by %s), so its next rules cannot aggregate" o o;
                       Some (DRule (false, { h with hname = o ^ "#next"; hargs = key_args h.hpos o h.hargs }, body))
                   | _ -> None)
                 expanded)
          owner_rels
      in
      (* what is proved: every new fact of R has its owner in the new state *)
      let cases = List.concat_map (function DEnum (_, cs, _) -> cs | DUnion (_, cs, _) -> List.map fst cs | _ -> []) decls in
      let props =
        List.map
          (fun (r, cs, o, ocs, text, p) ->
            let vn c = if List.mem c cases then c ^ "_" else c in
            let v c = { e = EVar (vn c); pos = p } in
            let ks = List.map (fun k -> List.assoc k (List.combine ocs cs)) (key_of o p) in
            let names = List.map fst (cols_or p r) in
            let index c = let rec go i = function [] -> 0 | x :: rest -> if x = c then i else go (i + 1) rest in go 0 names in
            last_owned := ((p.line, p.col), (o, List.map index ks)) :: !last_owned;
            DProp
              { pnext = true;
                prel = r;
                pargs = List.map (fun (c, _) -> v c) (cols_or p r);
                prhs = { e = ECall (o ^ "#next", List.map v ks); pos = p };
                ppos = p;
                ptext =
                  Printf.sprintf "%s  [every new %s fact has its %s after the tick: always next %s(%s) => %s#next(%s)]" text r o r
                    (String.concat ", " (List.map (fun (c, _) -> vn c) (cols_or p r))) o
                    (String.concat ", " (List.map vn ks)) })
          owns
      in
      (* the initial facts: an owned one needs its owner's *)
      let inits r = List.filter_map (function DInit (n, es, p) when n = r -> Some (es, p) | _ -> None) decls in
      let rec same (a : expr) (b : expr) =
        match (a.e, b.e) with
        | EInt x, EInt y -> Z.equal x y
        | EStr x, EStr y -> x = y
        | EBool x, EBool y -> x = y
        | EUnit, EUnit -> true
        | EVar x, EVar y -> x = y
        | EUn ("-", x), EUn ("-", y) -> same x y
        | _ -> false
      in
      List.iter
        (fun (r, cs, o, ocs, _, _) ->
          let rcols = List.map fst (cols_or { line = 1; col = 1 } r) and ocols = List.map fst (cols_or { line = 1; col = 1 } o) in
          List.iter
            (fun (es, p) ->
              if List.length es = List.length rcols then
                let arg names args c = List.assoc c (List.combine names args) in
                if
                  not
                    (List.exists
                       (fun (oes, _) ->
                         List.length oes = List.length ocols
                         && List.for_all2 (fun c k -> same (arg rcols es c) (arg ocols oes k)) cs ocs)
                       (inits o))
                then error p "this initial %s fact has no initial %s fact to own it (own %s by %s)" r o r o)
            (inits r))
        owns;
      expanded @ next_views @ props

(* Divisions whose divisor may be 0. In ol x / 0 is 0 and x % 0 is x (so
   every division has a value, as in Lean), which can quietly make a
   number the program did not mean. Each division is proved to have a
   nonzero divisor where it can be: a constant, or on every path to it (the
   ifs, lets and match cases around it, with the function calls inlined) by
   the verified prover, from the rule's body, as the property [v != 0] of a
   rule [%div(d where the path leads to it, 1 elsewhere) :- body] made up for
   the purpose. The others are
   reported (and --strict rejects them); safe_div(x, d) and safe_mod(x, d)
   say what 0 gives (none). *)
let div_warnings cdecls (props : C.props) (rules : (C.rule * pos) list) : string list =
  let one = C.EConst (C.VInt (Zint.z_of_int 1), C.TInt) in
  let zero = C.EConst (C.VInt (Zint.z_of_int 0), C.TInt) in
  let decls' = cdecls @ [ { C.rname = "%div"; rcols = [ C.TInt ]; rrole = C.Derived } ] in
  let goal = { C.pvars0 = [ "v" ]; pbody = C.PfGuard (C.EUn (C.ONot, C.EBin (C.OEq, C.EVar "v", zero))) } in
  (* [e] as a variable under projections: the variable, and the path (false: .0) *)
  let rec chain (e : C.expr) =
    match e with
    | C.EVar v -> Some (v, [])
    | C.EFst a -> Option.map (fun (v, p) -> (v, p @ [ false ])) (chain a)
    | C.ESnd a -> Option.map (fun (v, p) -> (v, p @ [ true ])) (chain a)
    | _ -> None
  in
  let rec ty_path (t : C.ty) path =
    match (path, t) with
    | [], t -> Some t
    | false :: p, C.TProd (a, _) -> ty_path a p
    | true :: p, C.TProd (_, b) -> ty_path b p
    | _ -> None
  in
  let part_name v path = "%" ^ v ^ "." ^ String.concat "" (List.map (fun b -> if b then "1" else "0") path) in
  (* what the checker reads: arithmetic, comparisons, ifs and lets, over
     variables and the parts of the values [bs] stands for *)
  let rec simple bs (e : C.expr) =
    match e with
    | C.EVar _ | C.EConst _ -> true
    | C.EUn (_, a) -> simple bs a
    | C.EBin (_, a, b) -> simple bs a && simple bs b
    | C.EIf (c, a, b) -> simple bs c && simple bs a && simple bs b
    | C.ELet (_, a, b) -> simple bs a && simple bs b
    | C.EFst _ | C.ESnd _ -> ( match chain e with Some (v, _ :: _) -> List.mem_assoc v bs | _ -> false)
    | _ -> false
  in
  List.concat_map
    (fun ((r : C.rule), (p : pos)) ->
      (* Each division's obligation: the divisor where the path to it leads
         (1 elsewhere), and the names [bs] that can be any value: a fold's
         element and accumulator, a let or a case the checker cannot read.
         Leaving out what the checker cannot read only weakens what is
         assumed. ([None]: the walk lost a type, or a name is bound twice.) *)
      let obs = ref [] in
      let renames = ref 0 in
      (* [x] as [y] in [e], up to where [e] binds [x] again *)
      let rec rename x y (e : C.expr) : C.expr =
        let r = rename x y in
        match e with
        | C.EVar v -> if v = x then C.EVar y else e
        | C.ELet (v, a, b) -> C.ELet (v, r a, if v = x then b else r b)
        | C.ECase (a, v1, l, v2, rr) -> C.ECase (r a, v1, (if v1 = x then l else r l), v2, if v2 = x then rr else r rr)
        | C.EFold (l, i, v1, v2, b) -> C.EFold (r l, r i, v1, v2, if v1 = x || v2 = x then b else r b)
        | C.EUn (o, a) -> C.EUn (o, r a)
        | C.EBin (o, a, b) -> C.EBin (o, r a, r b)
        | C.EPair (a, b) -> C.EPair (r a, r b)
        | C.EFst a -> C.EFst (r a)
        | C.ESnd a -> C.ESnd (r a)
        | C.EInl (t, a) -> C.EInl (t, r a)
        | C.EInr (t, a) -> C.EInr (t, r a)
        | C.EIf (c, a, b) -> C.EIf (r c, r a, r b)
        | C.ECons (a, b) -> C.ECons (r a, r b)
        | C.EConst _ | C.ENil _ -> e
      in
      let rec walk st (e : C.expr) =
        let ty a = Option.bind st (fun (_, ctx, _) -> C.typeof ctx a) in
        let fresh_in x = match st with Some (_, ctx, bs) -> not (List.mem_assoc x ctx || List.mem_assoc x bs) | None -> false in
        (* a name not bound yet on this path for [x], and [b] with it *)
        let unique x b =
          if fresh_in x then (x, b)
          else (incr renames; let y = Printf.sprintf "%%r%d" !renames in (y, rename x y b))
        in
        let free x t = match (st, t) with Some (w, ctx, bs), Some t -> Some (w, (x, t) :: ctx, bs @ [ (x, t) ]) | _ -> None in
        match e with
        | C.EBin (((C.ODiv | C.OMod) as o), a, d) ->
            (match d with
             | C.EConst (C.VInt z, _) when not (Z.equal z Z.zero) -> ()
             | _ -> obs := (o, Option.map (fun (w, _, bs) -> (w d, bs)) st) :: !obs);
            walk st a; walk st d
        | C.EIf (cnd, a, b) ->
            walk st cnd;
            let side f = Option.map (fun (w, ctx, bs) -> ((if simple bs cnd then f w else w), ctx, bs)) st in
            walk (side (fun w x -> w (C.EIf (cnd, x, one)))) a;
            walk (side (fun w x -> w (C.EIf (cnd, one, x)))) b
        | C.ELet (x, a, b) ->
            walk st a;
            let x, b = unique x b in
            let st' =
              match st with
              | Some (w, ctx, bs) -> (
                  match C.typeof ctx a with
                  | Some t when simple bs a -> Some ((fun z -> w (C.ELet (x, a, z))), (x, t) :: ctx, bs)
                  | t -> free x t)
              | None -> None
            in
            walk st' b
        | C.ECase (a, x, l, y, rr) -> (
            walk st a;
            match ty a with
            | Some (C.TSum (tl, tr)) ->
                let x, l = unique x l in
                walk (free x (Some tl)) l;
                let y, rr = unique y rr in
                walk (free y (Some tr)) rr
            | _ -> walk None l; walk None rr)
        | C.EFold (l, i, x, acc, b) -> (
            walk st l;
            walk st i;
            match (ty l, ty i) with
            | Some (C.TList te), Some ta when x <> acc -> (
                let x, b = unique x b in
                match free x (Some te) with
                | Some (w, ctx, bs) ->
                    let acc, b =
                      if List.mem_assoc acc ctx || List.mem_assoc acc bs then (
                        incr renames;
                        let y = Printf.sprintf "%%r%d" !renames in
                        (y, rename acc y b))
                      else (acc, b)
                    in
                    walk (Some (w, (acc, ta) :: ctx, bs @ [ (acc, ta) ])) b
                | None -> walk None b)
            | _ -> walk None b)
        | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> walk st a
        | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) -> walk st a; walk st b
        | C.EVar _ | C.EConst _ | C.ENil _ -> ()
      in
      let top = Option.map (fun ctx -> ((fun x -> x), ctx, [])) (C.check_body cdecls [] r.C.body) in
      List.iter (function C.LBind (_, e) | C.LGuard e | C.LIn (_, e) -> walk top e | _ -> ()) r.C.body;
      List.iter (walk top) r.C.head_args;
      Option.iter (walk top) r.C.ragg;
      let proved = function
        | None -> false
        | Some (g, bs) ->
            (* the parts of the names in [bs], as names of their own *)
            let parts = ref [] in
            let rec sub (e : C.expr) : C.expr =
              match chain e with
              | Some (v, (_ :: _ as path)) when List.mem_assoc v bs -> (
                  match ty_path (List.assoc v bs) path with
                  | Some t ->
                      let n = part_name v path in
                      if not (List.mem_assoc n !parts) then parts := !parts @ [ (n, t) ];
                      C.EVar n
                  | None -> e)
              | _ -> (
                  match e with
                  | C.EUn (o, a) -> C.EUn (o, sub a)
                  | C.EBin (o, a, b) -> C.EBin (o, sub a, sub b)
                  | C.EIf (c, a, b) -> C.EIf (sub c, sub a, sub b)
                  | C.ELet (x, a, b) -> C.ELet (x, sub a, sub b)
                  | e -> e)
            in
            let g = sub g in
            let binders = bs @ !parts in
            let decls'', body =
              if binders = [] then (decls', r.C.body)
              else
                ( decls' @ [ { C.rname = "%any"; rcols = List.map snd binders; rrole = C.Input } ],
                  r.C.body @ [ C.LPos ("%any", List.map (fun (x, _) -> C.PVar x) binders) ] )
            in
            let r' = { C.head = "%div"; head_args = [ g ]; rwhen = C.Now; ragg = None; body } in
            let ok =
              match C.check_body decls'' [] body with
              | Some ctx -> C.prove_prop decls'' props r' ctx goal = None
              | None -> false
            in
            if (not ok) && Sys.getenv_opt "OL_DIV_DEBUG" <> None then prerr_endline ("div: not proved: " ^ Coreshow.expr g);
            ok
      in
      List.filter_map
        (fun (o, g) ->
          if proved g then None
          else
            Some
              (Printf.sprintf "line %s: a %s whose divisor may be 0 (x / 0 is 0 and x %% 0 is x in ol): add a condition that it is not, or write %s, which is none for 0"
                 (show_line p) (if o = C.ODiv then "division" else "remainder") (if o = C.ODiv then "safe_div(x, d)" else "safe_mod(x, d)")))
        (List.rev !obs))
    rules

(* Static Wasm 62-bit integer overflow checking (matching WasmBridge.in_range_62:
   [-2^62, 2^62 - 1]). Enabled by --check-overflow or --sandbox (where --int-max
   supplies input/state integer bounds). *)
let check_overflow = ref false
let int_max_bound : Z.t option ref = ref None
let int62_min = Z.of_string "-4611686018427387904"
let int62_max = Z.of_string "4611686018427387903"

let overflow_warnings cdecls (props : C.props) (rules : (C.rule * pos) list) : string list =
  let lo_e = C.EConst (C.VInt int62_min, C.TInt) in
  let hi_e = C.EConst (C.VInt int62_max, C.TInt) in
  let zero = C.EConst (C.VInt Z.zero, C.TInt) in
  (* Under --sandbox with --int-max N, every input and state integer column
     is enforced within [-N, N] at the host boundary. *)
  let bound_props =
    match !int_max_bound with
    | None -> []
    | Some imax ->
        let b_lo = C.EConst (C.VInt (Z.neg imax), C.TInt) in
        let b_hi = C.EConst (C.VInt imax, C.TInt) in
        List.concat_map
          (fun (rd : C.reldecl) ->
            match rd.C.rrole with
            | C.Input | C.State ->
                let xs = List.mapi (fun i _ -> Printf.sprintf "%%im%d" i) rd.C.rcols in
                let guards =
                  List.filter_map Fun.id
                    (List.mapi
                       (fun i t ->
                         if t = C.TInt then
                           let v = C.EVar (List.nth xs i) in
                           Some (C.EBin (C.OAnd, C.EBin (C.OLe, b_lo, v), C.EBin (C.OLe, v, b_hi)))
                         else None)
                       rd.C.rcols)
                in
                (match guards with
                 | [] -> []
                 | g :: gs ->
                     let body = List.fold_left (fun a b -> C.EBin (C.OAnd, a, b)) g gs in
                     [ (rd.C.rname, { C.pvars0 = xs; pbody = C.PfGuard body }) ])
            | _ -> [])
          cdecls
  in
  let props' = props @ bound_props in
  let decls' = cdecls @ [ { C.rname = "%ovf"; rcols = [ C.TInt ]; rrole = C.Derived } ] in
  let goal =
    { C.pvars0 = [ "%x" ];
      pbody = C.PfGuard (C.EBin (C.OAnd, C.EBin (C.OLe, lo_e, C.EVar "%x"), C.EBin (C.OLe, C.EVar "%x", hi_e))) }
  in
  let is_const = function C.EConst (C.VInt _, _) -> true | _ -> false in
  let rec simple bs (e : C.expr) =
    match e with
    | C.EVar _ | C.EConst _ -> true
    | C.EUn (_, a) -> simple bs a
    | C.EBin (_, a, b) -> simple bs a && simple bs b
    | C.EIf (c, a, b) -> simple bs c && simple bs a && simple bs b
    | C.ELet (_, a, b) -> simple bs a && simple bs b
    | _ -> false
  in
  List.concat_map
    (fun ((r : C.rule), (p : pos)) ->
      let obs = ref [] in
      let rec walk st (e : C.expr) =
        match e with
        (* checked_add, _sub, _mul and _neg stay in range themselves; their arguments need not *)
        | C.ELet ("%chk_a", a, C.ELet ("%chk_b", b, _)) -> walk st a; walk st b
        | C.ELet ("%chk_a", a, _) -> walk st a
        (* fits_int's own sums are of 0 or 1 and small constants; the text it is about is looked at beside it *)
        | C.ELet ("%neg", _, _) -> ()
        | C.EBin (((C.OAdd | C.OSub | C.OMul) as o), a, b) ->
            if not (is_const a && is_const b) then
              obs := (o, Option.map (fun (w, _, bs) -> (w e, bs)) st) :: !obs;
            walk st a; walk st b
        | C.EUn (C.ONeg, a) ->
            if not (is_const a) then
              obs := (C.OSub, Option.map (fun (w, _, bs) -> (w e, bs)) st) :: !obs;
            walk st a
        | C.EIf (cnd, a, b) ->
            walk st cnd;
            let side f = Option.map (fun (w, ctx, bs) -> ((if simple bs cnd then f w else w), ctx, bs)) st in
            walk (side (fun w x -> w (C.EIf (cnd, x, zero)))) a;
            walk (side (fun w x -> w (C.EIf (cnd, zero, x)))) b
        | C.ELet (x, a, b) ->
            walk st a;
            let st' =
              match st with
              | Some (w, ctx, bs) when not (List.mem_assoc x ctx || List.mem_assoc x bs) -> (
                  match C.typeof ctx a with
                  | Some t when simple bs a -> Some ((fun z -> w (C.ELet (x, a, z))), (x, t) :: ctx, bs)
                  | Some t -> Some (w, (x, t) :: ctx, bs @ [ (x, t) ])
                  | None -> None)
              | _ -> None
            in
            walk st' b
        | C.ECase (a, x, l, y, rr) ->
            walk st a;
            (match Option.bind st (fun (_, ctx, _) -> C.typeof ctx a) with
             | Some (C.TSum (tl, tr)) ->
                 let add v t =
                   match st with
                   | Some (w, ctx, bs) when not (List.mem_assoc v ctx || List.mem_assoc v bs) ->
                       Some (w, (v, t) :: ctx, bs @ [ (v, t) ])
                   | _ -> None
                 in
                 walk (add x tl) l; walk (add y tr) rr
             | _ -> walk None l; walk None rr)
        | C.EFold (l, i, _, _, b) -> walk st l; walk st i; walk None b
        | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> walk st a
        | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) -> walk st a; walk st b
        | C.EVar _ | C.EConst _ | C.ENil _ -> ()
      in
      let top = Option.map (fun ctx -> ((fun x -> x), ctx, [])) (C.check_body cdecls [] r.C.body) in
      List.iter (function C.LBind (_, e) | C.LGuard e | C.LIn (_, e) -> walk top e | _ -> ()) r.C.body;
      List.iter (walk top) r.C.head_args;
      Option.iter (walk top) r.C.ragg;
      let proved = function
        | None -> false
        | Some (g, bs) ->
            let decls'', body =
              if bs = [] then (decls', r.C.body)
              else
                ( decls' @ [ { C.rname = "%any_ovf"; rcols = List.map snd bs; rrole = C.Input } ],
                  r.C.body @ [ C.LPos ("%any_ovf", List.map (fun (x, _) -> C.PVar x) bs) ] )
            in
            let r' = { C.head = "%ovf"; head_args = [ g ]; rwhen = C.Now; ragg = None; body } in
            (match C.check_body decls'' [] body with
             | Some ctx -> C.prove_prop decls'' props' r' ctx goal = None
             | None -> false)
      in
      let seen_msg = Hashtbl.create 8 in
      List.filter_map
        (fun (o, g) ->
          if proved g then None
          else
            let what, safe =
              match o with
              | C.OAdd -> ("addition", "checked_add(a, b)")
              | C.OMul -> ("multiplication", "checked_mul(a, b)")
              | _ -> ("subtraction/negation", "checked_sub(a, b) or checked_neg(a)")
            in
            let msg =
              Printf.sprintf "line %s: %s not proved within Wasm 62-bit integer range [-2^62, 2^62 - 1]: add bounds or use %s"
                (show_line p) what safe
            in
            if Hashtbl.mem seen_msg msg then None
            else (Hashtbl.add seen_msg msg (); Some msg))
        (List.rev !obs))
    rules

(* The sums and counts the last expansion made: the aggregate view, its
   number of columns, the relation the total goes to and its number of
   columns, and the term each solution adds (1, or its value). For each, two
   lemmas are guessed (agg_candidates): the view's list adds up to at least 0
   (Props.agg_fold_ok), and so does the total (Props.fold_rule_ok). *)
let last_sums : (string * int * string * int * C.expr) list ref = ref []
let last_minmax : (string * string * string) list ref = ref []

let agg_candidates () : C.props =
  List.concat_map
    (fun (aux, na, total, nt, t) ->
      let ps r k = List.init k (fun i -> Printf.sprintf "%%%s.%d" r i) in
      let zero = C.EConst (C.VInt (Zint.z_of_int 0), C.TInt) in
      let pa = ps aux na and pt = ps total nt in
      let fold = C.EFold (C.EVar (List.nth pa (na - 1)), zero, "%x", "%a", C.EBin (C.OAdd, C.EVar "%a", t)) in
      [ (aux, { C.pvars0 = pa; pbody = C.PfGuard (C.EBin (C.OLe, zero, fold)) });
        (total, { C.pvars0 = pt; pbody = C.PfGuard (C.EBin (C.OLe, zero, C.EVar (List.nth pt (nt - 1)))) }) ])
    !last_sums

(* count(), sum(e), min(e) and max(e) in a rule head count each solution of
   the body once, so equal values from different facts all count (collect
   gathers a set: collect(p) over two orders of the same price has one p).
   They become the verified collect, over one tuple per solution:

     total(o, sum(p)) :- line(o, item, p).
   is
     view total#agg1(o: int, xs: list<(int, (int, (int, int)))>)
     total#agg1(o, collect((p, (item, (o, p))))) :- line(o, item, p).
     total(%g0, fold %xs from 0 with (%x, %a) => %a + %x.0) :- total#agg1(%g0, %xs).

   The tuple is the value, then every variable of the body (a wildcard in a
   positive atom is a variable here too): two solutions differ in some
   variable, so they are two elements. When the body reads more than state,
   the group's own columns are left out: a group's solutions agree on them,
   and a request's id then stays out of what a page shows (Page_reuse).
   Without group columns, count and sum are also 0 when nothing matches. *)
let expand_aggregates c (decls : decl list) : (string * rel_info) list * decl list =
  let n = ref 0 in
  let added = ref [] in
  let total_aggs : (string * string * expr list * expr * literal list) list ref = ref [] in
  let ne_keys : decl list ref = ref [] in
  last_sums := [];
  last_minmax := [];
  (* Count how many rules define each relation so we only unfold single-rule total *0 views *)
  let rule_count = Hashtbl.create 32 in
  List.iter
    (function
      | DRule (_, h, _) ->
          let prev = Option.value ~default:0 (Hashtbl.find_opt rule_count h.hname) in
          Hashtbl.replace rule_count h.hname (prev + 1)
      | _ -> ())
    decls;
  let rec expr_vars_s (e : expr) =
    match e.e with
    | EVar x -> [ x ]
    | ENamed (_, a) | EUn (_, a) | EProj (a, _) | EField (a, _) | EOk (_, a) | EErr (_, a) | EOkInfer a | EErrInfer a -> expr_vars_s a
    | ECall (_, es) | ETuple es | EList es -> List.concat_map expr_vars_s es
    | EBin (_, a, b) -> expr_vars_s a @ expr_vars_s b
    | EIf (a, b, c) -> expr_vars_s a @ expr_vars_s b @ expr_vars_s c
    | ELet (x, a, b) -> expr_vars_s a @ List.filter (( <> ) x) (expr_vars_s b)
    | EFold (a, b, x, y, c) | EFoldl (a, b, x, y, c) ->
        expr_vars_s a @ expr_vars_s b @ List.filter (fun v -> v <> x && v <> y) (expr_vars_s c)
    | EMatch (a, b, x, c) -> expr_vars_s a @ expr_vars_s b @ List.filter (( <> ) x) (expr_vars_s c)
    | EMatchCases (a, cs) ->
        expr_vars_s a @ List.concat_map (fun (_, xs, b, _) -> List.filter (fun v -> not (List.mem v xs)) (expr_vars_s b)) cs
    | ERecord fs -> List.concat_map (fun (_, a) -> expr_vars_s a) fs
    | EWith (a, fs) -> expr_vars_s a @ List.concat_map (fun (_, b) -> expr_vars_s b) fs
    | EInt _ | EStr _ | EBool _ | EUnit | EWild | ERest | ENil _ | ENone _ | ENoneInfer -> []
  in
  let lit_vars_s = function
    | LNot (_, es, _) -> List.concat_map expr_vars_s es
    | LBind (x, e, _) -> x :: expr_vars_s e
    | LSome (xs, e, _) | LOk (xs, e, _) | LErr (xs, e, _) | LIn (xs, e, _) -> xs @ expr_vars_s e
    | LExpr e -> expr_vars_s e
  in
  let expand = function
    | DRule (next, ({ hagg = Some { e = ECall (k, args); pos = ap }; _ } as h), lits)
      when List.mem k [ "%count"; "%sum"; "%min"; "%max"; "%count0"; "%sum0"; "%collect0" ] ->
        incr n;
        let p = h.hpos in
        let v x = { e = EVar x; pos = ap } in
        let is_total = List.mem k [ "%count0"; "%sum0"; "%collect0" ] in
        let base_kind =
          match k with
          | "%count" | "%count0" -> "count"
          | "%sum" | "%sum0" -> "sum"
          | "%collect0" -> "collect0"
          | _ -> String.sub k 1 (String.length k - 1)
        in
        let rec expr_has_wild (e : expr) =
          match e.e with
          | EWild -> true
          | ECall (_, xs) | ETuple xs | EList xs -> List.exists expr_has_wild xs
          | _ -> false
        in
        let lit_has_wild = function
          | LExpr e -> expr_has_wild e
          | LNot (_, xs, _) -> List.exists expr_has_wild xs
          | _ -> false
        in
        let anchor_lits () =
          let gvars = List.sort_uniq compare (List.concat_map expr_vars_s h.hargs) in
          if gvars = [] then []
          else
            (* Keep the leading prefix of literals that only touch group variables
               (or bind variables strictly from group literals, like route views).
               Once every group variable is bound, stop before the final literal or
               any wildcard atom (e.g. `item(x, _)`) so the counted relation itself
               is never swallowed into the zero-fallback anchor. *)
            let rec prefix acc seen = function
              | [] -> List.rev acc
              | l :: rest ->
                  let vs = lit_vars_s l in
                  let all_bound = List.for_all (fun gv -> List.mem gv seen) gvars in
                  let is_counted_tail = all_bound && (rest = [] || lit_has_wild l) in
                  if (not is_counted_tail) && vs <> [] && List.for_all (fun x -> List.mem x gvars) vs then
                    prefix (l :: acc) (vs @ seen) rest
                  else List.rev acc
            in
            let anc = prefix [] [] lits in
            let bound = List.sort_uniq compare (List.concat_map lit_vars_s anc) in
            List.iter
              (fun gv ->
                if not (List.mem gv bound) then
                  error ap
                    "%s(...) needs every group variable (%s) to be bound by leading literals that mention only group variables (e.g. a route block or request(rid, ...))"
                    (String.sub k 1 (String.length k - 1)) gv)
              gvars;
            anc
        in
        if base_kind = "collect0" then begin
          let ri = rel_info c h.hname p in
          let ncols = List.length ri.cols in
          if List.length h.hargs + 1 <> ncols then
            error p "%s has %d columns but the head gives %d" h.hname ncols (List.length h.hargs + 1);
          let lname, lty = List.nth ri.cols (ncols - 1) in
          let elem_ty =
            match lty with
            | TyList te -> te
            | _ -> error ap "collect0(...) gives a list, but column %s of %s is a %s" lname h.hname (show_sty lty)
          in
          let ae = List.hd args in
          let aux = h.hname ^ "#agg" ^ string_of_int !n in
          let groups = List.filteri (fun i _ -> i < ncols - 1) ri.cols in
          added := !added @ [ (aux, { role = RView; cols = groups @ [ ("xs", lty) ]; rpos = p }) ];
          let gs = List.mapi (fun i _ -> v ("%g" ^ string_of_int i)) groups in
          let anc = anchor_lits () in
          let dflt = { e = ENil elem_ty; pos = ap } in
          if ri.role = RView && Option.value ~default:0 (Hashtbl.find_opt rule_count h.hname) = 1 then
            total_aggs := (h.hname, aux, h.hargs, dflt, anc) :: !total_aggs;
          [ DRule (false, { hname = aux; hargs = h.hargs; hagg = Some ae; hpos = p }, lits);
            DRule (next, { h with hargs = gs @ [ v "%xs" ]; hagg = None }, [ LExpr { e = ECall (aux, gs @ [ v "%xs" ]); pos = p } ]);
            DRule (next, { h with hargs = h.hargs @ [ dflt ]; hagg = None },
                   anc @ [ LNot (aux, h.hargs @ [ { e = EWild; pos = p } ], p) ]) ]
        end
        else begin
        let wild = ref 0 in
        (* each _ is named, in an atom or in a case pattern in one
           (win(_, Project(_))), so every solution is told apart by named values *)
        let rec named (x : expr) =
          match x.e with
          | EWild -> incr wild; { x with e = EVar ("%w" ^ string_of_int !wild) }
          | ECall (k, subs) when union_case k <> None -> { x with e = ECall (k, List.map named subs) }
          | _ -> x
        in
        let lits_named =
          List.map
            (function
              | LExpr ({ e = ECall (r, xs); _ } as a) when List.mem_assoc r c.rels ->
                  LExpr { a with e = ECall (r, List.map named xs) }
              | LIn (xs, e, lp) ->
                  LIn (List.map (fun x -> if x = "_" then (incr wild; "%w" ^ string_of_int !wild) else x) xs, e, lp)
              | l -> l)
            lits
        in
        let _, env = elab_body c lits_named in
        let env =
          List.filter (fun (x, _) -> x = "" || x.[0] <> '%' || (String.length x > 2 && x.[1] = 'w')) env
        in
        let ri = rel_info c h.hname p in
        let ncols = List.length ri.cols in
        if List.length h.hargs + 1 <> ncols then
          error p "%s has %d columns but the head gives %d" h.hname ncols (List.length h.hargs + 1);
        let lname, lty = List.nth ri.cols (ncols - 1) in
        let what = base_kind in
        if lty <> TyInt then
          error ap "%s(...) gives an int, but column %s of %s is a %s" what lname h.hname (show_sty lty);
        (match args with
         | [ a ] ->
             let _, ta = elab c env a in
             if ta <> TyInt then error a.pos "%s(...) adds up or compares ints, but this is a %s" what (show_sty ta)
         | _ -> ());
        (* a group's solutions agree on the variables that are its columns; an
           aggregate over state alone keeps them, as the tables that are
           maintained between ticks expect (GirDeltaAgg.store_ok) *)
        let state r = match List.assoc_opt r c.rels with Some ri -> ri.role = RState | None -> true in
        let of_state = List.for_all (function
          | LExpr { e = ECall (r, _); _ } | LNot (r, _, _) -> state r
          | _ -> true) lits in
        let grouped x = not of_state && List.exists (fun (g : expr) -> g.e = EVar x) h.hargs in
        let vars = List.filter (fun x -> not (grouped x)) (List.sort_uniq compare (List.map fst env)) in
        let tuple = { e = (match args @ List.map v vars with [] -> EUnit | [ a ] -> a.e | es -> ETuple es); pos = ap } in
        let _, tt = elab c env tuple in
        let aux = h.hname ^ "#agg" ^ string_of_int !n in
        let groups = List.filteri (fun i _ -> i < ncols - 1) ri.cols in
        added := !added @ [ (aux, { role = RView; cols = groups @ [ ("xs", TyList tt) ]; rpos = p }) ];
        let gs = List.mapi (fun i _ -> v ("%g" ^ string_of_int i)) groups in
        let value = if List.length args + List.length vars > 1 then { e = EProj (v "%x", 0); pos = ap } else v "%x" in
        let int i = { e = EInt (Z.of_int i); pos = ap } in
        let bin o a b = { e = EBin (o, a, b); pos = ap } in
        let fold init body = { e = EFold (v "%xs", init, "%x", "%a", body); pos = ap } in
        (if what = "count" || what = "sum" then
           let t =
             if what = "count" then C.EConst (C.VInt (Zint.z_of_int 1), C.TInt)
             else if List.length args + List.length vars > 1 then C.EFst (C.EVar "%x")
             else C.EVar "%x"
           in
           last_sums := (aux, List.length groups + 1, h.hname, ncols, t) :: !last_sums);
        (if (what = "min" || what = "max") then
           match args with
           | [ { e = EVar x; _ } ] -> last_minmax := (aux, h.hname, x) :: !last_minmax
           | _ -> ());
        let result =
          match what with
          | "count" -> fold (int 0) (bin "+" (v "%a") (int 1))
          | "sum" -> fold (int 0) (bin "+" (v "%a") value)
          | _ ->
              let better = bin (if what = "min" then "<" else ">") value { e = EProj (v "%a", 1); pos = ap } in
              let first = { e = EUn ("!", { e = EProj (v "%a", 0); pos = ap }); pos = ap } in
              let pick = { e = EIf (bin "||" first better, value, { e = EProj (v "%a", 1); pos = ap }); pos = ap } in
              { e = EProj (fold { e = ETuple [ { e = EBool false; pos = ap }; int 0 ]; pos = ap } { e = ETuple [ { e = EBool true; pos = ap }; pick ]; pos = ap }, 1); pos = ap }
        in
        if is_total then begin
          let ne = h.hname ^ "#ne" ^ string_of_int !n in
          added := !added @ [ (ne, { role = RView; cols = groups @ [ ("v", TyInt) ]; rpos = p }) ];
          ne_keys := DKey (ne, List.map fst groups, p) :: !ne_keys;
          (if what = "count" || what = "sum" then
             let t =
               if what = "count" then C.EConst (C.VInt (Zint.z_of_int 1), C.TInt)
               else if List.length args + List.length vars > 1 then C.EFst (C.EVar "%x")
               else C.EVar "%x"
             in
             last_sums := (aux, List.length groups + 1, ne, ncols, t) :: !last_sums);
          let anc = anchor_lits () in
          let dflt = int 0 in
          if ri.role = RView && Option.value ~default:0 (Hashtbl.find_opt rule_count h.hname) = 1 then
            total_aggs := (h.hname, ne, h.hargs, dflt, anc) :: !total_aggs;
          [ DRule (false, { hname = aux; hargs = h.hargs; hagg = Some tuple; hpos = p }, lits_named);
            DRule (false, { hname = ne; hargs = gs @ [ result ]; hagg = None; hpos = p }, [ LExpr { e = ECall (aux, gs @ [ v "%xs" ]); pos = p } ]);
            DRule (next, { h with hargs = gs @ [ v "%v" ]; hagg = None }, [ LExpr { e = ECall (ne, gs @ [ v "%v" ]); pos = p } ]);
            DRule (next, { h with hargs = h.hargs @ [ dflt ]; hagg = None },
                   anc @ [ LNot (ne, h.hargs @ [ { e = EWild; pos = p } ], p) ]) ]
        end
        else
          let default_rule =
            if groups = [] && (what = "count" || what = "sum") then
              [ DRule (next, { h with hargs = [ int 0 ]; hagg = None }, [ LNot (aux, [ { e = EWild; pos = p } ], p) ]) ]
            else []
          in
          [ DRule (false, { hname = aux; hargs = h.hargs; hagg = Some tuple; hpos = p }, lits_named);
            DRule (next, { h with hargs = gs @ [ result ]; hagg = None }, [ LExpr { e = ECall (aux, gs @ [ v "%xs" ]); pos = p } ]) ]
          @ default_rule
        end
    | d -> [ d ]
  in
  let expanded0 = List.concat_map expand decls in
  (* Unfold total collect0/sum0/count0 views in consumer rules whose body
     already carries the anchor literals: splits V(gs, x) into V#ne(gs, x) and
     (not V#ne(gs, _)) with x substituted by the default value (no LBind), so
     Answers.v and Static.v prove totality and keys automatically. *)
  let total_list = !total_aggs in
  let expanded =
    if total_list = [] then expanded0
    else
      let rec subst_var x by (e : expr) : expr =
        let s = subst_var x by in
        let d =
          match e.e with
          | EVar y when y = x -> by.e
          | EVar _ | EInt _ | EStr _ | EBool _ | EUnit | EWild | ERest | ENil _ | ENone _ | ENoneInfer -> e.e
          | ECall (f, es) -> ECall (f, List.map s es)
          | EBin (o, a, b) -> EBin (o, s a, s b)
          | EUn (o, a) -> EUn (o, s a)
          | ENamed (k, a) -> ENamed (k, s a)
          | ETuple es -> ETuple (List.map s es)
          | EList es -> EList (List.map s es)
          | EProj (a, i) -> EProj (s a, i)
          | EField (a, k) -> EField (s a, k)
          | EOk (t, a) -> EOk (t, s a)
          | EErr (t, a) -> EErr (t, s a)
          | EOkInfer a -> EOkInfer (s a)
          | EErrInfer a -> EErrInfer (s a)
          | EIf (a, b, d) -> EIf (s a, s b, s d)
          | ELet (y, a, b) -> ELet (y, s a, if y = x then b else s b)
          | EFold (a, b, y, z, d) -> EFold (s a, s b, y, z, if y = x || z = x then d else s d)
          | EFoldl (a, b, y, z, d) -> EFoldl (s a, s b, y, z, if y = x || z = x then d else s d)
          | EMatch (a, b, y, d) -> EMatch (s a, s b, y, if y = x then d else s d)
          | EMatchCases (a, cs) ->
              EMatchCases (s a, List.map (fun (k, ys, b, p) -> (k, ys, (if List.mem x ys then b else s b), p)) cs)
          | ERecord fs -> ERecord (List.map (fun (k, a) -> (k, s a)) fs)
          | EWith (a, fs) -> EWith (s a, List.map (fun (k, b) -> (k, s b)) fs)
        in
        { e with e = d }
      in
      let subst_lit x by = function
        | LNot (r, es, p) -> LNot (r, List.map (subst_var x by) es, p)
        | LBind (y, e, p) -> LBind (y, subst_var x by e, p)
        | LSome (ys, e, p) -> LSome (ys, subst_var x by e, p)
        | LOk (ys, e, p) -> LOk (ys, subst_var x by e, p)
        | LErr (ys, e, p) -> LErr (ys, subst_var x by e, p)
        | LIn (ys, e, p) -> LIn (ys, subst_var x by e, p)
        | LExpr e -> LExpr (subst_var x by e)
      in
      let subst_head x by (h : head) =
        { h with hargs = List.map (subst_var x by) h.hargs; hagg = Option.map (subst_var x by) h.hagg }
      in
      let lit_eq_ignoring_pos l1 l2 =
        let rec eeq a b =
          match (a.e, b.e) with
          | EVar x, EVar y -> x = y
          | EInt x, EInt y -> Z.equal x y
          | EStr x, EStr y -> x = y
          | EBool x, EBool y -> x = y
          | EUnit, EUnit | EWild, EWild -> true
          | ECall (f1, es1), ECall (f2, es2) -> f1 = f2 && List.length es1 = List.length es2 && List.for_all2 eeq es1 es2
          | _ -> false
        in
        match (l1, l2) with
        | LExpr a, LExpr b -> eeq a b
        | LNot (r1, es1, _), LNot (r2, es2, _) ->
            r1 = r2 && List.length es1 = List.length es2 && List.for_all2 eeq es1 es2
        | _ -> false
      in
      (* [x = e] and [x in e] after [x] has a value compare with it: with the
         default written in its place there would be nothing to compare with *)
      let binds_again x =
        List.exists (function LBind (y, _, _) -> y = x | LSome (ys, _, _) | LOk (ys, _, _) | LErr (ys, _, _) | LIn (ys, _, _) -> List.mem x ys | LNot _ | LExpr _ -> false)
      in
      let unfold_rule = function
        | DRule (nx, h, body) when h.hagg = None && not (List.exists (fun (vn, _, _, _, _) -> vn = h.hname) total_list) ->
            let rec go branches =
              if List.length branches >= 64 then branches
              else
                let rec step acc changed = function
                  | [] -> (List.rev acc, changed)
                  | (rh, rbody) :: rest ->
                      let rec find_cand seen_vars prefix = function
                        | [] -> None
                        | (LExpr { e = ECall (r, args); pos = lp } as lit) :: tail -> (
                            match List.find_opt (fun (vn, _, _, _, _) -> vn = r) total_list with
                            | Some (_, ne, orig_gs, dflt, anc) when List.length args = List.length orig_gs + 1 ->
                                let g_args, res_e =
                                  let rev = List.rev args in
                                  (List.rev (List.tl rev), List.hd rev)
                                in
                                (* The view's row with the default is there for the groups [anc] holds
                                   of. The groups are different variables (V(x, x) has no row for two
                                   different values), each given a value here (V(_, n) asks for some
                                   group's), and replaced all at once, as the arguments can have the
                                   same names in another order. *)
                                let gxs = List.filter_map (fun og -> match og.e with EVar gx -> Some gx | _ -> None) orig_gs in
                                let anc_ok =
                                  List.length (List.sort_uniq compare gxs) = List.length orig_gs
                                  && List.for_all (fun ga -> match ga.e with EVar _ | EInt _ | EStr _ | EBool _ -> true | _ -> false) g_args
                                  &&
                                  let nth i = "%grp" ^ string_of_int i in
                                  let step1 = List.mapi (fun i gx -> (gx, { e = EVar (nth i); pos = lp })) gxs in
                                  let step2 = List.mapi (fun i ga -> (nth i, ga)) g_args in
                                  let renamed_anc =
                                    List.fold_left (fun ls (x, by) -> List.map (subst_lit x by) ls) anc (step1 @ step2)
                                  in
                                  List.for_all (fun al -> List.exists (lit_eq_ignoring_pos al) prefix) renamed_anc
                                in
                                (match res_e.e with
                                 | EVar x when anc_ok && not (List.mem x seen_vars) && enum_of c x = None && not (binds_again x tail) ->
                                     Some (List.rev prefix, lp, ne, g_args, x, dflt, tail)
                                 | _ -> find_cand (seen_vars @ lit_vars_s lit) (lit :: prefix) tail)
                            | _ -> find_cand (seen_vars @ lit_vars_s lit) (lit :: prefix) tail)
                        | lit :: tail -> find_cand (seen_vars @ lit_vars_s lit) (lit :: prefix) tail
                      in
                      (match find_cand [] [] rbody with
                       | None -> step ((rh, rbody) :: acc) changed rest
                       | Some (pre, lp, ne, g_args, x, dflt, tail) ->
                           let b_ne =
                             (rh, pre @ [ LExpr { e = ECall (ne, g_args @ [ { e = EVar x; pos = lp } ]); pos = lp } ] @ tail)
                           in
                           let b_empty =
                             ( subst_head x dflt rh,
                               pre @ [ LNot (ne, g_args @ [ { e = EWild; pos = lp } ], lp) ] @ List.map (subst_lit x dflt) tail )
                           in
                           step (b_empty :: b_ne :: acc) true rest)
                in
                let next_bs, changed = step [] false branches in
                if changed then go next_bs else next_bs
            in
            List.map (fun (rh, rbody) -> DRule (nx, rh, rbody)) (go [ (h, body) ])
        | d -> [ d ]
      in
      List.concat_map unfold_rule expanded0
  in
  (* a relation only an aggregate writes has its group columns as a key, as
     collect's has, unless the program says otherwise *)
  let keys =
    !ne_keys
    @ List.filter_map
        (function
          | DRule (false, ({ hagg = Some { e = ECall (k, _); _ }; _ } as h), _)
            when List.mem k [ "%count"; "%sum"; "%min"; "%max"; "%count0"; "%sum0"; "%collect0" ]
                 && List.for_all
                      (function
                        | DRule (_, h', _) | DUpdate (_, h', _) -> h'.hname <> h.hname || h' == h
                        | DKey (r, _, _) | DChecked (DKey (r, _, _), _) -> r <> h.hname
                        | _ -> true)
                      decls ->
              let ri = rel_info c h.hname h.hpos in
              Some (DKey (h.hname, List.map fst (List.filteri (fun i _ -> i < List.length ri.cols - 1) ri.cols), h.hpos))
          | _ -> None)
        decls
  in
  (!added, expanded @ keys)

(* newtype, refine and enums with values: registered for the elaborator
   ([nominals], [unions]), checked, and each refinement made a property of
   every column that holds one:

     refine Title = str where len(value) > 0.
     state todo(id: int, title: Title)
   adds
     always todo(id, title) => let value = title.value in len(value) > 0.

   proved like any property: a rule that could store a title that is not a
   Title is a compile error. A refinement inside another type (a list of
   them, an option) is not checked, so a relation's column cannot be one. *)
let rec declare_types (decls : decl list) : decl list =
  nominals := [];
  unions := [];
  Hashtbl.reset type_sizes;
  let taken = Hashtbl.create 16 in
  let name_once p what n =
    if Hashtbl.mem taken n then error p "%s %s is declared twice (or is already a type or case)" what n;
    Hashtbl.add taken n ()
  in
  List.iter
    (function
      | DEnum (n, cs, p) -> name_once p "type" n; List.iter (name_once p "case") cs
      | DUnion (n, cs, p) ->
          name_once p "type" n;
          List.iter
            (fun (x, fs) ->
              name_once p "case" x;
              let seen = Hashtbl.create 4 in
              List.iter (fun (f, _) -> if Hashtbl.mem seen f then error p "%s has two values named %s" x f; Hashtbl.add seen f ()) fs)
            cs;
          unions := !unions @ [ (n, cs) ]
      | DNominal (n, b, pr, p) ->
          name_once p "type" n;
          (match b with
           | TyEnum m when m = n -> error p "%s cannot be defined as itself" n
           | TyHtml -> error p "%s: html cannot be a newtype's base (html is checked as it is made)" n
           | _ -> ());
          nominals := !nominals @ [ (n, (b, pr)) ]
      | _ -> ())
    decls;
  List.iter (function DUnion (n, _, p) | DNominal (n, _, _, p) -> ignore (type_size p (TyEnum n)) | _ -> ()) decls;
  List.iter
    (function
      | DUnion (n, cs, p) ->
          List.iter
            (fun (x, fs) ->
              List.iter (fun (f, t) -> if refined_in t then error p "%s's value %s of enum %s cannot be a refinement (%s): only a relation's column is checked" x f n (show_sty t)) fs)
            cs
      | _ -> ())
    decls;
  decls

(* a type with a refinement in it *)
and refined_in = function
  | TyEnum n -> (match nominal_of n with Some (_, Some _) -> true | Some (b, None) -> refined_in b | None -> false)
  | TyList t | TyOpt t -> refined_in t
  | TyPair (a, b) | TyResult (a, b) -> refined_in a || refined_in b
  | TyRec fs -> List.exists (fun (_, t) -> refined_in t) fs
  | _ -> false

(* each refinement, as a property of every direct column that holds one (after
   routes are expanded, so a route's decoded values have them too); refinements
   nested inside option<T>/list<T>/result<T, E>/tuples/records are proved by
   Rocq at every construction site T(...) and init fact. *)
let refinement_props (decls : decl list) : decl list =
  let rec direct_cond p (t : sty) (e : expr) : (string * expr) option =
    match t with
    | TyEnum n -> (
        match nominal_of n with
        | Some (_, Some pred) ->
            let v = { e = EField (e, "value"); pos = p } in
            Some (n, { e = ELet ("value", v, pred); pos = pred.pos })
        | Some (b, None) -> direct_cond p b { e = EField (e, "value"); pos = p }
        | None -> None)
    | _ -> None
  in
  let props =
    List.concat_map
      (function
        | DRel (role, name, cols, p) when role <> RInput ->
            let xs = List.map (fun (cn, _) -> { e = EVar cn; pos = p }) cols in
            List.concat_map
              (fun (cn, t) ->
                match direct_cond p t { e = EVar cn; pos = p } with
                | Some (n, prhs) ->
                    let label = Printf.sprintf "every %s's %s is a %s (refine %s)" name cn n n in
                    [ DProp { pnext = false; prel = name; pargs = xs; ppos = p; prhs; ptext = label } ]
                | None -> [])
              cols
        | _ -> [])
      decls
  in
  decls @ props

(* route METHOD "/toggle/{id: TodoId}" form(note: str) => toggle.

   The requests a route decodes, as ordinary views and rules:

     toggle#shape(rid)       the request has the route's method, its written
                             segments, and as many segments as it has
     toggle(rid, id, note)   ... and every value decodes: an int from its
                             decimal text, a newtype from its base, a
                             refinement only when its condition holds
     toggle#bad(rid, ...)    the shape, but a value that does not decode; with
                             the route's str path values, which always do, so a
                             reply can look up what the request names
                             (route POST "/items/{name: str}/add/{n: int}" => add:
                             add#bad(rid, name) when n is not an int)
     unrouted(rid)           a request of no route's shape

   with [key toggle(rid)], and outcomes the program must prove: every
   decoded command and every malformed one is answered (by a response or a
   redirect, those the program declares), and so is every request no route
   matches. So a command reaches the rules only well typed, and none goes
   unanswered. *)
let expand_routes (decls : decl list) : decl list =
  let routes = List.filter_map (function DRoute (m, segs, form, name, p) -> Some (m, segs, form, name, p) | _ -> None) decls in
  if routes = [] then decls
  else
    let declared n = List.exists (function DRel (_, n', _, _) -> n' = n | _ -> false) decls in
    let p0 = match routes with (_, _, _, _, p) :: _ -> p | [] -> { line = 1; col = 1 } in
    List.iter (fun r -> if not (declared r) then error p0 "routes read %s: declare it, with the other HTTP relations the program uses:\n  %s" r (List.assoc r platform_decls)) [ "request"; "segment" ];
    let answer_by = List.filter (fun r -> List.exists (function DRel (ROutput, n, _, _) -> n = r | _ -> false) decls) [ "response"; "redirect"; "page_response" ] in
    (* A required answers over every HTTP request is stronger than the same
       outcome for each decoded route. Do not re-prove it once per route: that
       expands the same whole-server case split repeatedly. Checked outcomes do
       not qualify. Every generated route below reads request(rid,_,_). *)
    let globally_answered = List.exists (function
      | DAnswers ("request", "rid", targets, _)
      | DAnswersElse ("request", "rid", targets, _, _) ->
          List.sort compare targets = List.sort compare (List.map (fun r -> r, "rid") answer_by)
      | _ -> false) decls in
    let answer_by = if globally_answered then [] else answer_by in
    let v p x = { e = EVar x; pos = p } in
    let lit p s = { e = EStr s; pos = p } in
    let int p n = { e = EInt (Z.of_int n); pos = p } in
    let wild p = { e = EWild; pos = p } in
    let atom p r args = LExpr { e = ECall (r, args); pos = p } in
    let rule p name args body = DRule (false, { hname = name; hargs = args; hagg = None; hpos = p }, body) in
    (* the literals that decode the str [raw] as a [t], into [x] *)
    let rec decode p t raw x =
      match t with
      | TyStr -> [ LBind (x, v p raw, p) ]
      | TyInt ->
          (* the int whose decimal text it is (as int(s), but without the
             option, so the checkers read it: a parse and a comparison) *)
          (if !sandbox then List.map (fun g -> LExpr g) (fits_int p (v p raw)) else [])
          @ [ LBind (x, { e = ECall ("%parse_int", [ v p raw ]); pos = p }, p);
            LExpr { e = EBin ("==", { e = ECall ("show", [ v p x ]); pos = p }, v p raw); pos = p } ]
      | TyEnum n when nominal_of n <> None ->
          let base, pred = Option.get (nominal_of n) in
          let b = x ^ "#base" in
          decode p base raw b
          @ (match pred with Some pr -> [ LExpr { e = ELet ("value", v p b, pr); pos = p } ] | None -> [])
          @ [ LBind (x, { e = ECall (n, [ v p b ]); pos = p }, p) ]
      | t -> error p "a route decodes int, str, and newtypes and refinements of them; not %s" (show_sty t)
    in
    let expand (meth, segs, form, name, p) =
      List.iter (fun n -> if declared n then error p "%s is a route's; it cannot be declared too" n) [ name; name ^ "#bad" ];
      let params = List.filter_map (function RParam (x, t) -> Some (x, t) | RLit _ -> None) segs @ form in
      (* what a #bad fact carries: the str path values, which decode from any segment *)
      let carried = List.filter_map (function RParam (x, TyStr) -> Some (x, TyStr) | _ -> None) segs in
      let seen = Hashtbl.create 8 in
      List.iter
        (fun (x, _) ->
          if x = "rid" || Hashtbl.mem seen x then error p "route %s names %s twice (rid is the request's)" name x;
          Hashtbl.add seen x ())
        params;
      if form <> [] && not (declared "form") then error p "route %s reads form fields: declare input form(...)" name;
      let rid = v p "rid" in
      let n = List.length segs in
      let shape =
        (atom p "request" [ rid; lit p meth; wild p ]
         :: List.mapi (fun i sg -> atom p "segment" [ rid; int p i; (match sg with RLit s -> lit p s | RParam _ -> wild p) ]) segs)
        @ [ LNot ("segment", [ rid; int p n; wild p ], p) ]
      in
      let raw x = "%raw#" ^ x and dec x = "%v#" ^ x in
      (* the shape, with each path value's text named *)
      let bound_shape =
        (atom p "route#any" [ rid ] :: atom p "request" [ rid; lit p meth; wild p ]
         :: List.mapi (fun i sg -> atom p "segment" [ rid; int p i; (match sg with RLit s -> lit p s | RParam (x, _) -> v p (raw x)) ]) segs)
        @ [ LNot ("segment", [ rid; int p n; wild p ], p) ]
      in
      let read_form f = atom p "form" [ rid; lit p f; v p (raw f) ] in
      let decodes = List.concat_map (fun (x, t) -> decode p t (raw x) (dec x)) params in
      (* the ways a value fails to decode, each a list of literals: an int
         that is not its own decimal text, a refinement's condition false *)
      let rec failures t r x =
        match t with
        | TyStr -> []
        | TyInt ->
            let fits = if !sandbox then fits_int p (v p r) else [] in
            (* the first condition it fails, after those it passes *)
            let rec unfit ok = function
              | g :: rest -> (List.rev ok @ [ LExpr { e = EUn ("!", g); pos = p } ]) :: unfit (LExpr g :: ok) rest
              | [] -> []
            in
            unfit [] fits
            @ [ List.map (fun g -> LExpr g) fits @ [ LExpr { e = EBin ("!=", { e = ECall ("show", [ { e = ECall ("%parse_int", [ v p r ]); pos = p } ]); pos = p }, v p r); pos = p } ] ]
        | TyEnum nm when nominal_of nm <> None -> (
            let base, pred = Option.get (nominal_of nm) in
            let b = x ^ "#base" in
            failures base r b
            @
            match pred with
            | Some pr -> [ decode p base r b @ [ LExpr { e = EUn ("!", { e = ELet ("value", v p b, pr); pos = p }); pos = p } ] ]
            | None -> [])
        | _ -> []
      in
      let bad_bodies =
        List.concat_map
          (fun (x, t) ->
            let read = if List.mem_assoc x form then [ read_form x ] else [] in
            List.map (fun fl -> bound_shape @ read @ fl) (failures t (raw x) (dec x))
            @ if List.mem_assoc x form then [ bound_shape @ [ LNot ("form", [ rid; lit p x; wild p ], p) ] ] else [])
          params
      in
      (* what each of the route's facts says of its request (proved from the
         rules, one from the next), so the checkers can tell routes apart *)
      let shape_text = String.concat "/" (List.map (function RLit s -> s | RParam (x, _) -> "{" ^ x ^ "}") segs) in
      let says rel cols =
        let conj =
          List.fold_left
            (fun acc l -> { e = EBin ("&&", acc, l); pos = p })
            { e = EBin ("&&", { e = ECall ("route#any", [rid]); pos = p },
                       { e = ECall ("request", [ rid; lit p meth; wild p ]); pos = p }); pos = p }
            (List.concat (List.mapi (fun i sg -> match sg with RLit s -> [ { e = ECall ("segment", [ rid; int p i; lit p s ]); pos = p } ] | RParam _ -> []) segs))
        in
        DProp
          { pnext = false; prel = rel; pargs = rid :: List.map (fun c -> v p c) cols; ppos = p; prhs = conj;
            ptext = Printf.sprintf "every %s fact is a %s /%s request (route %s)" rel meth shape_text name }
      in
      (* Helper: test whether any user rule references a compiler-generated view *)
      let uses_rel rel =
        let rec in_e e =
          match e.e with
          | ECall (r, args) -> r = rel || List.exists in_e args
          | ENamed (_, a) | EUn (_, a) | EProj (a, _) | EField (a, _) | EOk (_, a) | EErr (_, a) | EOkInfer a | EErrInfer a -> in_e a
          | EBin (_, a, b) | ELet (_, a, b) -> in_e a || in_e b
          | ETuple es | EList es -> List.exists in_e es
          | EIf (a, b, c) | EFold (a, b, _, _, c) | EFoldl (a, b, _, _, c) | EMatch (a, b, _, c) -> in_e a || in_e b || in_e c
          | ERecord fs -> List.exists (fun (_, a) -> in_e a) fs
          | EWith (a, fs) -> in_e a || List.exists (fun (_, b) -> in_e b) fs
          | EMatchCases (a, cs) -> in_e a || List.exists (fun (_, _, b, _) -> in_e b) cs
          | _ -> false
        in
        let in_l = function LNot (r, es, _) -> r = rel || List.exists in_e es | LBind (_, e, _) | LSome (_, e, _) | LOk (_, e, _) | LErr (_, e, _) | LIn (_, e, _) | LExpr e -> in_e e in
        List.exists (function DRule (_, _, ls) | DUpdate (_, _, ls) -> List.exists in_l ls | _ -> false) decls
      in
      (* When bad: rules reference raw_<param>, emit name#bad_raw carrying all
         raw parameter strings directly as columns so Answers.v proves totality
         with zero extra segment/form queries. *)
      let use_bad_raw = bad_bodies <> [] && uses_rel (name ^ "#bad_raw") in
      let bad_raw_decls =
        if not use_bad_raw then []
        else
          let raw_cols = List.map (fun (x, _) -> ("raw_" ^ x, TyStr)) params in
          let has_pos_form f body =
            List.exists
              (function LExpr { e = ECall ("form", [ _; { e = EStr f'; _ }; _ ]); _ } -> f' = f | _ -> false)
              body
          in
          let has_neg_form f body =
            List.exists
              (function LNot ("form", [ _; { e = EStr f'; _ }; _ ], _) -> f' = f | _ -> false)
              body
          in
          let expand_raw_body body =
            (* For each form field, ensure raw_f is either bound or "" when absent *)
            let branches =
              List.fold_left
                (fun acc (f, _) ->
                  List.concat_map
                    (fun (b, fvals) ->
                      if has_pos_form f b then [ (b, (f, v p (raw f)) :: fvals) ]
                      else if has_neg_form f b then [ (b, (f, lit p "") :: fvals) ]
                      else
                        [ (b @ [ read_form f ], (f, v p (raw f)) :: fvals);
                          (b @ [ LNot ("form", [ rid; lit p f; wild p ], p) ], (f, lit p "") :: fvals) ])
                    acc)
                [ (body, []) ] form
            in
            List.map
              (fun (b, fvals) ->
                let raw_head_args =
                  List.map
                    (fun (x, _) ->
                      match List.assoc_opt x fvals with Some e -> e | None -> v p (raw x))
                    params
                in
                rule p (name ^ "#bad_raw")
                  (rid :: List.map (fun (x, _) -> v p (raw x)) carried @ raw_head_args)
                  b)
              branches
          in
          [ says (name ^ "#bad_raw") (List.map fst carried @ List.map fst raw_cols);
            DRel (RView, name ^ "#bad_raw", ("rid", TyInt) :: carried @ raw_cols, p) ]
          @ List.concat_map expand_raw_body bad_bodies
      in
      [ says name (List.map fst params);
        says (name ^ "#bad") (List.map fst carried);
        (* a request of some route's shape (so unrouted is not, and every
           route's facts say so: they read it) *)
        rule p "route#any" [ rid ] shape;
        DRel (RView, name, ("rid", TyInt) :: params, p);
        rule p name (rid :: List.map (fun (x, _) -> v p (dec x)) params) (bound_shape @ List.map (fun (f, _) -> read_form f) form @ decodes);
        DKey (name, [ "rid" ], p);
        (* and at most one per tick (a tick has one request), so rules that read a
           route's values (update R(k, v) :- add(_, k, n), ...) are proved one per tick *)
        DKey (name, [], p);
        DRel (RView, name ^ "#bad", ("rid", TyInt) :: carried, p) ]
      (* the shape, and a value that does not decode: one rule for each way it can fail *)
      @ List.map (fun body -> rule p (name ^ "#bad") (rid :: List.map (fun (x, _) -> v p (raw x)) carried) body) bad_bodies
      @ bad_raw_decls
      @
      if answer_by = [] then []
      else
        [ DAnswers (name, "rid", List.map (fun t -> (t, "rid")) answer_by, p)
          (* a route with nothing to decode never makes a #bad fact *) ]
        @
        if bad_bodies = [] then []
        else if use_bad_raw then [ DAnswers (name ^ "#bad_raw", "rid", List.map (fun t -> (t, "rid")) answer_by, p) ]
        else [ DAnswers (name ^ "#bad", "rid", List.map (fun t -> (t, "rid")) answer_by, p) ]
    in
    List.iter (fun n -> if declared n then error p0 "%s is the routes': it cannot be declared too" n) [ "unrouted"; "route#any" ];
    List.iter
      (function
        | DRule (_, { hname = "unrouted"; hpos; _ }, _) ->
            error hpos "unrouted is the routes': it holds for the requests of no route's shape, and no other rule adds to it"
        | _ -> ())
      decls;

    let uses_unrouted_req =
      let rec in_e e =
        match e.e with
        | ECall (r, args) -> r = "unrouted#req" || List.exists in_e args
        | ENamed (_, a) | EUn (_, a) | EProj (a, _) | EField (a, _) | EOk (_, a) | EErr (_, a) | EOkInfer a | EErrInfer a -> in_e a
        | EBin (_, a, b) | ELet (_, a, b) -> in_e a || in_e b
        | ETuple es | EList es -> List.exists in_e es
        | EIf (a, b, c) | EFold (a, b, _, _, c) | EFoldl (a, b, _, _, c) | EMatch (a, b, _, c) -> in_e a || in_e b || in_e c
        | ERecord fs -> List.exists (fun (_, a) -> in_e a) fs
        | EWith (a, fs) -> in_e a || List.exists (fun (_, b) -> in_e b) fs
        | EMatchCases (a, cs) -> in_e a || List.exists (fun (_, _, b, _) -> in_e b) cs
        | _ -> false
      in
      let in_l = function LNot (r, es, _) -> r = "unrouted#req" || List.exists in_e es | LBind (_, e, _) | LSome (_, e, _) | LOk (_, e, _) | LErr (_, e, _) | LIn (_, e, _) | LExpr e -> in_e e in
      List.exists (function DRule (_, _, ls) | DUpdate (_, _, ls) -> List.exists in_l ls | _ -> false) decls
    in
    let unrouted =
      if uses_unrouted_req then
        [ DRel (RView, "route#any", [ ("rid", TyInt) ], p0);
          DRel (RView, "unrouted#req", [ ("rid", TyInt); ("method", TyStr); ("path", TyStr) ], p0);
          DRel (RView, "unrouted", [ ("rid", TyInt) ], p0);
          rule p0 "unrouted#req" [ v p0 "rid"; v p0 "method"; v p0 "path" ]
            [ atom p0 "request" [ v p0 "rid"; v p0 "method"; v p0 "path" ]; LNot ("route#any", [ v p0 "rid" ], p0) ];
          rule p0 "unrouted" [ v p0 "rid" ] [ atom p0 "unrouted#req" [ v p0 "rid"; wild p0; wild p0 ] ] ]
        @ if answer_by = [] then [] else [ DAnswers ("unrouted#req", "rid", List.map (fun t -> (t, "rid")) answer_by, p0) ]
      else
        [ DRel (RView, "route#any", [ ("rid", TyInt) ], p0);
          DRel (RView, "unrouted", [ ("rid", TyInt) ], p0);
          rule p0 "unrouted" [ v p0 "rid" ] [ atom p0 "request" [ v p0 "rid"; wild p0; wild p0 ]; LNot ("route#any", [ v p0 "rid" ], p0) ] ]
        @ if answer_by = [] then [] else [ DAnswers ("unrouted", "rid", List.map (fun t -> (t, "rid")) answer_by, p0) ]
    in
    List.concat_map (function DRoute _ -> [] | d -> [ d ]) decls @ List.concat_map expand routes @ unrouted

(* Routes that cannot both match, said where the checkers can use it. A request
   has one shape, so two routes whose shapes differ (another method, another
   number of segments, another word at one position) never both decode it, and a
   route's view and its #bad view never both hold for it; a tick has one request
   (Platform.expand_event), so they never hold together in one tick either. The
   checkers do not know that of views they do not see into (a route's view is the
   subject of its own answers, so it stays a view), and an update read from one
   route and another from a second route, or a reply from a route and its #bad,
   are then two facts that could clash. So a rule that reads a route's view also
   reads that the other routes' views (and its own #bad) do not hold, where it
   does not name the request (an update from a route's values). On the ticks
   the platform runs these say nothing new; the checker proves the result. *)
let route_exclusions (written : decl list) (decls : decl list) : decl list =
  let routes = List.filter_map (function DRoute (m, segs, form, name, _) -> Some (m, segs, form, name) | _ -> None) written in
  if routes = [] then decls
  else
    let disjoint (m1, s1, _, _) (m2, s2, _, _) =
      m1 <> m2 || List.length s1 <> List.length s2
      || List.exists2 (fun a b -> match (a, b) with RLit x, RLit y -> x <> y | _ -> false) s1 s2
    in
    let nparams (_, segs, form, _) = List.length (List.filter (function RParam _ -> true | RLit _ -> false) segs) + List.length form in
    let ncarried (_, segs, _, _) = List.length (List.filter (function RParam (_, TyStr) -> true | _ -> false) segs) in
    let declared n = List.exists (function DRel (_, n', _, _) -> n' = n | _ -> false) decls in
    (* each route's views and their arities *)
    let views ((_, _, _, name) as r) =
      (name, 1 + nparams r)
      :: (if declared (name ^ "#bad") then [ (name ^ "#bad", 1 + ncarried r) ] else [])
      @ if declared (name ^ "#bad_raw") then [ (name ^ "#bad_raw", 1 + ncarried r + nparams r) ] else []
    in
    let route_of v = List.find_opt (fun r -> List.mem_assoc v (views r)) routes in
    let own = List.concat_map (fun r -> List.map fst (views r)) routes @ [ "unrouted"; "unrouted#req"; "route#any" ] in
    let extra p body =
      List.concat_map
        (function
          (* only where the rule does not name the request (an update from a route's
             values): a reply that names it is answered for its own route, and the
             answers checker would have to show the others do not hold *)
          | LExpr { e = ECall (v, { e = EWild; _ } :: _); _ } -> (
              match route_of v with
              | None -> []
              | Some r ->
                  let rid' = { e = EWild; pos = p } in
                  let wild = { e = EWild; pos = p } in
                  let others =
                    List.concat_map (fun s -> if s == r then [] else if disjoint r s then views s else []) routes
                    @ List.filter (fun (n, _) -> n <> v) (views r)
                  in
                  List.map (fun (n, ar) -> LNot (n, rid' :: List.init (ar - 1) (fun _ -> wild), p)) others)
          | _ -> [])
        body
    in
    let has body l = List.exists (fun l' -> l' = l) body in
    List.map
      (function
        | DRule (nx, h, body) when not (List.mem h.hname own) ->
            let add = List.fold_left (fun acc l -> if has body l || has acc l then acc else acc @ [ l ]) [] (extra h.hpos body) in
            if add = [] then DRule (nx, h, body) else DRule (nx, h, body @ add)
        | d -> d)
      decls

(* The requirements report: for each state relation, what keeps its facts
   across ticks, what wins when an update and a delete meet, its key, and the
   properties about it; for requests and routes, whether each is answered and
   the properties about who may run it; and the keys of outputs. Each is
   proved, checked on every tick (monitored), or not declared at all: the
   undeclared ones are flagged (true), since nothing checks what was never
   said. Authorization is whatever the program states as properties: the
   report lists them, and says when there are none. *)
let requirements_report ~written ~rels ~rules ~keys ~proved_keys ~key_text ~answers ~proved_answers ~answer_text ~prop_report
    ~next_report =
  let role r = Option.map (fun ri -> ri.role) (List.assoc_opt r rels) in
  let status_key k = if List.mem k proved_keys then "proved" else "checked on every tick" in
  let key_of r =
    match List.find_opt (fun (n, _) -> n = r) keys with
    | Some k -> Printf.sprintf "key %s: %s" (key_text k) (status_key k)
    | None -> "no key"
  in
  let props_on ~next r =
    let ds = List.filter (fun ((d : prop_decl), _) -> d.prel = r) (if next then next_report else prop_report) in
    (* the compiler's own (a route's shape, a refinement) say nothing of who may *)
    let ds =
      List.filter
        (fun ((d : prop_decl), _) ->
          let t = d.ptext and sub = " request (route " in
          let n = String.length sub in
          let rec has_at i = i + n <= String.length t && (String.sub t i n = sub || has_at (i + 1)) in
          not (has_at 0))
        ds
    in
    List.map (fun ((d : prop_decl), _) -> Printf.sprintf "line %s, proved: %s" (show_line d.ppos) d.ptext) ds
  in
  let answered src =
    match List.filter (fun (s, _, _) -> s = src) answers with
    | [] ->
        (match List.find_opt (fun ((s, _, targets) as a) -> s = "request" &&
          List.mem a proved_answers && targets <> [] &&
          List.for_all (fun (r, _) -> List.mem r ["response"; "redirect"; "page_response"]) targets) answers with
         | Some a -> false, "covered by " ^ answer_text a ^ ": proved"
         | None -> true, "NOT DECLARED: nothing says it gets a reply")
    | l ->
        ( false,
          String.concat "; "
            (List.map
               (fun a -> answer_text a ^ ": " ^ if List.mem a proved_answers then "proved" else "checked on every tick")
               l) )
  in
  let states = List.filter_map (fun (n, ri) -> if ri.role = RState && not (String.contains n '#') then Some n else None) rels in
  let has f = List.exists f written in
  let state_line r =
    let next_rules = List.filter (fun ((ru : C.rule), _) -> ru.C.head = r && ru.C.rwhen = C.Next) rules in
    let kept = has (function DKeep (n, _) -> n = r | _ -> false) in
    let rebuilt = has (function DRebuild (n, _) -> n = r | _ -> false) in
    let owners = List.filter_map (function DOwn (n, _, o, _, _, _) when n = r -> Some o | _ -> None) written in
    let clears =
      List.filter_map
        (function
          | DClear (n, _, t, _) when n = r ->
              let s = String.trim t in
              Some (if String.ends_with ~suffix:"." s then String.sub s 0 (String.length s - 1) else s)
          | _ -> None)
        written
    in
    let ttls =
      List.filter_map
        (function DTtl (n, ms, col, _, _) when n = r -> Some (Printf.sprintf "ttl %s by %s" (Z.to_string ms) col) | _ -> None)
        written
    in
    let life_note =
      match clears @ ttls with
      | [] -> ""
      | xs -> "; lifetimes: " ^ String.concat ", " xs
    in
    let undeclared, retention =
      if kept && owners <> [] then
        ( false,
          Printf.sprintf "keep while its owner%s stay%s (own: every fact is carried over while no update or delete accepted takes it and %s; proved: every new fact has its owner in the new state)"
            (if List.length owners = 1 then "" else "s")
            (if List.length owners = 1 then "s" else "")
            (String.concat " and " (List.map (fun o -> o ^ "#next has its key") owners)) )
      else if kept then (false, "keep (proved: every fact no update or delete accepted is carried over, Keep.tick_keeps)")
      else if rebuilt then (false, "rebuild (only what its rules make each tick)")
      else if next_rules = [] then (true, "NONE: no rule carries its facts over, so it is empty after every tick")
      else
        ( false,
          Printf.sprintf "%d next rule%s written by hand (what survives a tick is what they make; no keep R. to prove it)"
            (List.length next_rules)
            (if List.length next_rules = 1 then "" else "s") )
    in
    let ops k =
      let rec has_op = function
        | DUpdate (k', h, _) -> k' = k && h.hname = r
        | DFirst (_, ds, _) -> List.exists has_op ds
        | DClear (n, _, _, _) | DTtl (n, _, _, _, _) -> k = "delete" && n = r
        | _ -> false
      in
      List.exists has_op written
    in
    let conflicts =
      match List.find_map (function DPrefer (k, n, _) when n = r -> Some k | _ -> None) written with
      | Some k -> [ "an update and a delete of one key: prefer " ^ k ]
      | None when (ops "update" || ops "upsert") && ops "delete" -> [ "an update and a delete of one key: proved never to meet" ]
      | None -> []
    in
    let across = props_on ~next:true r and always = props_on ~next:false r in
    ( undeclared,
      Printf.sprintf "state %s: retention: %s%s; %s%s; properties: %s" r retention life_note (key_of r)
        (String.concat "" (List.map (fun c -> "; " ^ c) conflicts))
        (match always @ across with [] -> "none stated" | l -> String.concat "; " l) )
  in
  let routes = List.filter_map (function DRoute (m, segs, form, name, _) -> Some (m, segs, form, name) | _ -> None) written in
  let route_line (m, segs, form, name) =
    let path = "/" ^ String.concat "/" (List.map (function RLit s -> s | RParam (x, t) -> "{" ^ x ^ ": " ^ show_sty t ^ "}") segs) in
    let form = if form = [] then "" else " form(" ^ String.concat ", " (List.map (fun (f, t) -> f ^ ": " ^ show_sty t) form) ^ ")" in
    let u1, a = answered name in
    let bad = if List.exists (fun (s, _, _) -> s = name ^ "#bad") answers then [ "malformed: " ^ snd (answered (name ^ "#bad")) ] else [] in
    let who = props_on ~next:false name in
    ( u1,
      Printf.sprintf "route %s %s%s => %s: %s%s; who may run it: %s" m path form name a
        (String.concat "" (List.map (fun b -> "; " ^ b) bad))
        (match who with [] -> "no property stated (anyone who sends the request)" | l -> String.concat "; " l) )
  in
  let requests =
    if role "request" <> Some RInput then []
    else if routes = [] then [ (let u, a = answered "request" in (u, "requests: " ^ a)) ]
    else List.map route_line routes @ [ (let u, a = answered "unrouted" in (u, "requests of no route's shape: " ^ a)) ]
  in
  let outputs =
    List.filter_map
      (fun (n, ri) -> if ri.role = ROutput && List.mem_assoc n keys then Some (false, "output " ^ n ^ ": " ^ key_of n) else None)
      rels
  in
  List.map state_line states @ requests @ outputs

(* ---------- formulas over facts in rule bodies ----------

   A body literal may combine facts, and conditions, with &&, ||, not and
   parentheses:

     ok(x) :- a(x) || b(x), c(x).          ok(x) :- a(x), c(x).   ok(x) :- b(x), c(x).
     ok(x) :- req(x), not (a(x), b(x)).    ok(x) :- req(x), not ok#not1(x).   ok#not1(x) :- a(x), b(x).

   This pass turns such bodies into ordinary rules right after parsing, so every
   later pass, every checker and the proved core see only rules one could have
   written by hand. Nothing here is trusted: what it makes is checked like any
   other rule.

   - The literal is put in disjunctive normal form: && binds tighter than ||,
     the comma between literals is looser than both, and each alternative keeps
     the order things were written in (so a variable is bound left to right as
     before). The rule becomes one rule per alternative of its body (an update,
     one update each). A part with no facts in it, like [x > 1 || y > 2], stays
     one condition.
   - not of a fact is the usual negated literal; not (A || B) is not A, not B.
   - not of anything else reads a view [ROOT#notN] that holds when the group
     does. Its columns are the group's variables bound before the not. When
     some alternative of the group does not bind them itself, the view's rules
     start with the literals before the not.
   - A head with collect or an aggregate must make one group fact, so its
     alternatives go into a view [ROOT#orN] whose columns are the variables
     every alternative binds, and the head reads that view.

   ROOT is the head relation of the rule written. The views' column types are
   inferred once relations are known ([formula_view_types]). *)

(* the views made here, inner ones first: each one's types can be inferred
   from its first rule once the views it reads have theirs *)
let formula_views : string list ref = ref []

let max_alternatives = 64

let expand_formulas (decls : decl list) : decl list =
  formula_views := [];
  let counter = ref 0 in
  let fn_names =
    builtin_names @ [ "ok"; "err"; "safe_div"; "safe_mod" ]
    @ List.concat_map
        (function
          | DFn (n, _, _, _, _) | DNominal (n, _, _, _) -> [ n ]
          | DUnion (_, cs, _) -> List.map fst cs
          | _ -> [])
        decls
  in
  let cases = List.concat_map (function DEnum (_, cs, _) -> cs | DUnion (_, cs, _) -> List.map fst cs | _ -> []) decls in
  let is_rel f = not (List.mem f fn_names) && not (String.length f > 0 && f.[0] = '%') in
  let rec has_atom (e : expr) =
    match e.e with
    | ECall (f, args) -> is_rel f || List.exists has_atom args
    | EUn ("not", _) -> true
    | EUn (_, a) | EProj (a, _) | EField (a, _) | EOk (_, a) | EErr (_, a) | EOkInfer a | EErrInfer a | ENamed (_, a) -> has_atom a
    | EBin (_, a, b) | ELet (_, a, b) -> has_atom a || has_atom b
    | ETuple es | EList es -> List.exists has_atom es
    | EIf (a, b, d) | EFold (a, b, _, _, d) | EFoldl (a, b, _, _, d) | EMatch (a, b, _, d) -> has_atom a || has_atom b || has_atom d
    | ERecord fs -> List.exists (fun (_, x) -> has_atom x) fs
    | EWith (a, fs) -> has_atom a || List.exists (fun (_, x) -> has_atom x) fs
    | EMatchCases (a, cs) -> has_atom a || List.exists (fun (_, _, x, _) -> has_atom x) cs
    | EInt _ | EStr _ | EBool _ | EUnit | EVar _ | EWild | ERest | ENil _ | ENone _ | ENoneInfer -> false
  in
  (* a literal that is a formula: facts combined, rather than one fact or a condition *)
  let is_formula (e : expr) = has_atom e && (match e.e with ECall (r, _) -> not (is_rel r) | _ -> true) in
  (* the variables an expression reads, first occurrence first, with where *)
  let vars_of (e : expr) : (string * pos) list =
    let acc = ref [] in
    let rec go bound (e : expr) =
      let g = go bound in
      match e.e with
      | EVar x ->
          if not (List.mem x bound || List.mem x cases || List.mem_assoc x !acc) then acc := (x, e.pos) :: !acc
      | ECall (_, a) | ETuple a | EList a -> List.iter g a
      | EBin (_, a, b) -> g a; g b
      | EUn (_, a) | EProj (a, _) | EField (a, _) | EOk (_, a) | EErr (_, a) | EOkInfer a | EErrInfer a | ENamed (_, a) -> g a
      | EIf (a, b, d) -> g a; g b; g d
      | ELet (x, a, b) -> g a; go (x :: bound) b
      | EFold (a, b, x, y, d) | EFoldl (a, b, x, y, d) -> g a; g b; go (x :: y :: bound) d
      | EMatch (a, b, x, d) -> g a; g b; go (x :: bound) d
      | EMatchCases (a, cs) -> g a; List.iter (fun (_, xs, x, _) -> go (xs @ bound) x) cs
      | ERecord fs -> List.iter (fun (_, x) -> g x) fs
      | EWith (a, fs) -> g a; List.iter (fun (_, x) -> g x) fs
      | EInt _ | EStr _ | EBool _ | EUnit | EWild | ERest | ENil _ | ENone _ | ENoneInfer -> ()
    in
    go [] e;
    List.rev !acc
  in
  let plain_var (a : expr) = match a.e with EVar x when not (List.mem x cases) -> Some x | _ -> None in
  (* what a literal binds, given what is bound before it *)
  let binds bound = function
    | LExpr { e = ECall (r, args); _ } when is_rel r ->
        List.sort_uniq compare
          (List.filter_map (fun a -> match plain_var a with Some x when not (List.mem x bound) -> Some x | _ -> None) args)
    | LBind (x, _, _) when not (List.mem x bound) -> [ x ]
    | LSome (xs, _, _) | LOk (xs, _, _) | LErr (xs, _, _) | LIn (xs, _, _) ->
        List.filter (fun x -> x <> "_" && not (List.mem x bound)) xs
    | _ -> []
  in
  let binds_all lits = List.fold_left (fun bound l -> bound @ binds bound l) [] lits in
  (* what a literal reads, which must be bound before it *)
  let uses = function
    | LExpr { e = ECall (r, args); _ } when is_rel r ->
        List.concat_map (fun a -> match plain_var a with Some _ -> [] | None -> vars_of a) args
    | LNot (_, args, _) -> List.concat_map vars_of args
    | LBind (_, e, _) | LSome (_, e, _) | LOk (_, e, _) | LErr (_, e, _) | LIn (_, e, _) | LExpr e -> vars_of e
  in
  let product p xs ys =
    let r = List.concat_map (fun x -> List.map (fun y -> x @ y) ys) xs in
    if List.length r > max_alternatives then
      error p "this body has more than %d alternatives (each || multiplies them); name parts of it as views" max_alternatives;
    r
  in
  (* a formula's alternatives, each a list of literals; [not] of a group is
     left as [LExpr (not g)] to be made a view where its context is known *)
  let rec dnf (e : expr) : literal list list =
    if not (has_atom e) then [ [ LExpr e ] ]
    else
      match e.e with
      | EBin ("||", a, b) ->
          let r = dnf a @ dnf b in
          if List.length r > max_alternatives then
            error e.pos "this body has more than %d alternatives; name parts of it as views" max_alternatives;
          r
      | EBin ("&&", a, b) -> product e.pos (dnf a) (dnf b)
      | ETuple es -> List.fold_left (fun acc x -> product e.pos acc (dnf x)) [ [] ] es
      | ECall (r, args) when is_rel r -> (
          match List.find_opt has_atom args with
          | Some a -> error a.pos "a fact's arguments are values; a fact (or not) cannot be one"
          | None -> [ [ LExpr e ] ])
      | EUn ("not", g) when not (has_atom g) ->
          error e.pos "not takes facts, like not form(rid, \"title\", _) or not (a(x), b(x)); for a condition write !(...)"
      | EUn ("not", g) -> neg e.pos g
      | EUn ("!", _) -> error e.pos "! is for conditions; to say that facts are absent write not, like not a(x) or not (a(x), b(x))"
      | _ ->
          error e.pos
            "facts combine only with &&, || and not (and parentheses); this one is inside another expression"
  and neg p (g : expr) : literal list list =
    match g.e with
    | ECall (r, args) when is_rel r -> (
        match List.find_opt has_atom args with
        | Some a -> error a.pos "a fact's arguments are values; a fact (or not) cannot be one"
        | None -> [ [ LNot (r, args, p) ] ])
    | EBin ("||", a, b) ->
        (* not (a || b) is not a, not b *)
        let part x = if has_atom x then neg p x else [ [ LExpr { e = EUn ("!", x); pos = x.pos } ] ] in
        product p (part a) (part b)
    | _ -> [ [ LExpr { e = EUn ("not", g); pos = p } ] ]
  in
  let extra = ref [] in
  let before_rule = ref 0 in
  let var p x = { e = EVar x; pos = p } in
  let view name cols p rules =
    formula_views := !formula_views @ [ name ];
    extra := !extra @ (DRel (RView, name, List.map (fun v -> (v, TyUnit)) cols, p) :: rules)
  in
  (* the rules a rule written [mk h lits] stands for *)
  let rec expand ~root (mk : head -> literal list -> decl) (h : head) (lits : literal list) : decl list =
    if not (List.exists (function LExpr e -> is_formula e | _ -> false) lits) then [ mk h lits ]
    else begin
      let alts = List.map (function LExpr e when is_formula e -> dnf e | l -> [ [ l ] ]) lits in
      let ds = List.fold_left (fun acc a -> product h.hpos acc a) [ [] ] alts in
      (* each not of a group, as a view, given what comes before it *)
      let resolve (d : literal list) : literal list =
        let rec go bound before = function
          | [] -> List.rev before
          | LExpr { e = EUn ("not", g); pos } :: rest ->
              let vs = List.filter_map (fun (x, _) -> if List.mem x bound then Some x else None) (vars_of g) in
              let self = List.for_all (fun b -> let bb = binds_all b in List.for_all (fun v -> List.mem v bb) vs) (dnf g) in
              incr counter;
              if !counter - !before_rule > max_not_views then
                error pos "this rule needs more than %d views for its nots of groups (each || doubles them): name parts of it as views" max_not_views;
              let name = root ^ "#not" ^ string_of_int !counter in
              let hh = { hname = name; hargs = List.map (var pos) vs; hagg = None; hpos = pos } in
              let body = (if self then [] else List.rev before) @ [ LExpr g ] in
              let rules = expand ~root (fun h b -> DRule (false, h, b)) hh body in
              view name vs pos rules;
              go bound (LNot (name, List.map (var pos) vs, pos) :: before) rest
          | l :: rest -> go (bound @ binds bound l) (l :: before) rest
        in
        go [] [] d
      in
      let ds = List.map resolve ds in
      (* a variable the rest of the rule reads must be bound on every side of an || *)
      (if List.length ds > 1 then
         let somewhere = List.concat_map binds_all ds in
         List.iter
           (fun d ->
             let bound = ref [] in
             let check xs =
               List.iter
                 (fun (x, q) ->
                   if (not (List.mem x !bound)) && List.mem x somewhere then
                     error q
                       "%s is bound on one side of || but not on another: each alternative must bind the variables the \
                        rest of the rule uses (bind %s on every side, or before the ||)"
                       x x)
                 xs
             in
             List.iter (fun l -> check (uses l); bound := !bound @ binds !bound l) d;
             check (List.concat_map vars_of h.hargs @ match h.hagg with Some a -> vars_of a | None -> []))
           ds);
      match (h.hagg, ds) with
      | _, [ d ] -> [ mk h d ]
      | None, _ -> List.map (mk h) ds
      | Some _, d0 :: _ ->
          (* one group fact: the alternatives go into a view, which the head reads *)
          let all = List.map binds_all ds in
          let common = List.filter (fun x -> List.for_all (List.mem x) all) (binds_all d0) in
          incr counter;
          let name = root ^ "#or" ^ string_of_int !counter in
          let p = h.hpos in
          let hh = { hname = name; hargs = List.map (var p) common; hagg = None; hpos = p } in
          view name common p (List.map (fun d -> DRule (false, hh, d)) ds);
          [ mk h [ LExpr { e = ECall (name, List.map (var p) common); pos = p } ] ]
      | Some _, [] -> [ mk h [] ]
    end
  in
  let out =
    List.concat_map
      (function
        | DRule (next, h, lits) -> before_rule := !counter; expand ~root:h.hname (fun h b -> DRule (next, h, b)) h lits
        | DUpdate (kind, h, lits) -> before_rule := !counter; expand ~root:h.hname (fun h b -> DUpdate (kind, h, b)) h lits
        | d -> [ d ])
      decls
  in
  out @ !extra

(* the column types of the views [expand_formulas] made, from their first rules *)
let formula_view_types (c0 : ctx) (decls : decl list) : (string * rel_info) list =
  List.fold_left
    (fun rels name ->
      let c = { c0 with rels; fresh = 0; calling = [] } in
      match List.find_map (function DRule (_, h, b) when h.hname = name -> Some (h, b) | _ -> None) decls with
      | None -> rels
      | Some (h, body) ->
          let _, env = elab_body c body in
          let cols =
            match List.assoc_opt name rels with
            | Some ri -> List.map2 (fun (cn, _) a -> (cn, snd (elab c env a))) ri.cols h.hargs
            | None -> []
          in
          List.map (fun (n, ri) -> if n = name then (n, { ri with cols }) else (n, ri)) rels)
    c0.rels !formula_views

(* ---------- named columns: [automation(id: a, prio: p, ..)] ---------- *)

(* The edit distance of two names (for "did you mean"). *)
let edit_distance a b =
  let la = String.length a and lb = String.length b in
  let d = Array.make_matrix (la + 1) (lb + 1) 0 in
  for i = 0 to la do d.(i).(0) <- i done;
  for j = 0 to lb do d.(0).(j) <- j done;
  for i = 1 to la do
    for j = 1 to lb do
      let c = if a.[i - 1] = b.[j - 1] then 0 else 1 in
      d.(i).(j) <- min (min (d.(i - 1).(j) + 1) (d.(i).(j - 1) + 1)) (d.(i - 1).(j - 1) + c)
    done
  done;
  d.(la).(lb)

(* The columns of every relation a program declares, by name: declared relations,
   messages, shared copies, module parameters, outbound requests (and their replies)
   and the views of routes. *)
let named_columns (decls : decl list) : (string, string list) Hashtbl.t =
  let t = Hashtbl.create 64 in
  let add n cols = if not (Hashtbl.mem t n) then Hashtbl.replace t n cols in
  List.iter
    (function
      | DRel (_, n, cols, _) | DShared (n, cols, _) | DParam (n, cols, _) -> add n (List.map fst cols)
      | DMsg (_, peer_client, n, fields, _) ->
          add n (("rid" :: (if peer_client then [ "conn" ] else [])) @ List.map fst fields)
      | DNet nd ->
          let free = List.filter_map (fun (f, nf, _) -> match nf with NFree _ -> Some f | NFixed _ -> None) nd.nfields in
          add nd.nname ("rid" :: free);
          add (nd.nname ^ "_reply") (("rid" :: free) @ [ "status"; "body" ]);
          (match nd.nstream with
           | None ->
               Option.iter (fun (fs, _) -> add (nd.nname ^ "_data") (("rid" :: free) @ List.map (fun jf -> jf.jname) fs)) nd.nreply
           | Some _ ->
               add (nd.nname ^ "_chunk") (("rid" :: free) @ [ "seq"; "status"; "body" ]);
               add (nd.nname ^ "_stop") ("rid" :: free);
               Option.iter
                 (fun (fs, _) -> add (nd.nname ^ "_event") (("rid" :: free) @ ("seq" :: List.map (fun jf -> jf.jname) fs)))
                 nd.nreply)
      | DRoute (_, segs, form, n, _) ->
          add n ("rid" :: (List.filter_map (function RParam (x, _) -> Some x | RLit _ -> None) segs @ List.map fst form))
      | _ -> ())
    decls;
  t

let has_named (args : expr list) = List.exists (fun (a : expr) -> match a.e with ENamed _ | ERest -> true | _ -> false) args

(* [args] of an atom of [rel] in column order: positional arguments first, then
   [col: e] for any column, then [..] for every column not given yet ([_]). [head]:
   the atom makes facts, so it gives every column and [..] is an error. [agg]: the
   head's aggregate, which is its last column. *)
let place_named cols_of ~head ?agg (rel : string) (p : pos) (args : expr list) : expr list * expr option =
  let named_agg = match agg with Some { e = ENamed _; _ } -> true | _ -> false in
  if not (has_named args || named_agg) then (args, agg)
  else
    let cols =
      match Hashtbl.find_opt cols_of rel with
      | Some cols -> cols
      | None ->
          error p "%s has no declared columns to name: named columns (col: e) and .. are for relations the program declares"
            rel
    in
    let agg =
      match agg with
      | Some ({ e = ENamed (f, g); _ } as a) ->
          let last = List.nth cols (List.length cols - 1) in
          if f <> last then error a.pos "the aggregate of %s makes its last column, %s: write %s: ..." rel last last;
          Some g
      | a -> a
    in
    let ncols = List.length cols - if agg <> None then 1 else 0 in
    let cols = List.filteri (fun i _ -> i < ncols) cols in
    let rec split acc = function
      | ({ e = ENamed _ | ERest; _ } :: _) as rest -> (List.rev acc, rest)
      | a :: rest -> split (a :: acc) rest
      | [] -> (List.rev acc, [])
    in
    let positional, rest = split [] args in
    let npos = List.length positional in
    if npos > ncols then error p "%s has %d columns but is given %d before its named ones" rel ncols npos;
    let given = Hashtbl.create 8 in
    List.iteri (fun i a -> Hashtbl.replace given (List.nth cols i) a) positional;
    let rec walk saw_rest = function
      | [] -> saw_rest
      | ({ e = ERest; _ } as a) :: more ->
          if head then error a.pos "a fact of %s that a rule makes needs every column: .. is for atoms a rule reads" rel;
          if more <> [] then error a.pos ".. comes last: it stands for the columns not given before it";
          walk true more
      | ({ e = ENamed (f, v); _ } as a) :: more ->
          if not (List.mem f cols) then begin
            let close = List.filter (fun c -> edit_distance c f <= max 1 (String.length f / 3)) cols in
            error a.pos "%s has no column %s%s (its columns: %s)" rel f
              (match close with c :: _ -> Printf.sprintf "; did you mean %s?" c | [] -> "")
              (String.concat ", " cols)
          end;
          if Hashtbl.mem given f then begin
            let rec index i = function [] -> None | c :: cs -> if c = f then Some i else index (i + 1) cs in
            error a.pos "the column %s of %s is given twice%s" f rel
              (match index 0 cols with
              | Some i when i < npos -> Printf.sprintf " (it is column %d, given by position)" (i + 1)
              | _ -> "")
          end;
          Hashtbl.replace given f v;
          walk saw_rest more
      | (a : expr) :: _ ->
          error a.pos "a positional argument of %s comes after a named one: name it (col: e) or move it first" rel
    in
    let saw_rest = walk false rest in
    let missing = List.filter (fun c -> not (Hashtbl.mem given c)) cols in
    if missing <> [] && not saw_rest then
      error p "%s is missing the column%s %s%s" rel
        (if List.length missing > 1 then "s" else "")
        (String.concat ", " missing)
        (if head then "" else " (end with .. to match any value in the columns not named)");
    (List.map (fun c -> match Hashtbl.find_opt given c with Some v -> v | None -> { e = EWild; pos = p }) cols, agg)

(* A case of an enum is a constant wherever it is read, so it cannot also name a value.
   [Admin = role(u)] would name the role and test nothing, where Admin == role(u) was
   meant; [always grant(rid, Admin) => ok(Admin)] would be about every grant and one
   constant. So a case where a rule, function, let, fold, match or property names a
   value is an error. *)
let no_case_names (decls : decl list) : decl list =
  let cases = List.concat_map (function DEnum (_, cs, _) -> cs | DUnion (_, cs, _) -> List.map fst cs | _ -> []) decls in
  let own p x =
    if List.mem x cases then
      error p "%s is a case of an enum, a constant, so it cannot name a value here: test for it with ==, or start the name with a small letter" x
  in
  let rec ex (e : expr) : expr =
    (match e.e with
     | ELet (x, _, _) | EMatch (_, _, x, _) -> own e.pos x
     | EFold (_, _, x, acc, _) | EFoldl (_, _, x, acc, _) -> own e.pos x; own e.pos acc
     | EMatchCases (_, cs) -> List.iter (fun (_, xs, _, q) -> List.iter (own q) xs) cs
     | _ -> ());
    map_expr_children ex e
  in
  let see e = ignore (ex e) in
  let lit = function
    | LNot (_, args, _) -> List.iter see args
    | LBind (x, e, p) -> own p x; see e
    | LSome (xs, e, p) | LOk (xs, e, p) | LErr (xs, e, p) | LIn (xs, e, p) -> List.iter (own p) xs; see e
    | LExpr e -> see e
  in
  let head h = List.iter see h.hargs; Option.iter see h.hagg in
  let rec check = function
    | DRule (_, h, lits) | DUpdate (_, h, lits) -> head h; List.iter lit lits
    | DFirst (_, ds, _) -> List.iter check ds
    | DClear (_, trig, _, _) -> see trig
    | DAnswersElse (_, _, _, h, _) -> head h
    | DFn (_, _, ps, body, p) -> List.iter (fun (x, _) -> own p x) ps; see body
    | DProp pd ->
        List.iter (fun (a : expr) -> match a.e with EVar x -> own a.pos x | _ -> ()) pd.pargs;
        see pd.prhs
    | DNominal (_, _, pred, _) -> Option.iter see pred
    | DChecked (d, _) -> check d
    | _ -> ()
  in
  if cases <> [] then List.iter check decls;
  decls

(* Every atom with named columns or [..] as the plain atom it stands for, in column
   order with [_] for the columns [..] leaves out. Only notation: nothing after this
   sees a name. *)
(* A program's pages as rules (Parser.template_rules), each part a tag names
   written out where it stands. Once modules are expanded: a part may come
   from a file the program uses. *)
let expand_pages (decls : decl list) : decl list =
  let parts = List.filter_map (function DPart (n, ps, body, p) -> Some (n, (ps, body, p)) | _ -> None) decls in
  List.iteri
    (fun i (n, (_, _, p)) ->
      if List.exists (fun (m, _) -> m = n) (List.filteri (fun j _ -> j < i) parts) then
        error p "there is already a part called %s" n)
    parts;
  (* the names in a part that are not its variables: enum cases and constants *)
  let globals =
    List.concat_map
      (function
        | DEnum (_, cases, _) -> cases
        | DUnion (_, cases, _) -> List.map fst cases
        | DParamConst (n, _, _, _) -> [ n ]
        | _ -> [])
      decls
  in
  let is_var x = x <> "_" && not (List.mem x globals) in
  let table = List.map (fun (n, (ps, body, _)) -> (n, (List.map fst ps, body))) parts in
  let widgets = List.exists (function DWidget _ -> true | _ -> false) decls in
  List.concat_map
    (function
      | DPage (items, p) -> Parser.template_rules ~parts:table ~widgets ~is_var p items
      | DPart _ -> []
      | d -> [ d ])
    decls

let resolve_named (decls : decl list) : decl list =
  let cols_of = named_columns decls in
  let atom ?(head = false) rel p args = fst (place_named cols_of ~head rel p args) in
  let rec ex (e : expr) : expr =
    let r = ex in
    let d =
      match e.e with
      | ECall (n, args) -> ECall (n, List.map r (atom n e.pos args))
      | ENamed (f, _) -> error e.pos "%s: ... names a column of a relation: it is only an argument of an atom" f
      | ERest -> error e.pos ".. stands for a relation's other columns: it only ends an atom's arguments"
      | EBin (o, a, b) -> EBin (o, r a, r b)
      | EUn (o, a) -> EUn (o, r a)
      | ETuple es -> ETuple (List.map r es)
      | EProj (a, i) -> EProj (r a, i)
      | EList es -> EList (List.map r es)
      | EIf (a, b, c) -> EIf (r a, r b, r c)
      | ELet (x, a, b) -> ELet (x, r a, r b)
      | EFold (l, i, x, acc, b) -> EFold (r l, r i, x, acc, r b)
    | EFoldl (l, i, x, acc, b) -> EFoldl (r l, r i, x, acc, r b)
      | ERecord fs -> ERecord (List.map (fun (k, v) -> (k, r v)) fs)
      | EField (a, k) -> EField (r a, k)
      | EWith (a, fs) -> EWith (r a, List.map (fun (k, v) -> (k, r v)) fs)
      | EMatch (a, b, x, c) -> EMatch (r a, r b, x, r c)
      | EMatchCases (a, cs) -> EMatchCases (r a, List.map (fun (k, vs, b, q) -> (k, vs, r b, q)) cs)
      | EOk (t, a) -> EOk (t, r a)
      | EErr (t, a) -> EErr (t, r a)
      | EOkInfer a -> EOkInfer (r a)
      | EErrInfer a -> EErrInfer (r a)
      | (EInt _ | EStr _ | EBool _ | EUnit | EVar _ | EWild | ENil _ | ENone _ | ENoneInfer) as x -> x
    in
    { e with e = d }
  in
  let lit = function
    | LNot (n, args, p) -> LNot (n, List.map ex (atom n p args), p)
    | LBind (x, e, p) -> LBind (x, ex e, p)
    | LSome (xs, e, p) -> LSome (xs, ex e, p)
    | LOk (xs, e, p) -> LOk (xs, ex e, p)
    | LErr (xs, e, p) -> LErr (xs, ex e, p)
    | LIn (xs, e, p) -> LIn (xs, ex e, p)
    | LExpr e -> LExpr (ex e)
  in
  let head ?(rest_ok = false) h =
    let args, agg = place_named cols_of ~head:(not rest_ok) ?agg:h.hagg h.hname h.hpos h.hargs in
    { h with hargs = List.map ex args; hagg = Option.map ex agg }
  in
  let rec decl = function
    | DRule (nx, h, lits) -> DRule (nx, head h, List.map lit lits)
    | DUpdate (k, h, lits) ->
        (* [delete R(k, _)]: a delete names only the key, so it may end with .. *)
        DUpdate (k, head ~rest_ok:(k = "delete") h, List.map lit lits)
    | DFirst (opt_r, ds, p) -> DFirst (opt_r, List.map decl ds, p)
    | DClear (n, trig, t, p) -> DClear (n, ex trig, t, p)
    | DInit (n, es, p) -> DInit (n, List.map ex (atom ~head:true n p es), p)
    | DFn (n, tps, ps, body, p) -> DFn (n, tps, ps, ex body, p)
    | DChecked (d, p) -> DChecked (decl d, p)
    | DAnswersElse (s, k, ts, h, p) -> DAnswersElse (s, k, ts, head h, p)
    | DProp pd -> DProp { pd with pargs = List.map ex (atom pd.prel pd.ppos pd.pargs); prhs = ex pd.prhs }
    | DEventually ld ->
        DEventually
          { ld with
            largs = List.map ex (atom ld.lrel ld.lpos ld.largs);
            lconds = List.map ex ld.lconds;
            lgoals = List.map (fun (g, es, q) -> (g, List.map ex (atom g q es), q)) ld.lgoals;
            ldeadline = ex ld.ldeadline }
    | d -> d
  in
  List.map decl decls

(* Normalize selected input columns. Keep the declaration as a contract:
   the verified entry checker establishes it before any rule is evaluated. *)
let checked_inputs decls =
  let inputs = List.filter_map (function
    | DRel (RInput, n, cs, _) -> Some (n, List.map fst cs)
    | DMsg (true, client, n, cs, _) -> Some (n, "rid" :: (if client then ["conn"] else []) @ List.map fst cs)
    | _ -> None) decls in
  List.concat_map (function
    | DChecked (DProp d, p) ->
        if d.pnext then error p "checked input conditions describe this tick, not next state";
        let cols = match List.assoc_opt d.prel inputs with
          | Some cs -> cs
          | None -> error p "checked conditions require an input relation; %s is not one" d.prel in
        let vars = List.filter_map (fun a -> match a.e with
          | EVar x -> Some x | EWild -> None
          | _ -> error a.pos "name the input columns with variables (or _); conditions go after =>") d.pargs in
        if List.length (List.sort_uniq compare vars) <> List.length vars then
          error p "a checked input condition names a column twice; compare its values after =>";
        let args = if List.length d.pargs = List.length cols then d.pargs
          else if List.length d.pargs < List.length cols && List.length vars = List.length d.pargs
                  && List.for_all (fun x -> List.mem x cols) vars then
            List.map (fun col -> { e = (if List.mem col vars then EVar col else EWild); pos = p }) cols
          else error p "%s has %d columns: name them all, or select columns by their declared names" d.prel (List.length cols) in
        [DChecked (DProp { d with pargs = args }, p)]
    | d -> [d]) decls

let compile_program ?(file = "") ?(browser = false) (src : string) : program =
  Hashtbl.reset timings;
  Ast.warnings := [];
  Ast.all_errors := [];
  inference_gave_up := [];
  fixes := [];
  let parsed = List.filter (function DTest _ -> false | _ -> true) (expand_uses file (Parser.parse_program src)) in
  let written0 = no_case_names (resolve_types (resolve_named (expand_pages (no_made_names parsed)))) in
  let written = default_keeps (expand_formulas (expand_first written0)) in
  no_constant_names (constant_fns written) written;
  let decls = desugar_updates written in
  let decls = expand_routes (declare_types decls) in
  let decls = if Sys.getenv_opt "OL_NO_EXCL" = None then route_exclusions written decls else decls in
  let decls = answers_else (checked_inputs (refinement_props decls)) in
  let decls = if Sys.getenv_opt "OL_NO_UNFOLD" = None then unfold_views decls else decls in
  let decls = if Sys.getenv_opt "OL_NO_TIE" = None then tie_ticks decls else decls in
  let decls = if Sys.getenv_opt "OL_NO_INLINE" = None then inline_binds decls else decls in
  let rels =
    List.fold_left
      (fun acc -> function
        | DMsg (incoming, peer_client, name, fields, p) ->
            (* a message is a relation: the tick (rid), on a server the
               connection (conn), then its fields *)
            if List.mem_assoc name acc then error p "%s is declared twice" name;
            List.iter
              (fun (cn, t) ->
                if cn = "rid" || cn = "conn" then
                  error p "a message's fields cannot be called rid or conn (those come first, implicitly)";
                match t with
                | TyInt | TyStr | TyBool -> ()
                | _ -> error p "message fields are int, str or bool; %s is a %s" cn (show_sty t))
              fields;
            let cols = ("rid", TyInt) :: ((if peer_client then [ ("conn", TyInt) ] else []) @ fields) in
            acc @ [ (name, { role = (if incoming then RInput else ROutput); cols; rpos = p }) ]
        | DNet n ->
            (* an outbound request is an output: the tick, then the fields the
               program fills in; its reply comes back on a later tick as the
               input NAME_reply: the tick, the same fields, the status and body *)
            (* a streamed reply (reply stream ...) comes in piece by piece: the
               input NAME_chunk is the tick, the request's fields, the piece's
               number (from 0), the reply's status and the piece; NAME_reply
               then ends the stream, and the output NAME_stop (the tick, the
               fields) closes it. Its JSON data is NAME_event, read from each
               piece, in place of NAME_data *)
            let streamed = n.nstream <> None in
            let reply = n.nname ^ "_reply" and data = n.nname ^ (if streamed then "_event" else "_data") in
            let chunk = n.nname ^ "_chunk" and stop = n.nname ^ "_stop" in
            List.iter
              (fun r ->
                if List.mem_assoc r acc then
                  error n.npos "%s is declared twice%s" r
                    (if r = n.nname then "" else Printf.sprintf " (the request %s declares it)" n.nname))
              ([ n.nname; reply ] @ (if n.nreply <> None then [ data ] else []) @ if streamed then [ chunk; stop ] else []);
            let free =
              List.filter_map
                (fun (f, nf, fp) ->
                  if List.mem f [ "rid"; "status"; "body" ] then
                    error fp "a request's fields cannot be called rid, status or body (its reply has those)";
                  if streamed && f = "seq" then
                    error fp "a streamed request's fields cannot be called seq (each piece of its reply has that)";
                  match nf with
                  | NFree ((TyInt | TyStr | TyBool) as t) -> Some (f, t)
                  | NFree t -> error fp "a request's fields are int, str or bool; %s is a %s" f (show_sty t)
                  | NFixed _ -> None)
                n.nfields
            in
            acc
            @ [ (n.nname, { role = ROutput; cols = ("rid", TyInt) :: free; rpos = n.npos });
                (reply, { role = RInput; cols = (("rid", TyInt) :: free) @ [ ("status", TyInt); ("body", TyStr) ]; rpos = n.npos }) ]
            @ (if streamed then
                 [ (chunk,
                    { role = RInput;
                      cols = (("rid", TyInt) :: free) @ [ ("seq", TyInt); ("status", TyInt); ("body", TyStr) ];
                      rpos = n.npos });
                   (stop, { role = ROutput; cols = ("rid", TyInt) :: free; rpos = n.npos }) ]
               else [])
            (* the reply's JSON data, when it has the declared fields: the tick,
               the request's fields, then the reply's *)
            @ (match n.nreply with
            | None -> []
            | Some (fs, rp) ->
                let names = List.map (fun jf -> jf.jname) fs in
                let scalar = function TyInt | TyStr | TyBool -> true | _ -> false in
                (* the parts of an element type: along the right spine of its
                   tuple, as (a, b, c) is (a, (b, c)) (Json.tuple_ty) *)
                let rec spine = function TyPair (a, b) -> a :: spine b | t -> [ t ] in
                List.iter
                  (fun jf ->
                    let f = jf.jname and t = jf.jty in
                    if f = "rid" || List.mem_assoc f free || (streamed && f = "seq") then
                      error rp "the reply's field %s has the name of a column of %s (rid, %sor a request field)" f data
                        (if streamed then "seq, " else "");
                    match (t, jf.jparts) with
                    | (TyInt | TyStr | TyBool), None -> ()
                    | (TyInt | TyStr | TyBool), Some _ ->
                        error rp "%s is a %s, not a list: it is read at a path, not from an array ([])" f (show_sty t)
                    | TyList _, None ->
                        error rp "%s is a list: say which array it is read from, %s: %s from PATH[] (or PATH[] (key, key) for each element's parts)" f f (show_sty t)
                    | TyList el, Some ps ->
                        let parts = spine el in
                        if not (List.for_all scalar parts) then
                          error rp "a list field's elements are int, str, bool or tuples of them; %s is a %s" f (show_sty t);
                        if List.length ps <> List.length parts then
                          error rp "%s's elements are %s, %d part%s, but %d path%s into each element %s given" f (show_sty el)
                            (List.length parts) (if List.length parts = 1 then "" else "s")
                            (List.length ps) (if List.length ps = 1 then "" else "s") (if List.length ps = 1 then "is" else "are")
                    | _ -> error rp "a reply's JSON fields are int, str, bool or lists of them; %s is a %s" f (show_sty t))
                  fs;
                List.iteri
                  (fun i f -> if List.mem f (List.filteri (fun j _ -> j < i) names) then error rp "the reply names %s twice" f)
                  names;
                [ (data,
                   { role = RInput;
                     cols = (("rid", TyInt) :: free) @ (if streamed then [ ("seq", TyInt) ] else []) @ List.map (fun jf -> (jf.jname, jf.jty)) fs;
                     rpos = rp }) ])
        | DShared (name, cols, p) ->
            if List.mem_assoc name acc then error p "%s is declared twice" name;
            if List.mem_assoc name browser_keys then
              error p
                "shared %s collides with the browser's built-in %s input (which carries its own key); give this shared relation another name"
                name name;
            List.iter
              (fun (cn, t) ->
                match t with
                | TyInt | TyStr | TyBool -> ()
                | _ -> error p "shared columns are int, str or bool; %s is a %s" cn (show_sty t))
              cols;
            acc @ [ (name, { role = RInput; cols; rpos = p }) ]
        | DRel (role, name, cols, p) ->
            if List.mem_assoc name acc then error p "%s is declared twice" name;
            let seen = Hashtbl.create 8 in
            List.iter
              (fun (cn, _) ->
                if Hashtbl.mem seen cn then error p "column %s of %s appears twice" cn name;
                Hashtbl.add seen cn ())
              cols;
            acc @ [ (name, { role; cols; rpos = p }) ]
        | _ -> acc)
      [] decls
  in
  let fns =
    List.filter_map
      (function DFn (name, tparams, params, body, p) -> Some (name, (tparams, params, body, p)) | _ -> None)
      decls
  in
  (* a call of a built-in's name is the built-in, so a function of that name
     could never be called *)
  List.iter
    (fun (n, (_, _, _, p)) ->
      if List.mem n (builtin_names @ [ "safe_div"; "safe_mod" ]) then
        error p "%s is a built-in function; name this function differently" n;
      if union_case n <> None || nominal_of n <> None then
        error p "%s is already a type or a case of an enum, which a call of it makes; name this function differently" n)
    fns;
  let shared_names = List.filter_map (function DShared (n, _, _) -> Some n | _ -> None) decls in
  List.iter
    (fun (n, (role, tys)) ->
      match List.assoc_opt n rels with
      | Some ri when ri.role <> role || List.map snd ri.cols <> tys ->
          error ri.rpos "%s is the page's relation; declare it as %s" n (dom_signature n)
      | _ -> ())
    dom_rels;
  let enums =
    List.fold_left
      (fun acc d ->
        match d with
        | DEnum (n, cs, p) ->
            if List.mem_assoc n acc then error p "enum %s is declared twice" n;
            List.iter
              (fun x ->
                match List.find_opt (fun (_, cs') -> List.mem x cs') acc with
                | Some (m, _) -> error p "%s is already a case of enum %s" x m
                | None -> ())
              cs;
            List.iteri (fun i x -> if List.mem x (List.filteri (fun j _ -> j < i) cs) then error p "%s is named twice" x) cs;
            acc @ [ (n, cs) ]
        | _ -> acc)
      [] decls
  in
  let c = { rels; shared_names; fns; enums; fresh = 0; calling = [] } in
  let rels = formula_view_types c decls in
  let c = { c with rels } in
  (* every type a declaration writes is known; enums are not inputs: a
     decoder could hand the program any string as one *)
  List.iter
    (fun (n, ri) ->
      List.iter
        (fun (cn, t) ->
          check_sty c ri.rpos t;
          let rec has_enum = function
            (* a newtype has no condition: any value of its base type is one *)
            | TyEnum n when (match nominal_of n with Some (_, None) -> true | _ -> false) ->
                has_enum (fst (Option.get (nominal_of n)))
            | TyEnum _ -> true
            | TyList t | TyOpt t -> has_enum t
            | TyResult (a, b) -> has_enum a || has_enum b
            | TyPair (a, b) -> has_enum a || has_enum b
            | TyRec fs -> List.exists (fun (_, t) -> has_enum t) fs
            | _ -> false
          in
          if ri.role = RInput && has_enum t then
            error ri.rpos "%s is an input, so its column %s cannot be an enum (%s): inputs come from outside the program%s" n cn
              (show_sty t)
              (match t with
               | TyEnum m when nominal_of m <> None ->
                   Printf.sprintf " (read it as a %s, and make a %s of it where the condition is checked)"
                     (show_sty (fst (Option.get (nominal_of m)))) m
               | _ -> "");
          let rec has_html = function
            | TyHtml -> true
            | TyList t | TyOpt t -> has_html t
            | TyPair (a, b) -> has_html a || has_html b
            | TyRec fs -> List.exists (fun (_, t) -> has_html t) fs
            | _ -> false
          in
          if ri.role = RInput && has_html t then
            error ri.rpos "%s is an input, so its column %s cannot be html: its text comes from outside, unescaped (make html of it with text(...))" n cn)
        ri.cols)
    rels;
  List.iter (fun (_, (_, params, _, p)) -> List.iter (fun (_, t) -> check_sty c p t) params) fns;
  (* a module instance's relation parameters: relations of the program with
     the columns the module expects *)
  List.iter
    (function
      | DParam (r, cols, p) -> (
          let want = String.concat ", " (List.map (fun (c, t) -> c ^ ": " ^ show_sty t) cols) in
          match List.assoc_opt r rels with
          | None -> error p "the module's parameter is %s, which the program does not declare (it needs %s(%s))" r r want
          | Some ri ->
              if List.map snd ri.cols <> List.map snd cols then
                error p "the module's parameter %s must have the columns (%s), but it has (%s)" r want
                  (String.concat ", " (List.map (fun (c, t) -> c ^ ": " ^ show_sty t) ri.cols)))
      | _ -> ())
    decls;
  (* an input that reads a stored table, when the database is migrated *)
  List.iter
    (function
      | DStored (r, t, p) ->
          let cols_of rel = match List.assoc_opt rel c.rels with Some ri -> ri.cols | None -> [] in
          let my_cols = cols_of r in
          if List.exists (function DStored (r', t', _) -> r' <> r && t' = t && cols_of r' = my_cols | _ -> false) decls then
            error p "two inputs read the stored table %s with the same columns" t;
          if List.exists (function DPort (r', _, _, _) -> r' = r | _ -> false) decls then
            error p "%s reads a stored table, so it is not also a port's" r
      | _ -> ())
    decls;
  (* Type-check every function body once, even if unused (a generic one with unit
     for each type parameter). *)
  List.iter
    (fun (_, (tparams, params, body, p)) ->
      start_steps max_rule_nodes;
      let units = List.map (fun tv -> (tv, TyUnit)) tparams in
      let params, body =
        if tparams = [] then (params, body)
        else (List.map (fun (x, t) -> (x, subst_sty units t)) params, subst_expr_ty units body)
      in
      if nodes_within max_rule_nodes (fst (elab c params body)) = None then too_much p)
    fns;
  let program_nodes = ref 0 in
  let aggs, decls = expand_aggregates c decls in
  let rels = rels @ aggs in
  let c = { c with rels } in
  let elab_errs = ref [] in
  let rules_with_obs =
    List.filter_map
      (function
        | DRule (next, h, lits) -> (
            try
              start_steps max_rule_nodes;
              let r, obs = with_refine_obs (fun () -> elab_rule c next h lits) in
              let exprs =
                r.C.head_args @ Option.to_list r.C.ragg
                @ List.filter_map (function C.LBind (_, e) | C.LGuard e | C.LIn (_, e) -> Some e | _ -> None) r.C.body
                @ List.map (fun (_, _, ob) -> ob) obs (* what its refinements have to prove, with calls written out too *)
              in
              List.iter
                (fun e ->
                  match nodes_within max_rule_nodes e with
                  | None -> too_much h.hpos
                  | Some n ->
                      program_nodes := !program_nodes + n;
                      if !program_nodes > max_program_nodes then
                        error h.hpos "with every fn call written out, this program comes to more than %d expression nodes: keep the \
                                      results of its largest fns in views" max_program_nodes)
                exprs;
              Some ((r, h.hpos), obs)
            with Ast.Error (ep, em) ->
              if List.length !elab_errs < 15 then elab_errs := (ep, em) :: !elab_errs;
              None)
        | _ -> None)
      decls
  in
  (match List.rev !elab_errs with
   | [] -> ()
   | [ (p, m) ] ->
       Ast.all_errors := [ (p, m) ];
       raise (Ast.Error (p, m))
   | ((p, m) :: rest) as all ->
       Ast.all_errors := all;
       let extras =
         String.concat "\n"
           (List.map (fun (q, msg) -> Printf.sprintf "  %s: %s" (show_pos q) msg) rest)
       in
       raise (Ast.Error (p, Printf.sprintf "%s\n\n(+ %d more error%s):\n%s" m (List.length rest) (if List.length rest = 1 then "" else "s") extras)));
  start_steps max_later_steps;
  let rules = List.map fst rules_with_obs in
  (* ports: external handlers the platform runs; facts of [output r(...) to
     h] go to h, and h's messages come back as [input r(...) from h] facts,
     each on its own tick, decoded by the verified decoder *)
  let net_decls = List.filter_map (function DNet n -> Some n | _ -> None) decls in
  (match net_decls with
   | n :: _ when List.exists (function DMsg (_, false, _, _, _) | DShared _ -> true | _ -> false) decls ->
       error n.npos "a client program talks only to its server; requests to the network are made by servers"
   | _ -> ());
  if !sandbox then
    List.iter
      (function
        | DExtern (_, _, p) | DPort (_, _, _, p) ->
            error p "a sandboxed program reaches the network only through its to net contracts, not through ports"
        | DWidget (_, p) -> error p "a sandboxed client has no JavaScript of its own (widgets)"
        | _ -> ())
      decls;
  (* outbound requests go through the platform's net port, "%net" (a name no
     program can declare): the request out, its reply back in *)
  let externs =
    List.filter_map (function DExtern (n, cmd, p) -> Some (n, (cmd, p)) | _ -> None) decls
    @ match net_decls with [] -> [] | n :: _ -> [ ("%net", ("%net", n.npos)) ]
  in
  let ports =
    List.filter_map (function DPort (r, inc, port, p) -> Some (r, inc, port, p) | _ -> None) decls
    @ List.concat_map
        (fun n ->
          [ (n.nname, false, "%net", n.npos); (n.nname ^ "_reply", true, "%net", n.npos) ]
          @ if n.nstream <> None then [ (n.nname ^ "_chunk", true, "%net", n.npos); (n.nname ^ "_stop", false, "%net", n.npos) ] else [])
        net_decls
  in
  List.iter
    (fun (r, inc, port, p) ->
      if not (List.mem_assoc port externs) then
        error p "unknown port %s (declare its handler: extern %s = \"command\".)" port port;
      match List.assoc_opt r rels with
      | Some ri -> (
          if inc && ri.role <> RInput then error p "a port's messages come in: %s must be an input" r;
          if (not inc) && ri.role <> ROutput then error p "what a port is sent must be an output; %s is not" r;
          match ri.cols with
          | (_, TyInt) :: rest ->
              List.iter
                (fun (cn, t) ->
                  match t with
                  | TyInt | TyStr | TyBool -> ()
                  | _ -> error p "a port's columns are int, str or bool; %s is a %s" cn (show_sty t))
                rest
          | _ -> error p "the first column of %s must be the tick (rid: int)" r)
      | None -> unknown_relation p r)
    ports;
  let exts =
    List.filter_map
      (fun (r, inc, _, _) ->
        if inc then Some (r, List.map (fun (_, t) -> core_ty t) (List.tl (List.assoc r rels).cols)) else None)
      ports
  in
  let jsons =
    List.filter_map
      (fun n ->
        match n.nreply with
        | Some (fs, _) ->
            let core_path p = List.map (function JSKey k -> C.JKey k | JSIdx i -> C.JIdx i | JSParse -> C.JParse) p in
            let rec spine = function TyPair (a, b) -> a :: spine b | t -> [ t ] in
            (* Platform.json_facts reads the body of a fact that ends in a 2xx
               status and a body, and keeps what comes before them: of a
               streamed reply that is each piece (NAME_chunk: the fields and
               the piece's number are kept), of another the whole reply *)
            Some
              ( n.nname ^ (if n.nstream <> None then "_chunk" else "_reply"),
                ( n.nname ^ (if n.nstream <> None then "_event" else "_data"),
                  List.map
                    (fun jf ->
                      ( core_path jf.jpath,
                        match jf.jparts with
                        | None -> C.JScalar (core_ty jf.jty)
                        | Some ps ->
                            let el = match jf.jty with TyList t -> t | t -> t in
                            C.JList (List.map2 (fun p t -> (core_path p, core_ty t)) ps (spine el)) ))
                    fs ) )
        | None -> None)
      net_decls
  in
  let now_rules = List.filter (fun ((r : C.rule), _) -> r.C.rwhen = C.Now) rules in
  let next_rules =
    List.filter_map (fun ((r : C.rule), _) -> if r.C.rwhen = C.Next then Some r else None) rules
  in
  let strata = stratify now_rules in
  let cdecls =
    List.map
      (fun (name, ri) ->
        { C.rname = name; rcols = List.map (fun (_, t) -> core_ty t) ri.cols; rrole = core_role ri.role })
      rels
  in
  let prog = { C.decls = cdecls; strata; next_rules } in
  if not (C.wf_prog prog) then begin
    let bad = List.filter (fun ((r : C.rule), _) -> not (C.check_rule cdecls r)) rules in
    match bad with
    | (_, p) :: _ -> error p "internal compiler error: the verified checker rejects this rule"
    | [] -> error { line = 1; col = 1 } "internal compiler error: the verified checker rejects the strata"
  end;
  (* a sandbox needs a bound on what every rule costs (Bound.prog_bounded,
     rule_bound_sound): no fold may grow its accumulator by more than a fixed
     amount per step *)
  if !sandbox && not (C.prog_bounded prog) then
    List.iter
      (fun ((r : C.rule), p) ->
        match Bounds.rule r with
        | Ok _ | (exception Bounds.Too_long) -> ()
        | Error f ->
            let why =
              match (f.Bounds.op, f.Bounds.acc) with
              | Some op, _ ->
                  Printf.sprintf "it calls `%s(...)`, which does not have a static cost bound in --sandbox" op
              | None, Some a ->
                  let a = Bounds.visible a in
                  Printf.sprintf
                    "a fold can make its accumulator %s more than a fixed amount bigger at each step (as %s * %s or %s ++ %s would), so its cost can grow exponentially with the length of its list"
                    a a a a a
              | None, None -> "the analysis cannot bound one of its expressions"
            in
            error p "a sandboxed program needs a bound on what each rule costs, and this one has none: %s" why)
      rules;
  let init_at =
    List.filter_map
      (function
        | DInit (name, args, p) ->
            let ri = rel_info c name p in
            if ri.role <> RState then error p "init facts must be for state relations; %s is not" name;
            if List.length args <> List.length ri.cols then error p "%s has %d columns" name (List.length ri.cols);
            Some ((name, List.map2 (fun (_, t) a -> constant_value c a t) ri.cols args), p)
        | _ -> None)
      decls
  in
  let init = List.map fst init_at in
  (* Outbound requests: each contract checked by the verified checker
     (Flow.flow_check_sound), its fixed parts handed to the net port. *)
  let input_cols =
    List.filter_map (fun (n, ri) -> if ri.role = RInput then Some (n, List.map fst ri.cols) else None) rels
  in
  let nets, egress_report, cs_flows =
    if net_decls = [] then ([], [], [])
    else
      let deps = Egress.infer prog init input_cols (net_elems c rels net_decls) in
      let client_inputs, client_visible =
        if not !sandbox then ([], [])
        else
          let incoming =
            List.filter_map (function DMsg (true, true, r, _, _) -> Some r | _ -> None) decls
            (* Platform.expand_event: a browser can echo server data through
               a URL, form body or cookie, or control whether a request or
               connection event occurs. Even random, whose bits the host
               chooses, is present only when an HTTP request arrives. *)
            @ [ "request"; "segment"; "form"; "header"; "cookie"; "random";
                "ws_open"; "ws_msg"; "ws_arg"; "ws_close" ]
          in
          let visible =
            List.concat_map
              (function
                | DMsg (false, true, r, _, _) -> [ r ]
                | DShare (r, scope, _) -> r :: (match scope with Some (v, _) -> [ v ] | None -> [])
                | _ -> []) decls
            @ [ "ws_send"; "response"; "response_header"; "redirect"; "page_response"; "node"; "text"; "attr" ]
          in
          (incoming, List.filter_map
             (fun r -> Option.map (fun ri -> (r, List.length ri.cols)) (List.assoc_opt r rels))
             (List.sort_uniq compare visible))
      in
      let results = List.map (net_contract c rels rules prog init deps (client_inputs, client_visible) net_decls) net_decls in
      (List.map (fun (ni, _, _) -> ni) results,
       List.map (fun (_, rep, _) -> rep) results,
       List.concat_map (fun (_, _, fls) -> fls) results)
  in
  (* the columns named, by the verified Surface.tr_cols (tr_key_ok: each is
     the column of that name); a name no column has is an error *)
  let col_indexes name cols p =
    let ri = rel_info c name p in
    match C.tr_cols (List.map fst ri.cols) cols with
    | Some is -> is
    | None ->
        let missing = List.find (fun col -> not (List.mem_assoc col ri.cols)) cols in
        error p "%s has no column %s" name missing
  in
  let col_index name col p = List.hd (col_indexes name [ col ] p) in
  let input_keys = List.filter_map (function
    | DChecked (DKey (name, cols, p), _) when (rel_info c name p).role = RInput && not (List.mem name shared_names) ->
        Some (name, col_indexes name cols p)
    | _ -> None) decls in
  let input_decls = List.filter_map (function
    | DChecked (DProp d, _) ->
        let rp = elab_prop ~contracts:[d.prel] c d in
        if not (C.prop_wf cdecls rp) || not (C.pf_pure (snd rp).C.pbody) then
          error d.ppos "an input contract must be a boolean condition on that input's own columns";
        Some (d, rp)
    | _ -> None) decls in
  let input_contracts = List.map snd input_decls in
  (* Sandboxes retain their existing restriction on runtime refusals. *)
  if !sandbox && (input_keys <> [] || input_contracts <> []) then
    error {line = 1; col = 1} "a sandboxed program cannot declare checked input contracts";
  (* outcomes, each with whether it may stay a run-time check ([checked ...]) and its position *)
  let outcome_decls =
    List.filter_map
      (function
        | DChecked (DProp _, _) -> None
        | DChecked (DKey (name, _, p), _) when (rel_info c name p).role = RInput && not (List.mem name shared_names) -> None
        | DChecked (_, p) when !sandbox ->
            error p "a sandboxed program proves every outcome: a run-time check rolls a tick back, and whether a tick is rolled back could depend on anything"
        | DChecked (((DKey _ | DAnswers _) as d), _) -> Some (d, true)
        | DChecked (_, p) -> error p "only key and answers can be checked at run time"
        | (DKey _ | DAnswers _) as d -> Some (d, false)
        | _ -> None)
      decls
  in
  let keys_c =
    List.filter_map
      (function
        | DKey (name, cols, p), chk -> Some ((name, col_indexes name cols p), chk, p)
        | _ -> None)
      outcome_decls
  in
  let answers_c =
    List.filter_map
      (function
        | DAnswers (src, k, targets, p), chk ->
            Some ((src, col_index src k p, List.map (fun (t, tk) -> (t, col_index t tk p)) targets), chk, p)
        | _ -> None)
      outcome_decls
  in
  (* the page's keys are required (unless stated); keys of a client's copies
     of shared state are the server's, imported: `ol check` makes sure the
     server proves them *)
  let keys_c =
    keys_c
    @ List.filter_map
        (fun (n, ks) ->
          match List.assoc_opt n rels with
          | Some ri when not (List.exists (fun ((r, _), _, _) -> r = n) keys_c) -> Some ((n, ks), false, ri.rpos)
          | _ -> None)
        dom_keys
  in
  let imported_keys = List.filter_map (fun ((r, ks), _, _) -> if List.mem r shared_names then Some (r, ks) else None) keys_c in
  (* keys of the inputs that read stored tables: assumed, and checked on the
     stored facts when the database is migrated (no other tick has such facts) *)
  let stored_names = List.filter_map (function DStored (r, _, _) -> Some r | _ -> None) decls in
  let stored_keys = List.filter_map (fun ((r, ks), _, _) -> if List.mem r stored_names then Some (r, ks) else None) keys_c in
  let keys_c = List.filter (fun ((r, _), _, _) -> not (List.mem r shared_names) && not (List.mem r stored_names)) keys_c in
  let keys = List.map (fun (k, _, _) -> k) keys_c in
  let answers = List.map (fun (a, _, _) -> a) answers_c in
  (* Properties: proved here, by the verified checker, or the program is rejected. *)
  let elaborated =
    let contracts = List.filter_map (function DPort (r, true, _, _) | DStored (r, _, _) -> Some r | _ -> None) decls in
    List.filter_map (function DProp d -> Some (d, elab_prop ~contracts c d) | _ -> None) decls
  in
  (* What the platform proves about its input facts (Platform.v), for the
     input relations this program declares. *)
  let platform = C.platform_props_for cdecls in
  let nexts, elaborated = List.partition (fun (d, _) -> d.pnext) elaborated in
  let imports, elaborated = List.partition (fun (d, _) -> List.mem d.prel shared_names) elaborated in
  (* a property of what a port sends is its contract: checked on entry
     (Platform.inputs_of drops a message that breaks it), so it holds *)
  let contract_decls, elaborated =
    List.partition
      (fun (d, _) ->
        List.exists (fun (r, inc, _, _) -> inc && r = d.prel) ports
        || List.exists (function DStored (r, _, _) -> r = d.prel | _ -> false) decls)
      elaborated
  in
  List.iter
    (fun (d, (_, (pr : C.prop))) ->
      if not (C.pf_pure pr.C.pbody) then
        error d.ppos "a port's contract can only be about the message's own columns (it is checked on entry)")
    contract_decls;
  let contracts = List.map snd contract_decls in
  (* --stopgap: input contracts that rule a failing case out (not in a
     sandbox, which takes none) *)
  let cols_of rel = match List.assoc_opt rel rels with Some ri -> List.map fst ri.cols | None -> [] in
  let rel_pos rel = match List.assoc_opt rel rels with Some ri -> ri.rpos | None -> { line = 1; col = 1 } in
  let stopgap_for f = if !stopgap && not !sandbox then Option.join (within f) else None in
  let no_stopgap () =
    if !stopgap && not !sandbox then
      "  No stopgap: no condition on one input fact this rule reads lets the checker prove it.\n"
    else ""
  in
  (* what counterexamples run (Cex, untrusted): the program, its initial
     state, and the events the platform makes input facts of; a trace shown
     is confirmed by the verified tick *)
  let cex_world =
    lazy
      (let msgs =
         List.filter_map
           (function DMsg (true, _, name, fields, _) -> Some (name, List.map (fun (_, t) -> core_ty t) fields) | _ -> None)
           decls
       in
       let schema = { C.msgs; exts; contract = contracts; jsons } in
       let base_rel r = match List.assoc_opt r rels with Some ri -> ri.role = RInput || ri.role = RState | None -> false in
       {
         Cexrun.info =
           {
             Cexrun.decls = cdecls;
             strata;
             next_rules = prog.C.next_rules;
             keys = List.filter (fun (r, _) -> base_rel r) (keys @ C.platform_keys schema);
           };
         schema;
         init;
         boots = List.exists (fun (d : C.reldecl) -> d.C.rname = "boot" && d.C.rrole = C.Input) cdecls;
         fire = None;
         host =
           List.exists
             (fun (d : C.reldecl) ->
               d.C.rrole = C.Input
               && (not (List.mem d.C.rname C.platform_names))
               && not (List.mem_assoc d.C.rname msgs))
             cdecls;
       })
  in
  (* Inter-view relational postcondition inference + targeted witness materialization:
     infer [always V(...) => T(...)] for views whose rules require T, and materialize
     the proved witness into downstream rules that need T for a relational property or
     an [own] owner-establishment check. *)
  let own_siblings o =
    List.filter_map (fun (ch, _, o', _) -> if o' = o then Some ch else None) !last_own_meta
  in
  let orig_next_rules = prog.C.next_rules in
  let owner_creation_triggers o =
    match List.find_opt (fun (r, _) -> r = o) keys with
    | None -> []
    | Some (_, oks) ->
        let is_keep_rule (ru : C.rule) =
          let key_vars =
            List.filter_map
              (fun ki -> match List.nth_opt ru.C.head_args ki with Some (C.EVar x) -> Some x | _ -> None)
              oks
          in
          List.length key_vars = List.length oks
          && List.exists
               (function
                 | C.LPos (s, pats) when s = o ->
                     List.for_all2
                       (fun ki kv -> match List.nth_opt pats ki with Some (C.PVar y) -> y = kv | _ -> false)
                       oks key_vars
                 | _ -> false)
               ru.C.body
        in
        List.concat_map
          (fun (ru : C.rule) ->
            if ru.C.head <> o || is_keep_rule ru then []
            else
              List.filter_map
                (function
                  | C.LPos (s, _)
                    when s <> o
                         && not (String.ends_with ~suffix:"#next" s)
                         && not (String.ends_with ~suffix:"#updated" s) ->
                      Some s
                  | _ -> None)
                ru.C.body)
          orig_next_rules
  in
  let rel_needs =
    let from_props =
      List.filter_map
        (fun (_, (h, (pr : C.prop))) ->
          let ts = pf_atoms [] pr.C.pbody in
          if ts = [] then None else Some (h, ts))
        (elaborated @ nexts)
    in
    let from_owns =
      List.concat_map
        (fun (r, o, _, _, orig_body, _, _) ->
          let ts = o :: (o ^ "#next") :: own_siblings o @ owner_creation_triggers o in
          let read_views =
            List.filter_map
              (function
                | LExpr { e = ECall (v, _); _ } -> (
                    match List.assoc_opt v rels with Some ri when ri.role = RView -> Some (v, ts) | _ -> None)
                | _ -> None)
              orig_body
          in
          (r, ts) :: read_views)
        !last_own_checks
    in
    from_props @ from_owns
  in
  let strata, next_rules, rel_inferred, rel_repls =
    if not !proving then (strata, prog.C.next_rules, [], [])
    else infer_relational_views cdecls rels strata prog.C.next_rules rel_needs
  in
  let prog, rules =
    if rel_repls = [] then (prog, rules)
    else
      let prog' = { C.decls = cdecls; strata; next_rules } in
      if C.wf_prog prog' then
        let replace r =
          match List.find_opt (fun (old_r, _) -> old_r == r) rel_repls with
          | Some (_, new_r) -> new_r
          | None -> r
        in
        (prog', List.map (fun (r, p) -> (replace r, p)) rules)
      else (prog, rules)
  in
  (* what is true of views, inferred and proved, so programs need not state
     the steps in between *)
  let base = platform @ contracts @ input_contracts @ List.map snd imports @ List.map snd elaborated in
  (* what each proof will cost, before any runs (estimate_costs) *)
  let estimates =
    let key_label (r, ks) =
      let cols = match List.assoc_opt r rels with Some ri -> List.map fst ri.cols | None -> [] in
      if ks = [] then Printf.sprintf "at most one %s per tick" r
      else
        Printf.sprintf "key %s(%s)" r
          (String.concat ", " (List.map (fun i -> match List.nth_opt cols i with Some c -> c | None -> string_of_int i) ks))
    in
    estimate_costs ~label:key_label ~rules ~props:base ~keys ~stated:elaborated ~answers
  in
  last_estimates := estimates;
  if !proving then
    List.iter
      (fun e ->
        if e.e_secs >= !warn_secs || e.e_nodes >= !warn_nodes then
          Printf.printf "WARNING: %s: %s (%s), predicted %s of CPU%s\n%!"
            (if e.e_secs >= !proof_secs then "likely to give up" else "likely slow to prove")
            e.e_label (show_pos e.e_pos) (show_secs e.e_secs)
            (match e.e_why with [] -> "" | l -> "; from " ^ String.concat "; " l))
      estimates;
  (* Guessed lemmas are optional (dropping one is always safe), so their proofs
     get a smaller budget than stated properties: a guess that needs a large
     case split is usually too weak to be worth it. OL_INFER_BUDGET changes it. *)
  let inferred =
    if not !proving then [] else
    let full = !Ol_budget.steps in
    let small = match Option.bind (Sys.getenv_opt "OL_INFER_BUDGET") int_of_string_opt with Some n -> n | None -> 5000 in
    infer_budget := min full small;
    Ol_budget.steps := !infer_budget;
    Fun.protect ~finally:(fun () -> Ol_budget.steps := full) (fun () ->
      timed "inferring lemmas about views" (fun () -> let cands = infer_candidates rels strata base @ enum_candidates rels c.enums @ agg_candidates () in
        if trace then Printf.eprintf "      %d candidate lemmas
%!" (List.length cands);
        let kept = settle cdecls rules base cands in
        if trace then
          Printf.eprintf "      kept lemmas about: %s
      dropped: %s
%!"
            (String.concat "
        " (List.map (show_inferred rels) kept))
            (String.concat ", " (List.filter_map (fun c -> if List.memq c kept then None else Some (fst c)) cands));
        if trace && rel_inferred <> [] then
          Printf.eprintf "      inferred relational lemmas:\n        %s\n%!"
            (String.concat "\n        " (List.map (show_inferred rels) rel_inferred));
        rel_inferred @ kept))
  in
  let props = platform @ contracts @ input_contracts @ List.map snd imports @ inferred @ List.map snd elaborated in
  let src (d : prop_decl) = Printf.sprintf "line %s: %s" (show_line d.ppos) d.ptext in
  let cs_props =
    List.map (fun p -> ("a platform theorem (Platform.v)", p)) platform
    @ List.map (fun (d, p) -> (src d ^ "  [a port's contract: checked on entry]", p)) contract_decls
    @ List.map (fun (d, p) -> (src d ^ "  [an input contract: validated before evaluation]", p)) input_decls
    @ List.map (fun (d, p) -> (src d ^ "  [of a copy: proved from the server's properties]", p)) imports
    @ List.map (fun p -> ("inferred lemma", p)) inferred
    @ List.map (fun (d, p) -> (src d, p)) elaborated
  in
  let cs_next = List.map (fun (d, p) -> (src d, p)) nexts in
  if not (C.no_input_props cdecls (List.map snd elaborated)) then
    error { line = 1; col = 1 } "internal compiler error: a property of an input relation";
  List.iter
    (fun (d, rp) ->
      if not (C.prop_wf cdecls rp) then
        error d.ppos "internal compiler error: the verified checker rejects the form of this property")
    elaborated;
  (* every rule's proof of every property, in parallel first (Par): the
     proofs below then find them known *)
  if !proving then
    Proofcache.prefetch ~deadline:(Unix.gettimeofday () +. !proof_secs)
      (List.concat_map
         (fun (_, (rel, pr)) ->
           List.filter_map
             (fun ((r : C.rule), _) ->
               if r.C.head = rel && C.check_body cdecls [] r.C.body <> None then Some (fun () -> C.prop_ob cdecls props r pr) else None)
             rules)
         elaborated);
  let prop_report =
    List.map
      (fun (d, (rel, pr)) ->
        let writers = List.filter (fun ((r : C.rule), _) -> r.C.head = rel) rules in
        if !proving then List.iter
          (fun ((r : C.rule), rp) ->
            match C.check_body cdecls [] r.C.body with
            | None -> error rp "internal compiler error: the verified checker rejects this rule"
            | Some g -> (
                match
                  timed (Printf.sprintf "property at line %s (rule at line %s)" (show_line d.ppos) (show_line rp)) (fun () ->
                      within (fun () -> prove_prop_c ~need_lits:true cdecls props r g pr))
                with
                | None -> error d.ppos "cannot prove this property: %s" (out_of_time ("proving it for the rule at line " ^ show_line rp))
                | Some None -> ()
                | Some (Some lits) when gave_up lits ->
                    error d.ppos "%s" (gave_up_msg ("this property for the rule at line " ^ show_line rp)
                                         (blowup_sources rules props [ r ]))
                | Some (Some lits) ->
                    let example =
                      Option.value ~default:""
                        (Option.join
                           (within (fun () ->
                                Cex.prop_example ~decls:cdecls ~line_of:(fun _ -> Ast.line_in rp) ~world:(Lazy.force cex_world)
                                  ~valid:(fun d -> C.inv_check (pure_props props) (C.norm d) d)
                                  (rel, pr) r lits)))
                    in
                    let gap = stopgap_for (fun () -> prop_stopgap cdecls props ~cols_of r pr) in
                    let fix =
                      match Option.join (within (fun () -> prop_fix cdecls props r g pr)) with
                      | Some lit ->
                          fix_text ~record:(gap = None) rp [ lit ] "with it, the checker proves the property for this rule"
                      | None -> ""
                    in
                    let stopgap = match gap with Some s -> stopgap_text (rel_pos rel) s | None -> no_stopgap () in
                    explain_failure ~example ~fix ~stopgap c d r rp lits))
          writers;
        (d, List.length writers))
      elaborated
  in
  if !proving && not (timed "verified check of all properties" (fun () -> C.props_ok_c Proofcache.oracle prog props)) then
    error { line = 1; col = 1 } "internal compiler error: the verified checker rejects the properties";
  (* properties across ticks: proved on the next rules, knowing [props] *)
  let next_report =
    List.map
      (fun (d, (rel, pr)) ->
        if not (C.next_wf cdecls (rel, pr)) then
          error d.ppos "internal compiler error: the verified checker rejects the form of this property";
        let writers = List.filter (fun ((r : C.rule), _) -> r.C.head = rel && r.C.rwhen = C.Next) rules in
        if !proving then List.iter
          (fun ((r : C.rule), rp) ->
            match C.check_body cdecls [] r.C.body with
            | None -> error rp "internal compiler error: the verified checker rejects this rule"
            | Some g -> (
                match
                  timed (Printf.sprintf "property at line %s (rule at line %s)" (show_line d.ppos) (show_line rp)) (fun () ->
                      prove_prop_c ~need_lits:true cdecls props r g pr)
                with
                | None -> ()
                | Some lits when gave_up lits ->
                    error d.ppos "%s" (gave_up_msg ("this property for the rule at line " ^ show_line rp)
                                         (blowup_sources rules props [ r ]))
                | Some lits when List.mem_assoc (d.ppos.line, d.ppos.col) !last_owned ->
                    (* own R by O: the rule must read O#next of the key it gives its fact (a
                       view, which a running example does not have, so none is shown) *)
                    let o, idxs = List.assoc (d.ppos.line, d.ppos.col) !last_owned in
                    let pats =
                      List.map
                        (fun i ->
                          match List.nth_opt r.C.head_args i with
                          | Some (C.EVar x) -> Some (C.PVar x)
                          | Some (C.EConst (v, _)) -> Some (C.PConst v)
                          | _ -> None)
                        idxs
                    in
                    let why = Printf.sprintf "%s#next(...) holds when the %s has this key after the tick: it stays, or this tick makes it" o o in
                    let fix =
                      if List.for_all Option.is_some pats then
                        fix_text rp [ C.LPos (o ^ "#next", List.map Option.get pats) ] why
                      else Printf.sprintf "  Read %s#next(...) of the fact's owner key in the rule's body (%s).\n" o why
                    in
                    explain_failure ~fix c d r rp lits
                | Some lits ->
                    let example =
                      Option.value ~default:""
                        (Cex.prop_example ~decls:cdecls ~line_of:(fun _ -> Ast.line_in rp) ~world:(Lazy.force cex_world)
                           ~valid:(fun d -> C.inv_check (pure_props props) (C.norm d) d)
                           (rel, pr) r lits)
                    in
                    let gap = stopgap_for (fun () -> prop_stopgap cdecls props ~cols_of r pr) in
                    let fix =
                      match prop_fix cdecls props r g pr with
                      | Some lit ->
                          fix_text ~record:(gap = None) rp [ lit ] "with it, the checker proves the property for this rule"
                      | None -> ""
                    in
                    let stopgap = match gap with Some s -> stopgap_text (rel_pos rel) s | None -> no_stopgap () in
                    explain_failure ~example ~fix ~stopgap c d r rp lits))
          writers;
        (d, List.length writers))
      nexts
  in
  if !proving && not (timed "verified check of properties across ticks" (fun () -> C.next_ok_c Proofcache.oracle prog props (List.map snd nexts))) then
    error { line = 1; col = 1 } "internal compiler error: the verified checker rejects the properties across ticks";
  (* Compile-time owner-establishment check for add/upsert rules on [own] relations
     where O#next(...) was implied automatically: verify the rule's original body
     establishes that owner O exists (directly, via an inferred relational view, or
     via an owned sibling state) or is created in this tick, so bogus foreign keys
     remain compile errors while same-tick owner deletion wins cleanly. *)
  if !proving && !last_own_checks <> [] then begin
    let stratum_of_rel _ = 0 in
    let max_st = List.length strata + 1 in
    let est_cache : (string, (string * int list) list) Hashtbl.t = Hashtbl.create 16 in
    let est_for_owner o o_key_idxs =
      match Hashtbl.find_opt est_cache o with
      | Some res -> res
      | None ->
          let klen = List.length o_key_idxs in
          let seed = ref [ (o, o_key_idxs); (o ^ "#next", List.init klen Fun.id) ] in
          let add_est entry = if not (List.mem entry !seed) then seed := entry :: !seed in
          (* Owned sibling states inductively guarantee owner existence at start of tick *)
          List.iter
            (fun (ch, ch_fk_cols, o', _) ->
              if o' = o then
                match List.assoc_opt ch rels with
                | None -> ()
                | Some ch_ri ->
                    let cols = List.map fst ch_ri.cols in
                    let idxs =
                      List.filter_map
                        (fun fc ->
                          let rec find i = function
                            | [] -> None
                            | c :: rest -> if c = fc then Some i else find (i + 1) rest
                          in
                          find 0 cols)
                        ch_fk_cols
                    in
                    if List.length idxs = klen then add_est (ch, idxs))
            !last_own_meta;
          (* Single-trigger creation rules of owner O (excluding keep rules) *)
          let is_keep_cr (cr : C.rule) =
            let kvs =
              List.filter_map
                (fun ki -> match List.nth_opt cr.C.head_args ki with Some (C.EVar x) -> Some x | _ -> None)
                o_key_idxs
            in
            List.length kvs = klen
            && List.exists
                 (function
                   | C.LPos (s, pats) when s = o ->
                       List.for_all2
                         (fun ki kv -> match List.nth_opt pats ki with Some (C.PVar y) -> y = kv | _ -> false)
                         o_key_idxs kvs
                   | _ -> false)
                 cr.C.body
          in
          List.iter
            (fun (cr : C.rule) ->
              if cr.C.head = o && not (is_keep_cr cr) then
                let kvs =
                  List.filter_map
                    (fun ki -> match List.nth_opt cr.C.head_args ki with Some (C.EVar x) -> Some x | _ -> None)
                    o_key_idxs
                in
                if List.length kvs = klen then
                  let triggers =
                    List.filter_map
                      (function
                        | C.LPos (s, pats)
                          when s <> o
                               && not (String.ends_with ~suffix:"#next" s)
                               && not (String.ends_with ~suffix:"#updated" s) ->
                            let s_idxs =
                              List.filter_map
                                (fun kv ->
                                  let rec find i = function
                                    | [] -> None
                                    | C.PVar y :: rest -> if y = kv then Some i else find (i + 1) rest
                                    | _ :: rest -> find (i + 1) rest
                                  in
                                  find 0 pats)
                                kvs
                            in
                            if List.length s_idxs = klen then Some (s, s_idxs) else None
                        | _ -> None)
                      cr.C.body
                  in
                  let key_guards =
                    List.exists
                      (function C.LGuard g -> List.for_all (fun v -> List.mem v kvs) (fv g) | _ -> false)
                      cr.C.body
                  in
                  match triggers with
                  | [ tr ] when not key_guards -> add_est tr
                  | _ -> ())
            orig_next_rules;
          (* Inductive propagation over non-recursive views (including min/max aggregates) *)
          List.iter
            (fun st ->
              let heads = List.sort_uniq compare (List.map (fun (ru : C.rule) -> ru.C.head) st) in
              let rec_heads =
                List.filter
                  (fun h ->
                    List.exists
                      (fun (ru : C.rule) ->
                        ru.C.head = h
                        && List.exists
                             (function C.LPos (s, _) | C.LNeg (s, _) -> List.mem s heads | _ -> false)
                             ru.C.body)
                      st)
                  heads
              in
              List.iter
                (fun h ->
                  match List.assoc_opt h rels with
                  | Some ri when ri.role = RView && not (List.mem h rec_heads) ->
                      let rs = List.filter (fun (ru : C.rule) -> ru.C.head = h) st in
                      let rule_est (ru : C.rule) =
                        let eff_args =
                          match ru.C.ragg with
                          | None -> (
                              match
                                List.find_map
                                  (fun (aux, hp, _) ->
                                    if hp = h
                                       && List.exists (function C.LPos (s, _) -> s = aux | _ -> false) ru.C.body
                                    then Some aux
                                    else None)
                                  !last_minmax
                              with
                              | Some aux ->
                                  let aux_est =
                                    List.filter_map (fun (s, idxs) -> if s = aux then Some idxs else None) !seed
                                  in
                                  `Direct aux_est
                              | None -> `Args ru.C.head_args)
                          | Some _ -> (
                              match
                                List.find_map
                                  (fun (aux, _, x) -> if aux = h then Some x else None)
                                  !last_minmax
                              with
                              | Some x -> `Args (ru.C.head_args @ [ C.EVar x ])
                              | None -> `Direct [])
                        in
                        match eff_args with
                        | `Direct xs -> xs
                        | `Args hargs ->
                            let out = ref [] in
                            List.iter
                              (function
                                | C.LPos (s, pats) ->
                                    List.iter
                                      (fun (s', s_idxs) ->
                                        if s' = s then
                                          let pvs =
                                            List.filter_map
                                              (fun j ->
                                                match List.nth_opt pats j with
                                                | Some (C.PVar x) -> Some x
                                                | _ -> None)
                                              s_idxs
                                          in
                                          if List.length pvs = klen then
                                            let h_idxs =
                                              List.filter_map
                                                (fun x ->
                                                  let rec find i = function
                                                    | [] -> None
                                                    | C.EVar y :: rest -> if y = x then Some i else find (i + 1) rest
                                                    | _ :: rest -> find (i + 1) rest
                                                  in
                                                  find 0 hargs)
                                                pvs
                                            in
                                            if List.length h_idxs = klen && not (List.mem h_idxs !out) then
                                              out := h_idxs :: !out)
                                      !seed
                                | _ -> ())
                              ru.C.body;
                            !out
                      in
                      (match List.map rule_est rs with
                       | [] -> ()
                       | first :: rest ->
                           let common =
                             List.filter (fun idxs -> List.for_all (fun cur -> List.mem idxs cur) rest) first
                           in
                           List.iter (fun idxs -> add_est (h, idxs)) common)
                  | _ -> ())
                heads)
            strata;
          let res = !seed in
          Hashtbl.replace est_cache o res;
          res
    in
    List.iter
      (fun (r, o, fk_exprs, h, orig_body, own_text, own_pos) ->
        let o_ri = rel_info c o own_pos in
        let o_key_idxs =
          match List.find_opt (fun (rn, _) -> rn = o) keys with
          | Some (_, ks) -> ks
          | None -> []
        in
        let fk_tys = List.map (fun ki -> core_ty (snd (List.nth o_ri.cols ki))) o_key_idxs in
        let chk_rel = "%own_chk" in
        let cdecls' = cdecls @ [ { C.rname = chk_rel; rcols = fk_tys; rrole = C.Derived } ] in
        let fk_pvars = List.mapi (fun i _ -> Printf.sprintf "%%ok%d" i) o_key_idxs in
        (* Elaborate original pre-injection body and materialize inferred relational witnesses *)
        let cbody, env = elab_body c orig_body in
        let fk_cargs =
          List.map2
            (fun e ki ->
              let ce, ct = elab c env e in
              let want_t = snd (List.nth o_ri.cols ki) in
              if not (fits e ct want_t) then error e.pos "type mismatch in own key";
              ce)
            fk_exprs o_key_idxs
        in
        let ru0 = { C.head = chk_rel; head_args = fk_cargs; body = cbody; rwhen = C.Now; ragg = None } in
        let want_ts = o :: (o ^ "#next") :: own_siblings o @ owner_creation_triggers o in
        let ru = materialize_witnesses cdecls' rel_inferred want_ts stratum_of_rel max_st ru0 in
        (* Disjunct 1: owner O exists at start of tick *)
        let o_pats =
          List.mapi
            (fun ci _ ->
              let rec find_pos k = function
                | [] -> C.PWild
                | ki :: rest -> if ki = ci then C.PVar (List.nth fk_pvars k) else find_pos (k + 1) rest
              in
              find_pos 0 o_key_idxs)
            o_ri.cols
        in
        let d_owner = C.PfAtom (o, o_pats) in
        (* Disjunct 2: O#next explicitly established *)
        let d_next = C.PfAtom (o ^ "#next", List.map (fun v -> C.PVar v) fk_pvars) in
        (* Disjunct 3: any sibling state S owned by O exists at start of tick *)
        let d_siblings =
          List.filter_map
            (fun (ch, ch_fk_cols, o', _) ->
              if o' <> o then None
              else
                match List.assoc_opt ch rels with
                | None -> None
                | Some ch_ri ->
                    let ch_pats =
                      List.map
                        (fun (cname, _) ->
                          let rec find_pos k = function
                            | [] -> C.PWild
                            | fc :: rest -> if fc = cname then C.PVar (List.nth fk_pvars k) else find_pos (k + 1) rest
                          in
                          find_pos 0 ch_fk_cols)
                        ch_ri.cols
                    in
                    Some (C.PfAtom (ch, ch_pats)))
            !last_own_meta
        in
        (* Disjunct 4: a creation rule of owner O (add/upsert/next O, excluding keep) holds on this tick *)
        let d_creators =
          let is_keep (cr : C.rule) =
            let kvs =
              List.filter_map
                (fun ki -> match List.nth_opt cr.C.head_args ki with Some (C.EVar x) -> Some x | _ -> None)
                o_key_idxs
            in
            List.length kvs = List.length o_key_idxs
            && List.exists
                 (function
                   | C.LPos (s, pats) when s = o ->
                       List.for_all2
                         (fun ki kv -> match List.nth_opt pats ki with Some (C.PVar y) -> y = kv | _ -> false)
                         o_key_idxs kvs
                   | _ -> false)
                 cr.C.body
          in
          List.filter_map
            (fun (cr : C.rule) ->
              if cr.C.head <> o || is_keep cr then None
              else
                let kv_map =
                  List.filter_map
                    (fun (kpos, ki) ->
                      match List.nth_opt cr.C.head_args ki with
                      | Some (C.EVar x) -> Some (x, List.nth fk_pvars kpos)
                      | _ -> None)
                    (List.mapi (fun i ki -> (i, ki)) o_key_idxs)
                in
                let pos_goals =
                  List.filter_map
                    (function
                      | C.LPos (s, pats)
                        when s <> o
                             && not (String.ends_with ~suffix:"#next" s)
                             && not (String.ends_with ~suffix:"#updated" s) ->
                          let proj =
                            List.map
                              (function
                                | C.PVar x -> (match List.assoc_opt x kv_map with Some pv -> C.PVar pv | None -> C.PWild)
                                | C.PConst c -> C.PConst c
                                | C.PWild -> C.PWild)
                              pats
                          in
                          if pats = [] || List.exists (function C.PVar _ -> true | _ -> false) proj then
                            Some (C.PfAtom (s, proj))
                          else None
                      | _ -> None)
                    cr.C.body
                in
                let guard_goals =
                  List.filter_map
                    (function
                      | C.LGuard g when List.for_all (fun v -> List.mem_assoc v kv_map) (fv g) ->
                          let m = List.map (fun (x, pv) -> (x, C.EVar pv)) kv_map in
                          Some (C.PfGuard (subst m g))
                      | _ -> None)
                    cr.C.body
                in
                match pos_goals @ guard_goals with
                | [] -> None
                | g0 :: gs -> Some (List.fold_left (fun a b -> C.PfAnd (a, b)) g0 gs))
            orig_next_rules
        in
        (* Disjunct 5: views inductively proved to establish owner O (including through owned states and min/max) *)
        let body_pos_rels =
          List.filter_map (function C.LPos (s, _) -> Some s | _ -> None) ru.C.body
        in
        let d_est =
          List.filter_map
            (fun (v, v_idxs) ->
              if v = o || v = o ^ "#next" || not (List.mem v body_pos_rels) then None
              else
                match List.assoc_opt v rels with
                | Some v_ri when v_ri.role = RView ->
                    let v_pats =
                      List.mapi
                        (fun ci _ ->
                          let rec find_pos k = function
                            | [] -> C.PWild
                            | vi :: rest -> if vi = ci then C.PVar (List.nth fk_pvars k) else find_pos (k + 1) rest
                          in
                          find_pos 0 v_idxs)
                        v_ri.cols
                    in
                    Some (C.PfAtom (v, v_pats))
                | _ -> None)
            (est_for_owner o o_key_idxs)
        in
        let goal_pf = List.fold_left (fun a b -> C.PfOr (a, b)) d_owner (d_next :: d_siblings @ d_creators @ d_est) in
        let goal_prop = { C.pvars0 = fk_pvars; pbody = goal_pf } in
        match C.check_body cdecls' [] ru.C.body with
        | None -> ()
        | Some g -> (
            if trace then
              Printf.eprintf "      own-check %s -> %s: body=[%s] goal=%s\n%!" r o
                (String.concat ", "
                   (List.map (function C.LPos (s, _) -> s | C.LNeg (s, _) -> "not " ^ s | _ -> "?") ru.C.body))
                (show_inferred rels (chk_rel, goal_prop));
            match C.prove_prop cdecls' props ru g goal_prop with
            | None -> ()
            | Some _ ->
                let rule_text = match span_of h.hpos with Some t -> t | None -> "(rule)" in
                error own_pos
                  "cannot prove this property:\n    %s\n  The rule at line %s produces %s facts:\n    %s\n  Nothing establishes that owner %s exists or is created in this tick.\n  Add %s(...) or %s#next(...) to the rule."
                  own_text (show_line h.hpos) r rule_text o o o))
      (List.rev !last_own_checks)
  end;
  List.iter
    (fun (f, p) ->
      if not (C.inv_check props init [ f ]) then
        error p "this initial fact breaks a property of %s: %s" (fst f) (Zint.show_fact f))
    init_at;
  if not (C.db_okb cdecls init) then
    error { line = 1; col = 1 } "internal compiler error: an initial fact is not well typed";
  (* keys: proved at compile time (Static.v) where possible *)
  let role_of_rel n = match List.assoc_opt n rels with Some ri -> Some ri.role | None -> None in
  let msgs_in_l =
    List.filter_map
      (function
        | DMsg (true, _, name, fields, _) -> Some (name, List.map (fun (_, t) -> core_ty t) fields)
        | _ -> None)
      decls
  in
  let ki =
    List.filter (fun (r, _) -> role_of_rel r = Some RInput)
      (C.platform_keys { C.msgs = msgs_in_l; exts; contract = contracts; jsons }
       @ (if browser || List.exists (function DMsg (_, false, _, _, _) -> true | _ -> false) decls then browser_keys else []))
    @ input_keys @ imported_keys @ stored_keys
  in
  if trace then
    Printf.eprintf "      keys of inputs: %s
%!"
      (String.concat ", " (List.map (fun (r, ks) -> r ^ "(" ^ String.concat "," (List.map string_of_int ks) ^ ")") ki));
  let defs = List.concat strata in
  let declared_state = List.filter (fun (r, _) -> role_of_rel r = Some RState) keys in
  let declared_derived =
    List.filter (fun (r, _) -> match role_of_rel r with Some (RView | ROutput) -> true | _ -> false) keys
  in
  (* an aggregate's group columns are a key by construction *)
  let agg_keys =
    List.sort_uniq compare
      (List.filter_map
         (fun (r : C.rule) ->
           if r.C.ragg <> None then Some (r.C.head, List.init (List.length r.C.head_args) Fun.id) else None)
         defs)
  in
  let candidates =
    declared_derived
    @ List.filter (fun k -> not (List.mem k declared_derived)) agg_keys
    @ List.filter_map
        (fun (n, ri) ->
          if ri.role = RView && not (List.mem_assoc n declared_derived) && not (List.mem (n, []) agg_keys) then Some (n, [])
          else None)
        rels
  in
  let key_label (r, ks) =
    let cols = match List.assoc_opt r rels with Some ri -> List.map fst ri.cols | None -> [] in
    if ks = [] then Printf.sprintf "at most one %s per tick" r
    else
      Printf.sprintf "key %s(%s)" r
        (String.concat ", " (List.map (fun i -> match List.nth_opt cols i with Some c -> c | None -> string_of_int i) ks))
  in
  (* keys of views and outputs, each allowed to use the ones proved before it.
     A key that fails is tried again only once a key of something its rules
     read has been proved since (otherwise it would fail the same way). The
     keys nobody declared ("at most one per tick" of a view) are optional
     guesses, so they get the smaller budget of guessed lemmas. *)
  let reads_of r =
    List.sort_uniq compare
      (List.concat_map
         (fun (ru : C.rule) ->
           if ru.C.head = r then List.filter_map (function C.LPos (x, _) | C.LNeg (x, _) -> Some x | _ -> None) ru.C.body
           else [])
         defs)
  in
  (* Partition writer rules by constant key-column values so pairs with
     disjoint constant keys (e.g. 1,000 distinct page node/attr kinds) are
     skipped in O(W) instead of enumerating O(W^2) clashing pairs. *)
  let non_clashing_pairs (type a) ~(rule_of : a -> C.rule) ~(ordered : bool) (ks : int list) (writers : a list) : (a * a) list =
    let emit_bucket_pairs b1 b2 acc =
      List.fold_left
        (fun acc x ->
          List.fold_left
            (fun acc y ->
              if C.const_clash ks (rule_of x) (rule_of y) then acc else (x, y) :: acc)
            acc b2)
        acc b1
    in
    let emit_self_pairs b acc =
      if ordered then emit_bucket_pairs b b acc
      else
        let rec go acc = function
          | [] -> acc
          | x :: rest ->
              let acc =
                List.fold_left
                  (fun acc y -> if C.const_clash ks (rule_of x) (rule_of y) then acc else (x, y) :: acc)
                  acc (x :: rest)
              in
              go acc rest
        in
        go acc b
    in
    if ks = [] || List.length writers <= 16 then emit_self_pairs writers []
    else
      let const_at r i =
        match List.nth_opt (rule_of r).C.head_args i with Some (C.EConst (v, _)) -> Some v | _ -> None
      in
      let best_col =
        List.fold_left
          (fun best i ->
            let tbl = Hashtbl.create 16 in
            let wilds = ref 0 in
            List.iter
              (fun w ->
                match const_at w i with
                | Some v -> Hashtbl.replace tbl v ()
                | None -> incr wilds)
              writers;
            let distinct = Hashtbl.length tbl in
            if distinct >= 2 then
              match best with
              | Some (_, bd, bw) when bd > distinct || (bd = distinct && bw <= !wilds) -> best
              | _ -> Some (i, distinct, !wilds)
            else best)
          None ks
      in
      match best_col with
      | None -> emit_self_pairs writers []
      | Some (col, _, _) ->
          let buckets : (C.value, a list) Hashtbl.t = Hashtbl.create 32 in
          let wild = ref [] in
          List.iter
            (fun w ->
              match const_at w col with
              | Some v ->
                  let prev = Option.value ~default:[] (Hashtbl.find_opt buckets v) in
                  Hashtbl.replace buckets v (w :: prev)
              | None -> wild := w :: !wild)
            writers;
          let acc = emit_self_pairs !wild [] in
          Hashtbl.fold
            (fun _ b acc ->
              let acc = emit_self_pairs b acc in
              if !wild = [] then acc
              else if ordered then emit_bucket_pairs !wild b (emit_bucket_pairs b !wild acc)
              else emit_bucket_pairs !wild b acc)
            buckets acc
  in
  (* OL_TRACE: for a slow key, the pairs of rules that took longest *)
  let slow_pairs r ks known =
    let writers = List.filter (fun (ru : C.rule) -> ru.C.head = r && ru.C.ragg = None) defs in
    let line (ru : C.rule) =
      match List.find_opt (fun ((x : C.rule), _) -> x == ru || x = ru) rules with Some (_, p) -> p.line | None -> 0
    in
    let times =
      List.map
        (fun (r1, r2) ->
          let t0 = Sys.time () in
          let res = C.key_pair cdecls props known defs ks r1 r2 in
          let dt = Sys.time () -. t0 in
          if dt > 1. then
            Printf.eprintf "        lines %d and %d: %.1fs (%s)\n%!" (line r1) (line r2) dt
              (if res = None then "proved" else "not proved");
          (dt, line r1, line r2))
        (non_clashing_pairs ~rule_of:Fun.id ~ordered:true ks writers)
    in
    let top = List.filteri (fun i _ -> i < 8) (List.sort (fun (a, _, _) (b, _, _) -> compare b a) times) in
    Printf.eprintf "      %d pairs of rules write %s; the slowest:\n%!" (List.length times) r;
    List.iter (fun (t, a, b) -> Printf.eprintf "        %.2fs: lines %d and %d\n%!" t a b) top
  in
  let hopeless = Hashtbl.create 16 in
  (* each rule read through a view it reads (Static.unfold_rules), as
     Static.derived_keys_ok proves keys of views and outputs from them *)
  let udefs = List.concat_map (C.unfold_rules cdecls defs) defs in
  let prove_derived k0 =
    let attempt proven ((r, ks) as k) =
      let guess = not (List.mem k declared_derived || List.mem k agg_keys) in
      let full = !Ol_budget.steps in
      (* a true "at most one per tick" follows in a few steps from what it reads *)
      if guess then Ol_budget.steps := min full (!infer_budget / 5);
      Fun.protect ~finally:(fun () -> Ol_budget.steps := full) (fun () ->
          let t0 = Sys.time () in
          (* from the rules as written, or (a declared key) from them read
             through the views they read, as Static.derived_keys_ok tries *)
          let with_rules rs =
            (* the key's non-clashing pairs of rules, in parallel first (Par) *)
            let writers = List.filter (fun (ru : C.rule) -> ru.C.head = r && ru.C.ragg = None) rs in
            Proofcache.prefetch ~deadline:(Unix.gettimeofday () +. !proof_secs)
              (List.map
                 (fun (r1, r2) -> fun () -> C.pair_ob cdecls props (k0 @ proven) defs ks r1 r2)
                 (non_clashing_pairs ~rule_of:Fun.id ~ordered:false ks writers));
            timed_proof (key_label (r, ks)) (fun () -> C.key_rules_ok_c Proofcache.oracle cdecls props (k0 @ proven) defs r ks rs)
          in
          let ok = with_rules defs || ((not guess) && with_rules udefs) in
          if trace && Sys.time () -. t0 > 5. then slow_pairs r ks (k0 @ proven);
          ok)
    in
    (* in the order of the strata, so the keys of what a view reads are
       tried (and usually proved) before its own; each attempt may use
       every key proved before it *)
    let level r =
      let rec find i = function
        | [] -> max_int
        | st :: rest -> if List.exists (fun (ru : C.rule) -> ru.C.head = r) st then i else find (i + 1) rest
      in
      find 0 strata
    in
    let ordered = List.stable_sort (fun (a, _) (b, _) -> compare (level a) (level b)) candidates in
    (* a guessed "at most one per tick" can only hold if every rule of the
       view reads something that is itself one per tick *)
    let consts (ru : C.rule) = List.mapi (fun i e -> match e with C.EConst (v, _) -> Some (i, v) | _ -> None) ru.C.head_args in
    let clash r1 r2 =
      List.exists
        (function Some (i, v) -> List.exists (function Some (j, w) -> i = j && v <> w | None -> false) (consts r2) | None -> false)
        (consts r1)
    in
    let plausible known ((r, ks) as k) =
      List.mem k declared_derived || List.mem k agg_keys || ks <> []
      || (* rules writing different constants make different facts *)
      (not (List.exists (fun r1 -> r1.C.head = r && List.exists (fun r2 -> r2.C.head = r && clash r1 r2) defs) defs)
      && List.for_all
           (fun (ru : C.rule) ->
             ru.C.head <> r
             || List.exists (function C.LPos (x, _) -> List.mem (x, []) known | _ -> false) ru.C.body)
           defs)
    in
    let rec go proven pending changed =
      let worth ((r, _) as k) =
        plausible (k0 @ proven) k
        && match changed with None -> true | Some rs -> List.exists (fun x -> List.mem x rs) (r :: reads_of r)
      in
      let proven', got =
        List.fold_left
          (fun (pr, got) k -> if worth k && attempt pr k then (pr @ [ k ], got @ [ k ]) else (pr, got))
          (proven, []) pending
      in
      if got = [] then begin
        (* what is left could not be proved with every key there was; a later
           pass (after a state key is dropped) only has fewer, so skip it then *)
        List.iter (fun k -> Hashtbl.replace hopeless k ()) pending;
        proven
      end
      else go proven' (List.filter (fun k -> not (List.mem k got)) pending) (Some (List.map fst got))
    in
    go [] (List.filter (fun k -> not (Hashtbl.mem hopeless k)) ordered) None
  in
  (* the keys of views proved in the first round, when every declared key of
     state is assumed: a state key that fails is explained with these, so its
     message shows the first thing that went wrong, not the keys that failed
     only because it did *)
  let first_round = ref [] in
  let rec settle_keys ks_state =
    let kd = prove_derived (ki @ ks_state) in
    if ks_state = declared_state then first_round := kd;
    let ok =
      List.filter
        (fun ((r, ks) as k) ->
          timed_proof (key_label (r, ks)) (fun () ->
              C.state_keys_ok_c Proofcache.oracle prog props (ki @ ks_state @ kd) [ k ]))
        ks_state
    in
    if List.length ok = List.length ks_state then (ks_state, kd)
    else begin
      if trace then
        List.iter (fun k -> if not (List.mem k ok) then
          Printf.eprintf "      state key not proved: %s; rechecking dependents\n%!" (key_label k)) ks_state;
      settle_keys ok
    end
  in
  let ks_state, kd = if !proving then settle_keys declared_state else ([], []) in
  if !proving && not (timed "verified check of all keys" (fun () ->
             C.derived_keys_ok_c Proofcache.oracle prog props (ki @ ks_state) kd
             && C.state_keys_ok_c Proofcache.oracle prog props (ki @ ks_state @ kd) ks_state))
  then error { line = 1; col = 1 } "internal compiler error: the verified checker rejects the keys";
  List.iter
    (fun (r, ks) ->
      if not (C.key_check init r ks) then
        error { line = 1; col = 1 } "the initial facts break key %s" r)
    ks_state;
  let key_text (r, ks) =
    let cols = match List.assoc_opt r rels with Some ri -> List.map fst ri.cols | None -> [] in
    Printf.sprintf "%s(%s)" r (String.concat ", " (List.map (fun i -> List.nth cols i) ks))
  in
  let proved_keys = ks_state @ kd in
  let line_of (ru : C.rule) =
    match List.find_opt (fun ((x : C.rule), _) -> x == ru) rules with
    | Some (_, p) -> p.line
    | None -> ( match List.find_opt (fun ((x : C.rule), _) -> x = ru) rules with Some (_, p) -> p.line | None -> 0)
  in
  (* whether key [k] would be proved if the keys [kctx] held: no two rules
     that make its facts could share it *)
  (* a view's or output's writers, read through what they read (Static.unfold_rules) *)
  let unfold_writers state writers =
    if state then writers else List.concat_map (fun ((ru : C.rule), p) -> List.map (fun r -> (r, p)) (C.unfold_rules cdecls defs ru)) writers
  in
  let provable_assuming kctx (r, ks) =
    let state = role_of_rel r = Some RState in
    let writers =
      unfold_writers state (List.filter (fun ((ru : C.rule), _) -> ru.C.head = r && (ru.C.rwhen = C.Next) = state) rules)
    in
    List.for_all (fun ((ru : C.rule), _) -> ru.C.ragg = None) writers
    && List.for_all
         (fun (((r1 : C.rule), _), ((r2 : C.rule), _)) -> C.key_pair cdecls props kctx defs ks r1 r2 = None)
         (non_clashing_pairs ~rule_of:fst ~ordered:true ks writers)
  in
  (* why a key is not proved: two rules whose facts could share it *)
  let key_why kctx ((r, ks) as k) =
    let state = role_of_rel r = Some RState in
    let writers =
      unfold_writers state (List.filter (fun ((ru : C.rule), _) -> ru.C.head = r && (ru.C.rwhen = C.Next) = state) rules)
    in
    let text, fix =
      match String.index_opt r '#' with
      | Some i when String.sub r i (String.length r - i) = "#op" ->
          let base = String.sub r 0 i in
          ( Printf.sprintf "an update and a delete of %s could both apply to one key in one tick" base,
            Printf.sprintf "  Make their conditions exclusive, or say which wins: `prefer delete %s.` or `prefer update %s.`" base base )
      | _ ->
          ( Printf.sprintf "cannot prove key %s" (key_text k),
            if !strict_mode || !sandbox then "  Fix the rules or state a property."
            else Printf.sprintf "  Fix the rules, state a property, or write `checked key %s.` to check it on every tick instead." (key_text k) )
    in
    let line_text rp = Printf.sprintf "line %s: %s" (show_line rp) (match span_of rp with Some t -> t | None -> "(rule)") in
    match List.find_opt (fun ((ru : C.rule), _) -> ru.C.ragg <> None) writers with
    | Some (_, rp) -> Printf.sprintf "%s: the rule at %s aggregates, and keys of aggregates are not proved.\n%s" text (line_text rp) fix
    | None -> (
        let pairs = non_clashing_pairs ~rule_of:fst ~ordered:true ks writers in
        let failing_with kctx =
          List.find_map
            (fun (((r1 : C.rule), p1), ((r2 : C.rule), p2)) ->
              match C.key_pair cdecls props kctx defs ks r1 r2 with
              | Some lits -> Some (r1, p1, r2, p2, lits)
              | None -> None)
            pairs
        in
        (* the root cause: the case that fails even when every declared state
           key holds now (as the proof of a state key assumes of itself), not
           one that only fails because another key was not proved *)
        let assumed = kctx @ List.filter (fun x -> not (List.mem x kctx)) (declared_state @ !first_round) in
        let kctx, failing =
          match failing_with assumed with Some f -> (assumed, Some f) | None -> (kctx, failing_with kctx)
        in
        (* an example must be a state the proof is about: one where the keys
           and properties it assumes hold *)
        let valid (d : C.db) =
          let d' = C.norm d in
          List.for_all (fun (x, xs) -> C.key_check d' x xs) kctx && C.inv_check (pure_props props) d' d
        in
        match failing with
        | None -> Printf.sprintf "%s.\n%s" text fix
        | Some (r1, p1, r2, p2, lits) when gave_up lits ->
            Printf.sprintf "%s: %s" text
              (gave_up_msg (Printf.sprintf "it for the rules at lines %s and %s" (show_line p1) (show_line p2))
                 (blowup_sources rules props [ r1; r2 ]))
        | Some (r1, p1, r2, p2, lits) ->
            let key_line_of ru =
              if ru == r1 then Ast.line_in p1
              else if ru == r2 then Ast.line_in p2
              else let l = line_of ru in if l = 0 then 0 else Ast.line_in { line = l; col = 1 }
            in
            let example =
              match
                Cex.key_example ~decls:cdecls ~strata ~next_rules:prog.C.next_rules ~world:(Lazy.force cex_world)
                  ~is_base:(fun x -> match role_of_rel x with Some (RInput | RState) -> true | _ -> false)
                  ~line_of:key_line_of ~valid r ks r1 r2 lits
              with
              | Some e -> e
              | None -> ""
            in
            let i1 = C.insts r1.C.body and i2 = C.insts r2.C.body in
            let all = i1 @ i2 in
            let n1 = List.length i1 and h2 = List.length all in
            let qs =
              C.neg_queries (fun x -> C.AV x) r1.C.body
              @ C.neg_queries (fun x -> C.AW x) r2.C.body
              @ List.map (fun ((q, _), _) -> q) (C.closures defs all)
            in
            let col rel i =
              match List.assoc_opt rel rels with
              | Some ri -> (match List.nth_opt ri.cols i with Some (n, _) -> n | None -> string_of_int i)
              | None -> string_of_int i
            in
            let rec name = function
              | C.AV x -> clean x
              | C.AW x -> clean x ^ "'"
              | C.AH i -> r ^ "." ^ col r i
              | C.AF (j, i) when j = h2 -> r ^ "'." ^ col r i
              | C.AF (j, i) ->
                  let rel = fst (List.nth all j) in
                  rel ^ (if j >= n1 then "'" else "") ^ "." ^ col rel i
              | C.AE q -> (
                  match List.nth_opt qs q with
                  | Some (qr, args) ->
                      Printf.sprintf "%s(%s)" qr
                        (String.concat ", " (List.map (function Some t -> show_tm name t | None -> "_") args))
                  | None -> "?")
            in
            let show = function
              | C.LTrue (C.TA (C.AE q)) -> "there is " ^ name (C.AE q)
              | C.LFalse (C.TA (C.AE q)) -> "there is no " ^ name (C.AE q)
              | l -> show_lit name l
            in
            (* leave out how patterns bind (x == fact.col), facts that follow
               from others, and != already implied by an == to a constant *)
            let nneg = List.length (C.neg_queries (fun x -> C.AV x) r1.C.body) + List.length (C.neg_queries (fun x -> C.AW x) r2.C.body) in
            let read = function C.AF (j, _) -> j < h2 | _ -> false in
            let var = function C.AV _ | C.AW _ -> true | _ -> false in
            let orient = function
              | C.LTrue (C.TBin (C.OEq, (C.TC _ as c), (C.TA _ as a))) -> C.LTrue (C.TBin (C.OEq, a, c))
              | C.LFalse (C.TBin (C.OEq, (C.TC _ as c), (C.TA _ as a))) -> C.LFalse (C.TBin (C.OEq, a, c))
              | l -> l
            in
            let lits = List.map orient (List.rev lits) in
            let fixed = List.filter_map (function C.LTrue (C.TBin (C.OEq, C.TA a, C.TC _)) -> Some a | _ -> None) lits in
            let keep = function
              | C.LTrue (C.TBin (C.OEq, C.TA a, C.TA b)) when (var a && read b) || (read a && var b) -> false
              | C.LTrue (C.TBin (C.OEq, C.TA a, C.TC _)) when read a -> false
              | C.LFalse (C.TBin (C.OEq, C.TA a, C.TC _)) when List.mem a fixed -> false
              | C.LTrue (C.TA (C.AE q)) | C.LFalse (C.TA (C.AE q)) -> q < nneg
              | _ -> true
            in
            let shown =
              List.fold_left (fun acc l -> let x = show l in if List.mem x acc then acc else acc @ [ x ]) []
                (List.filter keep lits)
            in
            let aggs = List.sort_uniq compare (List.map fst agg_keys) in
            let agg_reads =
              List.filter_map
                (fun (rel, _) -> if List.mem rel aggs then Some (Printf.sprintf "the contents of %s (an aggregate)" rel) else None)
                all
            in
            let parts =
              opaque_parts
                ~skip_col:(fun i -> List.nth_opt r1.C.head_args i = List.nth_opt r2.C.head_args i)
                ~col [ (r1, p1); (r2, p2) ] lits
              @ List.sort_uniq compare agg_reads
            in
            let case =
              if example <> "" then example
              else
                "\n  and nothing rules out a case where (the second rule's names are primed):\n    "
                ^ String.concat "\n    " shown ^ "\n"
            in
            let case =
              case
              ^
              if String.ends_with ~suffix:"#op" r then ""
              else
              match key_fix cdecls props kctx defs ks r1 r2 with
              | Some (y, lit) -> (
                  match List.find_opt (fun ((x : C.rule), _) -> x == y) rules with
                  | Some (_, yp) -> fix_text yp lit "with it, the checker proves these two rules agree on the key"
                  | None -> "")
              | None -> ""
            in
            Printf.sprintf "%s: two %s facts could agree on it and still differ.\n  One made by %s\n  and one by %s%s%s" text r
              (line_text p1) (line_text p2) case
              (if example <> "" && parts = [] then "" else hint ~outcome:("key " ^ key_text k) parts ^ inference_note ()))
  in
  let runtime_keys = List.filter (fun k -> not (List.mem k proved_keys)) keys in
  let is_first_branch_key r =
    match String.index_opt r '#' with
    | Some i when i + 1 < String.length r && r.[i + 1] = 'f' -> true
    | _ -> false
  in
  let keys_report =
    List.map (fun k -> "proved: key " ^ key_text k)
      (List.filter (fun ((r, _) as k) -> List.mem k keys && not (is_first_branch_key r)) proved_keys)
    @ List.map
        (fun (r, ks) ->
          if ks = [] then Printf.sprintf "proved: at most one %s fact per tick" r
          else "proved: key " ^ key_text (r, ks))
        (List.filter (fun ((r, _) as k) -> not (List.mem k keys) && not (is_first_branch_key r)) kd)
    @ List.map (fun k -> "not proved, checked on every tick instead: key " ^ key_text k)
        (List.filter (fun (r, _) -> not (is_first_branch_key r)) runtime_keys)
  in
  (* answers: proved at compile time (Answers.v) where possible *)
  (* An answer about state means the next state (a foreign key, a promise):
     that is what the run-time check reads (Server.violations_gen), while the
     static checker reads the tick's facts, the old state's. So those are
     checked on every tick, never proved here. *)
  let about_state (src, _, targets) =
    role_of_rel src = Some RState || List.exists (fun (t, _) -> role_of_rel t = Some RState) targets
  in
  let proved_answers, runtime_answers =
    if not !proving then ([], answers) else
    List.partition
      (fun ((src, k, targets) as a) ->
        (not (about_state a))
        && timed_proof (Printf.sprintf "answers for %s" src) (fun () -> Proofcache.holds (C.ans_ob cdecls props src k targets defs)))
      answers
  in
  if not (C.answers_ok_c Proofcache.oracle prog props (List.map (fun (s, k, t) -> ((s, k), t)) proved_answers)) then
    error { line = 1; col = 1 } "internal compiler error: the verified checker rejects the answers";
  let answer_text (src, k, targets) =
    let col r i =
      match List.assoc_opt r rels with
      | Some ri -> (match List.nth_opt ri.cols i with Some (c, _) -> c | None -> string_of_int i)
      | None -> string_of_int i
    in
    Printf.sprintf "answers %s(%s) by %s" src (col src k)
      (String.concat " || " (List.map (fun (t, kt) -> Printf.sprintf "%s(%s)" t (col t kt)) targets))
  in
  (* searched once per case: the report and the error both say why *)
  let answer_examples = Hashtbl.create 4 in
  let answer_example src k targets qs lits =
    match Hashtbl.find_opt answer_examples (src, k, targets, qs, lits) with
    | Some e -> e
    | None ->
        let e =
          Cex.answer_example ~decls:cdecls ~strata ~world:(Lazy.force cex_world)
            ~is_base:(fun x -> match role_of_rel x with Some (RInput | RState) -> true | _ -> false)
            ~valid:(fun d ->
              let d' = C.norm d in
              List.for_all (fun (x, xs) -> C.key_check d' x xs) (ki @ ks_state @ kd) && C.inv_check (pure_props props) d' d)
            src k targets qs lits
        in
        Hashtbl.replace answer_examples (src, k, targets, qs, lits) e;
        e
  in
  (* why an answer is not proved: a case of the request no rule answers *)
  let answer_why ((src, k, targets) as a) =
    if about_state a then
      " (about the next state: checked on every tick, as `foreign`, `promise` and `checked answers` say; an unmarked one is an error)"
    else
    match C.answer_case cdecls props src k targets defs with
    | None -> ""
    | Some (lits, _) when gave_up lits ->
        let rs = List.filter_map (fun ((r : C.rule), _) -> if List.mem_assoc r.C.head targets then Some r else None) rules in
        "\n  " ^ gave_up_msg "it" (blowup_sources rules props rs)
    | Some (lits, qs) when
        answer_example src k targets qs lits <> None ->
        Option.get (answer_example src k targets qs lits)
    | Some (lits, qs) ->
        let cols = match List.assoc_opt src rels with Some ri -> List.map fst ri.cols | None -> [] in
        let rec name = function
          | C.AF (0, i) -> (match List.nth_opt cols i with Some c -> c | None -> string_of_int i)
          | C.AF (j, i) -> (
              (* a column of the fact query j - 1 found (Answers.v: its witness) *)
              match List.nth_opt qs (j - 1) with
              | Some (r, _) ->
                  let rc = match List.assoc_opt r rels with Some ri -> List.map fst ri.cols | None -> [] in
                  Printf.sprintf "%s.%s" r (match List.nth_opt rc i with Some c -> c | None -> string_of_int i)
              | None -> "?")
          | C.AE j -> (
              match List.nth_opt qs j with
              | Some (r, args) ->
                  Printf.sprintf "%s(%s)" r
                    (String.concat ", "
                       (List.map (function Some t -> show_tm name t | None -> "_") args))
              | None -> "?")
          | _ -> "?"
        in
        let show = function
          | C.LTrue (C.TA (C.AE j)) -> "there is " ^ name (C.AE j)
          | C.LFalse (C.TA (C.AE j)) -> "there is no " ^ name (C.AE j)
          | l -> show_lit name l
        in
        (* constants on the right; a column equal to a constant needs no "!=" *)
        let orient = function
          | C.LTrue (C.TBin (C.OEq, (C.TC _ as c), (C.TA _ as a))) -> C.LTrue (C.TBin (C.OEq, a, c))
          | C.LFalse (C.TBin (C.OEq, (C.TC _ as c), (C.TA _ as a))) -> C.LFalse (C.TBin (C.OEq, a, c))
          | l -> l
        in
        let lits = List.map orient (List.rev lits) in
        let fixed = List.filter_map (function C.LTrue (C.TBin (C.OEq, C.TA a, C.TC _)) -> Some a | _ -> None) lits in
        let lits =
          List.filter (function C.LFalse (C.TBin (C.OEq, C.TA a, C.TC _)) -> not (List.mem a fixed) | _ -> true) lits
        in
        let is_fact = function C.LTrue (C.TA (C.AE _)) | C.LFalse (C.TA (C.AE _)) -> true | _ -> false in
        let lits = List.filter (fun l -> not (is_fact l)) lits @ List.filter is_fact lits in
        let shown = List.fold_left (fun acc l -> let s = show l in if List.mem s acc then acc else acc @ [ s ]) [] lits in
        if shown = [] then "" else "\n         no rule answers a " ^ src ^ " where: " ^ String.concat ", " shown
  in
  (* what the answer checker cannot see into: target rules it cannot use at
     all, and nonlinear arithmetic in the case *)
  let answer_parts (src, k, targets) =
    (* a rule that reads another obligation's request (another route's view, its
       #bad, unrouted) answers that one, not this: not worth naming *)
    let others = List.filter_map (fun ((s, _, _), _, _) -> if s <> src then Some s else None) answers_c in
    let reads_other (ra : C.rule) =
      List.exists (function C.LPos (r, _) -> List.mem r others | _ -> false) ra.C.body
    in
    let unusable =
      List.filter_map
        (fun ((ra : C.rule), (rp : pos)) ->
          match List.assoc_opt ra.C.head targets with
          | Some ko when ra.C.rwhen = C.Now && not (reads_other ra) && C.fire src k ko ra [] = None ->
              let why =
                if ra.C.ragg <> None then "it aggregates"
                else if List.exists (function C.LBind _ -> true | _ -> false) ra.C.body then "it binds a variable with ="
                else "two facts it reads share a variable the request does not give, or a condition it cannot translate"
              in
              Some (Printf.sprintf "the rule at line %s (%s)" (show_line rp) why)
          | _ -> None)
        rules
    in
    let lits = match C.answer_case cdecls props src k targets defs with Some (l, _) -> l | None -> [] in
    let collect_hints =
      if not (List.exists (function DRoute (_, _, _, name, _) -> name = src | _ -> false) written) then []
      else
        List.filter_map
          (fun ((ra : C.rule), (rp : pos)) ->
            if not (List.mem_assoc ra.C.head targets) || reads_other ra
               || List.exists (function C.LPos (r, _) -> r = src | _ -> false) ra.C.body then None
            else
              List.find_map
                (function
                  | C.LPos (r, _) when List.exists (fun ((a : C.rule), _) -> a.C.head = r && a.C.ragg <> None) rules ->
                      Some (Printf.sprintf
                        "the rule at line %s reads collect view %s without route view %s; add %s(...) to its body and handle an empty collection's missing group"
                        (show_line rp) r src src)
                  | _ -> None)
                ra.C.body)
          rules
    in
    unusable @ collect_hints @ opaque_parts ~col:(fun _ i -> string_of_int i) [] lits
  in
  (* Prove every refinement construction T(...) (including inside option<T>,
     list<T>, result<T, E>, tuples, records, if/match branches, and inlined fns)
     using the Rocq-verified prover [C.prove_prop]. Placing [ob] directly in
     [ref_goal.pbody] ensures [Props.pf_goal] decomposes ELet/EIf/OAnd/OOr. *)
  if !proving then begin
    let dedup_ctx ctx =
      let seen = Hashtbl.create 16 in
      List.filter
        (fun (x, _) ->
          if Hashtbl.mem seen x then false
          else (Hashtbl.add seen x (); true))
        ctx
    in
    List.iter
      (fun ((r, _), obs) ->
        if obs <> [] then
          match C.check_body cdecls [] r.C.body with
          | None -> ()
          | Some raw_ctx ->
              let ctx = dedup_ctx raw_ctx in
              let vars = List.map fst ctx in
              let tys = List.map snd ctx in
              let ref_decls = cdecls @ [ { C.rname = "%ref"; rcols = tys; rrole = C.Derived } ] in
              let check_r =
                { C.head = "%ref"; head_args = List.map (fun x -> C.EVar x) vars; rwhen = C.Now; body = r.C.body; ragg = None }
              in
              List.iter
                (fun (rn, rp, ob) ->
                  let ref_goal = { C.pvars0 = vars; pbody = C.PfGuard ob } in
                  let ok =
                    match C.check_body ref_decls [] r.C.body with
                    | Some ctx' -> C.prove_prop ref_decls props check_r ctx' ref_goal = None
                    | None -> false
                  in
                  if not ok then
                    error rp "cannot prove refinement %s(...) satisfies its condition (add a guard proving it first)" rn)
                obs)
      rules_with_obs
  end;
  let div_report = if !proving then div_warnings cdecls props rules else [] in
  let overflow_report =
    if !proving && (!check_overflow || !sandbox) then overflow_warnings cdecls props rules else []
  in
  (* keep R.: the compiled program has the copy rule Keep.tick_keeps is about *)
  let keep_report =
    List.rev_map
      (fun (r, negs) ->
        if not (C.keep_rule prog r negs) then
          error { line = 1; col = 1 } "internal: keep %s did not compile to a rule that carries %s over" r r;
        Printf.sprintf "proved: keep %s: every %s fact whose key no update or delete accepted is carried over (Keep.tick_keeps)" r r)
      !last_kept
  in
  (* the view R#op is the compiler's: an update and a delete of one key *)
  let op_text l =
    match String.index_opt l '#' with
    | Some i when String.length l > i + 3 && String.sub l i 4 = "#op(" ->
        let start = String.rindex_from l i ' ' + 1 in
        let r = String.sub l start (i - start) in
        if String.length l >= 7 && String.sub l 0 7 = "proved:" then
          Printf.sprintf "proved: no update and delete of %s apply to one key in one tick" r
        else Printf.sprintf "%s (an update and a delete of %s in one tick)" l r
    | _ -> l
  in
  let keys_report =
    keep_report
    @ List.map op_text keys_report
    @ List.map (fun a -> "proved: " ^ answer_text a) proved_answers
    @ List.map
        (fun a -> "not proved, checked on every tick instead: " ^ answer_text a ^ if !proving then answer_why a else "")
        runtime_answers
  in
  let requirements = requirements_report ~written ~rels ~rules ~keys ~proved_keys ~key_text ~answers ~proved_answers ~answer_text ~prop_report ~next_report in
  (* an outcome not marked [checked] must be proved, like a property *)
  let proved_k = ki @ ks_state @ kd in
  (* Keys are proved assuming each other, so one that fails can take others
     with it. Sort topologically by stratum (state first, then lowest stratum
     first) so root causes appear before downstream views/outputs. *)
  let stratum_of r =
    let rec find i = function
      | [] -> if role_of_rel r = Some RState then -1 else 1000000
      | rs :: rest -> if List.exists (fun (ru : C.rule) -> ru.C.head = r) rs then i else find (i + 1) rest
    in
    if role_of_rel r = Some RState then -1 else find 0 strata
  in
  let failed_keys =
    if not !proving then []
    else
      List.filter (fun (k, chk, _) -> not chk && not (List.mem k proved_keys)) keys_c
      |> List.sort (fun ((r1, _), _, _) ((r2, _), _, _) -> compare (stratum_of r1) (stratum_of r2))
  in
  let declared_keys = List.map (fun (k, _, _) -> k) keys_c in
  let dependent =
    if List.length failed_keys < 2 then []
    else
      List.filter_map
        (fun (k, _, _) ->
          match within (fun () -> provable_assuming (proved_k @ List.filter (fun x -> x <> k) declared_keys) k) with
          | Some true -> Some k
          | _ -> None)
        failed_keys
  in
  (* if every failure depends on another, show them all: it is a cycle *)
  let dependent = if List.length dependent = List.length failed_keys then [] else dependent in
  let root_failed_keys = List.filter (fun (k, _, _) -> not (List.mem k dependent)) failed_keys in
  let max_root_keys = 10 in
  let shown_root_keys = List.filteri (fun i _ -> i < max_root_keys) root_failed_keys in
  let hidden_root_keys = List.filteri (fun i _ -> i >= max_root_keys) root_failed_keys in
  let unproved =
    if not !proving then [] else
    List.map
      (fun (k, _, p) ->
        ( p,
          match within (fun () -> key_why proved_k k) with
          | Some why -> why
          | None ->
              if !strict_mode || !sandbox then
                Printf.sprintf "cannot prove key %s: %s.\n  Fix the rules or state a property."
                  (key_text k) (out_of_time "looking for an example of why")
              else
                Printf.sprintf "cannot prove key %s: %s.\n  Fix the rules, state a property, or write `checked key %s.` to check it on every tick instead."
                  (key_text k) (out_of_time "looking for an example of why") (key_text k) ))
      shown_root_keys
    @ (match hidden_root_keys with
       | [] -> []
       | ks ->
           [ ( (match shown_root_keys with (_, _, p) :: _ -> p | [] -> { line = 1; col = 1 }),
               Printf.sprintf "and %d more unproved key%s: %s" (List.length ks)
                 (if List.length ks = 1 then "" else "s")
                 (String.concat ", " (List.map (fun (k, _, _) -> key_text k) ks)) ) ])
    @ (match dependent with
       | [] -> []
       | ks ->
           [ ( (match failed_keys with (_, _, p) :: _ -> p | [] -> { line = 1; col = 1 }),
               Printf.sprintf "and %d more key%s that would be proved if the one%s above were: %s" (List.length ks)
                 (if List.length ks = 1 then "" else "s")
                 (if List.length failed_keys - List.length ks = 1 then "" else "s")
                 (String.concat ", " (List.map key_text ks)) ) ])
    @ (let failed_answers = List.filter (fun (a, chk, _) -> not chk && not (List.mem a proved_answers)) answers_c in
       let format_answer (a, _, p) =
         let (src, k, targets) = a in
         let gave =
           match C.answer_case cdecls props src k targets defs with Some (l, _) -> gave_up l | None -> false
         in
         let why = answer_why a in
         (* a confirmed example (it ends a line) already says what the case is *)
         let confirmed = String.length why > 0 && why.[String.length why - 1] = '\n' in
         ( p,
           Printf.sprintf "cannot prove %s%s%s%s" (answer_text a) why
             (if gave || (confirmed && answer_parts a = []) then ""
              else hint ~outcome:(answer_text a) (answer_parts a) ^ inference_note ())
             (if src = "request" && List.exists (function DRoute _ -> true | _ -> false) written then
                "\nWith routes, this line is not needed: each route's view, its #bad view and unrouted get an \
                 answers of their own, proved, and together they cover every request. Drop it."
              else "") )
       in
       if List.length failed_answers <= 3 then List.map format_answer failed_answers
       else
         let shown = List.filteri (fun i _ -> i < 3) failed_answers in
         let hidden = List.filteri (fun i _ -> i >= 3) failed_answers in
         let p0 = match shown with (_, _, p) :: _ -> p | [] -> { line = 1; col = 1 } in
         List.map format_answer shown
         @ [ ( p0,
               Printf.sprintf "and %d more unproved answers obligation%s: %s"
                 (List.length hidden)
                 (if List.length hidden = 1 then "" else "s")
                 (String.concat ", " (List.map (fun (a, _, _) -> answer_text a) hidden)) ) ])
  in
  (match unproved with
   | [] -> ()
   | (p, _) :: _ ->
       Ast.all_errors := unproved;
       error p "%s" (String.concat "\n\n" (List.map snd unproved)));
  (* eventually: what must happen, proved with certificates (theories/Live.v) *)
  let cs_lives = ref [] in
  let live_report =
    let lives = List.filter_map (function DEventually l -> Some l | _ -> None) decls in
    let lives = if !proving then lives else [] in
    List.map
      (fun (ld : live_decl) ->
        let ri = rel_info c ld.lrel ld.lpos in
        if ri.role <> RState then error ld.lpos "eventually starts from a fact of the state; %s is not state" ld.lrel;
        if List.length ld.largs <> List.length ri.cols then
          error ld.lpos "%s has %d columns" ld.lrel (List.length ri.cols);
        (* the columns' names; a constant or repeated name is a condition *)
        let extra = ref [] in
        let names =
          List.mapi
            (fun i (a : expr) ->
              let v = fresh c ("c" ^ string_of_int i) in
              match a.e with
              | EVar x when not (is_case c x) && not (List.mem x (List.map fst !extra)) && not (List.mem_assoc x []) -> x
              | EWild -> v
              | _ ->
                  extra := (v, a) :: !extra;
                  v)
            ld.largs
        in
        let names =
          (* a variable named twice: the second is a condition *)
          List.mapi
            (fun i x ->
              if List.mem x (List.filteri (fun j _ -> j < i) names) then begin
                let v = fresh c ("c" ^ string_of_int i) in
                extra := (v, { e = EVar x; pos = ld.lpos }) :: !extra;
                v
              end
              else x)
            names
        in
        let env = List.combine names (List.map snd ri.cols) in
        let cond_of (e : expr) =
          let ce, t = elab c env e in
          if t <> TyBool then error e.pos "a condition must be a bool, but this is a %s" (show_sty t);
          ce
        in
        let conds =
          List.map (fun (v, (a : expr)) -> cond_of { e = EBin ("==", { e = EVar v; pos = a.pos }, a); pos = a.pos }) (List.rev !extra)
          @ List.map cond_of ld.lconds
        in
        let m = C.src_map names in
        List.iter2
          (fun ce (e : expr) -> if C.trc m ce = None then error e.pos "the checker cannot reason about this condition (it uses let, fold or pairs)")
          (List.map cond_of ld.lconds) ld.lconds;
        let dl, dt = elab c env ld.ldeadline in
        if dt <> TyInt then error ld.ldeadline.pos "the deadline is a time in ms (an int), not a %s" (show_sty dt);
        let goals =
          List.map
            (fun (g, gargs, gp) ->
              let gi = rel_info c g gp in
              if List.length gargs <> List.length gi.cols then error gp "%s has %d columns" g (List.length gi.cols);
              let pat =
                List.map2
                  (fun (cn, t) (a : expr) ->
                    match a.e with
                    | EWild -> None
                    | _ -> (
                        let ce, t' = elab c env a in
                        if t' <> t then error a.pos "column %s of %s is a %s, not a %s" cn g (show_sty t) (show_sty t');
                        match C.trc m ce with
                        | Some tm -> Some tm
                        | None -> error a.pos "the checker cannot reason about this expression"))
                  gi.cols gargs
              in
              ((g, pat), if gi.role = RState then C.After else C.Here))
            ld.lgoals
        in
        let trig_ok r = match List.assoc_opt r rels with Some { role = RInput; cols = [ (_, TyInt) ]; _ } -> true | _ -> false in
        if not (trig_ok "tick") then error ld.lpos "eventually needs the platform's tick: declare input tick(rid: int)";
        (match List.assoc_opt "time" rels with
         | Some { role = RInput; cols = [ (_, TyInt); (_, TyInt) ]; _ } -> ()
         | _ -> error ld.lpos "eventually needs the platform's time (a deadline is a time): declare input time(rid: int, ms: int)");
        if not (trig_ok ld.ltrig) then error ld.lpos "%s must be an input with one column, the tick (rid: int)" ld.ltrig;
        let lv0 =
          { C.lv_src = ld.lrel; lv_vars = names; lv_conds = conds; lv_deadline = dl; lv_trig = ld.ltrig; lv_goals = goals;
            lv_persist = C.LContra; lv_due = C.LContra }
        in
        let conds_t = match C.trcs_all m conds with Some ts -> ts | None -> error ld.lpos "the checker cannot reason about these conditions" in
        let dl_t = match C.trc m dl with Some t -> t | None -> error ld.ldeadline.pos "the checker cannot reason about this deadline" in
        let derived r = List.exists (fun (ru : C.rule) -> ru.C.head = r) defs in
        let start kn hs = Liveness.mk ~ats:[ ld.lrel; "tick"; "time" ] ~kn ~kn':[] ~ab:[] ~hs in
        let hs0 = List.map (fun t -> C.HL (C.LTrue t)) conds_t in
        let colname rel i =
          match List.assoc_opt rel rels with
          | Some ri -> (match List.nth_opt ri.cols i with Some (n, _) -> n | None -> string_of_int i)
          | None -> string_of_int i
        in
        let explain what (st : Liveness.st option) =
          match st with
          | None -> ""
          | Some st ->
              let name = function
                | C.AF (0, i) -> (match List.nth_opt names i with Some x -> clean x | None -> "?")
                | C.AF (2, 1) -> "now"
                | C.AF (1, 0) -> "rid"
                | C.AF (j, i) -> (match List.nth_opt st.Liveness.ats j with Some r -> Printf.sprintf "%s#%d.%s" r j (colname r i) | None -> "?")
                | _ -> "?"
              in
              let showf (r, ts) = r ^ "(" ^ String.concat ", " (List.map (show_tm name) ts) ^ ")" in
              let showp (r, ps) =
                "no " ^ r ^ "(" ^ String.concat ", " (List.map (function Some t -> show_tm name t | None -> "_") ps) ^ ")"
              in
              let lits = List.filter_map (function C.HL l -> Some (show_lit name l) | _ -> None) st.Liveness.hs in
              Printf.sprintf
                "\n  %s: in a tick where\n    %s\n  no rule could be shown to make %s."
                what
                (String.concat "\n    " (List.map showf st.Liveness.kn @ List.map showp st.Liveness.ab @ lits))
                (String.concat " or " (List.map (fun (g, _, _) -> g) ld.lgoals))
        in
        let prove goals st = Liveness.prove ~decls:cdecls ~props ~prog ~goals ~derived st in
        let persist, pfail = prove (C.persist_goals lv0) (start (C.start_kn lv0) hs0) in
        let due, dfail =
          prove goals
            (start (C.start_kn lv0 @ [ (ld.ltrig, [ C.TA (C.AF (1, 0)) ]) ])
               (hs0 @ [ C.HL (C.LTrue (C.TBin (C.OLe, dl_t, C.TA (C.AF (2, 1))))) ]))
        in
        match (persist, due) with
        | Some pc, Some dc ->
            let lv = { lv0 with C.lv_persist = pc; lv_due = dc } in
            if not (timed ("eventually at line " ^ show_line ld.lpos) (fun () -> C.live_ok cdecls props prog lv)) then
              error ld.lpos "internal compiler error: the verified checker rejects the certificate for this";
            cs_lives := (Printf.sprintf "line %s: %s" (show_line ld.lpos) ld.ltext, lv) :: !cs_lives;
            "proved: " ^ ld.ltext
        | None, _ ->
            error ld.lpos "cannot prove this:\n    %s%s\n  (a tick before the deadline must keep %s(...) or make %s)" ld.ltext
              (explain "keeping it until a goal is made" pfail) ld.lrel
              (String.concat " or " (List.map (fun (g, _, _) -> g) ld.lgoals))
        | _, None ->
            error ld.lpos "cannot prove this:\n    %s%s" ld.ltext (explain ("at the deadline (a " ^ ld.ltrig ^ " tick)") dfail))
      lives
  in
  let msgs dir =
    List.filter_map
      (function
        | DMsg (incoming, _, name, fields, _) when incoming = dir ->
            Some (name, List.map (fun (_, t) -> core_ty t) fields)
        | _ -> None)
      decls
  in
  let peers = List.filter_map (function DMsg (_, pc, _, _, p) -> Some (pc, p) | _ -> None) decls in
  let side =
    match peers with
    | [] -> ""
    | (pc, _) :: _ ->
        (match List.find_opt (fun (pc', _) -> pc' <> pc) peers with
         | Some (_, p) -> error p "a program talks either to clients (it is a server) or to a server, not both"
         | None -> ());
        if pc then "server" else "client"
  in
  let client_file =
    match List.filter_map (function DServeClient (f, p) -> Some (f, p) | _ -> None) decls with
    | [] -> None
    | [ (f, p) ] ->
        if !sandbox && not (sandbox_readable ~entry:file (Filename.concat (Filename.dirname file) f)) then
          error p "no client program %s (a sandboxed program's client is under its own directory)" f;
        Some (f, p)
    | _ :: (_, p) :: _ -> error p "only one client program can be served"
  in
  let shares =
    List.filter_map
      (function
        | DShare (n, _, p) -> (
            match List.assoc_opt n rels with
            | Some ri when ri.role = RState ->
                List.iter
                  (fun (cn, t) ->
                    match t with
                    | TyInt | TyStr | TyBool -> ()
                    | _ -> error p "shared columns are int, str or bool; %s is a %s" cn (show_sty t))
                  ri.cols;
                Some (n, List.map (fun (_, t) -> core_ty t) ri.cols)
            | Some _ -> error p "only state can be shared; %s is not state" n
            | None -> unknown_relation p n)
        | _ -> None)
      decls
  in
  let scopes =
    List.filter_map
      (function
        | DShare (n, Some (v, col), p) ->
            let ri = List.assoc n rels in
            let rec index i = function
              | [] -> error p "%s has no column %s" n col
              | (cn, t) :: _ when cn = col -> (i, t)
              | _ :: r -> index (i + 1) r
            in
            let i, t = index 0 ri.cols in
            (match List.assoc_opt v rels with
            | Some vi when vi.role = RState -> (
                match vi.cols with
                | [ (_, TyInt); (_, t') ] when t' = t -> ()
                | _ ->
                    error p "the viewer %s must have the columns (conn: int, %s: %s), naming a connection and what it sees"
                      v col (show_sty t))
            | Some _ -> error p "the viewer %s must be state" v
            | None -> unknown_relation p v);
            Some (n, (v, i))
        | _ -> None)
      decls
  in
  let shared =
    List.filter_map
      (function DShared (n, cols, _) -> Some (n, List.map (fun (_, t) -> core_ty t) cols) | _ -> None)
      decls
  in
  (* The program handed on (to run, to generated code, to certificates) is
     the checked one with each scan filtered by a printed key, as in
     [todo(id, t), s == show(id)], turned into a keyed lookup
     ([id = parse_int(s), s == show(id), todo(id, t)]): theories/ShowKey.v,
     [key_checked_tick] (the same ticks) and [key_checked_wf]. Every check
     above was made on the rules as written; what follows is read off the
     rules that run, which keep their source positions. A program the pass
     does not change is handed on as it is. OL_SHOWKEY=0 turns it off. *)
  let prog, rules =
    if Sys.getenv_opt "OL_SHOWKEY" = Some "0" then (prog, rules)
    else
      let keyed = C.key_prog_checked prog in
      if keyed == prog then (prog, rules)
      else begin
        let changed = ref [] in
        let note (r : C.rule) (r' : C.rule) = if r != r' then changed := (r, r') :: !changed in
        List.iter2 (List.iter2 note) prog.C.strata keyed.C.strata;
        List.iter2 note prog.C.next_rules keyed.C.next_rules;
        (keyed, List.map (fun (r, at) -> ((match List.assq_opt r !changed with Some r' -> r' | None -> r), at)) rules)
      end
  in
  let pspec, part_report = partitioning decls rels rules prog jsons in
  let core_spec =
    { cs_props; cs_next; cs_input_keys = ki; cs_keys = ks_state @ kd;
      cs_answers = List.map (fun (s, k, t) -> ((s, k), t)) proved_answers; cs_lives = List.rev !cs_lives;
      cs_flows }
  in
  let transients =
    List.sort_uniq compare
      (List.filter_map
         (function
           | DTransient (r, p) -> (
               match List.assoc_opt r rels with
               | Some { role = RState; _ } ->
                   if List.exists (function DStored (_, t, _) -> t = r | _ -> false) decls then
                     error p "transient %s: a transient relation is never stored, so it cannot be migrated with from stored" r;
                   Some r
               | Some _ -> error p "transient %s: only state relations can be transient" r
               | None -> error p "transient %s: there is no relation %s" r r)
           | _ -> None)
         decls)
  in
  let caps =
    List.filter_map
      (function
        | DLimit (r, n, p) -> (
            match List.assoc_opt r rels with
            | Some { role = RState; _ } -> Some (r, n)
            | Some _ -> error p "limit %s: only a state relation has a limit" r
            | None -> error p "limit %s: there is no relation %s" r r)
        | _ -> None)
      decls
  in
  { prog; core_spec; init; pspec; part_report; requirements; source_policies = []; rels; keys = runtime_keys; caps; transients; answers = runtime_answers; state_keys = ks_state; imported_keys; nrules = List.length rules; props; platform; prop_report; keys_report; div_report; overflow_report;
    inferred = List.map (show_inferred rels) inferred; next_report;
    msgs_in = msgs true; msgs_out = msgs false; side; client_file; shares; scopes; shared; imports;
    rules_at = rules;
    externs = List.map (fun (n, (cmd, _)) -> (n, cmd)) externs;
    ports_out = List.filter_map (fun (r, inc, port, _) -> if inc then None else Some (r, port)) ports;
    ports_in = List.filter_map (fun (r, inc, port, _) -> if inc then Some (r, port) else None) ports;
    exts; jsons; contracts; contract_report = List.map fst contract_decls;
    input_contracts; input_keys; input_report = List.map fst input_decls;
    widgets = List.filter_map (function DWidget (f, _) -> Some f | _ -> None) decls;
    msg_decls = List.filter_map (function DMsg (inc, _, n, fs, _) -> Some (inc, n, fs) | _ -> None) decls;
    live_report;
    check_times = List.sort (fun (_, a) (_, b) -> compare b a) (List.of_seq (Hashtbl.to_seq timings));
    nets; egress_report; enums = c.enums;
    nominal_tys = List.map (fun (n, (b, _)) -> (n, b)) !nominals; union_tys = !unions;
    stored = List.filter_map (function DStored (r, t, _) -> Some (r, t) | _ -> None) decls; stored_keys }

(* A server and the client program it serves must agree on every message:
   what one sends, the other receives, with the same field types. *)
let check_agreement (server : program) (client : program) : string list =
  let show ts =
    String.concat ", " (List.map (function C.TInt -> "int" | C.TStr -> "str" | _ -> "bool") ts)
  in
  let one dir sent recv =
    List.filter_map
      (fun (n, ts) ->
        match List.assoc_opt n recv with
        | Some ts' when ts' = ts -> None
        | Some ts' -> Some (Printf.sprintf "%s(%s) is sent %s but received as %s(%s)" n (show ts) dir n (show ts'))
        | None -> Some (Printf.sprintf "%s(%s) is sent %s but never received" n (show ts) dir))
      sent
  in
  (if client.side <> "client" then [ "the served program must be a client (declare from server / to server messages)" ]
   else [])
  @ one "to clients" server.msgs_out client.msgs_in
  @ one "to the server" client.msgs_out server.msgs_in
  @ List.filter_map
      (fun (n, ts) ->
        if List.mem_assoc n client.msgs_out then None
        else Some (Printf.sprintf "the server receives %s(%s) but the client never sends it" n (show ts)))
      server.msgs_in
  @ List.filter_map
      (fun (n, ts) ->
        if List.mem_assoc n server.msgs_out then None
        else Some (Printf.sprintf "the client receives %s(%s) but the server never sends it" n (show ts)))
      client.msgs_in

(* ---------- checking a server and its client against each other ---------- *)

(* The conditions a program's rules put on the fields of message [m] alone:
   for each rule that reads [m], its guards over [m]'s field variables, and
   the constants its pattern requires. Fields are numbered from 0; [first] is
   the column of the first field ([rid] and, on a server, [conn] come first). *)
let conditions (p : program) (m : string) (first : int) : (pos * ((string * int) list * C.expr)) list =
  match List.assoc_opt m p.rels with
  | None -> []
  | Some ri ->
  List.concat_map
    (fun ((r : C.rule), pos) ->
      List.concat_map
        (function
          | C.LPos (x, pats) when x = m ->
              let fields = List.filteri (fun i _ -> i >= first) pats in
              let vars =
                List.concat
                  (List.mapi (fun i pt -> match pt with C.PVar v -> [ (v, i) ] | _ -> []) fields)
              in
              let consts =
                List.concat
                  (List.mapi
                     (fun i pt ->
                       match pt with
                       | C.PConst c ->
                           let t = core_ty (snd (List.nth ri.cols (first + i))) in
                           [ ([ ("%k", i) ], C.EBin (C.OEq, C.EVar "%k", C.EConst (c, t))) ]
                       | _ -> [])
                     fields)
              in
              let guards =
                List.filter_map
                  (function
                    | C.LGuard e when List.for_all (fun v -> List.mem_assoc v vars) (fv e) -> Some (vars, e)
                    | _ -> None)
                  r.C.body
              in
              List.map (fun c -> (pos, c)) (consts @ guards)
          | _ -> [])
        r.C.body)
    p.rules_at

(* Does every [m] the sender can produce meet [cond]? Proved by the verified
   property checker: the rule [%accept(xs) :- m(xs)], with the sender's
   properties of [m] known, must keep the property [cond] of [%accept]. *)
(* A condition on [m]'s fields as a goal over the columns [%c0, %c1, ...]. *)
let cond_goal (first : int) ((bind, cond) : (string * int) list * C.expr) : C.expr =
  List.fold_right (fun (v, i) acc -> C.ELet (v, C.EVar (Printf.sprintf "%%c%d" (first + i)), acc)) bind cond

(* Does every [m] the sender can produce meet [goal]? Proved by the verified
   property checker: the rule [%accept(xs) :- m(xs)], with the sender's
   properties of [m] known, must keep the property [goal] of [%accept]. *)
let sender_proves (sender : program) (m : string) (goal : C.expr) =
  match List.assoc_opt m sender.rels with
  | None -> true (* a message only one side declares: the protocol check reports it *)
  | Some ri ->
      let xs = List.mapi (fun i _ -> Printf.sprintf "%%c%d" i) ri.cols in
      let imp = "%accept" in
      let decls = sender.prog.C.decls @ [ { C.rname = imp; rcols = List.map (fun (_, t) -> core_ty t) ri.cols; rrole = C.Derived } ] in
      let pr = { C.pvars0 = xs; pbody = C.PfGuard goal } in
      C.prop_wf decls (imp, pr) && C.rule_props_ok decls (sender.props @ [ (imp, pr) ]) (C.import_rule imp m xs)

let sender_meets (sender : program) (m : string) (first : int) c = sender_proves sender m (cond_goal first c)

(* A client's property of its copy of [r] follows from the server's
   properties of [r] (Replica.import_sound). *)
let imported_holds (server : program) (r : string) (pr : C.prop) =
  match List.assoc_opt r server.rels with
  | None -> false
  | Some ri ->
      let xs = List.mapi (fun i _ -> Printf.sprintf "%%c%d" i) ri.cols in
      let imp = "%import" in
      let decls = server.prog.C.decls @ [ { C.rname = imp; rcols = List.map (fun (_, t) -> core_ty t) ri.cols; rrole = C.Derived } ] in
      C.prop_wf decls (imp, pr) && C.rule_props_ok decls (server.props @ [ (imp, pr) ]) (C.import_rule imp r xs)

(* What `ol check` says about a server and its client beyond each program on
   its own: problems, and what was proved. *)
let check_pair (server : program) (client : program) : string list * string list =
  let protocol = check_agreement server client in
  let shares =
    let show ts = String.concat ", " (List.map (function C.TInt -> "int" | C.TStr -> "str" | _ -> "bool") ts) in
    List.filter_map
      (fun (n, ts) ->
        match List.assoc_opt n server.shares with
        | Some ts' when ts' = ts -> None
        | Some ts' -> Some (Printf.sprintf "the client's copy %s(%s) does not match the server's %s(%s)" n (show ts) n (show ts'))
        | None -> Some (Printf.sprintf "the client keeps a copy of %s, which the server does not share" n))
      client.shared
  in
  let imports =
    List.filter_map
      (fun ((d : prop_decl), (r, pr)) ->
        if imported_holds server r pr then None
        else Some (Printf.sprintf "line %s: the server's properties of %s do not imply this:\n    %s" (show_line d.ppos) r d.ptext))
      client.imports
  in
  let key_imports =
    List.filter_map
      (fun (r, ks) ->
        if List.mem (r, ks) server.state_keys then None
        else
          Some
            (Printf.sprintf "the client relies on key %s(%s) of its copy, which the server does not prove" r
               (String.concat ", " (List.map string_of_int ks))))
      client.imported_keys
  in
  (* The sender's proved properties decide every condition the receiver's
     rules put on a message's fields: always met (the rule accepts every such
     message), never met (a rejection the sender never triggers), or met
     together with another rule's condition (the receiver dispatches on the
     message, and every message reaches one of the branches). *)
  let direction ~sender ~receiver ~sfirst ~rfirst msgs label =
    List.map
      (fun (m, _) ->
        let conds = conditions receiver m rfirst in
        let met = List.filter (fun (_, c) -> sender_meets sender m sfirst c) conds in
        let rest = List.filter (fun x -> not (List.memq x met)) conds in
        let never = List.filter (fun (_, c) -> sender_proves sender m (C.EUn (C.ONot, cond_goal sfirst c))) rest in
        let rest = List.filter (fun x -> not (List.memq x never)) rest in
        let dispatched =
          List.filter
            (fun ((p, c) as x) ->
              List.exists
                (fun ((p', c') as y) ->
                  y != x && p' <> p
                  && sender_proves sender m (C.EBin (C.OOr, cond_goal sfirst c, cond_goal sfirst c')))
                conds)
            rest
        in
        let failed = List.filter (fun x -> not (List.memq x dispatched)) rest in
        (m, label, (List.length met, List.length never, List.length dispatched), failed))
      msgs
  in
  let results =
    direction ~sender:client ~receiver:server ~sfirst:1 ~rfirst:2 client.msgs_out "to the server"
    @ direction ~sender:server ~receiver:client ~sfirst:2 ~rfirst:1 server.msgs_out "to the client"
  in
  let cond_errors =
    List.concat_map
      (fun (m, label, _, failed) ->
        List.map
          (fun (pos, _) ->
            Printf.sprintf "%s messages sent %s may or may not meet a condition of the receiver's rule at line %s (the sender's properties decide it neither way):\n    %s"
              m label (show_line pos) (match span_of pos with Some t -> t | None -> ""))
          failed)
      results
  in
  let report =
    (if client.imports = [] then []
     else
       [ Printf.sprintf "client properties of shared state, proved from the server's: %s"
           (String.concat "; " (List.map (fun ((d : prop_decl), _) -> d.ptext) client.imports)) ])
    @ [ "the sender's properties decide every condition the receiver puts on a message (met / never met / dispatched): "
        ^ String.concat ", "
            (List.filter_map
               (fun (m, _, (a, n, d), _) ->
                 if a + n + d = 0 then None else Some (Printf.sprintf "%s (%d/%d/%d)" m a n d))
               results) ]
  in
  (protocol @ shares @ imports @ key_imports @ cond_errors, report)

(* Source policies run before the application's compile, so their temporary
   parser/type-checker state cannot replace the application's reports or types.
   Browser compilation has no project filesystem and only checks the program. *)
let compile ?(file = "") ?(browser = false) (src : string) : program =
  let compile_policy policy source =
    let old_proving = !proving and old_sandbox = !sandbox in
    let p = Fun.protect
      ~finally:(fun () -> proving := old_proving; sandbox := old_sandbox)
      (fun () -> proving := true; sandbox := false; compile_program ~file:policy source)
    in
    let bad pos message = error pos "codestyles: %s" message in
    List.iter (fun (name, r) ->
      let types = List.map snd r.cols in
      match r.role with
      | RInput ->
          if List.assoc_opt name Codestyles.inputs <> Some types then
            bad r.rpos ("unsupported source input or wrong columns: " ^ name ^ "; use std/codestyles.ol")
      | ROutput ->
          if (name, types) <> Codestyles.output then
            bad r.rpos "the only output is violation(file: str, line: int, column: int, message: str)"
      | RState -> bad r.rpos "source policies run once and cannot declare state; use views for helpers"
      | RView -> ()) p.rels;
    (match List.assoc_opt "violation" p.rels with
     | Some { role = ROutput; _ } -> ()
     | _ -> bad Codestyles.origin "declare output violation, or use std/codestyles.ol");
    if p.externs <> [] || p.widgets <> []
       || p.nets <> [] || p.client_file <> None || p.ports_in <> [] || p.ports_out <> [] then
      bad Codestyles.origin "source policies are pure: host declarations are not supported";
    if p.keys <> [] || p.answers <> [] || p.input_contracts <> [] || p.input_keys <> [] then
      bad Codestyles.origin "source policies cannot defer checks to a runtime host";
    p.prog, p.init
  in
  (* an admitted program passed its policy when the operator admitted it *)
  let dependencies = if browser || file = "" || !Proofcache.admitted <> None then [] else
    Codestyles.check ~compile_policy ~std_dir:(std_dir ()) ~module_file:(module_file ~entry:file)
      ~sandbox:!sandbox ~file ~src in
  (* The playground uses unqualified main-file locations for editor markers. *)
  if browser || file = "" then Hashtbl.remove Ast.files 0 else Hashtbl.replace Ast.files 0 file;
  let p = compile_program ~file ~browser src in
  List.iter (fun path -> if not (List.mem path !modules_used) then modules_used := path :: !modules_used) dependencies;
  { p with source_policies = (match dependencies with policy :: _ -> [policy] | [] -> []) }
