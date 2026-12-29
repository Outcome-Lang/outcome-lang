(* What a verified certificate says, for a reader: [ol verify] and [olverify]
   with --show-contract. The report counts claims; this prints them, and the
   premises they rest on. It is the core's text (Coreshow), as the checkers
   had it. It is no part of verification, so it is not in [Artifact_identity]. *)
module C = Oc_core
module A = Artifact_certificate

(* Coreshow: olverify does not link the library it is in *)
module type PRINTER = sig
  val ty : C.ty -> string
  val value : C.value -> string
  val prop : ?next:bool -> C.rel * C.prop -> string
  val key : (C.rel -> string list) -> C.rel * int list -> string
  val answers : (C.rel -> string list) -> (C.rel * int) * (C.rel * int) list -> string
  val live : C.live -> string
  val rule : C.rule -> string
end

(* The names in a certificate are its producer's: only printable ASCII as it is,
   so that none can move the cursor, hide text or pass for another line. *)
let safe s =
  let b = Buffer.create (String.length s) in
  String.iter (fun c -> if c >= ' ' && c < '\127' then Buffer.add_char b c
    else Buffer.add_string b (Printf.sprintf "\\x%02x" (Char.code c))) s;
  Buffer.contents b

let is_input (c : A.claims) r = C.role_of c.A.program.C.decls r = Some C.Input
let role = function C.Input -> "input" | C.State -> "state" | C.Derived -> "view" | C.Output -> "output"

let show_opt_val (module P : PRINTER) = function
  | None -> ""
  | Some v -> "[=" ^ P.value v ^ "]"

let show_flow (module P : PRINTER) (fl : A.flow_claim) =
  let cols = String.concat ", " (List.map (fun j -> "#" ^ string_of_int j) fl.A.fl_cols) in
  let srcs =
    List.map (fun (r, ov) -> r ^ show_opt_val (module P) ov) fl.A.fl_rows
    @ List.map (fun ((r, ov), j) -> Printf.sprintf "%s%s.#%d" r (show_opt_val (module P) ov) j) fl.A.fl_colsrc
    @ List.map (fun s -> P.value (C.VStr s)) fl.A.fl_lits
  in
  let srcs = List.sort_uniq compare srcs in
  Printf.sprintf "%s(%s) depends only on: %s" fl.A.fl_sink cols
    (if srcs = [] then "(no public inputs)" else String.concat ", " srcs)

let show_egress (eg : A.egress_decl) =
  let secs = A.egress_secrets eg in
  let extra =
    (match eg.A.eg_stream with Some m -> ["stream: " ^ m] | None -> [])
    @ (match secs with [] -> [] | ks -> ["secrets: " ^ String.concat ", " ks])
  in
  Printf.sprintf "%s %s (relation %s%s)" eg.A.eg_method eg.A.eg_url eg.A.eg_rel
    (if extra = [] then "" else "; " ^ String.concat "; " extra)

let show (module P : PRINTER) v =
  let c = A.claims v in
  let p = c.A.program in
  let b = Buffer.create 4096 in
  let section title f = function
    | [] -> ()
    | items ->
        Buffer.add_string b (title ^ ":\n");
        List.iter (fun x -> Buffer.add_string b ("  " ^ safe (f x) ^ "\n")) items in
  let premises, proved = List.partition (fun (r, _) -> is_input c r) c.A.properties in
  let cols _ = [] in
  Buffer.add_string b (Printf.sprintf "contract %s (columns are #0, #1, ..; relations and rules as the compiler made them)\n" (A.program_hash v));
  section "relations" (fun (d : C.reldecl) ->
    Printf.sprintf "%s %s(%s)" (role d.C.rrole) d.C.rname (String.concat ", " (List.map P.ty d.C.rcols))) p.C.decls;
  (match c.A.egress with
   | [] ->
       Buffer.add_string b "egress:\n  none (zero Wasm host imports; no outbound network relations)\n"
   | es ->
       section "egress (host-enforced destinations; data-flow proved by Flow.flow_check)" show_egress es);
  section "information-flow bounds, proved (Flow.flow_check)" (show_flow (module P)) c.A.flows;
  section "assumed of the inputs, not proved: whoever runs this must refuse any other input" P.prop premises;
  section "keys of the inputs, assumed in the same way" (P.key cols) c.A.input_keys;
  section "proved of every tick" P.prop proved;
  section "proved from one tick to the next" (P.prop ~next:true) c.A.next_properties;
  section "keys, proved" (P.key cols) (c.A.state_keys @ c.A.derived_keys);
  section "answers, proved" (P.answers cols) c.A.answers;
  section "eventually, proved" P.live c.A.lives;
  section "limits on the state, assumed: whoever runs this must enforce them on every commit"
    (fun (r, n) -> Printf.sprintf "limit %s %d" r n) (match A.budget v with Some b -> b.A.caps | None -> []);
  (match A.budget v with
   | None -> ()
   | Some bd ->
       let pages = match A.plan v with
         | Some pl -> pl.Olart.Sandbox_budget.wasm_pages
         | None -> Big_int_Z.div_big_int (Big_int_Z.add_big_int bd.A.wasm_peak_bytes (Big_int_Z.big_int_of_int (A.page - 1))) (Big_int_Z.big_int_of_int A.page) in
       Buffer.add_string b "sandbox resource bounds (recomputed by verifier):\n";
       Buffer.add_string b (Printf.sprintf "  limits: input_facts=%d, state_facts=%d, value_size=%d, int_max=%d\n"
         bd.A.limits.in_facts bd.A.limits.st_facts bd.A.limits.vsize bd.A.limits.int_max);
       Buffer.add_string b (Printf.sprintf "  reference tick cost (CostCheck/CostRoute): <= %s steps\n"
         (Big_int_Z.string_of_big_int bd.A.tick_cost));
       Buffer.add_string b (Printf.sprintf "  Wasm peak linear memory (GirWasmBound): <= %s bytes (%s x 64 KiB pages; ceiling %d bytes)\n"
         (Big_int_Z.string_of_big_int bd.A.wasm_peak_bytes) (Big_int_Z.string_of_big_int pages) bd.A.memory);
       Buffer.add_string b (Printf.sprintf "  Wasm instruction budget (GirWasmBound): <= %s / tick\n"
         (Big_int_Z.string_of_big_int bd.A.wasm_instrs)));
  section "initial state" (fun (r, vs) -> Printf.sprintf "%s(%s)" r (String.concat ", " (List.map P.value vs))) c.A.initial;
  section "rules" P.rule (List.concat p.C.strata @ p.C.next_rules);
  Buffer.contents b

(* The inputs no fact can satisfy the premises of: what is proved about a tick
   with such an input is true of nothing. The verified checker decides, on a
   program with one view, there when the input is, that is said never to be: if
   it proves that from the premises, they contradict each other. A small budget:
   what it does not prove within it is not reported. *)
let impossible_inputs v =
  let c = A.claims v in
  let never = { C.pvars0 = []; pbody = C.PfGuard (C.EConst (C.VBool false, C.TBool)) } in
  let impossible (d : C.reldecl) =
    match List.filter (fun (r, _) -> r = d.C.rname) c.A.properties with
    | [] -> false
    | premises ->
        let view = d.C.rname ^ "%there" in
        let row = List.mapi (fun i _ -> C.PVar ("x" ^ string_of_int i)) d.C.rcols in
        let p = { C.decls = [ d; { C.rname = view; rcols = []; rrole = C.Derived } ];
                  strata = [ [ { C.head = view; head_args = []; rwhen = C.Now; body = [ C.LPos (d.C.rname, row) ]; ragg = None } ] ];
                  next_rules = [] } in
        let steps = !Ol_budget.steps in
        Ol_budget.steps := min steps 20_000;
        Fun.protect ~finally:(fun () -> Ol_budget.steps := steps) (fun () ->
          try C.wf_prog p && C.props_ok p (premises @ [ (view, never) ]) with Failure _ | Invalid_argument _ | Stack_overflow -> false) in
  List.filter_map (fun d -> if d.C.rrole = C.Input && impossible d then Some d.C.rname else None) c.A.program.C.decls

let warnings v =
  String.concat "" (List.map (fun r -> Printf.sprintf
    "WARNING: no %s fact satisfies the input premises about it, so what is proved says nothing about a tick with one (--show-contract prints the premises)\n"
    (safe r)) (impossible_inputs v))
