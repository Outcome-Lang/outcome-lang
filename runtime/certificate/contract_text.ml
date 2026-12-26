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
  section "assumed of the inputs, not proved: whoever runs this must refuse any other input" P.prop premises;
  section "keys of the inputs, assumed in the same way" (P.key cols) c.A.input_keys;
  section "proved of every tick" P.prop proved;
  section "proved from one tick to the next" (P.prop ~next:true) c.A.next_properties;
  section "keys, proved" (P.key cols) (c.A.state_keys @ c.A.derived_keys);
  section "answers, proved" (P.answers cols) c.A.answers;
  section "eventually, proved" P.live c.A.lives;
  section "limits on the state, assumed: whoever runs this must enforce them on every commit"
    (fun (r, n) -> Printf.sprintf "limit %s %d" r n) (match A.budget v with Some b -> b.A.caps | None -> []);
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
