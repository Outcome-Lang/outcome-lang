(* Generated code agrees with the GIR semantics it was printed from.

   The generator (GirGen.gen) and its theorem (GirProof.gen_run_spec) are
   about GIR programs run by the GIR semantics (GirGen.ir_exec_ref, extracted).
   What runs with OL_GEN=1 is OCaml printed from those programs
   (runtime/gen/girprint.ml) over a small runtime (runtime/gen/rt.ml); both
   are trusted. This test checks that trusted base: on random states and
   inputs (edge-case integers, unusual strings) for each program below, the
   printed code's result is exactly the GIR semantics' result, and a tick
   through the generated program, when it does not bail, is [tick]'s (the
   theorem, checked on the extracted code). gen_ops.ol calls every runtime
   primitive; the others are suite and example programs. *)

module Zt = Z
open Oc_core
open Olc [@@warning "-33"]

let () =
  Gen_t_ops.registered;
  Gen_t_app.registered;
  Gen_t_reach.registered;
  Gen_t_report.registered;
  Gen_t_rooms.registered;
  Gen_t_timers.registered;
  Gen_t_shop.registered;
  Gen_t_csi.registered

(* paths as the dune rules give them to olgen (from _build/default/test) *)
let progs =
  [ "gen_ops.ol"; "../../../../bench/app.ol"; "../../../../bench/suite/reach.ol"; "../../../../bench/suite/report.ol";
    "../../../../bench/rooms.ol"; "../../../../bench/timers.ol"; "../../../../examples/shop/shop.ol";
    "../../../../examples/textproc/csi.ol" ]

let fuel = 1_000_000
let rounds = match Sys.getenv_opt "GEN_AGREES_ROUNDS" with Some n -> int_of_string n | None -> 300

let pick l = List.nth l (Random.int (List.length l))

let rnd_int () =
  (* mostly small, so joins match; now and then at or past the 63-bit edge,
     where native ints overflow and the generated code must bail *)
  match Random.int 200 with
  | 0 -> Zt.succ (Zt.of_int max_int)
  | 1 -> Zt.neg (Zt.pow (Zt.of_int 2) 70)
  | 2 | 3 -> Zt.of_int max_int
  | 4 | 5 -> Zt.of_int min_int
  | 6 | 7 | 8 -> Zt.of_int (max_int / 2 + 1)
  | n when n < 50 -> Zt.of_int (Random.int 300 - 30)
  | _ -> Zt.of_int (Random.int 7 - 2)

let strs =
  [ ""; "a"; "b"; "ab"; "ba"; "/"; "a/b"; "//"; "<&>\"'"; "12"; "-3"; "007"; "\xc3\xa9t\xc3\xa9"; "\xff"; "Ab"; "GET";
    "POST"; "/add"; "title"; "x,y"; ","; "aaa" ]

let rec rnd_val = function
  | TUnit -> VUnit
  | TBool -> VBool (Random.bool ())
  | TInt -> VInt (rnd_int ())
  | TStr -> VStr (pick strs)
  | TProd (a, b) -> VPair (rnd_val a, rnd_val b)
  | TSum (a, b) -> if Random.bool () then VInl (rnd_val a) else VInr (rnd_val b)
  | TList a -> List.fold_left (fun acc _ -> VCons (rnd_val a, acc)) VNil (List.init (Random.int 3) Fun.id)

let rnd_facts decls role =
  List.concat_map
    (fun d -> if d.rrole = role then List.init (Random.int 5) (fun _ -> (d.rname, List.map rnd_val d.rcols)) else [])
    decls

let same_db a b = db_eqb a b

let check file =
  let ic = open_in_bin file in
  let src = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let p = (Elab.compile ~file src).Elab.prog in
  let g = match gen fuel p with Some g -> g | None -> failwith (file ^ ": the generator does not cover it") in
  let f =
    match List.assoc_opt (Obj.repr g.gc_prog) !Gir_hook.table with
    | Some f -> f
    | None -> failwith (file ^ ": no printed module for this program (regenerate it)")
  in
  let ran = ref 0 and bailed = ref 0 and ticked = ref 0 in
  for _ = 1 to rounds do
    let state = norm (rnd_facts p.decls State) and inputs = rnd_facts p.decls Input in
    let ins = split_rels g.gc_rels (add_facts inputs state) in
    let compiled : value list list list option = Obj.obj (f (Obj.repr ins)) in
    let reference = ir_exec_ref g.gc_prog ins in
    if compiled <> reference then failwith (file ^ ": printed code and GIR semantics differ");
    (match reference with Some _ -> incr ran | None -> incr bailed);
    match gen_run g state inputs with
    | None -> ()
    | Some (s', outs) -> (
        match tick fuel p state inputs with
        | Some (s, o) when same_db s s' && same_db o outs -> incr ticked
        | _ -> failwith (file ^ ": a generated tick differs from tick"))
  done;
  Printf.printf "gen: %s: %d random ticks, printed code = GIR semantics on all (%d ran, %d bailed), %d = tick\n"
    (Filename.basename file) rounds !ran !bailed !ticked;
  flush stdout;
  if !ran = 0 then failwith (file ^ ": no random tick ran to the end")

let () =
  Random.init (match Sys.getenv_opt "GEN_AGREES_SEED" with Some s -> int_of_string s | None -> 20261026);
  List.iter check progs
