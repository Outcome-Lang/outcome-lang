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
    "POST"; "/add"; "title"; "x,y"; ","; "aaa"; "&amp;"; "'"; "\"\""; "<<>>"; "a'b&c\"d<e>f"; "\x00<\x00"; "&#39;&lt;" ]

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

(* for a failure's report *)
let rec show_v = function
  | VUnit -> "()"
  | VBool b -> string_of_bool b
  | VInt z -> Zt.to_string z
  | VStr s -> Printf.sprintf "%S" s
  | VPair (a, b) -> "(" ^ show_v a ^ ", " ^ show_v b ^ ")"
  | VInl a -> "inl " ^ show_v a
  | VInr a -> "inr " ^ show_v a
  | VNil -> "[]"
  | VCons (a, b) -> show_v a ^ " :: " ^ show_v b

let show_rows (r : value list list list option) =
  match r with
  | None -> "bail"
  | Some rels ->
      String.concat "\n"
        (List.mapi (fun i rows -> Printf.sprintf "  #%d: %s" i (String.concat "; " (List.map (fun vs -> "(" ^ String.concat ", " (List.map show_v vs) ^ ")") rows))) rels)

let differ file what ins a b =
  Printf.printf "%s: %s differ\ninputs:\n%s\nprinted code:\n%s\nGIR semantics:\n%s\n%!" file what (show_rows (Some ins)) (show_rows a) (show_rows b);
  failwith (file ^ ": " ^ what ^ " differ")

let check file =
  let ic = open_in_bin file in
  let src = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let p = (Elab.compile ~file src).Elab.prog in
  let g = match gen fuel p with Some g -> g | None -> failwith (file ^ ": the generator does not cover it") in
  let f =
    match Gir_hook.lookup Gir_hook.Exec (Obj.repr g.gc_prog) with
    | Some f -> f
    | None -> failwith (file ^ ": no printed module for this program (regenerate it)")
  in
  (* carried state, as genc builds it and as genh does (tables updated in
     place): the compiled load, step and dump against the GIR semantics'
     (their tables differ in representation, so compare what comes out: rows
     and dumps), then genc_tick against tick *)
  let codecs =
    List.map
      (fun (name, k) ->
        let k = match k with Some k -> k | None -> failwith (file ^ ": " ^ name ^ " does not cover it") in
        let reg kind q =
          match Gir_hook.lookup kind (Obj.repr q) with
          | Some f -> f
          | None -> failwith (file ^ ": no printed " ^ name ^ " module (regenerate it)")
        in
        (k, reg Gir_hook.Step k.gk_step, reg Gir_hook.Load k.gk_load, reg Gir_hook.Dump k.gk_dump))
      [ ("genc", genc fuel p); ("genh", genh_checked fuel p) ]
  in
  let ran = ref 0 and bailed = ref 0 and ticked = ref 0 and cran = ref 0 and cticked = ref 0 and cadd = ref 0 in
  let carried (k, fstep, fload, fdump) state inputs =
    let sins = split_rels k.gk_states state and iins = split_rels k.gk_rels (norm inputs) in
    let load_c () : Obj.t list option = Obj.obj (fload (Obj.repr sins)) in
    let r_load = ir_load_ref k.gk_load sins in
    let dump_c t : value list list list option = Obj.obj (fdump (Obj.repr t)) in
    match (load_c (), r_load) with
    | None, None -> ()
    | Some tc, Some tr ->
        if dump_c tc <> ir_dump_ref k.gk_dump tr then failwith (file ^ ": compiled load/dump and GIR semantics differ");
        (* the compiled step may update tc in place: tc is not used after it *)
        let c_step : (value list list list * Obj.t list) option = Obj.obj (fstep (Obj.repr (iins, tc))) in
        let r_step = ir_step_ref k.gk_step iins tr in
        (match (c_step, r_step) with
         | None, None -> ()
         | Some (rc, tc'), Some (rr, tr') ->
             if rc <> rr || dump_c tc' <> ir_dump_ref k.gk_dump tr' then
               failwith (file ^ ": compiled step and GIR semantics differ");
             incr cran
         | _ -> failwith (file ^ ": compiled step and GIR semantics differ (one bailed)"));
        (* with OL_GEN set, the hooks run compiled tables (loaded afresh)
           through the compiled step and the GIR semantics' tables through the
           GIR semantics: both give the same tick *)
        (if Gir_hook.enabled then
           match load_c () with
           | None -> ()
           | Some tc2 -> (
               match (genc_tick k (Obj.magic tc2) inputs, genc_tick k tr inputs) with
               | Some (((tc', a1), d1), o1), Some (((tr', a2), d2), o2) ->
                   if not (same_db a1 a2 && same_db d1 d2 && same_db o1 o2 && genc_dump k tc' = genc_dump k tr') then
                     failwith (file ^ ": compiled and GIR-semantics tables give different ticks through the hooks")
               | None, _ | _, None -> ()));
        (match genc_tick k tr inputs with
         | None -> ()
         | Some (((tr', a), d), o) -> (
             match (tick fuel p state inputs, genc_dump k tr') with
             | Some (s, o'), Some s2
               when same_db s s2 && same_db o o' && same_db a (fresh s state) && same_db d (fresh state s) ->
                 incr cticked;
                 if a <> [] then incr cadd
             | _ -> failwith (file ^ ": a generated tick (carried state) differs from tick")))
    | _ -> failwith (file ^ ": compiled load and GIR semantics differ (one bailed)")
  in
  (* More than the direct-scan cutoff, with repeated later-column keys.
     Check native indexes on changing/interleaved carried tables as well as
     the normal small random states below. *)
  if Filename.basename file = "gen_ops.ol" then begin
    let vi n = VInt (Zt.of_int n) in
    for offset = 0 to 5 do
      let state = norm (List.init 48 (fun i ->
        "kept", [vi (i + offset); VStr (if i mod 2 = 0 then "a" else "b"); vi (i mod 4)])) in
      let inputs = ["n", [vi 2; vi 3]; "s", [VStr "a"; VStr "b"]] in
      List.iter (fun c -> carried c state inputs) codecs;
      let ins = split_rels g.gc_rels (add_facts inputs state) in
      let compiled : value list list list option = Obj.obj (f (Obj.repr ins)) in
      let reference = ir_exec_ref g.gc_prog ins in
      if compiled <> reference || compiled = None then
        differ file "large secondary-column joins" ins compiled reference
    done
  end;
  for _ = 1 to rounds do
    (let state = norm (rnd_facts p.decls State) and inputs = rnd_facts p.decls Input in
     List.iter (fun c -> carried c state inputs) codecs);
    let state = norm (rnd_facts p.decls State) and inputs = rnd_facts p.decls Input in
    let ins = split_rels g.gc_rels (add_facts inputs state) in
    let compiled : value list list list option = Obj.obj (f (Obj.repr ins)) in
    let reference = ir_exec_ref g.gc_prog ins in
    if compiled <> reference then differ file "printed code and GIR semantics" ins compiled reference;
    (match reference with Some _ -> incr ran | None -> incr bailed);
    match gen_run g state inputs with
    | None -> ()
    | Some (s', outs) -> (
        match tick fuel p state inputs with
        | Some (s, o) when same_db s s' && same_db o outs -> incr ticked
        | _ -> failwith (file ^ ": a generated tick differs from tick"))
  done;
  Printf.printf "gen: %s: %d random ticks, printed code = GIR semantics on all (%d ran, %d bailed), %d = tick; carried state: %d ran, %d = tick, %d adding facts\n"
    (Filename.basename file) rounds !ran !bailed !ticked !cran !cticked !cadd;
  flush stdout;
  if !ran = 0 || !cran = 0 then failwith (file ^ ": no random tick ran to the end")

(* the printed code's escape (Rt.escape, two passes) is the core's, on random
   strings of escaped, plain and high bytes *)
let check_escape () =
  let alphabet = "<>&\"'a \x00\xc3\xa9\xff;#" in
  let n = 200_000 in
  for _ = 1 to n do
    let len = Random.int 12 in
    let s = String.init len (fun _ -> alphabet.[Random.int (String.length alphabet)]) in
    if Rt.escape s <> Oc_core.escape s then failwith (Printf.sprintf "Rt.escape %S differs from Oc_core.escape" s)
  done;
  Printf.printf "gen: Rt.escape = Oc_core.escape on %d random strings\n%!" n

let () =
  Random.init (match Sys.getenv_opt "GEN_AGREES_SEED" with Some s -> int_of_string s | None -> 20261026);
  check_escape ();
  List.iter check progs
