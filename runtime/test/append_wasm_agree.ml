(* Differential check of PAppend's three instances: the two of the bench library (not
   proved), GirWasmBench.append_fn and the tuned WasmAppendFast.f_append_fast, and
   the proved WasmAppendP.f_append_p (WasmAppendPCall.append_inst),
   each through wasmtime against Gir.prim_sem (PAppend ps) on the pieces the
   suite's fused programs use and on random arguments. Checked per call: the
   result's bytes; that an accumulator ending at the arena top is extended in
   place (same pointer) and any other is left untouched; and that the arena
   top ends exactly at the end of the result.
   Without wasmtime it prints a notice and succeeds. *)
open Oc_core

let z = Big_int_Z.big_int_of_int
let string_of_chars l = String.init (List.length l) (List.nth l)
let get = function Ok x -> x | Error e -> failwith e
let rd32 s o = Char.code s.[o] lor (Char.code s.[o + 1] lsl 8) lor (Char.code s.[o + 2] lsl 16) lor (Char.code s.[o + 3] lsl 24)

let hp0 = 1 lsl 16

(* the flat Wasm parameters of an argument type, and their signature letters *)
let flat_sig = function YI -> ([ I64 ], "I") | YB -> ([ I32 ], "i") | YS -> ([ I32; I32 ], "ii") | _ -> failwith "argument type"

(* function 1: the instance; function 2: a wrapper storing its two results at 8 and 12 *)
let module_of (f : func) (ats : gty list) =
  let params = [ I32; I32 ] @ List.concat_map (fun t -> fst (flat_sig t)) ats in
  let n = List.length params in
  let wrapper =
    { fn_params = params; fn_results = []; fn_locals = [ I32; I32 ];
      fn_body = List.init n (fun k -> ILocalGet k) @ [ ICall 1; ILocalSet (n + 1); ILocalSet n;
                  IConst (I32, z 8); ILocalGet n; IStore (I32, None, z 0);
                  IConst (I32, z 12); ILocalGet (n + 1); IStore (I32, None, z 0) ] } in
  { wm_funcs = [ alloc; f; wrapper ];
    wm_globals = [ { gl_type = I32; gl_mut = true; gl_init = z hp0 } ];
    wm_mem_min = z 4; wm_mem_max = Some (z 4096); wm_data = [];
    wm_exports = [ ("memory", EMem); ("hp", EGlobal 0); ("w", EFunc 2) ] }

type arg = AI of int | AB of bool | AS of string

let checks = ref 0

let run_case name inst hp w (ps : rpiece list) (acc : string) (at_top : bool) (args : arg list) =
  incr checks;
  (* strings at 1024.., the accumulator either below the arena (not at its
     top) or at the arena's bottom with the top right after it *)
  let pos = ref 1024 in
  let put s = let p = !pos in assert (Wasmrt.write inst p s); pos := p + String.length s; p in
  let wargs = List.concat_map (function
    | AI n -> [ n ] | AB b -> [ if b then 1 else 0 ]
    | AS s -> let p = put s in [ p; String.length s ]) args in
  let accp = if at_top then hp0 else put acc in
  if at_top then assert (Wasmrt.write inst hp0 acc);
  assert (Wasmrt.global_set inst hp (if at_top then hp0 + String.length acc else hp0));
  let top0 = Wasmrt.global_get inst hp in
  let expected =
    match prim_sem (PAppend ps) (GS acc :: List.map (function AI n -> GI (z n) | AB b -> GB b | AS s -> GS s) args) with
    | Some (GS s) -> s
    | _ -> failwith (name ^ ": prim_sem refuses a well-typed PAppend") in
  (match Wasmrt.call w (Array.of_list (accp :: String.length acc :: wargs)) with
   | None -> failwith (name ^ ": the instance trapped")
   | Some _ -> ());
  let r = Option.get (Wasmrt.read inst 8 8) in
  let p = rd32 r 0 and len = rd32 r 4 in
  let fail what =
    failwith (Printf.sprintf "%s: %s (acc %S, %s; expected %S)" name what acc
      (String.concat ", " (List.map (function AI n -> string_of_int n | AB b -> string_of_bool b | AS s -> Printf.sprintf "%S" s) args))
      expected) in
  if Wasmrt.read inst p len <> Some expected then fail "wrong bytes";
  if at_top && p <> accp then fail "an accumulator at the arena top was not extended in place";
  if (not at_top) && (p < top0 || Wasmrt.read inst accp (String.length acc) <> Some acc) then fail "the accumulator was written";
  if Wasmrt.global_get inst hp <> p + len then fail "the arena top is not the end of the result"

let ints =
  [ 0; 1; 9; 10; 11; 99; 100; 999; 1000; 1001; 9999; 10000; 99999; 100000; 999999; 1000000; 9999999; 10000000;
    99999999; 100000000; 999999999; 1000000000; 2000000000; 2147483647; 2147483648; 4294967295; 4294967296;
    9999999999; 123456789012345678; 4611686018427387903; -1; -9; -10; -2147483648; -4294967296; -4611686018427387904 ]

let strings =
  [ ""; "a"; "plain"; "Task 7 <x> & \"q\""; "<"; ">"; "&"; "\""; "'"; "<<>>&&\"\"''"; String.init 256 Char.chr;
    "abcdefghijklmnopqrstuvwxyz"; "0123456789 !#$%()*+,-./:;=?@[\\]^_`{|}~" ]

let check_pieces name (ps : rpiece list) (ats : gty list) (gen : int -> arg list) (fixed : arg list list) =
  List.iter (fun (iname, mk) ->
    let name = name ^ " (" ^ iname ^ ")" in
    let f = match mk ps ats with Some f -> f | None -> failwith (name ^ ": no instance") in
    let bytes = match encode0 (module_of f ats) with Some b -> string_of_chars b | None -> failwith (name ^ ": the encoder refuses") in
    let inst = get (Wasmrt.instantiate (get (Wasmrt.compile bytes))) in
    let hp = get (Wasmrt.global inst "hp") in
    let w = get (Wasmrt.func inst "w" ("ii" ^ String.concat "" (List.map (fun t -> snd (flat_sig t)) ats) ^ ":")) in
    let both acc args = run_case name inst hp w ps acc true args; run_case name inst hp w ps acc false args in
    List.iter (fun args -> both "" args; both "<ul>" args) fixed;
    for k = 0 to 1500 do
      let acc = String.init (Random.int 40) (fun _ -> Char.chr (Random.int 256)) in
      both acc (gen k)
    done)
    [ ("append_fn", append_fn); ("f_append_fast", f_append_fast); ("f_append_p", f_append_p) ]

let rand_int () =
  match Random.int 6 with
  | 0 -> Random.int 10
  | 1 -> Random.int 100000
  | 2 -> Random.bits ()
  | 3 -> Random.bits () lsl 20 + Random.bits ()
  | 4 -> - (Random.bits ())
  | _ -> List.nth ints (Random.int (List.length ints))

let rand_str () =
  match Random.int 4 with
  | 0 -> List.nth strings (Random.int (List.length strings))
  | 1 -> String.init (Random.int 60) (fun _ -> Char.chr (Random.int 256))
  | _ -> String.init (Random.int 60) (fun _ -> "ab <>&\"'z09".[Random.int 11])

let () =
  if not Wasmrt.available then print_endline "append_wasm_agree: wasmtime not available, skipped"
  else begin
    Random.init 114;
    (* bench/app.ol's row, as the fused step appends it *)
    check_pieces "todo row"
      [ RLit "<li id=\"t"; RShow 0; RLit "\" class=\""; RIf0 (1, "done", "open"); RLit "\">"; REsc 2; RLit "</li>" ]
      [ YI; YB; YS ]
      (fun _ -> [ AI (rand_int ()); AB (Random.bool ()); AS (rand_str ()) ])
      (List.concat_map (fun n -> List.map (fun s -> [ AI n; AB (n land 1 = 0); AS s ]) strings) ints);
    (* bench/suite/report.ol's line *)
    check_pieces "report line" [ RStr 0; RLit " "; RShow 1; RLit "\n" ] [ YS; YI ]
      (fun _ -> [ AS (rand_str ()); AI (rand_int ()) ])
      (List.map (fun n -> [ AS "cust"; AI n ]) ints);
    (* a lone literal (the page's close) and literals of every store width *)
    check_pieces "literals" [ RLit "</ul>"; RLit ""; RLit "a"; RLit "ab"; RLit "abc"; RLit "abcdefghijklmnopq" ] []
      (fun _ -> []) [ [] ];
    check_pieces "escape twice" [ REsc 0; RLit "|"; REsc 0; RShow 1; RShow 1 ] [ YS; YI ]
      (fun _ -> [ AS (rand_str ()); AI (rand_int ()) ]) [];
    Printf.printf "append_wasm_agree: %d PAppend calls of the three instances agree with prim_sem\n" !checks
  end
