(* Differential check of PGroupFold's proved instance (WasmGroupFoldP.f_gfold_p:
   the integer sum over pairs ((k), (a, b)), by the inline merge sort and a
   backward scan) through wasmtime against Gir.prim_sem: lists of pairs in
   any order, with duplicates (each counted once), the empty list, one key
   and many, the extreme keys, sums that leave GIR's integer range (the
   group's mark) depending on the fold's order (the greatest pair first), and
   a start outside the range. The instance may trap only where the arena
   cannot grow; none of these does. Without wasmtime it prints a notice and
   succeeds. *)
open Oc_core

let z = Big_int_Z.big_int_of_int
let string_of_chars l = String.init (List.length l) (List.nth l)
let get = function Ok x -> x | Error e -> failwith e
let rd32 s o = Char.code s.[o] lor (Char.code s.[o + 1] lsl 8) lor (Char.code s.[o + 2] lsl 16) lor (Char.code s.[o + 3] lsl 24)
let rd64 s o = Int64.to_int (String.get_int64_le s o)
let le64 v = let b = Bytes.create 8 in Bytes.set_int64_le b 0 (Int64.of_int v); Bytes.to_string b
let le32 v = let b = Bytes.create 4 in Bytes.set_int32_le b 0 (Int32.of_int v); Bytes.to_string b

(* the input list's cells (32 bytes: next, padding, then the pair's three integers) from here *)
let cells_at = 4096
let hp0 = 1 lsl 17
let max_pairs = (hp0 - cells_at) / 32

let module_of (f : func) =
  { wm_funcs = [ alloc; f_strcmp; f ];
    wm_globals = [ { gl_type = I32; gl_mut = true; gl_init = z hp0 } ];
    wm_mem_min = z 4; wm_mem_max = Some (z 4096); wm_data = [];
    wm_exports = [ ("memory", EMem); ("hp", EGlobal 0); ("f", EFunc 2) ] }

let cadd = CBin (OAdd, CVar 1, CSnd (CVar 0))

let show_pairs ps = String.concat " " (List.map (fun (k, a, b) -> Printf.sprintf "((%d),(%d,%d))" k a b) ps)

let checks = ref 0

(* the output list at [p]: (key, Some sum) or (key, None) for a failed group *)
let read_list inst p =
  let rec go p acc n =
    if p = 0 then List.rev acc
    else if n > 100000 then failwith "the output list does not end"
    else
      let cell = Option.get (Wasmrt.read inst p 20) in
      let blk = Option.get (Wasmrt.read inst (rd32 cell 16) 16) in
      let v = match rd32 blk 0 with 0 -> Some (rd64 blk 8) | 1 -> None | _ -> failwith "a sum block's tag is not 0 or 1" in
      go (rd32 cell 0) ((rd64 cell 8, v) :: acc) (n + 1) in
  go p [] 0

let run_case name inst hp f zinit (pairs : (int * int * int) list) =
  incr checks;
  let n = List.length pairs in
  assert (n <= max_pairs);
  (* cell i at cells_at + 32 i, its next the following cell's address (0 after the last) *)
  let bytes = String.concat "" (List.mapi (fun i (k, a, b) ->
    le32 (if i + 1 < n then cells_at + 32 * (i + 1) else 0) ^ le32 0 ^ le64 k ^ le64 a ^ le64 b) pairs) in
  assert (n = 0 || Wasmrt.write inst cells_at bytes);
  assert (Wasmrt.global_set inst hp hp0);
  let expected =
    match prim_sem (PGroupFold ([ TInt ], TProd (TInt, TInt), cadd, VInt zinit))
            [ GL0 (List.map (fun (k, a, b) -> GT1 [ GT1 [ GI (z k) ]; GT1 [ GI (z a); GI (z b) ] ]) pairs) ] with
    | Some (GL0 l) ->
        List.map (function
          | GT1 [ GI k; GInl (GI s) ] -> (Big_int_Z.int_of_big_int k, Some (Big_int_Z.int_of_big_int s))
          | GT1 [ GI k; GInr GU ] -> (Big_int_Z.int_of_big_int k, None)
          | _ -> failwith (name ^ ": prim_sem's rows have another shape")) l
    | _ -> failwith (name ^ ": prim_sem refuses integer pairs") in
  match Wasmrt.call f [| (if n = 0 then 0 else cells_at) |] with
  | None -> failwith (Printf.sprintf "%s: the instance trapped on %s" name (show_pairs pairs))
  | Some p ->
      if read_list inst p <> expected then
        failwith (Printf.sprintf "%s: pairs %s: the groups differ from prim_sem's" name (show_pairs pairs))

let big = 1 lsl 61

let () =
  if not Wasmrt.available then print_endline "gfold_wasm_agree: wasmtime not available, skipped"
  else begin
    Random.init 232;
    let starts = [ z 0; z 5; z (-7); Big_int_Z.shift_left_big_int (z 1) 62 (* outside the range *) ] in
    List.iter (fun zinit ->
      let name = Printf.sprintf "f_gfold_p (from %s)" (Big_int_Z.string_of_big_int zinit) in
      let bytes = match encode0 (module_of (f_gfold_p zinit)) with
        | Some b -> string_of_chars b | None -> failwith (name ^ ": the encoder refuses") in
      let inst = get (Wasmrt.instantiate (get (Wasmrt.compile bytes))) in
      let hp = get (Wasmrt.global inst "hp") in
      let f = get (Wasmrt.func inst "f" "i:i") in
      let run = run_case name inst hp f zinit in
      run []; run [ (7, 1, 2) ]; run [ (min_int, 0, 5); (max_int, 1, 6) ];
      run [ (3, 1, 2); (3, 1, 2); (3, 1, 2) ];                          (* duplicates count once *)
      run [ (4, 2, 2); (3, 9, 9); (4, 1, 1); (3, 1, 1); (5, 0, 0) ];    (* unsorted *)
      run [ (3, 1, max_int); (3, 2, 1); (4, 1, 1) ];                    (* a sum past the range: the group's mark *)
      run [ (3, 1, max_int); (3, 2, 1); (3, 3, -5) ];                   (* in the fold's order (greatest first) it stays inside *)
      run [ (3, 3, 1); (3, 1, -5); (3, 2, max_int) ];                   (* and here it does not *)
      run [ (0, 1, min_int); (0, 2, -1) ];
      run (List.init 50 (fun i -> (i mod 7, i, i * 3)));                 (* already sorted by key? no: by key mod 7 *)
      run (List.init 50 (fun i -> (i / 5, i, i)));                       (* sorted *)
      for trial = 1 to 300 do
        let n = Random.int (if trial mod 50 = 0 then 1900 else 60) in
        let keys = match trial mod 4 with
          | 0 -> fun () -> Random.int 8
          | 1 -> fun () -> Random.int 400 - 200
          | 2 -> fun () -> (Random.bits () lsl 31) lxor Random.bits () - (1 lsl 59)
          | _ -> fun () -> if Random.int 20 = 0 then Random.bits () else 1000 + Random.int 50 in
        let vals = match trial mod 3 with
          | 0 -> fun () -> Random.int 100
          | 1 -> fun () -> Random.int 2001 - 1000
          | _ -> fun () -> if Random.int 3 = 0 then big + Random.int 1000 else if Random.int 2 = 0 then - big else Random.int 100 in
        let ps = List.init n (fun _ -> (keys (), Random.int 20, vals ())) in
        (* some lists twice over (each pair twice, as with two requests in a tick) *)
        run (if trial mod 5 = 0 then ps @ ps else ps)
      done) starts;
    Printf.printf "gfold_wasm_agree: %d PGroupFold pair lists through f_gfold_p agree with prim_sem\n" !checks
  end
