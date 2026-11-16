(* Differential check of PGroupFoldT's instances: the two bench-library
   ones (not proved), WasmTabFold.f_tabfold (hash grouping, heapsort) and
   WasmTabFoldDense.f_tabfold_dense (a slot per key value when the keys are
   dense, else the same hash grouping), and the proved
   WasmTabFoldP.f_tabfold_p (the dense path; a trap where the keys are not
   dense, which is then the only outcome accepted; also called through a
   carried table's header), each through wasmtime against
   Gir.prim_sem on strictly sorted tables of three integers: each key field,
   dense and sparse keys, spans on both sides of the dense threshold, sums
   that leave GIR's integer range (the group's mark), the extreme keys.
   Without wasmtime it prints a notice and succeeds. *)
open Oc_core

let z = Big_int_Z.big_int_of_int
let string_of_chars l = String.init (List.length l) (List.nth l)
let get = function Ok x -> x | Error e -> failwith e
let rd32 s o = Char.code s.[o] lor (Char.code s.[o + 1] lsl 8) lor (Char.code s.[o + 2] lsl 16) lor (Char.code s.[o + 3] lsl 24)
let rd64 s o = Int64.to_int (String.get_int64_le s o)
let le64 v = let b = Bytes.create 8 in Bytes.set_int64_le b 0 (Int64.of_int v); Bytes.to_string b

let rows_at = 4096
let hp0 = 1 lsl 17
let max_rows = (hp0 - rows_at) / 24

let module_of (f : func) =
  { wm_funcs = [ alloc; f ];
    wm_globals = [ { gl_type = I32; gl_mut = true; gl_init = z hp0 } ];
    wm_mem_min = z 4; wm_mem_max = Some (z 4096); wm_data = [];
    wm_exports = [ ("memory", EMem); ("hp", EGlobal 0); ("f", EFunc 1) ] }

let cadd = CBin (OAdd, CVar 1, CSnd (CVar 0))

let show_rows rows = String.concat " " (List.map (fun (a, b, c) -> Printf.sprintf "(%d,%d,%d)" a b c) rows)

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

(* the keys' span is below 4 n + 16 (the dense slots' condition), or no row *)
let dense kc rows =
  let key (a, b, c) = match kc with 0 -> a | 1 -> b | _ -> c in
  match rows with
  | [] -> true
  | r :: _ ->
      let ks = List.map key rows in
      let mn = List.fold_left min (key r) ks and mx = List.fold_left max (key r) ks in
      let n = List.length rows in
      n < 1 lsl 24 &&
      Big_int_Z.lt_big_int (Big_int_Z.sub_big_int (z mx) (z mn)) (z (4 * n + 16))

let hdr_at = 2048

let run_case ?(may_trap = false) ?hf name inst hp f zinit (kc, v1, v2) (rows : (int * int * int) list) =
  incr checks;
  let rows = List.sort_uniq compare rows in
  let n = List.length rows in
  assert (n <= max_rows);
  assert (Wasmrt.write inst rows_at (String.concat "" (List.map (fun (a, b, c) -> le64 a ^ le64 b ^ le64 c) rows)) || n = 0);
  assert (Wasmrt.global_set inst hp hp0);
  let expected =
    match prim_sem (PGroupFoldT (cadd, VInt (z zinit), 3, kc, v1, v2))
            [ GA0 (List.map (fun (a, b, c) -> GT1 [ GI (z a); GI (z b); GI (z c) ]) rows) ] with
    | Some (GL0 l) ->
        List.map (function
          | GT1 [ GI k; GInl (GI s) ] -> (Big_int_Z.int_of_big_int k, Some (Big_int_Z.int_of_big_int s))
          | GT1 [ GI k; GInr GU ] -> (Big_int_Z.int_of_big_int k, None)
          | _ -> failwith (name ^ ": prim_sem's rows have another shape")) l
    | _ -> failwith (name ^ ": prim_sem refuses a sorted integer table") in
  let check = function
    | None when may_trap && not (dense kc rows) -> ()
    | None -> failwith (Printf.sprintf "%s: the instance trapped on key field %d of %s" name kc (show_rows rows))
    | Some p ->
        if read_list inst p <> expected then
          failwith (Printf.sprintf "%s: key field %d, rows %s: the groups differ from prim_sem's" name kc (show_rows rows)) in
  check (Wasmrt.call f [| rows_at; n |]);
  match hf with
  | None -> ()
  | Some hf ->
      (* the same table through a carried table's header (rows' address, count, capacity) *)
      let w32 v = let b = Bytes.create 4 in Bytes.set_int32_le b 0 (Int32.of_int v); Bytes.to_string b in
      assert (Wasmrt.write inst hdr_at (w32 rows_at ^ w32 n ^ w32 n));
      assert (Wasmrt.global_set inst hp hp0);
      incr checks;
      check (Wasmrt.call hf [| hdr_at |])

let big = 1 lsl 61

let () =
  if not Wasmrt.available then print_endline "tabfold_wasm_agree: wasmtime not available, skipped"
  else begin
    Random.init 115;
    List.iter (fun (iname, mk, may_trap) ->
      List.iter (fun (kc, v1, v2) ->
        List.iter (fun zinit ->
          let name = Printf.sprintf "%s (key field %d, from %d)" iname kc zinit in
          let m = module_of (mk (z zinit) kc v2 false) in
          (* the proved instance also for a carried table: function 2, the header its parameter *)
          let m = if may_trap then { m with wm_funcs = m.wm_funcs @ [ mk (z zinit) kc v2 true ];
                                            wm_exports = m.wm_exports @ [ ("h", EFunc 2) ] } else m in
          let bytes = match encode0 m with
            | Some b -> string_of_chars b | None -> failwith (name ^ ": the encoder refuses") in
          let inst = get (Wasmrt.instantiate (get (Wasmrt.compile bytes))) in
          let hp = get (Wasmrt.global inst "hp") in
          let f = get (Wasmrt.func inst "f" "ii:i") in
          let hf = if may_trap then Some (get (Wasmrt.func inst "h" "i:i")) else None in
          let run = run_case ~may_trap ?hf name inst hp f zinit (kc, v1, v2) in
          (* a row with key [k] and the two other fields [a], [b] *)
          let row k a b = match kc with 0 -> (k, a, b) | 1 -> (a, k, b) | _ -> (a, b, k) in
          run []; run [ row 7 1 2 ]; run [ row min_int 0 5; row max_int 1 6 ];
          run [ row 3 1 max_int; row 3 2 1; row 4 1 1 ];           (* a sum past the range: the group's mark *)
          run [ row 3 1 max_int; row 3 2 1; row 3 3 (-5) ];        (* in the fold's order (last row first) it stays inside *)
          run [ row 3 1 (-5); row 3 2 max_int; row 3 3 1 ];        (* and here it does not *)
          run [ row 0 1 min_int; row 0 2 (-1) ];
          (* spans around the dense threshold 4 n + 16 (n = 2: 24) *)
          List.iter (fun span -> run [ row 100 1 1; row (100 + span) 2 2 ]; run [ row (-span) 1 1; row 0 2 2 ]) [ 22; 23; 24; 25; 1000 ];
          for trial = 1 to 400 do
            let n = Random.int (if trial mod 50 = 0 then 3000 else 60) in
            let keys = match trial mod 4 with
              | 0 -> fun () -> Random.int 8
              | 1 -> fun () -> Random.int 400 - 200
              | 2 -> fun () -> (Random.bits () lsl 31) lxor Random.bits () - (1 lsl 59)
              | _ -> fun () -> if Random.int 20 = 0 then Random.bits () else 1000 + Random.int 50 in
            let vals = match trial mod 3 with
              | 0 -> fun () -> Random.int 100
              | 1 -> fun () -> Random.int 2001 - 1000
              | _ -> fun () -> if Random.int 3 = 0 then big + Random.int 1000 else if Random.int 2 = 0 then - big else Random.int 100 in
            run (List.init n (fun i -> row (keys ()) i (vals ())))
          done) [ 0; 5 ]) [ (0, 1, 2); (1, 0, 2); (2, 0, 1) ])
      [ ("f_tabfold", f_tabfold, false); ("f_tabfold_dense", f_tabfold_dense, false); ("f_tabfold_p", f_tabfold_p, true) ];
    Printf.printf "tabfold_wasm_agree: %d PGroupFoldT tables through the three instances agree with prim_sem (the proved one trapping only on sparse keys)\n" !checks
  end
