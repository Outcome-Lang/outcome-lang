(* Differential check of the proved primitive library's functions through
   wasmtime: each function runs in a small module next to GirWasm.alloc and
   f_strcmp, on random inputs written into the memory, and its result is
   compared with a reference (another proved function, or OCaml).
   Covered: PSortPairs by hash grouping (WasmGroupV.f_groupv) against the
   plain sort (WasmPairs.f_sortpairs), on int keys and int values. Without
   wasmtime it prints a notice and succeeds. *)
open Oc_core

let z = Big_int_Z.big_int_of_int
let string_of_chars l = String.init (List.length l) (List.nth l)

let hp0 = 1 lsl 16

(* wrapper k: calls function k on (local 0) and stores its two results at 8 and 12 *)
let wrapper k =
  { fn_params = [ I32 ]; fn_results = []; fn_locals = [ I32; I32 ];
    fn_body = [ ILocalGet 0; ICall k; ILocalSet 1; ILocalSet 2;
                IConst (I32, z 8); ILocalGet 2; IStore (I32, None, z 0);
                IConst (I32, z 12); ILocalGet 1; IStore (I32, None, z 0) ] }

let module_of (fs : func list) =
  let n = 2 + List.length fs in
  { wm_funcs = [ alloc; f_strcmp ] @ fs @ List.mapi (fun i _ -> wrapper (2 + i)) fs;
    wm_globals = [ { gl_type = I32; gl_mut = true; gl_init = z hp0 } ];
    wm_mem_min = z 4; wm_mem_max = Some (z 4096); wm_data = [];
    wm_exports = ("memory", EMem) :: ("hp", EGlobal 0) :: List.mapi (fun i _ -> (Printf.sprintf "w%d" i, EFunc (n + i))) fs }

let le32 v = String.init 4 (fun i -> Char.chr ((v lsr (8 * i)) land 255))
let le64 v = String.init 8 (fun i -> Char.chr (Int64.to_int (Int64.logand (Int64.shift_right_logical (Int64.of_int v) (8 * i)) 255L)))
let rd32 s o = Char.code s.[o] lor (Char.code s.[o + 1] lsl 8) lor (Char.code s.[o + 2] lsl 16) lor (Char.code s.[o + 3] lsl 24)
let rd64 s o = Int64.to_int (String.get_int64_le s o)

(* the pairs (k, v) as list cells from 1024: next pointer, padding, the row *)
let cells pairs =
  let base = 1024 in
  let n = List.length pairs in
  String.concat ""
    (List.mapi (fun i (k, v) -> le32 (if i + 1 < n then base + 24 * (i + 1) else 0) ^ le32 0 ^ le64 k ^ le64 v) pairs)

let () =
  if not Wasmrt.available then print_endline "prims_wasm_agree: wasmtime not available, skipped"
  else begin
    let m = module_of [ f_groupv [ YI ] YI; f_sortpairs [ YI ] YI ] in
    let bytes = match encode0 m with Some b -> string_of_chars b | None -> failwith "encoder refuses" in
    let md = match Wasmrt.compile bytes with Ok md -> md | Error e -> failwith e in
    Random.init 7;
    let bad = ref 0 in
    for t = 1 to (try int_of_string (Sys.getenv "PRIMS_N") with _ -> 300) do
      let inst = match Wasmrt.instantiate md with Ok i -> i | Error e -> failwith e in
      let hp = match Wasmrt.global inst "hp" with Ok g -> g | Error e -> failwith e in
      let n = 1 + Random.int (if t < 50 then 6 else 400) in
      let nk = 1 + Random.int (max 1 (n / (1 + Random.int 5))) in
      let pairs = List.init n (fun _ -> (Random.int nk - nk / 2, Random.int (if Random.bool () then 3 else 1000))) in
      let run w =
        ignore (Wasmrt.global_set inst hp hp0);
        ignore (Wasmrt.write inst 1024 (cells pairs));
        let f = match Wasmrt.func inst w "i:" with Ok f -> f | Error e -> failwith e in
        match Wasmrt.call f [| 1024 |] with
        | None -> None
        | Some _ ->
            let r = Option.get (Wasmrt.read inst 8 8) in
            let p = rd32 r 0 and c = rd32 r 4 in
            let d = Option.get (Wasmrt.read inst p (16 * c)) in
            Some (List.init c (fun i -> (rd64 d (16 * i), rd64 d (16 * i + 8))))
      in
      let a = run "w0" and b = run "w1" in
      let expect = List.sort_uniq compare pairs in
      let show = function
        | None -> "trap"
        | Some l -> String.concat " " (List.map (fun (k, v) -> Printf.sprintf "(%d,%d)" k v) l) in
      if a <> b || b <> Some expect then begin
        incr bad;
        if !bad <= 3 then
          Printf.printf "DIFF n=%d input %s\n group %s\n sort  %s\n" n
            (show (Some pairs)) (show a) (show b)
      end
    done;
    if !bad > 0 then (Printf.printf "prims_wasm_agree: %d disagreements\n" !bad; exit 1)
    else print_endline "prims_wasm_agree: f_groupv agrees with f_sortpairs and List.sort_uniq"
  end
