(* Differential validation of WasmSub (theories/WasmSub.v) against wasmtime.

   Random well-typed WasmSub modules, covering every instruction with weight
   on the edges (signed shifts, div_s/rem_s on negatives and INT_MIN,
   wrap/extend, static offsets and addresses near the end of memory and near
   2^32, memory.grow past the maximum, overlapping memory.fill/copy, nested
   block/loop/if with br/br_if to every depth, calls), are run through the
   extracted big-step semantics (WasmSub.invoke) and, encoded by the
   extracted WasmSubEncode.encode, through wasmtime. Results, traps, globals
   and the final memory must agree. Every module is also checked with
   `wasm-tools validate` when it is on PATH.

   The engine is an external batch runner (WASMSUB_ENGINE, a command taking a
   directory; default `python3 wasmsub_engine.py` when the `wasmtime` Python
   package is importable). With no engine available, the encoder and the
   semantics still run on every program (each must encode, instantiate and
   not get stuck) and the differential part is reported as skipped.

   WASMSUB_ROUNDS (default 2000) programs, seed WASMSUB_SEED. A disagreement
   prints the program and exits 1. *)

module Zarith_Z = Z
open Wasmsub_core
module Z = Zarith_Z

let rounds = match Sys.getenv_opt "WASMSUB_ROUNDS" with Some n -> int_of_string n | None -> 2000
let seed = match Sys.getenv_opt "WASMSUB_SEED" with Some s -> int_of_string s | None -> 20261107
let rng = Random.State.make [| seed |]
let rand n = Random.State.int rng n
let chance k = rand 100 < k
let pick l = List.nth l (rand (List.length l))
let pick_w (l : (int * 'a) list) =
  let tot = List.fold_left (fun a (w, _) -> a + w) 0 l in
  let r = rand tot in
  let rec go acc = function
    | [] -> assert false
    | (w, x) :: rest -> if r < acc + w then x else go (acc + w) rest
  in
  go 0 l

let z = Z.of_int
let p2 n = Z.shift_left Z.one n
let page = 65536

(* ---------- constants ---------- *)

let rand_bits n =
  let rec go acc k = if k <= 0 then acc else go (Z.logor (Z.shift_left acc 30) (z (Random.State.bits rng))) (k - 30) in
  Z.extract (go Z.zero n) 0 n

let const_z t =
  let w = match t with I32 -> 32 | I64 -> 64 in
  pick_w [
    (3, z 0); (3, z 1); (3, z (-1)); (2, z 2); (2, z (-2));
    (3, Z.pred (p2 (w - 1)));            (* INT_MAX *)
    (3, Z.neg (p2 (w - 1)));             (* INT_MIN *)
    (2, z (w - 1)); (2, z w); (2, z (w + 1)); (1, z 7); (1, z 8);
    (2, z 255); (1, z 256); (1, z 65535); (1, z 65536); (1, z 0x80); (1, z 0x8000);
    (2, p2 31); (1, Z.pred (p2 32)); (1, p2 32);
    (6, rand_bits w);
    (4, z (rand 41 - 20));
    (1, Z.add (p2 w) (z (rand 100)));    (* non-canonical: taken modulo the width *)
    (1, Z.sub (z (rand 1000)) (p2 (w + 3)));
  ]

(* ---------- generation context ---------- *)

type label = { arity : vt list; target : bool }

type fsig = { params : vt list; results : vt list }

type ctx = {
  locals : vt array;          (* params and user locals: what local.set may write *)
  counter0 : int;             (* index of the first loop-counter local *)
  globals : (vt * bool) array;
  callees : (int * fsig) list;
  labels : label list;        (* innermost first *)
  loops : int;                (* enclosing counted loops *)
  maxp : int;                 (* the memory's maximum pages *)
  depth : int;
}

let budget = ref 0
let spend () = decr budget
let poor ctx = !budget <= 0 || ctx.depth > 6

let max_loops = 3

let locals_of ctx t =
  let r = ref [] in
  Array.iteri (fun i t' -> if t' = t then r := i :: !r) ctx.locals; !r

let globals_of ctx t ~mut =
  let r = ref [] in
  Array.iteri (fun i (t', m) -> if t' = t && (m || not mut) then r := i :: !r) ctx.globals; !r

let deeper ctx = { ctx with depth = ctx.depth + 1 }

(* ---------- addresses ---------- *)

let addr_const ctx =
  let p = 1 + rand (ctx.maxp + 1) in
  pick_w [
    (30, z (rand 300));
    (4, z (page - 8 - rand 16));
    (3, z (p * page - 1 - rand 16));
    (1, z (p * page + rand 4));
    (1, Z.pred (p2 32)); (1, Z.sub (p2 32) (z (1 + rand 8))); (1, p2 31); (1, Z.pred (p2 31));
  ]

let offset () =
  pick_w [
    (40, z 0); (12, z (rand 64)); (1, z 65535); (1, z 65536);
    (1, Z.pred (p2 32)); (1, Z.sub (p2 32) (z (1 + rand 8)));
  ]

(* ---------- expressions: push one value of type t ---------- *)

let rec expr ctx t : instr list =
  spend ();
  let ctx = deeper ctx in
  let leaf () =
    let ls = locals_of ctx t and gs = globals_of ctx t ~mut:false in
    pick_w ([ (4, [IConst (t, const_z t)]) ]
            @ (if ls = [] then [] else [ (3, [ILocalGet (pick ls)]) ])
            @ (if gs = [] then [] else [ (2, [IGlobalGet (pick gs)]) ]))
  in
  if poor ctx then leaf () else
  let common = [
    (6, `Leaf); (10, `Bin); (2, `Load); (2, `Block); (1, `BlockBrIf); (2, `If);
    (1, `Loop); (1, `Select); (1, `Tee); (1, `Call); (1, `Stmt);
  ] in
  let specific = match t with
    | I32 -> [ (4, `Rel); (2, `Eqz); (2, `Wrap); (1, `MemSize); (1, `MemGrow) ]
    | I64 -> [ (3, `Extend) ]
  in
  match pick_w (common @ specific) with
  | `Leaf -> leaf ()
  | `Bin ->
      let o = pick [BAdd; BSub; BMul; BDivS; BDivU; BRemS; BRemU; BAnd; BOr; BXor; BShl; BShrS; BShrU] in
      expr ctx t @ expr ctx t @ [IBin (t, o)]
  | `Rel ->
      let t' = pick [I32; I64] in
      let o = pick [REq; RNe; RLtS; RLtU; RLeS; RLeU; RGtS; RGtU; RGeS; RGeU] in
      expr ctx t' @ expr ctx t' @ [IRel (t', o)]
  | `Eqz -> let t' = pick [I32; I64] in expr ctx t' @ [IEqz t']
  | `Wrap -> expr ctx I64 @ [IWrap]
  | `Extend -> expr ctx I32 @ [if chance 50 then IExtendS else IExtendU]
  | `MemSize -> [IMemSize]
  | `MemGrow ->
      let d = pick_w [ (4, [IConst (I32, z (rand 3))]); (1, [IConst (I32, const_z I32)]); (1, expr ctx I32) ] in
      d @ [IMemGrow]
  | `Load ->
      let p = match t with
        | I32 -> pick [None; Some (P8, SX_S); Some (P8, SX_U); Some (P16, SX_S); Some (P16, SX_U)]
        | I64 -> pick [None; Some (P8, SX_S); Some (P8, SX_U); Some (P16, SX_S); Some (P16, SX_U); Some (P32, SX_S); Some (P32, SX_U)]
      in
      addr ctx @ [ILoad (t, p, offset ())]
  | `Block ->
      let ctx' = { ctx with labels = { arity = [t]; target = true } :: ctx.labels } in
      [IBlock (Some t, stmts ctx' @ expr ctx' t)]
  | `BlockBrIf ->
      let ctx' = { ctx with labels = { arity = [t]; target = true } :: ctx.labels } in
      [IBlock (Some t, stmts ctx' @ expr ctx' t @ expr ctx' I32 @ [IBrIf 0] @ stmts ctx')]
  | `If ->
      let ctx' = { ctx with labels = { arity = [t]; target = true } :: ctx.labels } in
      expr ctx I32 @ [IIf (Some t, stmts ctx' @ expr ctx' t, stmts ctx' @ expr ctx' t)]
  | `Loop -> counted_loop ctx (Some t)
  | `Select -> expr ctx t @ expr ctx t @ expr ctx I32 @ [ISelect]
  | `Tee ->
      (match locals_of ctx t with
       | [] -> leaf ()
       | ls -> expr ctx t @ [ILocalTee (pick ls)])
  | `Call ->
      (match List.filter (fun (_, s) -> s.results = [t]) ctx.callees with
       | [] -> leaf ()
       | cs -> let (k, s) = pick cs in List.concat_map (expr ctx) s.params @ [ICall k])
  | `Stmt -> stmt ctx @ expr ctx t

and addr ctx =
  pick_w [
    (10, [IConst (I32, addr_const ctx)]);
    (3, expr ctx I32 @ [IConst (I32, z 511); IBin (I32, BAnd)]);
    (1, expr ctx I32);
  ]

(* A loop that runs at most k times: its counter is a local of its own, which
   generated code never writes, and no generated br targets the loop. *)
and counted_loop ctx bt =
  if ctx.loops >= max_loops then
    (match bt with None -> [] | Some t -> expr ctx t)
  else begin
    let c = ctx.counter0 + ctx.loops in
    let k = pick_w [ (3, 1); (3, 2); (2, 3); (1, 5) ] in
    let ctx' = { ctx with labels = { arity = []; target = false } :: ctx.labels; loops = ctx.loops + 1 } in
    let tail = match bt with None -> [] | Some t -> expr ctx' t in
    [IConst (I32, z k); ILocalSet c;
     ILoop (bt, stmts ctx' @ [ILocalGet c; IConst (I32, z 1); IBin (I32, BSub); ILocalTee c; IBrIf 0] @ tail)]
  end

(* ---------- statements: leave the stack as it was ---------- *)

and stmt ctx : instr list =
  spend ();
  let ctx = deeper ctx in
  let any_t () = pick [I32; I64] in
  if poor ctx then
    (let t = any_t () in expr ctx t @ [IDrop])
  else
  match pick_w [
      (4, `Drop); (5, `Set); (2, `GSet); (6, `Store); (2, `Fill); (2, `Copy);
      (2, `Block); (2, `If); (2, `Loop); (3, `Br); (3, `BrIf); (1, `Return);
      (1, `Call); (1, `Nop); (1, `Unreachable); (1, `Grow); (3, `Dump);
    ] with
  | `Drop -> expr ctx (any_t ()) @ [IDrop]
  | `Set ->
      let t = any_t () in
      (match locals_of ctx t with [] -> expr ctx t @ [IDrop] | ls -> expr ctx t @ [ILocalSet (pick ls)])
  | `GSet ->
      let t = any_t () in
      (match globals_of ctx t ~mut:true with [] -> [INop] | gs -> expr ctx t @ [IGlobalSet (pick gs)])
  | `Store ->
      let t = any_t () in
      let p = match t with I32 -> pick [None; Some P8; Some P16] | I64 -> pick [None; Some P8; Some P16; Some P32] in
      addr ctx @ expr ctx t @ [IStore (t, p, offset ())]
  | `Fill ->
      addr ctx @ expr ctx I32 @ [IConst (I32, len ())] @ [IMemFill]
  | `Copy ->
      (* overlapping windows in both directions, and random ones *)
      let d = rand 200 in
      let s = pick [d; d + 1 + rand 8; max 0 (d - 1 - rand 8); rand 300] in
      let dst = if chance 80 then [IConst (I32, z d)] else addr ctx in
      let src = if chance 80 then [IConst (I32, z s)] else addr ctx in
      dst @ src @ [IConst (I32, len ())] @ [IMemCopy]
  | `Block ->
      let ctx' = { ctx with labels = { arity = []; target = true } :: ctx.labels } in
      [IBlock (None, stmts ctx')]
  | `If ->
      let ctx' = { ctx with labels = { arity = []; target = true } :: ctx.labels } in
      expr ctx I32 @ [IIf (None, stmts ctx', if chance 30 then [] else stmts ctx')]
  | `Loop -> counted_loop ctx None
  | `Br ->
      (match targets ctx with
       | [] -> [INop]
       | ts -> let (n, l) = pick ts in List.concat_map (expr ctx) l.arity @ [IBr n])
  | `BrIf ->
      (match targets ctx with
       | [] -> [INop]
       | ts ->
           let (n, l) = pick ts in
           List.concat_map (expr ctx) l.arity @ expr ctx I32 @ [IBrIf n] @ List.map (fun _ -> IDrop) l.arity)
  | `Return ->
      let fl = List.nth ctx.labels (List.length ctx.labels - 1) in
      if chance 50 then List.concat_map (expr ctx) fl.arity @ [IReturn] else [INop]
  | `Call ->
      (match ctx.callees with
       | [] -> [INop]
       | cs -> let (k, s) = pick cs in
               List.concat_map (expr ctx) s.params @ [ICall k] @ List.map (fun _ -> IDrop) s.results)
  | `Nop -> [INop]
  | `Unreachable -> if chance 20 then [IUnreachable] else [INop]
  | `Grow -> [IConst (I32, z (rand 2)); IMemGrow; IDrop]
  | `Dump -> dump ctx

(* Store every local (and the loop counters) at 2048 + 8i, so that values
   computed into locals are observed in the final memory. *)
and dump ctx =
  List.concat (List.init (ctx.counter0 + max_loops) (fun i ->
    let t = if i < ctx.counter0 then ctx.locals.(i) else I32 in
    [IConst (I32, z (2048 + 8 * i)); ILocalGet i; IStore (t, None, Z.zero)]))

and len () = pick_w [ (14, z (rand 33)); (3, z 0); (2, z 300); (1, Z.pred (p2 32)); (1, z (page + 1)) ]

and targets ctx =
  List.filteri (fun _ _ -> true) ctx.labels
  |> List.mapi (fun i l -> (i, l))
  |> List.filter (fun (_, l) -> l.target)

and stmts ctx =
  let n = if poor ctx then 0 else rand 4 in
  List.concat (List.init n (fun _ -> stmt ctx))

(* ---------- modules ---------- *)

let vt_list n = List.init n (fun _ -> pick [I32; I64])

let gen_module () =
  let maxp = 1 + rand 3 in
  let globals = Array.init (rand 4) (fun _ -> (pick [I32; I64], chance 75)) in
  let nf = 1 + rand 4 in
  let sigs = Array.init nf (fun _ -> { params = vt_list (rand 4); results = vt_list (pick_w [ (3, 0); (6, 1); (1, 2) ]) }) in
  let funcs = List.init nf (fun i ->
    let s = sigs.(i) in
    let user = vt_list (rand 4) in
    let locals = Array.of_list (s.params @ user) in
    let ctx = {
      locals; counter0 = Array.length locals; globals;
      callees = List.init i (fun j -> (j, sigs.(j)));
      labels = [ { arity = s.results; target = true } ];
      loops = 0; maxp; depth = 0;
    } in
    budget := 20 + rand 120;
    let body = stmts ctx @ stmts ctx @ dump ctx @ List.concat_map (expr ctx) s.results in
    { fn_params = s.params; fn_results = s.results;
      fn_locals = user @ List.init max_loops (fun _ -> I32); fn_body = body })
  in
  let data = List.init (rand 3) (fun _ ->
    let off = rand 250 in
    { d_offset = z off; d_bytes = List.init (rand 24) (fun _ -> Char.chr (rand 256)) }) in
  let exports =
    ("run", EFunc (nf - 1)) :: ("mem", EMem)
    :: List.mapi (fun i _ -> (Printf.sprintf "g%d" i, EGlobal i)) (Array.to_list globals) in
  let m = {
    wm_funcs = funcs;
    wm_globals = Array.to_list (Array.map (fun (t, mu) -> { gl_type = t; gl_mut = mu; gl_init = const_z t }) globals);
    wm_mem_min = Z.one; wm_mem_max = Some (z maxp); wm_data = data; wm_exports = exports;
  } in
  let args = List.map (fun t -> (t, const_z t)) sigs.(nf - 1).params in
  (m, nf - 1, args)

(* ---------- printing (for disagreements) ---------- *)

let s_vt = function I32 -> "i32" | I64 -> "i64"
let s_bin = function
  | BAdd -> "add" | BSub -> "sub" | BMul -> "mul" | BDivS -> "div_s" | BDivU -> "div_u"
  | BRemS -> "rem_s" | BRemU -> "rem_u" | BAnd -> "and" | BOr -> "or" | BXor -> "xor"
  | BShl -> "shl" | BShrS -> "shr_s" | BShrU -> "shr_u"
let s_rel = function
  | REq -> "eq" | RNe -> "ne" | RLtS -> "lt_s" | RLtU -> "lt_u" | RLeS -> "le_s" | RLeU -> "le_u"
  | RGtS -> "gt_s" | RGtU -> "gt_u" | RGeS -> "ge_s" | RGeU -> "ge_u"
let s_ps = function P8 -> "8" | P16 -> "16" | P32 -> "32"
let s_bt = function None -> "" | Some t -> " (result " ^ s_vt t ^ ")"

let rec pp_instrs ind is = String.concat "" (List.map (pp_instr ind) is)
and pp_instr ind i =
  let line s = ind ^ s ^ "\n" in
  match i with
  | IConst (t, v) -> line (Printf.sprintf "%s.const %s" (s_vt t) (Z.to_string v))
  | IBin (t, o) -> line (s_vt t ^ "." ^ s_bin o)
  | IRel (t, o) -> line (s_vt t ^ "." ^ s_rel o)
  | IEqz t -> line (s_vt t ^ ".eqz")
  | IWrap -> line "i32.wrap_i64"
  | IExtendS -> line "i64.extend_i32_s"
  | IExtendU -> line "i64.extend_i32_u"
  | IDrop -> line "drop"
  | ISelect -> line "select"
  | INop -> line "nop"
  | ILocalGet n -> line (Printf.sprintf "local.get %d" n)
  | ILocalSet n -> line (Printf.sprintf "local.set %d" n)
  | ILocalTee n -> line (Printf.sprintf "local.tee %d" n)
  | IGlobalGet n -> line (Printf.sprintf "global.get %d" n)
  | IGlobalSet n -> line (Printf.sprintf "global.set %d" n)
  | ILoad (t, p, off) ->
      let suf = match p with None -> "" | Some (w, s) -> s_ps w ^ (match s with SX_S -> "_s" | SX_U -> "_u") in
      line (Printf.sprintf "%s.load%s offset=%s" (s_vt t) suf (Z.to_string off))
  | IStore (t, p, off) ->
      let suf = match p with None -> "" | Some w -> s_ps w in
      line (Printf.sprintf "%s.store%s offset=%s" (s_vt t) suf (Z.to_string off))
  | IMemSize -> line "memory.size"
  | IMemGrow -> line "memory.grow"
  | IMemFill -> line "memory.fill"
  | IMemCopy -> line "memory.copy"
  | IBlock (bt, b) -> line ("block" ^ s_bt bt) ^ pp_instrs (ind ^ "  ") b ^ line "end"
  | ILoop (bt, b) -> line ("loop" ^ s_bt bt) ^ pp_instrs (ind ^ "  ") b ^ line "end"
  | IIf (bt, a, b) -> line ("if" ^ s_bt bt) ^ pp_instrs (ind ^ "  ") a ^ line "else" ^ pp_instrs (ind ^ "  ") b ^ line "end"
  | IBr n -> line (Printf.sprintf "br %d" n)
  | IBrIf n -> line (Printf.sprintf "br_if %d" n)
  | IReturn -> line "return"
  | ICall n -> line (Printf.sprintf "call %d" n)
  | IUnreachable -> line "unreachable"

let pp_module (m : wmodule) =
  let b = Buffer.create 1024 in
  Buffer.add_string b (Printf.sprintf "memory 1 %s\n" (match m.wm_mem_max with Some x -> Z.to_string x | None -> ""));
  List.iteri (fun i g -> Buffer.add_string b (Printf.sprintf "global %d %s mut=%b %s\n" i (s_vt g.gl_type) g.gl_mut (Z.to_string g.gl_init))) m.wm_globals;
  List.iter (fun d -> Buffer.add_string b (Printf.sprintf "data %s (%d bytes)\n" (Z.to_string d.d_offset) (List.length d.d_bytes))) m.wm_data;
  List.iteri (fun i f ->
    Buffer.add_string b (Printf.sprintf "func %d (param %s) (result %s) (local %s)\n" i
      (String.concat " " (List.map s_vt f.fn_params)) (String.concat " " (List.map s_vt f.fn_results))
      (String.concat " " (List.map s_vt f.fn_locals)));
    Buffer.add_string b (pp_instrs "  " f.fn_body)) m.wm_funcs;
  Buffer.contents b

(* ---------- running ---------- *)

let fuel = 100_000

type expect =
  | ENormal of Z.t list * Z.t list * mem   (* results, globals (canonical), memory *)
  | ETrap
  | ESkip                                   (* out of fuel *)

let canon = function V32 v -> Z.erem v (p2 32) | V64 v -> Z.erem v (p2 64)
let canon_t t v = Z.erem v (p2 (match t with I32 -> 32 | I64 -> 64))

let semantics (m, k, args) =
  match instantiate m with
  | None -> failwith "instantiate failed on a generated module"
  | Some (g, mem) ->
      let vargs = List.map (fun (t, v) -> mkval t v) args in
      let o = invoke fuel m k vargs g mem in
      (match o with
       | OOutOfFuel -> ESkip
       | OTrap -> ETrap
       | _ ->
           match results o with
           | Some ((vs, gs), mem') -> ENormal (List.map canon vs, List.map canon gs, mem')
           | None -> failwith "invoke returned a non-normal, non-trap outcome")

let bytes_of_chars cs =
  let b = Bytes.create (List.length cs) in
  List.iteri (Bytes.set b) cs; Bytes.to_string b

let write_file path s = let oc = open_out_bin path in output_string oc s; close_out oc
let read_file path = let ic = open_in_bin path in let s = really_input_string ic (in_channel_length ic) in close_in ic; s

let have cmd = Sys.command (Printf.sprintf "command -v %s > /dev/null 2>&1" cmd) = 0

let engine_cmd () =
  match Sys.getenv_opt "WASMSUB_ENGINE" with
  | Some c when c <> "" -> Some c
  | _ ->
      let py = Filename.concat (Filename.dirname Sys.argv.(0)) "wasmsub_engine.py" in
      let py = if Sys.file_exists py then py else "wasmsub_engine.py" in
      if have "python3" && Sys.command "python3 -c 'import wasmtime' > /dev/null 2>&1" = 0
      then Some ("python3 " ^ Filename.quote py) else None

let tmpdir () =
  let d = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "wasmsub_agrees_%d_%d" (Unix.getpid ()) seed) in
  ignore (Sys.command ("rm -rf " ^ Filename.quote d)); Unix.mkdir d 0o755; d

let fail_case m expect_s got_s =
  Printf.printf "DISAGREEMENT\nexpected (WasmSub): %s\ngot (wasmtime): %s\nprogram:\n%s\n%!" expect_s got_s (pp_module m);
  exit 1

let show_expect = function
  | ESkip -> "out of fuel"
  | ETrap -> "trap"
  | ENormal (vs, gs, mem) ->
      Printf.sprintf "ok results [%s] globals [%s] pages %s"
        (String.concat " " (List.map Z.to_string vs)) (String.concat " " (List.map Z.to_string gs))
        (Z.to_string mem.mem_pages)

let () =
  let cases = Array.init rounds (fun _ -> gen_module ()) in
  let expects = Array.map semantics cases in
  let encoded = Array.map (fun (m, _, _) ->
    match encode m with
    | Some bs -> bytes_of_chars bs
    | None -> Printf.printf "encode failed:\n%s\n" (pp_module m); exit 1) cases in
  let count p = Array.fold_left (fun a e -> if p e then a + 1 else a) 0 expects in
  Printf.printf "wasmsub: %d programs (%d normal, %d trap, %d out of fuel)\n%!" rounds
    (count (function ENormal _ -> true | _ -> false)) (count (( = ) ETrap)) (count (( = ) ESkip));
  let dir = tmpdir () in
  Array.iteri (fun i bs -> write_file (Filename.concat dir (Printf.sprintf "c%d.wasm" i)) bs) encoded;
  (if have "wasm-tools" then begin
     Array.iteri (fun i (m, _, _) ->
       let f = Filename.concat dir (Printf.sprintf "c%d.wasm" i) in
       if Sys.command ("wasm-tools validate " ^ Filename.quote f) <> 0 then begin
         Printf.printf "wasm-tools validate rejected:\n%s\n" (pp_module m); exit 1 end) cases;
     Printf.printf "wasmsub: wasm-tools validate accepted all %d modules\n%!" rounds
   end else print_endline "wasmsub: wasm-tools not found; validation skipped");
  match engine_cmd () with
  | None -> print_endline "wasmsub: no wasmtime engine (WASMSUB_ENGINE unset, python3 -c 'import wasmtime' fails); differential part skipped"
  | Some cmd ->
      let man = Buffer.create 4096 in
      Array.iteri (fun i (_, _, args) ->
        Buffer.add_string man (Printf.sprintf "c%d c%d.wasm %d" i i (List.length args));
        List.iter (fun (t, v) -> Buffer.add_string man (Printf.sprintf " %s %s" (s_vt t) (Z.to_string (signed t v)))) args;
        Buffer.add_char man '\n') cases;
      write_file (Filename.concat dir "manifest") (Buffer.contents man);
      if Sys.command (cmd ^ " " ^ Filename.quote dir) <> 0 then (print_endline "wasmsub: engine runner failed"; exit 1);
      let lines = String.split_on_char '\n' (read_file (Filename.concat dir "results")) |> List.filter (( <> ) "") in
      let full = ref 0 in
      List.iter (fun line ->
        let ws = String.split_on_char ' ' line |> List.filter (( <> ) "") in
        let id = List.hd ws in
        let i = int_of_string (String.sub id 1 (String.length id - 1)) in
        let (m, k, _) = cases.(i) in
        let e = expects.(i) in
        match List.tl ws, e with
        | _, ESkip -> ()
        | "error" :: _, _ -> fail_case m (show_expect e) line
        | ["trap"], ETrap -> ()
        | "ok" :: rest, ENormal (vs, gs, mem) ->
            let rest = Array.of_list rest in
            let nres = int_of_string rest.(0) in
            let res = List.init nres (fun j -> Z.of_string rest.(1 + j)) in
            let ng = int_of_string rest.(1 + nres) in
            let gl = List.init ng (fun j -> Z.of_string rest.(2 + nres + j)) in
            let fn = List.nth m.wm_funcs k in
            let res = List.map2 canon_t fn.fn_results res in
            let gl = List.map2 (fun g v -> canon_t g.gl_type v) m.wm_globals gl in
            if res <> vs || gl <> gs then fail_case m (show_expect e) line;
            let em = read_file (Filename.concat dir (id ^ ".mem")) in
            let size = Z.to_int (mem_size mem) in
            if String.length em <> size then
              fail_case m (show_expect e) (Printf.sprintf "%s, memory of %d bytes" line (String.length em));
            let check a =
              let mine = mem.mem_bytes (z a) in
              if mine <> em.[a] then
                fail_case m (show_expect e)
                  (Printf.sprintf "%s, memory differs at %d: WasmSub %d, wasmtime %d" line a (Char.code mine) (Char.code em.[a]))
            in
            (* every byte wasmtime has non-zero, and the windows the generator
               addresses; the whole memory for one program in 25 *)
            if i mod 25 = 0 then (incr full; for a = 0 to size - 1 do check a done)
            else begin
              String.iteri (fun a c -> if c <> '\000' then check a) em;
              for a = 0 to min size 600 - 1 do check a done;
              for a = 2048 to min size 2200 - 1 do check a done;
              let p = ref page in
              while !p <= size do
                for a = max 0 (!p - 40) to min size (!p + 8) - 1 do check a done;
                p := !p + page
              done
            end
        | _, _ -> fail_case m (show_expect e) line) lines;
      if List.length lines <> rounds then (Printf.printf "wasmsub: engine answered %d of %d\n" (List.length lines) rounds; exit 1);
      Printf.printf "wasmsub: wasmtime agrees on all %d programs (%d memories compared in full)\n%!" rounds !full;
      ignore (Sys.command ("rm -rf " ^ Filename.quote dir))
