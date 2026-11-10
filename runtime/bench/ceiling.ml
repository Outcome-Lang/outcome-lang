(* Ceiling experiment for compiled evaluation (docs/archive/research/compiled_evaluation.md).
   Unproved, never used by the server.  usage: ceiling DIR [dump] *)

open Olc [@@warning "-33"]
module C = Oc_core

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let rec sv = function
  | C.VUnit -> "()" | C.VBool b -> string_of_bool b | C.VInt z -> Zint.show_value (C.VInt z)
  | C.VStr s -> Printf.sprintf "%S" s | C.VPair (a, b) -> "(" ^ sv a ^ ", " ^ sv b ^ ")"
  | C.VInl a -> "inl " ^ sv a | C.VInr a -> "inr " ^ sv a | C.VNil -> "[]" | C.VCons (h, t) -> sv h ^ " :: " ^ sv t

let un = function
  | C.ONot -> "not" | C.ONeg -> "neg" | C.OStrLen -> "len" | C.OShow -> "show" | C.OEscape -> "escape"
  | C.OJoin -> "join" | C.OParseInt -> "int" | C.OChars -> "chars" | C.OLower -> "lower" | C.OUpper -> "upper"
  | _ -> "op"

let bin = function
  | C.OAdd -> "+" | C.OSub -> "-" | C.OMul -> "*" | C.ODiv -> "/" | C.OMod -> "%" | C.OLt -> "<" | C.OLe -> "<="
  | C.OEq -> "==" | C.OAnd -> "&&" | C.OOr -> "||" | C.OConcat -> "++" | C.OPrefix -> "prefix"
  | C.OSlice -> "slice" | C.OSliceChars -> "slice_chars" | C.OByte -> "byte" | C.OFind -> "find" | C.OSplit -> "split"
  | C.ORepeat -> "repeat" | C.OHmac -> "hmac_sha256" | C.OPwHash -> "password_hash"

let rec se = function
  | C.EVar x -> x
  | C.EConst (v, _) -> sv v
  | C.EUn (o, a) -> un o ^ "(" ^ se a ^ ")"
  | C.EBin (o, a, b) -> "(" ^ se a ^ " " ^ bin o ^ " " ^ se b ^ ")"
  | C.EPair (a, b) -> "(" ^ se a ^ ", " ^ se b ^ ")"
  | C.EFst a -> se a ^ ".0" | C.ESnd a -> se a ^ ".1"
  | C.EInl (_, a) -> "inl " ^ se a | C.EInr (_, a) -> "inr " ^ se a
  | C.ECase (a, x, l, y, r) -> "case " ^ se a ^ " of inl " ^ x ^ " => " ^ se l ^ " | inr " ^ y ^ " => " ^ se r
  | C.EIf (c, a, b) -> "if " ^ se c ^ " then " ^ se a ^ " else " ^ se b
  | C.ELet (x, a, b) -> "let " ^ x ^ " = " ^ se a ^ " in " ^ se b
  | C.ENil _ -> "nil" | C.ECons (h, t) -> se h ^ " :: " ^ se t
  | C.EFold (l, i, x, acc, b) -> "fold " ^ se l ^ " from " ^ se i ^ " with (" ^ x ^ ", " ^ acc ^ ") => " ^ se b

let sp = function C.PVar x -> x | C.PWild -> "_" | C.PConst v -> sv v

let sl = function
  | C.LPos (r, ps) -> r ^ "(" ^ String.concat ", " (List.map sp ps) ^ ")"
  | C.LNeg (r, ps) -> "not " ^ r ^ "(" ^ String.concat ", " (List.map sp ps) ^ ")"
  | C.LBind (x, e) -> x ^ " = " ^ se e
  | C.LGuard e -> "guard " ^ se e
  | C.LIn (x, e) -> x ^ " in " ^ se e

let sr (r : C.rule) =
  Printf.sprintf "%s%s(%s%s) :- %s." (if r.C.rwhen = C.Next then "next " else "") r.C.head
    (String.concat ", " (List.map se r.C.head_args))
    (match r.C.ragg with Some e -> ", collect " ^ se e | None -> "")
    (String.concat ", " (List.map sl r.C.body))

let dump file =
  let p = Elab.compile (read_file file) in
  Printf.printf "== %s\n" file;
  List.iteri (fun i s -> List.iter (fun r -> Printf.printf "stratum %d: %s\n" i (sr r)) s) p.Elab.prog.C.strata;
  List.iter (fun r -> Printf.printf "%s\n" (sr r)) p.Elab.prog.C.next_rules


(* ---------- workloads (same as suite.ml) ---------- *)

let vint i = C.VInt (Zint.z_of_int i)
let vstr s = C.VStr s
let rid = vint 2_000_000_000
let rel = Lexer.intern
let fuel = 1_000_000
let get path = [ (rel "request", [ rid; vstr "GET"; vstr path ]); (rel "tick", [ rid ]) ]

let todos n =
  List.init n (fun k ->
      let i = k + 1 in
      (rel "todo", [ vint i; vstr (Benchlib.title i); C.VBool (i mod 3 = 0) ]))

let reach_edges n =
  List.concat
    (List.init n (fun k ->
         let i = k + 1 in
         (if i < n then [ (rel "edge", [ vint i; vint (i + 1) ]) ] else [])
         @ [ (rel "edge", [ vint i; vint ((i * 7 mod n) + 1) ]) ]))

let reach_in = get "/reach/1" @ [ (rel "segment", [ rid; vint 0; vstr "reach" ]); (rel "segment", [ rid; vint 1; vstr "1" ]) ]

let report_state c m =
  List.init c (fun k -> (rel "customer", [ vint (k + 1); vstr ("cust" ^ string_of_int (k + 1)) ]))
  @ List.init m (fun k ->
        let o = k + 1 in
        (rel "order", [ vint o; vint ((o * 13 mod c) + 1); vint ((o * 37 mod 100) + 1) ]))

(* name, file, state, inputs *)
let workloads dir =
  [ ("todo-get-1000", dir ^ "/app.ol", todos 1000, get "/");
    ("reach-200", dir ^ "/suite/reach.ol", reach_edges 200, reach_in);
    ("report-300x1500", dir ^ "/suite/report.ol", report_state 300 1500, get "/report") ]

(* The suite's incremental tick: from the state a GET that matched nothing
   left, when that keeps the state; otherwise cold. *)
let warm_pst pl state =
  let cold = C.pst_init state in
  let warm_in = [ (rel "request", [ vint 1_999_999_999; vstr "GET"; vstr "/warm" ]); (rel "tick", [ vint 1_999_999_999 ]) ] in
  match C.itick pl fuel cold warm_in with
  | Some (((ps, _), _), _) when C.db_eqb (C.pst_db pl ps) state -> ps
  | _ -> cold

let med name f = Benchlib.measure "ceiling" name 0 (fun () -> ignore (Sys.opaque_identity (f ())))

let words f =
  let w0 = Gc.minor_words () in
  ignore (Sys.opaque_identity (f ()));
  Gc.minor_words () -. w0

(* ---------- where a tick's time goes ---------- *)

let time1 f =
  (* median of 5 single runs, in microseconds *)
  let a = Array.init 5 (fun _ -> let t0 = Unix.gettimeofday () in ignore (Sys.opaque_identity (f ())); Unix.gettimeofday () -. t0) in
  Array.sort compare a; a.(2) *. 1e6

(* The pieces of one stratum's evaluation, on map [m0] (its heads cleared). *)
let stratum_pieces ?(quiet = false) tag (sp : C.splan) m0 =
  if not sp.C.sp_own then begin
    let m1 = C.rm_index sp.C.sp_ix m0 in
    let tot = ref [] in
    List.iteri (fun j (r : C.rule) ->
        let sols () = C.eval_body_ix (C.ix_rels [] r.C.body) (C.body_rels r.C.body) { C.ix_map = m1; C.ix_srels = [] } [] r.C.body [] in
        let sl = sols () in
        let t = Printf.sprintf "%s   rule %d (%s, %d sols)" tag j r.C.head (List.length sl) in
        let tb = time1 sols in
        let th, ta = match r.C.ragg with
          | None -> (time1 (fun () -> C.plain_of sl r), 0.)
          | Some e -> let ps = C.pairs_of sl r e in (time1 (fun () -> C.pairs_of sl r e), time1 (fun () -> C.apply_agg_ps r.C.head ps)) in
        let out = C.flat_out m1 r in
        let tr = time1 (fun () -> C.rm_add out m1) in
        let tp = time1 (fun () -> C.plan_out m1 (C.compile_rule r)) -. time1 (fun () -> C.compile_rule r) in
        tot := (tb, th, ta, tr) :: !tot;
        if not quiet then Printf.printf "%s: body %.1f  head %.1f  agg %.1f  rm_add %.1f us; plan_out %.1f us\n" t tb th ta tr tp)
      sp.C.sp_rules;
    List.fold_left (fun (a, b, c, d) (w, x, y, z) -> (a +. w, b +. x, c +. y, d +. z)) (0., 0., 0., 0.) !tot
  end
  else (0., 0., 0., 0.)

(* Re-runs an incremental tick's strata (run_strata_c), timing each
   re-evaluated stratum and its rules. *)
let breakdown_ps ?(top = max_int) name (pl : C.iplan) (ps : C.pstate) inputs =
  let sps = C.plans_of pl.C.ip_strata in
  let cp = { C.cp_ip = pl; C.cp_strata = sps; C.cp_rd = C.readers_of sps; C.cp_next = List.map C.cnplan_of pl.C.ip_next; C.cp_hset = C.rs_of (pl.C.ip_hs @ pl.C.ip_nh) } in
  med (name ^ " itick") (fun () -> C.itick pl fuel ps inputs);
  med (name ^ " citick (plans)") (fun () -> C.citick cp fuel ps inputs);
  Printf.printf "ceiling %s citick minor_words=%.0f\n" name (words (fun () -> C.citick cp fuel ps inputs));
  Printf.printf "%s  rm_add inputs %.1f us\n" name (time1 (fun () -> C.rm_add inputs ps.C.ps_map));
  let irs = C.fact_rels inputs in
  let dirty = ref (Option.map (fun ch -> C.rs_of (irs @ ch)) ps.C.ps_dirty) in
  let m = ref (C.rm_add inputs ps.C.ps_map) in
  let rows = ref [] in
  let sum = ref (0., 0., 0., 0., 0.) in
  List.iteri (fun i ((sp : C.splan), prs) ->
      if C.dirty_in !dirty sp.C.sp_reads then begin
        let m0 = C.rm_clear sp.C.sp_heads !m in
        let ts = time1 (fun () -> C.stratum_mp fuel sp prs m0) in
        rows := (ts, i, sp, m0) :: !rows;
        let m1 = match C.stratum_mp fuel sp prs m0 with Some m' -> m' | None -> failwith "fuel" in
        let ch = List.filter (fun r -> not (C.facts_eqb (C.rfacts !m r) (C.rfacts m1 r))) sp.C.sp_heads in
        dirty := Option.map (C.rs_add_all ch) !dirty;
        let b, h, a, r = stratum_pieces ~quiet:true "" sp m0 in
        let (s0, b0, h0, a0, r0) = !sum in
        sum := (s0 +. ts, b0 +. b, h0 +. h, a0 +. a, r0 +. r);
        m := m1
      end)
    cp.C.cp_strata;
  let (s0, b0, h0, a0, r0) = !sum in
  Printf.printf "%s  %d strata re-evaluated of %d: %.1f us (non-recursive rules: body %.1f, head exprs %.1f, group/canon %.1f, rm_add %.1f)\n"
    name (List.length !rows) (List.length pl.C.ip_strata) s0 b0 h0 a0 r0;
  let sorted = List.sort (fun (a, _, _, _) (b, _, _, _) -> compare b a) !rows in
  List.iteri (fun k (ts, i, (sp : C.splan), m0) ->
      if k < top then begin
        Printf.printf "%s  stratum %d%s: %.1f us\n" name i (if sp.C.sp_own then " (recursive)" else "") ts;
        if top < max_int then List.iter (fun r -> Printf.printf "      %s\n" (sr r)) sp.C.sp_rules;
        ignore (stratum_pieces (Printf.sprintf "%s  stratum %d" name i) sp m0)
      end)
    sorted;
  Printf.printf "%s  rm_index next-step relations %.1f us
" name (time1 (fun () -> C.rm_index pl.C.ip_nix !m));
  let m1 = C.rm_index pl.C.ip_nix !m in
  Printf.printf "%s  next_step %.1f us\n" name (time1 (fun () -> C.next_step m1 pl.C.ip_next m1));
  Printf.printf "%s  outputs %.1f us\n%!" name (time1 (fun () -> C.norm (List.concat_map (C.rfacts !m) pl.C.ip_outs)))

let breakdown (name, file, state, inputs) =
  let p = Elab.compile (read_file file) in
  let state = C.add_facts state [] in
  let pl = C.iplan_of p.Elab.prog in
  let ps = warm_pst pl state in
  Printf.printf "--- %s (%s)\n%!" name (if ps.C.ps_dirty = None then "cold" else "warm");
  Printf.printf "%s  pst_init (cold start) %.1f us\n" name (time1 (fun () -> C.pst_init state));
  breakdown_ps name pl ps inputs

(* Friendzi: two consecutive report ticks dumped by fzprof (FZ_DUMP); the
   first one makes the carried state the second one starts from. *)
let fz_breakdown file dump =
  if Sys.getenv_opt "FZ_NOPROVE" <> None then Elab.proving := false;
  let p = Elab.compile ~file (read_file file) in
  let pl = C.iplan_of p.Elab.prog in
  let ic = open_in_bin dump in
  let l : (C.db * C.db) list = Marshal.from_channel ic in
  close_in ic;
  match l with
  | [ (s0, in0); (s1, in1) ] ->
      let ps1 = match C.itick pl fuel (C.pst_init s0) in0 with
        | Some (((ps, _), _), _) when C.db_eqb (C.pst_db pl ps) s1 -> ps
        | _ -> failwith "dump: second state is not the first tick's" in
      (* CEIL_FZLOOP=SECS: cold citick in a loop, for perf *)
      (match Sys.getenv_opt "CEIL_FZLOOP" with
       | Some secs ->
           let cp = C.cplan_of p.Elab.prog in
           let cold = C.pst_init s1 in
           let stop = Unix.gettimeofday () +. float_of_string secs in
           while Unix.gettimeofday () < stop do ignore (Sys.opaque_identity (C.citick cp fuel cold in1)) done;
           exit 0
       | None -> ());
      Printf.printf "--- friendzi report tick: %d state facts, %d strata, %d rules\n%!" (List.length s1)
        (List.length pl.C.ip_strata) (List.length (List.concat p.Elab.prog.C.strata));
      let i1 = match C.ist_tick (C.ist_new fuel p.Elab.prog s0) in0 with Some (((i, _), _), _) -> i | None -> failwith "ist" in
      med "friendzi ist_tick (what the server runs: + input check, next state list)" (fun () -> C.ist_tick i1 in1);
      med "friendzi pst_db (the next state as a sorted list)" (fun () -> C.pst_db pl ps1);
      let cp = C.cplan_of p.Elab.prog in
      (match (C.itick pl fuel ps1 in1, C.citick cp fuel ps1 in1) with
       | Some (_, o1), Some (_, o2) when C.db_eqb o1 o2 -> ()
       | _ -> failwith "plans differ");
      med "friendzi citick (plans)" (fun () -> C.citick cp fuel ps1 in1);
      (* maintained strata: the previous final map from the first tick *)
      (match C.citick_ivm cp None fuel (C.pst_init s0) in0 with
       | Some ((((ps1', _), _), _), Some pm) ->
           med "friendzi citick_ivm (maintained strata)" (fun () -> C.citick_ivm cp (Some pm) fuel ps1' in1);
           (* per stratum, as run_strata_ivm runs them *)
           let irs = C.fact_rels in1 in
           (match ps1'.C.ps_dirty with
            | Some ch ->
                let d0 = C.rs_of (irs @ ch) in
                let m = ref (C.rm_add in1 ps1'.C.ps_map) and d = ref d0 in
                let rows = ref [] in
                List.iteri (fun k ((sp : C.splan), prs) ->
                    if C.dirty_in (Some !d) sp.C.sp_reads then begin
                      let t_ivm = time1 (fun () -> C.stratum_ivm fuel sp prs pm !d !m (C.dl1 pm !m)) in
                      let t_mp = time1 (fun () -> C.stratum_mp fuel sp prs (C.rm_clear sp.C.sp_heads !m)) in
                      rows := (t_ivm, t_mp, k, C.sp_ivm_p sp prs) :: !rows;
                      let m1 = Option.get (C.stratum_ivm fuel sp prs pm !d !m (C.dl1 pm !m)) in
                      let chh = List.filter (fun r -> not (C.facts_eqb (C.rfacts !m r) (C.rfacts m1 r))) sp.C.sp_heads in
                      d := C.rs_add_all chh !d; m := m1
                    end) cp.C.cp_strata;
                let rows = List.sort (fun (a, _, _, _) (b, _, _, _) -> compare b a) !rows in
                List.iteri (fun i (ti, tm, k, iv) -> if i < 12 then Printf.printf "  stratum %d (ivm=%b): maintained %.1f us, recomputed %.1f us\n" k iv ti tm) rows
            | None -> ())
       | _ -> Printf.printf "no previous map\n");
      med "friendzi-cold citick (plans)" (fun () -> C.citick cp fuel (C.pst_init s1) in1);
      med "friendzi-cold itick" (fun () -> C.itick pl fuel (C.pst_init s1) in1);
      breakdown_ps ~top:8 "friendzi" pl ps1 in1;
      Printf.printf "--- friendzi, same tick from a cold state\n%!";
      breakdown_ps ~top:8 "friendzi-cold" pl (C.pst_init s1) in1
  | _ -> failwith "dump"

(* ====================================================================== *)
(* Representation alone: the same generic, interpretive evaluation (rule   *)
(* bodies walked literal by literal, environments, expressions             *)
(* interpreted), over native data: machine integers, interned relation and *)
(* variable ids, facts as arrays, relations in arrays with hash indexes.   *)
(* ====================================================================== *)

module N = struct
  type v = U | B of bool | I of int | S of string | P of v * v | L of v list | Inl of v | Inr of v

  let rec of_c = function
    | C.VUnit -> U | C.VBool b -> B b | C.VInt z -> I (Zint.int_of_z z) | C.VStr s -> S s
    | C.VPair (a, b) -> P (of_c a, of_c b) | C.VInl a -> Inl (of_c a) | C.VInr a -> Inr (of_c a)
    | (C.VNil | C.VCons _) as l -> L (list l)
  and list = function C.VNil -> [] | C.VCons (h, t) -> of_c h :: list t | _ -> failwith "list"

  let rec to_c = function
    | U -> C.VUnit | B b -> C.VBool b | I i -> C.VInt (Zint.z_of_int i) | S s -> C.VStr s
    | P (a, b) -> C.VPair (to_c a, to_c b) | Inl a -> C.VInl (to_c a) | Inr a -> C.VInr (to_c a)
    | L l -> List.fold_right (fun h t -> C.VCons (to_c h, t)) l C.VNil
end

module R = struct
  open N
  type pat = PV of int | PW | PC of v
  type ex =
    | EV of int | EC of v | EUn of C.unop * ex | EBin of C.binop * ex * ex | EPair of ex * ex | EFst of ex | ESnd of ex
    | EInl of ex | EInr of ex | ECase of ex * int * ex * int * ex | EIf of ex * ex * ex | ELet of int * ex * ex
    | ENil | ECons of ex * ex | EFold of ex * ex * int * int * ex
  type lit = Pos of int * pat array | Neg of int * pat array | Bind of int * ex | Guard of ex | In of int * ex
  type rule = { head : int; args : ex list; agg : ex option; body : lit list }

  let vars : (string, int) Hashtbl.t = Hashtbl.create 64
  let var x = match Hashtbl.find_opt vars x with Some i -> i | None -> let i = Hashtbl.length vars in Hashtbl.add vars x i; i
  let rels : (string, int) Hashtbl.t = Hashtbl.create 64
  let names = ref [||]
  let rid x =
    match Hashtbl.find_opt rels x with
    | Some i -> i
    | None -> let i = Hashtbl.length rels in Hashtbl.add rels x i; names := Array.append !names [| x |]; i

  let rec ex = function
    | C.EVar x -> EV (var x) | C.EConst (v, _) -> EC (of_c v) | C.EUn (o, a) -> EUn (o, ex a)
    | C.EBin (o, a, b) -> EBin (o, ex a, ex b) | C.EPair (a, b) -> EPair (ex a, ex b) | C.EFst a -> EFst (ex a)
    | C.ESnd a -> ESnd (ex a) | C.EInl (_, a) -> EInl (ex a) | C.EInr (_, a) -> EInr (ex a)
    | C.ECase (a, x, l, y, r) -> ECase (ex a, var x, ex l, var y, ex r) | C.EIf (c, a, b) -> EIf (ex c, ex a, ex b)
    | C.ELet (x, a, b) -> ELet (var x, ex a, ex b) | C.ENil _ -> ENil | C.ECons (h, t) -> ECons (ex h, ex t)
    | C.EFold (l, i, x, a, b) -> EFold (ex l, ex i, var x, var a, ex b)
  let pat = function C.PVar x -> PV (var x) | C.PWild -> PW | C.PConst c -> PC (of_c c)
  let lit = function
    | C.LPos (r, ps) -> Pos (rid r, Array.of_list (List.map pat ps))
    | C.LNeg (r, ps) -> Neg (rid r, Array.of_list (List.map pat ps))
    | C.LBind (x, e) -> Bind (var x, ex e) | C.LGuard e -> Guard (ex e) | C.LIn (x, e) -> In (var x, ex e)
  let rule (r : C.rule) = { head = rid r.C.head; args = List.map ex r.C.head_args; agg = Option.map ex r.C.ragg; body = List.map lit r.C.body }

  exception Stuck
  let rec lookup x = function [] -> raise Stuck | (y, v) :: e -> if x = y then v else lookup x e
  let rec lookup_opt x = function [] -> None | (y, v) :: e -> if x = y then Some v else lookup_opt x e

  let unop o v =
    match o, v with
    | C.ONot, B b -> B (not b) | C.ONeg, I i -> I (- i) | C.OStrLen, S s -> I (String.length s)
    | C.OShow, I i -> S (string_of_int i) | C.OEscape, S s -> S (C.escape s) | C.OLower, S s -> S (C.lower s)
    | C.OUpper, S s -> S (C.upper s) | C.OParseInt, S s -> I (Zint.int_of_z (C.parse_int s))
    | C.OChars, S s -> L (List.init (String.length s) (fun i -> S (String.make 1 s.[i])))
    | C.OJoin, L l -> S (String.concat "" (List.map (function S s -> s | _ -> raise Stuck) l))
    | _ -> raise Stuck
  let binop o a b =
    match o, a, b with
    | C.OAdd, I x, I y -> I (x + y) | C.OSub, I x, I y -> I (x - y) | C.OMul, I x, I y -> I (x * y)
    | C.ODiv, I x, I y -> I (if y = 0 then 0 else Zint.int_of_z (Big_int_Z.div_big_int (Zint.z_of_int x) (Zint.z_of_int y)))
    | C.OMod, I x, I y -> I (if y = 0 then x else Zint.int_of_z (Big_int_Z.mod_big_int (Zint.z_of_int x) (Zint.z_of_int y)))
    | C.OLt, I x, I y -> B (x < y) | C.OLe, I x, I y -> B (x <= y) | C.OEq, x, y -> B (x = y)
    | C.OAnd, B x, B y -> B (x && y) | C.OOr, B x, B y -> B (x || y) | C.OConcat, S x, S y -> S (x ^ y)
    | C.OPrefix, S x, S y -> B (String.length x <= String.length y && String.sub y 0 (String.length x) = x)
    | _ -> raise Stuck

  let rec eval e = function
    | EV x -> lookup x e | EC v -> v | EUn (o, a) -> unop o (eval e a)
    | EBin (o, a, b) -> let va = eval e a in binop o va (eval e b)
    | EPair (a, b) -> let va = eval e a in P (va, eval e b)
    | EFst a -> (match eval e a with P (x, _) -> x | _ -> raise Stuck)
    | ESnd a -> (match eval e a with P (_, y) -> y | _ -> raise Stuck)
    | EInl a -> Inl (eval e a) | EInr a -> Inr (eval e a)
    | ECase (a, x, l, y, r) -> (match eval e a with Inl v -> eval ((x, v) :: e) l | Inr v -> eval ((y, v) :: e) r | _ -> raise Stuck)
    | EIf (c, a, b) -> (match eval e c with B true -> eval e a | B false -> eval e b | _ -> raise Stuck)
    | ELet (x, a, b) -> let va = eval e a in eval ((x, va) :: e) b
    | ENil -> L [] | ECons (h, t) -> (let vh = eval e h in match eval e t with L l -> L (vh :: l) | _ -> raise Stuck)
    | EFold (l, i, x, acc, b) ->
        (match eval e l with
         | L vl -> let vi = eval e i in List.fold_right (fun h va -> eval ((x, h) :: (acc, va) :: e) b) vl vi
         | _ -> raise Stuck)

  (* A database: per relation id, its facts, a membership table, and (built
     when needed) a first-column hash index. *)
  type store = { mutable facts : v array list; mem : (v array, unit) Hashtbl.t; mutable ix : (v, v array) Hashtbl.t option }
  type db = store array

  let new_store () = { facts = []; mem = Hashtbl.create 16; ix = None }
  let db_make () : db = Array.init (Hashtbl.length rels + 64) (fun _ -> new_store ())
  let add (d : db) r (f : v array) =
    let s = d.(r) in
    if Hashtbl.mem s.mem f then false
    else (Hashtbl.add s.mem f (); s.facts <- f :: s.facts; (match s.ix with Some ix -> Hashtbl.add ix f.(0) f | None -> ()); true)
  let index (d : db) r =
    let s = d.(r) in
    match s.ix with
    | Some ix -> ix
    | None -> let ix = Hashtbl.create (2 * List.length s.facts + 1) in
              List.iter (fun f -> Hashtbl.add ix f.(0) f) s.facts; s.ix <- Some ix; ix

  let bound e = function PV x -> lookup_opt x e | PC c -> Some c | PW -> None

  (* candidates of a literal: from [delta] for the delta relation, through
     the first-column index when the first argument is bound, else all *)
  let cands (d : db) delta e r (ps : pat array) =
    match delta with
    | Some (dr, dl) when dr = r -> dl
    | _ ->
        if Array.length ps > 0 then
          match bound e ps.(0) with Some k -> Hashtbl.find_all (index d r) k | None -> d.(r).facts
        else d.(r).facts

  let match_pats e (ps : pat array) (f : v array) =
    let rec go e i =
      if i = Array.length ps then Some e
      else match ps.(i) with
        | PW -> go e (i + 1)
        | PC c -> if c = f.(i) then go e (i + 1) else None
        | PV x -> (match lookup_opt x e with Some v -> if v = f.(i) then go e (i + 1) else None | None -> go ((x, f.(i)) :: e) (i + 1))
    in
    if Array.length f <> Array.length ps then None else go e 0

  let rec body (d : db) delta ls e =
    match ls with
    | [] -> [ e ]
    | Pos (r, ps) :: ls' -> List.concat_map (fun f -> match match_pats e ps f with Some e' -> body d delta ls' e' | None -> []) (cands d delta e r ps)
    | Neg (r, ps) :: ls' -> if List.exists (fun f -> match_pats e ps f <> None) (cands d None e r ps) then [] else body d delta ls' e
    | Bind (x, ex) :: ls' -> (match eval e ex with v -> body d delta ls' ((x, v) :: e) | exception Stuck -> [])
    | Guard ex :: ls' -> (match eval e ex with B true -> body d delta ls' e | _ -> [] | exception Stuck -> [])
    | In (x, ex) :: ls' -> (match eval e ex with L l -> List.concat_map (fun v -> body d delta ls' ((x, v) :: e)) l | _ -> [] | exception Stuck -> [])

  (* a rule's output facts *)
  let out (d : db) delta (r : rule) : v array list =
    let sols = body d delta r.body [] in
    match r.agg with
    | None -> List.filter_map (fun e -> try Some (Array.of_list (List.map (eval e) r.args)) with Stuck -> None) sols
    | Some a ->
        let ps = List.filter_map (fun e -> try let k = List.map (eval e) r.args in Some (k, eval e a) with Stuck -> None) sols in
        let ps = List.stable_sort (fun (k1, _) (k2, _) -> compare k1 k2) ps in
        let rec runs = function
          | [] -> []
          | (k, v) :: rest ->
              (match runs rest with
               | (k', vs) :: rr when k = k' -> (k, v :: vs) :: rr
               | rr -> (k, [ v ]) :: rr)
        in
        List.map (fun (k, vs) -> Array.of_list (k @ [ L (List.sort_uniq compare vs) ])) (runs ps)

  let own_count own (r : rule) = List.length (List.filter (function Pos (x, _) -> List.mem x own | _ -> false) r.body)
  let own_lit own (r : rule) = List.find_map (function Pos (x, _) when List.mem x own -> Some x | _ -> None) r.body

  (* one stratum: one round, or semi-naive rounds when it reads its own relations *)
  let stratum (d : db) (rs : rule list) =
    let own = List.map (fun r -> r.head) rs in
    let reads_own = List.exists (fun r -> own_count own r > 0) rs in
    let round delta_of =
      List.concat_map (fun r ->
          match delta_of r with
          | `Skip -> []
          | `Full -> List.filter_map (fun f -> if add d r.head f then Some (r.head, f) else None) (out d None r)
          | `Delta dl -> List.filter_map (fun f -> if add d r.head f then Some (r.head, f) else None) (out d (Some dl) r))
        rs
    in
    let first = round (fun _ -> `Full) in
    if reads_own then begin
      let delta = ref first in
      while !delta <> [] do
        let dl = !delta in
        delta := round (fun r ->
            match own_count own r with
            | 0 -> `Skip
            | 1 -> let x = Option.get (own_lit own r) in `Delta (x, List.filter_map (fun (y, f) -> if y = x then Some f else None) dl)
            | _ -> `Full)
      done
    end

  type prog = { strata : rule list list; outs : int list }

  let prog (p : C.prog) =
    { strata = List.map (List.map rule) p.C.strata;
      outs = List.filter_map (fun (d : C.reldecl) -> if d.C.rrole = C.Output then Some (rid d.C.rname) else None) p.C.decls }

  (* the state, carried in native form between ticks *)
  let load (facts : C.db) : db =
    List.iter (fun (r, _) -> ignore (rid r)) facts;
    let d = db_make () in
    List.iter (fun (r, vs) -> ignore (add d (rid r) (Array.of_list (List.map of_c vs)))) facts;
    d

  (* the strata write into a copy: the carried state stays as it was *)
  (* (inputs and derived facts never belong to a state relation: the state's
     stores are shared, read only, with their indexes carried over) *)
  let copy (d : db) : db = Array.map (fun s -> if s.facts = [] then new_store () else s) d

  (* one tick's outputs (the strata on state + inputs); the next state is
     not computed (on these inputs none of the timed programs changes it) *)
  let tick (p : prog) (state : db) (inputs : C.db) =
    let d = copy state in
    List.iter (fun (r, vs) -> ignore (add d (rid r) (Array.of_list (List.map of_c vs)))) inputs;
    List.iter (stratum d) p.strata;
    List.concat_map (fun r -> List.map (fun f -> (r, f)) d.(r).facts) p.outs

  let to_c_facts l = C.norm (List.map (fun (r, f) -> ((!names).(r), List.map to_c (Array.to_list f))) l)
end

(* ====================================================================== *)
(* Specialization alone: what a compiler would emit for these programs     *)
(* (fixed join order, patterns matched in place, no environments,          *)
(* expressions as direct code, grouping per rule), over the evaluator's    *)
(* own data: values with Zarith integers, facts as (name, value list), the *)
(* carried relation map and its first-key indexes, sorted fact lists and   *)
(* the core's norm/merge/fresh/canon for sets.                             *)
(* ====================================================================== *)

module S = struct
  let z = Zint.z_of_int
  let response rid body = (rel "response", [ rid; C.VInt (z 200); C.VStr "text/html"; C.VStr body ])
  let response_txt rid body = (rel "response", [ rid; C.VInt (z 200); C.VStr "text/plain"; C.VStr body ])

  (* app.ol *)
  let todo (ps : C.pstate) inputs =
    let m = C.rm_add inputs ps.C.ps_map in
    let reqs = C.rfacts m (rel "request") in
    (* items(rid, collect (id, row(id, t, d))) :- request(rid, "GET", "/"), todo(id, t, d). *)
    let items =
      List.filter_map (fun (_, vs) ->
          match vs with
          | [ rid; C.VStr "GET"; C.VStr "/" ] ->
              let pairs =
                List.map (fun (_, tv) ->
                    match tv with
                    | [ (C.VInt n as id); C.VStr t; C.VBool d ] ->
                        C.VPair (id, C.VStr ("<li id=\"t" ^ C.show_int n ^ "\" class=\"" ^ (if d then "done" else "open") ^ "\">" ^ C.escape t ^ "</li>"))
                    | _ -> assert false)
                  (C.rfacts m (rel "todo"))
              in
              if pairs = [] then None else Some (rid, C.canon pairs)
          | _ -> None)
        reqs
    in
    (* redirect(rid, "/") :- request(rid, "POST", _). *)
    let redirects = List.filter_map (fun (_, vs) -> match vs with [ rid; C.VStr "POST"; _ ] -> Some (rel "redirect", [ rid; C.VStr "/" ]) | _ -> None) reqs in
    (* response(rid, 200, "text/html", page(rows)) :- items(rid, rows).
       response(rid, 200, "text/html", page(nil)) :- request(rid, "GET", "/"), not items(rid, _). *)
    let page rows = "<ul>" ^ String.concat "" (List.map (function C.VPair (_, C.VStr r) -> r | _ -> assert false) rows) ^ "</ul>" in
    let r1 = List.map (fun (rid, rows) -> response rid (page rows)) items in
    let r2 = List.filter_map (fun (_, vs) ->
        match vs with
        | [ rid; C.VStr "GET"; C.VStr "/" ] when not (List.exists (fun (r, _) -> C.value_eqb r rid) items) -> Some (response rid (page []))
        | _ -> None) reqs in
    C.norm (r1 @ r2 @ redirects)

  (* reach.ol *)
  let reach (ps : C.pstate) inputs =
    let m = C.rm_index [ rel "edge" ] (C.rm_add inputs ps.C.ps_map) in
    let segs = C.rfacts m (rel "segment") in
    (* reach(rid, y) :- request(rid, "GET", _), segment(rid, 0, "reach"), segment(rid, 1, s), edge(x, y), s == show(x). *)
    let first =
      List.concat_map (fun (_, vs) ->
          match vs with
          | [ rid; C.VStr "GET"; _ ] ->
              List.concat_map (fun (_, sv) ->
                  match sv with
                  | [ r0; C.VInt k; C.VStr "reach" ] when C.value_eqb r0 rid && Big_int_Z.sign_big_int k = 0 ->
                      List.concat_map (fun (_, sv1) ->
                          match sv1 with
                          | [ r1; C.VInt k1; C.VStr s ] when C.value_eqb r1 rid && Big_int_Z.eq_big_int k1 Big_int_Z.unit_big_int ->
                              List.filter_map (fun (_, ev) ->
                                  match ev with
                                  | [ C.VInt x; y ] when String.equal s (C.show_int x) -> Some (rel "reach", [ rid; y ])
                                  | _ -> None)
                                (C.rfacts m (rel "edge"))
                          | _ -> [])
                        segs
                  | _ -> [])
                segs
          | _ -> [])
        (C.rfacts m (rel "request"))
    in
    (* reach(rid, z) :- reach(rid, y), edge(y, z).  semi-naive, over sorted lists *)
    let all = ref (C.norm first) and delta = ref (C.norm first) in
    while !delta <> [] do
      let out =
        List.concat_map (fun (_, vs) ->
            match vs with
            | [ rid; y ] -> List.map (fun (_, ev) -> (rel "reach", [ rid; List.nth ev 1 ])) (C.rm_first m (C.VPair (C.VStr (rel "edge"), y)))
            | _ -> [])
          !delta
      in
      let out = C.norm out in
      delta := C.fresh out !all;
      all := fst (C.merge0 out !all)
    done;
    (* found(rid, collect n) :- reach(rid, n).  (sorted: runs by rid) *)
    let rec groups = function
      | [] -> []
      | (_, [ rid; n ]) :: rest ->
          (match groups rest with
           | (rid', ns) :: gs when C.value_eqb rid rid' -> (rid, n :: ns) :: gs
           | gs -> (rid, [ n ]) :: gs)
      | _ -> assert false
    in
    let found = List.map (fun (rid, ns) -> (rid, C.canon ns)) (groups !all) in
    (* response(rid, 200, "text/plain", "reachable=" ++ show(count) ++ " sum=" ++ show(sum)) :- found(rid, ns). *)
    C.norm (List.map (fun (rid, ns) ->
        let count = List.fold_right (fun _ k -> Big_int_Z.add_big_int k Big_int_Z.unit_big_int) ns Big_int_Z.zero_big_int in
        let sum = List.fold_right (fun n s -> match n with C.VInt n -> Big_int_Z.add_big_int s n | _ -> assert false) ns Big_int_Z.zero_big_int in
        response_txt rid ("reachable=" ^ C.show_int count ^ " sum=" ^ C.show_int sum)) found)

  (* report.ol *)
  let report (ps : C.pstate) inputs =
    let m = C.rm_index [ rel "customer" ] (C.rm_add inputs ps.C.ps_map) in
    let reqs = List.filter_map (fun (_, vs) -> match vs with [ rid; C.VStr "GET"; C.VStr "/report" ] -> Some rid | _ -> None) (C.rfacts m (rel "request")) in
    (* spent(c, collect (o, a)) :- request(_, "GET", "/report"), order(o, c, a).
       grouped by sorting on the key (an integer) *)
    let pairs =
      if reqs = [] then []
      else List.map (fun (_, vs) -> match vs with [ o; (C.VInt c); a ] -> (c, C.VPair (o, a)) | _ -> assert false) (C.rfacts m (rel "order")) in
    let pairs = List.stable_sort (fun (c1, _) (c2, _) -> Big_int_Z.compare_big_int c1 c2) pairs in
    let rec runs = function
      | [] -> []
      | (c, v) :: rest ->
          (match runs rest with (c', vs) :: rr when Big_int_Z.eq_big_int c c' -> (c, v :: vs) :: rr | rr -> (c, [ v ]) :: rr)
    in
    let spent = List.map (fun (c, vs) -> (c, C.canon vs)) (runs pairs) in
    (* line(c, name ++ " " ++ show(fold xs from 0 with (x, t) => t + x.1) ++ "\n") :- spent(c, xs), customer(c, name). *)
    let lines =
      List.concat_map (fun (c, xs) ->
          let tot = List.fold_right (fun x t -> match x with C.VPair (_, C.VInt a) -> Big_int_Z.add_big_int t a | _ -> assert false) xs Big_int_Z.zero_big_int in
          let txt = " " ^ C.show_int tot ^ "\n" in
          List.map (fun (_, cv) -> match cv with [ _; C.VStr name ] -> C.VPair (C.VInt c, C.VStr (name ^ txt)) | _ -> assert false)
            (C.rm_first m (C.VPair (C.VStr (rel "customer"), C.VInt c))))
        spent
    in
    (* lines(rid, collect (c, t)) :- request(rid, "GET", "/report"), line(c, t).
       response(rid, 200, "text/plain", join(...)) :- lines(rid, ls). *)
    let ls = C.canon lines in
    let body = String.concat "" (List.map (function C.VPair (_, C.VStr t) -> t | _ -> assert false) ls) in
    C.norm (if ls = [] then [] else List.map (fun rid -> response_txt rid body) reqs)
end

(* ====================================================================== *)
(* Both: the same specialized code over native data (machine integers,     *)
(* typed tuples, hash indexes carried with the state, strings built in one *)
(* allocation). Only the final outputs are turned back into core facts.    *)
(* ====================================================================== *)

module B = struct
  module IH = Hashtbl.Make (struct type t = int let equal (a : int) b = a = b let hash (x : int) = x land max_int end)
  let z = Zint.z_of_int
  let ints = function C.VInt n -> Zint.int_of_z n | _ -> assert false
  let response ?(ct = "text/html") rid body = (rel "response", [ C.VInt (z rid); C.VInt (z 200); C.VStr ct; C.VStr body ])
  let requests inputs =
    List.filter_map (fun (r, vs) -> match vs with [ C.VInt rid; C.VStr m; C.VStr p ] when r = "request" -> Some (Zint.int_of_z rid, m, p) | _ -> None) inputs

  (* app.ol; the state: todos sorted by (id, title, done) *)
  let todo_state (st : C.db) =
    Array.of_list (List.filter_map (fun (r, vs) -> match vs with [ id; C.VStr t; C.VBool d ] when r = "todo" -> Some (ints id, t, d) | _ -> None) st)

  (* comparisons specialized to the column types, as a compiler would emit them *)
  let cmp_is (a, s) (b, t) = if a < b then -1 else if a > b then 1 else String.compare s t
  let cmp_ii (a, x) (b, y) = if a < b then -1 else if a > b then 1 else Int.compare x y
  let rec strictly_sorted a i = i + 1 >= Array.length a || (cmp_is a.(i) a.(i + 1) < 0 && strictly_sorted a (i + 1))

  let todo (st : (int * string * bool) array) inputs =
    let reqs = requests inputs in
    let items =
      List.filter_map (fun (rid, m, p) ->
          if m = "GET" && p = "/" && Array.length st > 0 then begin
            let rows = Array.map (fun (id, t, d) ->
                (id, String.concat "" [ "<li id=\"t"; string_of_int id; (if d then "\" class=\"done\">" else "\" class=\"open\">"); C.escape t; "</li>" ])) st in
            let rows = if strictly_sorted rows 0 then rows else Array.of_list (List.sort_uniq cmp_is (Array.to_list rows)) in
            Some (rid, rows)
          end
          else None)
        reqs
    in
    let page rows = String.concat "" ("<ul>" :: List.rev ("</ul>" :: List.rev_map snd (Array.to_list rows))) in
    let r1 = List.map (fun (rid, rows) -> response rid (page rows)) items in
    let r2 = List.filter_map (fun (rid, m, p) -> if m = "GET" && p = "/" && not (List.mem_assoc rid items) then Some (response rid "<ul></ul>") else None) reqs in
    let r3 = List.filter_map (fun (rid, m, _) -> if m = "POST" then Some (rel "redirect", [ C.VInt (z rid); C.VStr "/" ]) else None) reqs in
    C.norm (r1 @ r2 @ r3)

  (* Beyond what a rule-by-rule compiler does: items fused into the response
     (its rows never built as values), the page written into one buffer.
     Only right because nothing else reads items. *)
  let escape_into b s =
    String.iter (fun c -> match c with
        | '<' -> Buffer.add_string b "&lt;" | '>' -> Buffer.add_string b "&gt;" | '&' -> Buffer.add_string b "&amp;"
        | '"' -> Buffer.add_string b "&quot;" | '\'' -> Buffer.add_string b "&#39;" | c -> Buffer.add_char b c) s

  let rec ids_increasing (a : (int * string * bool) array) i =
    i + 1 >= Array.length a || (let (x, _, _) = a.(i) and (y, _, _) = a.(i + 1) in x < y && ids_increasing a (i + 1))

  let todo_fused (st : (int * string * bool) array) inputs =
    if not (ids_increasing st 0) then todo st inputs
    else
      C.norm (List.filter_map (fun (rid, m, p) ->
          if m = "GET" && p = "/" then begin
            let b = Buffer.create (80 * Array.length st + 16) in
            Buffer.add_string b "<ul>";
            Array.iter (fun (id, t, d) ->
                Buffer.add_string b "<li id=\"t"; Buffer.add_string b (string_of_int id);
                Buffer.add_string b (if d then "\" class=\"done\">" else "\" class=\"open\">");
                escape_into b t; Buffer.add_string b "</li>") st;
            Buffer.add_string b "</ul>";
            Some (response rid (Buffer.contents b))
          end
          else if m = "POST" then Some (rel "redirect", [ C.VInt (z rid); C.VStr "/" ])
          else None) (requests inputs))

  (* reach.ol; the state: the edges, and an adjacency index carried with it *)
  type rstate = { edges : (int * int) array; adj : int IH.t }

  let reach_state (st : C.db) =
    let edges = Array.of_list (List.filter_map (fun (r, vs) -> match vs with [ x; y ] when r = "edge" -> Some (ints x, ints y) | _ -> None) st) in
    let adj = IH.create 512 in
    Array.iter (fun (x, y) -> IH.add adj x y) edges;
    { edges; adj }

  let reach (st : rstate) inputs =
    let segs = List.filter_map (fun (r, vs) -> match vs with [ C.VInt rid; C.VInt k; C.VStr s ] when r = "segment" -> Some (Zint.int_of_z rid, Zint.int_of_z k, s) | _ -> None) inputs in
    let outs =
      List.filter_map (fun (rid, m, _) ->
          if m <> "GET" || not (List.exists (fun (r, k, s) -> r = rid && k = 0 && s = "reach") segs) then None
          else begin
            let seen = IH.create 256 in
            let delta = ref [] in
            List.iter (fun (r, k, s) ->
                if r = rid && k = 1 then
                  Array.iter (fun (x, y) -> if string_of_int x = s && not (IH.mem seen y) then (IH.add seen y (); delta := y :: !delta)) st.edges)
              segs;
            while !delta <> [] do
              let d = !delta in
              delta := [];
              List.iter (fun y -> List.iter (fun z -> if not (IH.mem seen z) then (IH.add seen z (); delta := z :: !delta)) (IH.find_all st.adj y)) d
            done;
            if IH.length seen = 0 then None
            else begin
              let ns = List.sort_uniq Int.compare (IH.fold (fun k () acc -> k :: acc) seen []) in
              let sum = List.fold_left ( + ) 0 ns in
              Some (response ~ct:"text/plain" rid (String.concat "" [ "reachable="; string_of_int (List.length ns); " sum="; string_of_int sum ]))
            end
          end)
        (requests inputs)
    in
    C.norm outs

  (* report.ol; the state: orders, and customers indexed by id *)
  type pstate = { orders : (int * int * int) array; cust : string IH.t }

  let report_state (st : C.db) =
    let cust = IH.create 512 in
    List.iter (fun (r, vs) -> match vs with [ c; C.VStr n ] when r = "customer" -> IH.add cust (ints c) n | _ -> ()) st;
    { orders = Array.of_list (List.filter_map (fun (r, vs) -> match vs with [ o; c; a ] when r = "order" -> Some (ints o, ints c, ints a) | _ -> None) st); cust }

  let report (st : pstate) inputs =
    let reqs = List.filter_map (fun (rid, m, p) -> if m = "GET" && p = "/report" then Some rid else None) (requests inputs) in
    if reqs = [] then []
    else begin
      (* spent: grouped in a hash table, each group made canonical *)
      let g : (int * int) list IH.t = IH.create 512 in
      Array.iter (fun (o, c, a) -> IH.replace g c ((o, a) :: (try IH.find g c with Not_found -> []))) st.orders;
      let lines =
        IH.fold (fun c xs acc ->
            let xs = List.sort_uniq cmp_ii xs in
            let tot = List.fold_left (fun t (_, a) -> t + a) 0 xs in
            let txt = " " ^ string_of_int tot ^ "\n" in
            List.fold_left (fun acc name -> (c, name ^ txt) :: acc) acc (IH.find_all st.cust c))
          g []
      in
      let ls = List.sort_uniq cmp_is lines in
      if ls = [] then []
      else
        let body = String.concat "" (List.map snd ls) in
        C.norm (List.map (fun rid -> response ~ct:"text/plain" rid body) reqs)
    end
end

(* ---------- what expression rewriting could gain (todo's row) ---------- *)

(* [let x = y in b] with [y] a variable: [b] with [x] renamed to [y] (the
   elaborator's names are fresh, so no capture here) *)
let rec subst x y (e : C.expr) : C.expr =
  let s = subst x y in
  match e with
  | C.EVar z -> if z = x then C.EVar y else e
  | C.EConst _ | C.ENil _ -> e
  | C.EUn (o, a) -> C.EUn (o, s a) | C.EBin (o, a, b) -> C.EBin (o, s a, s b) | C.EPair (a, b) -> C.EPair (s a, s b)
  | C.EFst a -> C.EFst (s a) | C.ESnd a -> C.ESnd (s a) | C.EInl (t, a) -> C.EInl (t, s a) | C.EInr (t, a) -> C.EInr (t, s a)
  | C.ECase (a, u, l, v, r) -> C.ECase (s a, u, (if u = x then l else s l), v, (if v = x then r else s r))
  | C.EIf (c, a, b) -> C.EIf (s c, s a, s b)
  | C.ELet (z, a, b) -> C.ELet (z, s a, if z = x then b else s b)
  | C.ECons (h, t) -> C.ECons (s h, s t)
  | C.EFold (l, i, u, v, b) -> C.EFold (s l, s i, u, v, if u = x || v = x then b else s b)

let rec unalias (e : C.expr) : C.expr =
  match e with
  | C.ELet (x, C.EVar y, b) -> unalias (subst x y b)
  | C.EUn (o, a) -> C.EUn (o, unalias a) | C.EBin (o, a, b) -> C.EBin (o, unalias a, unalias b)
  | C.EPair (a, b) -> C.EPair (unalias a, unalias b) | C.EIf (c, a, b) -> C.EIf (unalias c, unalias a, unalias b)
  | C.ELet (x, a, b) -> C.ELet (x, unalias a, unalias b)
  | _ -> e

let rec concat_parts (e : C.expr) : C.expr list =
  match e with C.EBin (C.OConcat, a, b) -> concat_parts a @ concat_parts b | _ -> [ e ]

(* report's grouping (1500 pairs, 300 groups), piece by piece *)
let agg dir =
  let p = Elab.compile (read_file (dir ^ "/suite/report.ol")) in
  let pl = C.iplan_of p.Elab.prog in
  let ps = C.pst_init (C.add_facts (report_state 300 1500) []) in
  let m = C.rm_add (get "/report") ps.C.ps_map in
  let r = List.hd (List.hd p.Elab.prog.C.strata) in
  ignore pl;
  let e = Option.get r.C.ragg in
  let sl = C.eval_body_ix (C.ix_rels [] r.C.body) (C.body_rels r.C.body) { C.ix_map = m; C.ix_srels = [] } [] r.C.body [] in
  let prs = C.pairs_of sl r e in
  let sorted = C.ksort prs in
  let rs = C.runs sorted in
  med "report agg: apply_agg_ps (all)" (fun () -> C.apply_agg_ps r.C.head prs);
  med "report agg: ksort" (fun () -> C.ksort prs);
  med "report agg: runs" (fun () -> C.runs sorted);
  med "report agg: canon per group" (fun () -> List.map (fun (k, vs) -> C.list_to_value (C.canon vs) :: k) rs);
  med "report agg: OCaml stable_sort on vals_cmp" (fun () -> List.stable_sort (fun (a, _) (b, _) -> match C.vals_cmp a b with C.Lt -> -1 | C.Eq -> 0 | C.Gt -> 1) prs);
  med "report agg: OCaml stable_sort, one-int keys compared directly" (fun () -> List.stable_sort (fun (a, _) (b, _) ->
      match a, b with [ C.VInt x ], [ C.VInt y ] -> Z.compare x y | _ -> 0) prs);
  Printf.printf "report agg: %d pairs, %d groups, comparisons by KeySort: %d\n" (List.length prs) (List.length rs)
    (let n = ref 0 in ignore (List.stable_sort (fun (a, _) (b, _) -> incr n; match C.vals_cmp a b with C.Lt -> -1 | C.Eq -> 0 | C.Gt -> 1) prs); !n)

let exprs dir =
  let p = Elab.compile (read_file (dir ^ "/app.ol")) in
  let pl = C.iplan_of p.Elab.prog in
  let ps = warm_pst pl (C.add_facts (todos 1000) []) in
  let m = C.rm_add (get "/") ps.C.ps_map in
  let r = List.hd (List.hd p.Elab.prog.C.strata) in
  let agg = Option.get r.C.ragg in
  let envs = C.eval_body_ix (C.ix_rels [] r.C.body) (C.body_rels r.C.body) { C.ix_map = m; C.ix_srels = [] } [] r.C.body [] in
  let plan, cx = C.cbody (C.ix_rels [] r.C.body) [] r.C.body in
  let slots = C.exec m plan [] in
  let c0 = C.cexp cx agg in
  let c1 = C.cexp cx (unalias agg) in
  (* the pair's second component, a chain of ++, built in one concatenation *)
  let parts = match unalias agg with C.EPair (k, v) -> (C.cexp cx k, List.map (C.cexp cx) (concat_parts v)) | _ -> failwith "agg" in
  let c2 sv =
    let k, ps = parts in
    match C.ceval sv k with
    | Some kv -> Some (C.VPair (kv, C.VStr (String.concat "" (List.map (fun e -> match C.ceval sv e with Some (C.VStr s) -> s | _ -> raise Exit) ps))))
    | None -> None
  in
  let a = List.map (fun e -> C.eval e agg) envs in
  assert (List.map (fun sv -> C.ceval sv c0) slots = a);
  assert (List.map (fun sv -> C.ceval sv c1) slots = a);
  assert (List.map c2 slots = a);
  Printf.printf "todo row: %s
  unaliased: %s
" (se agg) (se (unalias agg));
  med "todo-get-1000 row exprs: eval over environments (evaluator)" (fun () -> List.map (fun e -> C.eval e agg) envs);
  med "todo-get-1000 row exprs: ceval over slots (Plan.v)" (fun () -> List.map (fun sv -> C.ceval sv c0) slots);
  med "todo-get-1000 row exprs: + alias lets removed" (fun () -> List.map (fun sv -> C.ceval sv c1) slots);
  med "todo-get-1000 row exprs: + ++ chain in one concat" (fun () -> List.map c2 slots);
  let ids = List.init 1000 (fun i -> Zint.z_of_int (i + 1)) and titles = List.init 1000 (fun i -> Benchlib.title (i + 1)) in
  med "1000 x show_int (Zarith, proved)" (fun () -> List.map C.show_int ids);
  med "1000 x string_of_int" (fun () -> List.map (fun z -> string_of_int (Zint.int_of_z z)) ids);
  med "1000 x escape (as extracted)" (fun () -> List.map C.escape titles);
  med "1000 x escape (one Bytes pass)" (fun () -> List.map (fun t ->
      let n = ref 0 in
      String.iter (fun c -> n := !n + (match c with '<' | '>' -> 4 | '&' -> 5 | '"' -> 6 | '\'' -> 5 | _ -> 1)) t;
      if !n = String.length t then t else begin
        let b = Bytes.create !n in
        let j = ref 0 in
        let put s = Bytes.blit_string s 0 b !j (String.length s); j := !j + String.length s in
        String.iter (fun c -> match c with
            | '<' -> put "&lt;" | '>' -> put "&gt;" | '&' -> put "&amp;" | '"' -> put "&quot;" | '\'' -> put "&#39;"
            | c -> Bytes.unsafe_set b !j c; incr j) t;
        Bytes.unsafe_to_string b end) titles);
  med "todo-get-1000 row exprs: native (B's row)" (fun () ->
      List.map (fun (_, vs) -> match vs with
          | [ C.VInt n; C.VStr t; C.VBool d ] ->
              String.concat "" [ "<li id=\"t"; string_of_int (Zint.int_of_z n); (if d then "\" class=\"done\">" else "\" class=\"open\">"); C.escape t; "</li>" ]
          | _ -> "") (C.rfacts m (rel "todo")))

(* ---------- the ceiling table ---------- *)

let ceiling dir =
  List.iter (fun (name, file, state0, inputs) ->
      let p = Elab.compile (read_file file) in
      let state = C.add_facts state0 [] in
      let pl = C.iplan_of p.Elab.prog in
      let ps = warm_pst pl state in
      let base = match C.itick pl fuel ps inputs with Some (_, outs) -> outs | None -> failwith "fuel" in
      let rp = R.prog p.Elab.prog in
      let rst = R.load state in
      let check what outs = if not (C.db_eqb outs base) then (Printf.printf "MISMATCH %s %s\n%!" name what; exit 2) in
      check "R" (R.to_c_facts (R.tick rp rst inputs));
      let cp = C.cplan_of p.Elab.prog in
      check "P" (match C.citick cp fuel ps inputs with Some (_, outs) -> outs | None -> []);
      let s_f, b_f =
        match name with
        | "todo-get-1000" -> let bs = B.todo_state state in ((fun () -> S.todo ps inputs), fun () -> B.todo bs inputs)
        | "reach-200" -> let bs = B.reach_state state in ((fun () -> S.reach ps inputs), fun () -> B.reach bs inputs)
        | _ -> let bs = B.report_state state in ((fun () -> S.report ps inputs), fun () -> B.report bs inputs)
      in
      check "S" (s_f ());
      check "B" (b_f ());
      let fused = if name = "todo-get-1000" then (let bs = B.todo_state state in Some (fun () -> B.todo_fused bs inputs)) else None in
      Option.iter (fun f -> check "B fused" (f ())) fused;
      Printf.printf "--- %s: outputs of all variants equal the evaluator's (%d facts)\n%!" name (List.length base);
      (* CEIL_LOOP=NAME:VARIANT:SECS runs one variant in a loop, for perf *)
      (match Option.map (String.split_on_char ':') (Sys.getenv_opt "CEIL_LOOP") with
       | Some [ n; v; secs ] when n = name ->
           let f = match v with
             | "itick" -> (fun () -> ignore (Sys.opaque_identity (C.itick pl fuel ps inputs)))
             | "R" -> (fun () -> ignore (Sys.opaque_identity (R.tick rp rst inputs)))
             | "P" -> (fun () -> ignore (Sys.opaque_identity (C.citick cp fuel ps inputs)))
             | "S" -> (fun () -> ignore (Sys.opaque_identity (s_f ())))
             | _ -> (fun () -> ignore (Sys.opaque_identity (b_f ()))) in
           let stop = Unix.gettimeofday () +. float_of_string secs in
           while Unix.gettimeofday () < stop do for _ = 1 to 20 do f () done done
       | _ -> ());
      med (name ^ " evaluator (itick)") (fun () -> C.itick pl fuel ps inputs);
      med (name ^ " evaluator with plans (P, proved: Plan.citick)") (fun () -> C.citick cp fuel ps inputs);
      med (name ^ " representation alone (R)") (fun () -> R.tick rp rst inputs);
      med (name ^ " specialization alone (S)") s_f;
      med (name ^ " both (B)") b_f;
      Option.iter (fun f -> med (name ^ " both, items fused into the page (B+)") f) fused)
    (workloads dir)

(* A Friendzi trace (fzprof FZ_TRACE): each event ticked in order, with the
   carried previous map (maintained strata) and without (recomputation);
   median time per event kind. Checks both give the same outputs. *)
let fz_trace file trace =
  if Sys.getenv_opt "FZ_NOPROVE" <> None then Elab.proving := false;
  let p = Elab.compile ~file (read_file file) in
  let cp = C.cplan_of p.Elab.prog in
  let ic = open_in_bin trace in
  let l : (string * C.db * C.db) list = Marshal.from_channel ic in
  close_in ic;
  let times : (string, float list * float list) Hashtbl.t = Hashtbl.create 8 in
  let per : (int, float * float * int) Hashtbl.t = Hashtbl.create 8 in
  let recs : (int, float * float * int) Hashtbl.t = Hashtbl.create 8 in
  let strata_ix = ref 0. and strata_mp = ref 0. in
  let ps = ref None and pm = ref None in
  List.iter (fun (kind, s, inputs) ->
      let ps0 = match !ps with Some ps -> ps | None -> C.pst_init s in
      let po = match !ps with Some _ -> !pm | None -> None in
      let ti = time1 (fun () -> C.citick_ivm cp po fuel ps0 inputs) in
      let tc = time1 (fun () -> C.citick cp fuel ps0 inputs) in
      let a, b = try Hashtbl.find times kind with Not_found -> ([], []) in
      Hashtbl.replace times kind (ti :: a, tc :: b);
      (* per stratum *)
      (match (po, ps0.C.ps_dirty) with
       | Some pmap, Some ch ->
           let d = ref (C.rs_of (C.fact_rels inputs @ ch)) and m = ref (C.rm_add inputs ps0.C.ps_map) in
           List.iteri (fun k ((sp : C.splan), prs) ->
               if C.dirty_in (Some !d) sp.C.sp_reads then begin
                 let t_i = time1 (fun () -> C.stratum_ivm fuel sp prs pmap !d !m (C.dl1 pmap !m)) in
                 let t_m = time1 (fun () -> C.stratum_mp fuel sp prs (C.rm_clear sp.C.sp_heads !m)) in
                 strata_ix := !strata_ix +. time1 (fun () -> C.rm_index sp.C.sp_ix (C.rm_clear sp.C.sp_heads !m));
                 strata_mp := !strata_mp +. t_m;
                 if sp.C.sp_own then begin
                   let t_o = time1 (fun () -> C.stratum_m fuel sp (C.rm_clear sp.C.sp_heads !m)) in
                   let (a, b, n) = try Hashtbl.find recs k with Not_found -> (0., 0., 0) in
                   Hashtbl.replace recs k (a +. t_m, b +. t_o, n + 1)
                 end;
                 let (a, b, n) = try Hashtbl.find per k with Not_found -> (0., 0., 0) in
                 Hashtbl.replace per k (a +. t_i, b +. t_m, n + 1);
                 let m1 = Option.get (C.stratum_ivm fuel sp prs pmap !d !m (C.dl1 pmap !m)) in
                 let chh = List.filter (fun r -> not (C.facts_eqb (C.rfacts !m r) (C.rfacts m1 r))) sp.C.sp_heads in
                 d := C.rs_add_all chh !d; m := m1
               end) cp.C.cp_strata
       | _ -> ());
      match (C.citick_ivm cp po fuel ps0 inputs, C.citick cp fuel ps0 inputs) with
      | Some ((((ps', _), _), o1), p'), Some (_, o2) ->
          if not (C.db_eqb o1 o2) then failwith "outputs differ";
          ps := Some ps'; pm := p'
      | _ -> failwith "tick failed")
    l;
  let med l = let a = Array.of_list l in Array.sort compare a; a.(Array.length a / 2) in
  let tot l = List.fold_left ( +. ) 0. l in
  Hashtbl.iter (fun k (a, b) ->
      Printf.printf "trace %-10s n=%3d  maintained: median %.1f us total %.0f us | recomputed: median %.1f us total %.0f us\n"
        k (List.length a) (med a) (tot a) (med b) (tot b)) times;
  Hashtbl.iter (fun k (a, b, n) ->
      Printf.printf "  recursive stratum %3d runs %3d: saturate_x %.0f us, saturate %.0f us\n" k n a b) recs;
  Printf.printf "dirty strata: stratum_mp %.0f us, of which rm_index of sp_ix about %.0f us\n" !strata_mp !strata_ix;
  let rows = Hashtbl.fold (fun k (a, b, n) acc -> (a -. b, k, a, b, n) :: acc) per [] in
  let rows = List.sort (fun (x, _, _, _, _) (y, _, _, _, _) -> compare (abs_float y) (abs_float x)) rows in
  List.iteri (fun i (_, k, a, b, n) ->
      if i < 15 then
        Printf.printf "  stratum %3d (ivm=%b) runs %3d: maintained %.0f us, recomputed %.0f us\n" k
          (let (sp, prs) = List.nth cp.C.cp_strata k in C.sp_ivm_p sp prs) n a b) rows

(* The next step over a Friendzi trace: rel_delta's cost per relation, its
   mode, sizes, and how often its keep rules' relations changed since the
   previous tick's next step. *)
let fz_next file trace =
  if Sys.getenv_opt "FZ_NOPROVE" <> None then Elab.proving := false;
  let p = Elab.compile ~file (read_file file) in
  let cp = C.cplan_of p.Elab.prog in
  let ip = cp.C.cp_ip in
  let ic = open_in_bin trace in
  let l : (string * C.db * C.db) list = Marshal.from_channel ic in
  close_in ic;
  let stats : (string, float ref * int ref * int ref * int ref * int ref * int ref) Hashtbl.t = Hashtbl.create 8 in
  let ps = ref None and prev = ref None in
  let tot_next = ref 0. and tot_q = ref 0. and pmf = ref None and tot_ix = ref 0. in
  List.iter (fun (_kind, s, inputs) ->
      let ps0 = match !ps with Some ps -> ps | None -> C.pst_init s in
      let dirty = Option.map (fun ch -> C.rs_of (C.fact_rels inputs @ ch)) ps0.C.ps_dirty in
      let mf = Option.get (C.run_strata_c fuel ip.C.ip_strata dirty (C.rm_add inputs ps0.C.ps_map)) in
      let m1 = C.rm_index ip.C.ip_nix mf in
      tot_ix := !tot_ix +. time1 (fun () -> C.rm_index ip.C.ip_nix mf);
      tot_next := !tot_next +. time1 (fun () -> C.next_step m1 ip.C.ip_next m1);
      let q = C.nskip !pmf ps0 mf in
      tot_q := !tot_q +. time1 (fun () -> C.next_step_qc q m1 cp.C.cp_next m1);
      if C.next_step_qc q m1 cp.C.cp_next m1 <> C.next_step m1 ip.C.ip_next m1 then failwith "next_step_q differs";
      pmf := Some mf;
      List.iter (fun (np : C.nplan) ->
          let t = time1 (fun () -> C.rel_delta m1 np) in
          let (_, rm) = C.rel_delta m1 np in
          let brels = List.concat_map (fun (_, b) -> C.body_rels b) np.C.np_keeps in
          let changed = match !prev with
            | None -> true
            | Some pm -> List.exists (fun r -> not (C.facts_eqb (C.rfacts pm r) (C.rfacts m1 r))) (np.C.np_rel :: brels) in
          let (ti, n, sz, rmn, ch, _) =
            try Hashtbl.find stats np.C.np_rel
            with Not_found -> let e = (ref 0., ref 0, ref 0, ref 0, ref 0, ref 0) in Hashtbl.replace stats np.C.np_rel e; e in
          ti := !ti +. t; incr n; sz := !sz + List.length (C.rfacts m1 np.C.np_rel);
          rmn := !rmn + List.length rm; if changed then incr ch)
        ip.C.ip_next;
      prev := Some m1;
      match C.citick cp fuel ps0 inputs with
      | Some (((((ps', _), _), _))) -> ps := Some ps'
      | None -> failwith "tick failed")
    l;
  Printf.printf "next_step total %.0f us, next_step_q %.0f us, next-step index %.0f us, over %d ticks\n" !tot_next !tot_q !tot_ix (List.length l);
  let rows = Hashtbl.fold (fun k v acc -> (k, v) :: acc) stats [] in
  let rows = List.sort (fun (_, (a, _, _, _, _, _)) (_, (b, _, _, _, _, _)) -> compare !b !a) rows in
  List.iteri (fun i (k, (ti, n, sz, rmn, ch, _)) ->
      if i < 25 then begin
        let np = List.find (fun (np : C.nplan) -> np.C.np_rel = k) ip.C.ip_next in
        let mode = match np.C.np_mode with C.KAll -> "all" | C.KAnti _ -> "anti" | C.KScan -> "scan" in
        Printf.printf "  %-28s %-4s keeps %d gens %d: %.0f us, avg size %d, removed %d, keep rels changed %d/%d\n"
          k mode (List.length np.C.np_keeps) (List.length np.C.np_gens) !ti (!sz / max 1 !n) !rmn !ch !n
      end) rows

(* Experiment (untrusted): strata that keep a head's old map entry, index
   included, when re-evaluation leaves its facts unchanged; then the next
   step's indexing. Timed against run_strata_cp on the Friendzi trace. *)
let fz_keep file trace =
  if Sys.getenv_opt "FZ_NOPROVE" <> None then Elab.proving := false;
  let p = Elab.compile ~file (read_file file) in
  let cp = C.cplan_of p.Elab.prog in
  let ip = cp.C.cp_ip in
  let ic = open_in_bin trace in
  let l : (string * C.db * C.db) list = Marshal.from_channel ic in
  close_in ic;
  let rec run_keep sps dirty m =
    match sps with
    | [] -> m
    | ((sp : C.splan), prs) :: sps' ->
        if C.dirty_in dirty sp.C.sp_reads then
          match C.stratum_mp fuel sp prs (C.rm_clear sp.C.sp_heads m) with
          | Some m1 ->
              let ch = ref [] and m1 = ref m1 in
              List.iter (fun r ->
                  if C.facts_eqb (C.rfacts m r) (C.rfacts !m1 r) then
                    (match C.RMap.find (C.VStr r) m with Some e -> m1 := C.RMap.add (C.VStr r) e !m1 | None -> ())
                  else ch := r :: !ch) sp.C.sp_heads;
              run_keep sps' (Option.map (C.rs_add_all !ch) dirty) !m1
          | None -> failwith "fuel"
        else run_keep sps' dirty m
  in
  let ps = ref None in
  let t_ref = ref 0. and t_keep = ref 0. in
  (* the carried maps of both variants *)
  let km = ref None in
  List.iter (fun (_kind, s, inputs) ->
      let ps0 = match !ps with Some ps -> ps | None -> C.pst_init s in
      let dirty = Option.map (fun ch -> C.rs_of (C.fact_rels inputs @ ch)) ps0.C.ps_dirty in
      let kmap = match !km with Some m -> m | None -> ps0.C.ps_map in
      let m0 = C.rm_add inputs ps0.C.ps_map and k0 = C.rm_add inputs kmap in
      t_ref := !t_ref +. time1 (fun () -> C.rm_index ip.C.ip_nix (Option.get (C.run_strata_cp fuel cp.C.cp_strata dirty m0)));
      t_keep := !t_keep +. time1 (fun () -> C.rm_index ip.C.ip_nix (run_keep cp.C.cp_strata dirty k0));
      let mf = Option.get (C.run_strata_cp fuel cp.C.cp_strata dirty m0) in
      let kf = run_keep cp.C.cp_strata dirty k0 in
      if C.rm_facts (fun _ -> true) mf <> C.rm_facts (fun _ -> true) kf then failwith "keep differs";
      (match C.citick cp fuel ps0 inputs with
       | Some ((((ps', _), _), _)) ->
           ps := Some ps';
           (* the keep variant's next map: the same next step on its own map *)
           let k1 = C.rm_index ip.C.ip_nix kf in
           let (((k2, _), _), _) = C.next_step k1 ip.C.ip_next k1 in
           let junk = C.junk_of ip ps0 in
           km := Some (C.rm_clear (junk @ C.fact_rels inputs) k2)
       | None -> failwith "tick failed"))
    l;
  Printf.printf "strata + next-step index over %d ticks: as now %.0f us, keeping unchanged entries %.0f us\n"
    (List.length l) !t_ref !t_keep

let () =
  Gcconf.apply ();
  let dir = Sys.argv.(1) in
  let mode = if Array.length Sys.argv > 2 then Sys.argv.(2) else "all" in
  if mode = "dump" then begin
    dump (dir ^ "/app.ol"); dump (dir ^ "/suite/reach.ol"); dump (dir ^ "/suite/report.ol")
  end;
  if mode = "breakdown" then List.iter breakdown (workloads dir);
  if mode = "fz" then fz_breakdown Sys.argv.(3) Sys.argv.(4);
  if mode = "ceiling" then ceiling dir;
  if mode = "fztrace" then fz_trace Sys.argv.(3) Sys.argv.(4);
  if mode = "fznext" then fz_next Sys.argv.(3) Sys.argv.(4);
  if mode = "fzkeep" then fz_keep Sys.argv.(3) Sys.argv.(4);
  if mode = "exprs" then exprs dir;
  if mode = "agg" then agg dir
