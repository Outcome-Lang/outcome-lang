(* Mixed-backend entry points for structured boundary values. The extracted
   expression compiler, row/schema checks and instruction encoder are reused.
   This adapter is tested, not part of the flat-boundary compiler theorem.
   Carried steps retain their entire arena; host reclamation deep-copies live
   values through Structured_codec before reloading, so nested pointers never
   outlive their storage. The existing proved flat entry points stay unchanged. *)
open Oc_core
open Generated_codegen
let ( let* ) = Option.bind
let z = Big_int_Z.big_int_of_int
let empty = of_core { Oc_core.c_locals=[]; c_data=[]; c_insts=[] }
module Functions = Hashtbl.Make(struct
  type t = func
  let equal = (=)
  let hash = Hashtbl.hash_param 256 1024
end)
let unique_functions prefix funcs =
  let seen = Functions.create 1024 and unique = ref [] and count = ref prefix in
  let mapping = Array.of_list (List.init prefix Fun.id @ List.map (fun f ->
    match Functions.find_opt seen f with
    | Some i -> i
    | None -> let i = !count in incr count; Functions.add seen f i; unique := f :: !unique; i) funcs) in
  let rec rewrite = function
    | ICall k -> ICall mapping.(k)
    | IBlock (bt,xs) -> IBlock (bt,List.map rewrite xs)
    | ILoop (bt,xs) -> ILoop (bt,List.map rewrite xs)
    | IIf0 (bt,a,b) -> IIf0 (bt,List.map rewrite a,List.map rewrite b)
    | i -> i in
  List.map (fun f -> {f with fn_body=List.map rewrite f.fn_body}) (List.rev !unique),mapping,rewrite

let rec globs acc = function
  | XGlob g -> if List.mem g acc then acc else g :: acc
  | XLet0 (a,b) | XGLet (a,b) | XCons (a,b) -> globs (globs acc a) b
  | XWith (es,b) -> globs (List.fold_left globs acc es) b
  | XIf0 (a,b,c) | XCase (a,b,c) | XMatchL (a,b,c) | XFoldR (a,b,c) -> globs (globs (globs acc a) b) c
  | XRange (a,b,c,d) | XWhile (a,b,c,d) -> globs (globs (globs (globs acc a) b) c) d
  | XTup es | XPrim (_,es) -> List.fold_left globs acc es
  | XProj (_,_,a) | XInl a | XInr a -> globs acc a
  | XVar _ | XConst _ | XNil | XBail -> acc

(* Wasmtime's wasmparser accepts up to 1,000 flattened parameters per function. *)
let max_function_params = 1_000
let used_globals gs d =
  let count = List.length gs in
  List.sort compare (List.filter (fun g -> g < count) (globs [] d))
let param_count gs used =
  List.fold_left (fun n g -> n + nflat (fst (List.nth gs g))) 0 used

(* Compile definitions as separate functions. Each receives only the globals
   it reads. This bounds temporary-local growth and leaves their initial values
   zero, exactly as in a fresh Wasm function. The enclosing entry retains just
   the definition results; primitives still use the extracted compiler. *)
let rec call lib db gs d c =
  let used = used_globals gs d in
  if param_count gs used > max_function_params then expression lib db gs d c
  else outline lib db gs used d c
and outline lib db gs used d c =
  let started = Sys.time () in
  let trace = Sys.getenv_opt "OL_WASM_COMPILE_TRACE" = Some "1" in
  let bytes = if trace then String.length (Marshal.to_string d [Marshal.No_sharing]) else 0 in
  if trace && bytes > 5000 then Printf.eprintf "WASM expression start %d bytes, %.1fs CPU\n%!" bytes started;
  let bindings,params,args,_ = List.fold_left (fun (bs,ps,args,n) g ->
    let t,k = List.nth gs g in
    (g,(t,n))::bs, ps @ flat0 t, args @ get_vars k (nflat t), n+nflat t)
    ([],[],[],0) used in
  let inner_globals = List.mapi (fun g (t,_) ->
    Option.value (List.assoc_opt g bindings) ~default:(t,0)) gs in
  let* (t,body),inner = expression lib db inner_globals d (with_locals c params) in
  let ix = inst_base lib + List.length inner.c_insts in
  let f = {fn_params=params; fn_results=flat0 t;
    fn_locals=List.filteri (fun k _ -> k >= List.length params) (local_types inner);
    fn_body=body} in
  let c = {inner with c_locals=c.c_locals; c_local_count=c.c_local_count; c_insts=inner.c_insts @ [f]} in
  if trace && (bytes > 5000 || Sys.time () -. started > 1.) then
    Printf.eprintf "WASM expression end %d bytes, %d locals, %.1fs CPU\n%!" bytes (List.length inner.c_locals) (Sys.time () -. started);
  Some ((t,args @ [ICall ix]),c)
and expression lib db gs d c =
  match d with
  | XPrim ((PArr | PMergeRows _ | PSortRows _ | PToList as p),es) ->
      let rec args types chunks c = function
        | [] ->
            let* (t,code),c = cprim0 lib p (List.rev types) c in
            Some ((t,List.concat (List.rev chunks) @ code),c)
        | e::rest ->
            (* Keep the aggregation spine in one function. Outlining its
               left-recursive chain would create hundreds of nested calls. *)
            let compile = match e with
              | XPrim ((PArr | PMergeRows _ | PSortRows _ | PToList),_) -> expression
              | _ -> call in
            let* (t,code),c = compile lib db gs e c in
            args (t::types) (code::chunks) c rest in
      args [] [] c es
  | _ -> cexp0 lib db gs [] d c

(* ---- EXPERIMENT (unproved): per-definition memo across steps (OL_WASM_MEMO=1).
   A definition is a pure function of the globals it reads. Its last key (the
   flat words of those globals; a state table's version counter instead of its
   constant header address) and result are kept in a slot in the retained
   arena. A step reuses the result when the key is unchanged; when it had to
   recompute but the new result equals the old one, the old result (its
   pointers) is kept, so readers downstream still hit, and the allocations of
   the recomputation are dropped. [clear] starts a new epoch: no slot of an
   earlier epoch is read. ---- *)
let memo_on = Sys.getenv_opt "OL_WASM_MEMO" = Some "1"
let memo_cut = Sys.getenv_opt "OL_WASM_MEMO_CUT" <> Some "0"
type memo = { m_base : Big_int_Z.big_int; m_ni : int; m_ns : int; m_dir : Big_int_Z.big_int;
  m_free : int; (* 32 free-list heads, then 32 pending-free heads, 4 bytes each *)
  m_sp : int; m_valid : int; m_hp : int;
  m_kdefs : (int, gty * gty) Hashtbl.t; mutable m_delta : int; mutable m_fk : int;
  m_kwanted : (int, unit) Hashtbl.t; (* relations some plan reads by key *)
  mutable m_done : int; mutable m_skipped : int; mutable m_nocut : int }
let memo_prof = Sys.getenv_opt "OL_WASM_MEMO_PROF" = Some "1"
let memo_bytes ns ndefs = 8 + 8 * ((ns + 1) / 2) + 8 * ndefs + 256 + (if memo_prof then 16 * ndefs else 0) + 65536
let i32c n = IConst (I32, n)
let ld32 off = ILoad (I32, None, z off)
let st32 off = IStore (I32, None, z off)
let ver_addr m j = Big_int_Z.add_big_int m.m_base (z (8 + 4 * j))
let rec has_ref = function
  | YRef _ -> true
  | YT ts -> List.exists has_ref ts
  | YSum (a,b) -> has_ref a || has_ref b
  | YL t | YA t | YV t -> has_ref t
  | _ -> false
let rec impure = function
  | XPrim ((PInsRows _ | PClosure _),_) -> true
  | XGLet _ -> true
  | XLet0 (a,b) | XCons (a,b) -> impure a || impure b
  | XWith (es,b) -> List.exists impure es || impure b
  | XIf0 (a,b,c) | XCase (a,b,c) | XMatchL (a,b,c) | XFoldR (a,b,c) -> impure a || impure b || impure c
  | XRange (a,b,c,d) | XWhile (a,b,c,d) -> impure a || impure b || impure c || impure d
  | XTup es | XPrim (_,es) -> List.exists impure es
  | XProj (_,_,a) | XInl a | XInr a -> impure a
  | XVar _ | XGlob _ | XConst _ | XNil | XBail -> false
let rec gty_ty = function
  | YU -> Some TUnit | YB -> Some TBool | YI -> Some TInt | YS -> Some TStr
  | YT [a;b] -> (match gty_ty a, gty_ty b with Some a, Some b -> Some (TProd (a,b)) | _ -> None)
  | YSum (a,b) -> (match gty_ty a, gty_ty b with Some a, Some b -> Some (TSum (a,b)) | _ -> None)
  | _ -> None
let rec gty_name = function
  | YBot -> "bot" | YU -> "u" | YB -> "b" | YI -> "i" | YS -> "s"
  | YT ts -> "(" ^ String.concat "," (List.map gty_name ts) ^ ")"
  | YSum (a,b) -> "sum(" ^ gty_name a ^ "|" ^ gty_name b ^ ")"
  | YL t -> "list " ^ gty_name t | YA t -> "arr " ^ gty_name t | YV t -> "vec " ^ gty_name t
  | YRef t -> "ref " ^ gty_name t | YRaw _ -> "raw"
type key = KVer of int | KWord of vt * int | KArr of int * int
let memo_types : (string, int) Hashtbl.t = Hashtbl.create 16
let raw_tuple tys =
  let flat = function TInt | TStr | TBool | TUnit -> true | _ -> false in
  let t = YT (List.map ty_gty tys) in
  if List.for_all flat tys && Big_int_Z.eq_big_int (msize (YRaw tys)) (msize t) then Some t else None
let rec norm_raw = function
  | YRaw tys as t -> (match raw_tuple tys with Some t -> t | None -> t)
  | YT ts -> YT (List.map norm_raw ts)
  | YSum (a,b) -> YSum (norm_raw a,norm_raw b)
  | YL t -> YL (norm_raw t)
  | YA t -> YA (norm_raw t)
  | YV t -> YV (norm_raw t)
  | t -> t
let rec as_vec = function
  | YRaw tys as t -> (match raw_tuple tys with Some t -> as_vec t | None -> t)
  | YA t | YV t -> YV (as_vec t)
  | YT ts -> YT (List.map as_vec ts)
  | YSum (a,b) -> YSum (as_vec a,as_vec b)
  | YL t -> YL (as_vec t)
  | t -> t
(* structural comparison exists for these (cmp_code); an array has a vector's layout *)
let rec comparable = function
  | YRaw tys -> raw_tuple tys <> None
  | YU | YB | YI | YS -> true
  | YT ts -> List.for_all comparable ts
  | YSum (a,b) -> comparable a && comparable b
  | YL t | YA t | YV t -> comparable t
  | YBot | YRef _ -> false
(* ---- EXPERIMENT (unproved): per-definition compaction (OL_WASM_COMPACT=1).
   What a recomputed definition allocated lies in [mark, lim). Its result is
   copied (deep, by type; pointers below mark or into static data are shared,
   not copied) into fresh space above lim, with every pointer to a copy
   already written as its final address, and that space is then moved down to
   mark: the definition's scratch is gone and its result is contiguous.
   Globals 2, 3, 4: mark, lim, lim - mark. ---- *)
let compact_mode = match Sys.getenv_opt "OL_WASM_COMPACT" with Some "1" -> 1 | Some "2" -> 2 | _ -> 0
let compact_on = compact_mode = 1
(* OL_WASM_COMPACT=2: every result owns one block holding all of it (nothing
   outside static data is shared between results), blocks come in power-of-two
   classes with free lists, and a superseded result's block is freed (usable
   from the next step on). Globals 2, 3, 4: the copy's bump pointer, the end of
   static data, the relocation distance. *)
let own_on = compact_mode = 2
let g_mark = 2 and g_lim = 3 and g_delta = 4
let rec has_ptr = function
  | YRaw tys -> (match raw_tuple tys with Some t -> has_ptr t | None -> false)
  | YS | YA _ | YV _ | YSum _ | YL _ -> true
  | YT ts -> List.exists has_ptr ts
  | _ -> false
let rec copyable = function
  | YRaw tys -> raw_tuple tys <> None
  | YU | YB | YI | YS -> true
  | YT ts -> List.for_all copyable ts
  | YSum (a,b) -> copyable a && copyable b
  | YL t | YA t | YV t -> copyable t
  | YBot | YRef _ -> false
let bytes_of t = Big_int_Z.int_of_big_int (msize t)
let round8i n = (n + 7) land (-8)
let fix_index : (gty, int) Hashtbl.t = Hashtbl.create 64
(* fix_T (src, dst): dst holds a raw copy of the msize T bytes at src; copy what
   they point to inside the region and write the copies' final addresses *)
let rec fix_fn lib t c =
  let t = norm_raw t in
  match Hashtbl.find_opt fix_index t with
  | Some ix -> ix, c
  | None ->
    let g k = ILocalGet k and st k = ILocalSet k and c32 n = IConst (I32,z n) in
    let add = IBin (I32,BAdd0) and ld off = ILoad (I32,None,z off) and sto off = IStore (I32,None,z off) in
    let p = 2 and n = 3 and q = 4 and i = 5 and sl = 6 and dl = 7 in
    let in_region =
      if own_on then [g p; IGlobalGet 3; IRel (I32,RGeU)]
      else [g p; IGlobalGet g_mark; IRel (I32,RGeU); g p; IGlobalGet g_lim; IRel (I32,RLtU); IBin (I32,BAnd)] in
    (* size on the stack -> address *)
    let alloc =
      if own_on then [ILocalSet 8; IGlobalGet 2; IGlobalGet 2; ILocalGet 8; c32 7; add; c32 (-8); IBin (I32,BAnd); add; IGlobalSet 2]
      else [ICall 0] in
    let reloc = [g q; IGlobalGet g_delta; IBin (I32,BSub)] in
    let child t c = if has_ptr t then let ix,c = fix_fn lib t c in Some ix, c else None, c in
    let body,c = match t with
      | YS ->
          [g 0; ld 0; st p; g 0; ld 4; st n;
           g n; c32 0; IRel (I32,RNe)] @ in_region @ [IBin (I32,BAnd);
           IIf0 (None,[g n] @ alloc @ [st q; g q; g p; g n; IMemCopy; g 1] @ reloc @ [sto 0],[])], c
      | YA e | YV e ->
          let size = bytes_of e in
          let ce,c = child e c in
          if size = 0 then [],c else
          let each = match ce with
            | None -> []
            | Some ix ->
                [c32 0; st i;
                 IBlock (None,[ILoop (None,
                   [g i; g n; IRel (I32,RGeU); IBrIf 1;
                    g p; g i; c32 size; IBin (I32,BMul0); add;
                    g q; g i; c32 size; IBin (I32,BMul0); add; ICall ix;
                    g i; c32 1; add; st i; IBr 0])])] in
          [g 0; ld 0; st p; g 0; ld 4; st n;
           g n; c32 0; IRel (I32,RNe)] @ in_region @ [IBin (I32,BAnd);
           IIf0 (None,[g n; c32 size; IBin (I32,BMul0)] @ alloc @ [st q;
                       g q; g p; g n; c32 size; IBin (I32,BMul0); IMemCopy] @ each @
                      [g 1] @ reloc @ [sto 0],[])], c
      | YT ts ->
          let offs = offsets (z 0) ts in
          List.fold_left2 (fun (code,c) ft off ->
            let cf,c = child ft c in
            match cf with
            | None -> code,c
            | Some ix ->
                let o = IConst (I32,Z.of_N off) in
                code @ [g 0; o; add; g 1; o; add; ICall ix], c) ([],c) ts offs
      | YSum (ta,tb) ->
          let ca,c = child ta c in
          let cb,c = child tb c in
          let payload_fix = function
            | None -> []
            | Some ix -> [g p; c32 8; add; g q; c32 8; add; ICall ix] in
          [g 0; ld 0; st p] @ in_region @
          [IIf0 (None,
             [g p; ld 0; st n;
              c32 (round8i (8 + bytes_of tb)); c32 (round8i (8 + bytes_of ta)); g n; ISelect; st i;
              g i] @ alloc @ [st q; g q; g p; g i; IMemCopy;
              g n; IIf0 (None,payload_fix cb,payload_fix ca);
              g 1] @ reloc @ [sto 0],[])], c
      | YL e ->
          let ce,c = child e c in
          let cell = round8i (8 + bytes_of e) in
          [g 0; st sl; g 1; st dl;
           IBlock (None,[ILoop (None,
             [g sl; ld 0; st p] @ in_region @ [IEqz I32; IBrIf 1;
              c32 cell] @ alloc @ [st q; g q; g p; c32 cell; IMemCopy] @
             (match ce with None -> [] | Some ix -> [g p; c32 8; add; g q; c32 8; add; ICall ix]) @
             [g dl] @ reloc @ [sto 0; g p; st sl; g q; st dl; IBr 0])])], c
      | _ -> [],c in
    let f = { fn_params = [I32;I32]; fn_results = []; fn_locals = [I32;I32;I32;I32;I32;I32;I32]; fn_body = body } in
    let ix = inst_base lib + List.length c.c_insts in
    Hashtbl.replace fix_index t ix;
    ix, {c with c_insts = c.c_insts @ [f]}

(* size_T (src) -> the bytes [fix_T] takes from the bump pointer for the value at src *)
let size_index : (gty, int) Hashtbl.t = Hashtbl.create 64
let rec size_fn lib t c =
  let t = norm_raw t in
  match Hashtbl.find_opt size_index t with
  | Some ix -> ix, c
  | None ->
    let g k = ILocalGet k and st k = ILocalSet k and c32 n = IConst (I32,z n) in
    let add = IBin (I32,BAdd0) and ld off = ILoad (I32,None,z off) in
    let p = 1 and n = 2 and acc = 3 and i = 4 and sl = 5 in
    let in_region = [g p; IGlobalGet 3; IRel (I32,RGeU)] in
    let round = [c32 7; add; c32 (-8); IBin (I32,BAnd)] in
    let child t c = if has_ptr t then let ix,c = size_fn lib t c in Some ix, c else None, c in
    let body,c = match t with
      | YS ->
          [g 0; ld 0; st p; g 0; ld 4; st n;
           g n; c32 0; IRel (I32,RNe)] @ in_region @ [IBin (I32,BAnd);
           IIf0 (Some I32,[g n] @ round,[c32 0])], c
      | YA e | YV e ->
          let size = bytes_of e in
          let ce,c = child e c in
          if size = 0 then [c32 0],c else
          let each = match ce with
            | None -> []
            | Some ix ->
                [c32 0; st i;
                 IBlock (None,[ILoop (None,
                   [g i; g n; IRel (I32,RGeU); IBrIf 1;
                    g p; g i; c32 size; IBin (I32,BMul0); add; ICall ix; g acc; add; st acc;
                    g i; c32 1; add; st i; IBr 0])])] in
          [g 0; ld 0; st p; g 0; ld 4; st n;
           g n; c32 0; IRel (I32,RNe)] @ in_region @ [IBin (I32,BAnd);
           IIf0 (Some I32,[g n; c32 size; IBin (I32,BMul0)] @ round @ [st acc] @ each @ [g acc],[c32 0])], c
      | YT ts ->
          let offs = offsets (z 0) ts in
          List.fold_left2 (fun (code,c) ft off ->
            let cf,c = child ft c in
            match cf with
            | None -> code,c
            | Some ix -> code @ [g 0; IConst (I32,Z.of_N off); add; ICall ix; add], c) ([c32 0],c) ts offs
      | YSum (ta,tb) ->
          let ca,c = child ta c in
          let cb,c = child tb c in
          let payload = function
            | None -> [c32 0]
            | Some ix -> [g p; c32 8; add; ICall ix] in
          [g 0; ld 0; st p] @ in_region @
          [IIf0 (Some I32,
             [g p; ld 0; st n;
              c32 (round8i (8 + bytes_of tb)); c32 (round8i (8 + bytes_of ta)); g n; ISelect;
              g n; IIf0 (Some I32,payload cb,payload ca); add],[c32 0])], c
      | YL e ->
          let ce,c = child e c in
          let cell = round8i (8 + bytes_of e) in
          [g 0; st sl;
           IBlock (None,[ILoop (None,
             [g sl; ld 0; st p] @ in_region @ [IEqz I32; IBrIf 1;
              g acc; c32 cell; add; st acc] @
             (match ce with None -> [] | Some ix -> [g p; c32 8; add; ICall ix; g acc; add; st acc]) @
             [g p; st sl; IBr 0])]); g acc], c
      | _ -> [c32 0],c in
    let f = { fn_params = [I32]; fn_results = [I32]; fn_locals = [I32;I32;I32;I32;I32]; fn_body = body } in
    let ix = inst_base lib + List.length c.c_insts in
    Hashtbl.replace size_index t ix;
    ix, {c with c_insts = c.c_insts @ [f]}

(* ---- EXPERIMENT (unproved): keyed re-evaluation (OL_WASM_DELTA=1; needs
   OL_WASM_NARROW=1 and OL_WASM_COMPACT=2). See Delta_plan. A relation whose
   rows start with two integer or string columns keeps, below its memo slot,
   the step it last changed in and the keys (those two columns) of its changed
   rows, found by a merge of the old and new table the first time a reader
   asks. A reader with a plan, when only keyed dependencies changed, evaluates
   itself for the union of their changed keys against the old tables and
   against the new ones; if the two partial results are equal its result is
   unchanged and nothing else is computed. ---- *)
let delta_on = Sys.getenv_opt "OL_WASM_DELTA" = Some "1" && own_on
(* ---- EXPERIMENT (unproved): shared storage across splices (OL_WASM_CHAIN=n,
   default 8, 0 off). A spliced result gets a new block holding only its row
   array; the rows kept from the old result still point into the old result's
   storage, which stays alive in a chain of at most n blocks recorded in the
   memo slot (the former self-contained block, then one small block per splice
   with the new rows' strings). A full evaluation, or a splice with the chain
   full or no free block of the needed sizes, copies everything into one
   block again and frees the chain one step later. ---- *)
let chainmax = match Sys.getenv_opt "OL_WASM_CHAIN" with Some s -> int_of_string s | None -> 8
let kmax = match Sys.getenv_opt "OL_WASM_DELTA_KMAX" with Some s -> int_of_string s | None -> 32
let delta_fns : (string * gty, int) Hashtbl.t = Hashtbl.create 16
let fn_cached name t make lib c =
  match Hashtbl.find_opt delta_fns (name,t) with
  | Some ix -> ix, c
  | None ->
      let ix = inst_base lib + List.length c.c_insts in
      Hashtbl.replace delta_fns (name,t) ix;
      ix, {c with c_insts = c.c_insts @ [make ()]}
(* (old rows, old count, new rows, new count, key buffer) -> the number of
   distinct keys of rows in one table and not the other, written in order to
   the buffer; kmax+1 when there are more than kmax *)
let diff_fn rowt a b =
  let g k = ILocalGet k and st k = ILocalSet k and c32 n = IConst (I32,z n) in
  let add = IBin (I32,BAdd0) and sub = IBin (I32,BSub) and mul = IBin (I32,BMul0) in
  Oc_core.mkfn [I32;I32;I32;I32;I32] [I32] (fun c ->
    let fresh c = Oc_core.fresh_vt I32 c in
    let i,c = fresh c in let j,c = fresh c in let n,c = fresh c in
    let xa,c = fresh c in let xb,c = fresh c in let pick,c = fresh c in
    let last,c = fresh c in let cm,c = fresh c in
    let rowsz = Big_int_Z.int_of_big_int (sz rowt) in
    let cmp,c = Oc_core.cmp_code rowt xa xb c in
    let kcmp,c = Oc_core.cmp_code (YT [a;b]) pick last c in
    let inc x = [g x; c32 1; add; st x] in
    ([c32 0; st i; c32 0; st j; c32 0; st n;
      IBlock (None,[ILoop (None,
        [g i; g 1; IRel (I32,RGeU); g j; g 3; IRel (I32,RGeU); IBin (I32,BAnd); IBrIf 1;
         g 0; g i; c32 rowsz; mul; add; st xa;
         g 2; g j; c32 rowsz; mul; add; st xb;
         c32 0; st pick;
         g i; g 1; IRel (I32,RLtU); g j; g 3; IRel (I32,RLtU); IBin (I32,BAnd);
         IIf0 (None,
           cmp @ [st cm; g cm; IEqz I32;
             IIf0 (None, inc i @ inc j,
               [g cm; c32 0; IRel (I32,RLtS);
                IIf0 (None,[g xa; st pick] @ inc i,[g xb; st pick] @ inc j)])],
           [g i; g 1; IRel (I32,RLtU);
            IIf0 (None,[g xa; st pick] @ inc i,[g xb; st pick] @ inc j)]);
         g pick;
         IIf0 (None,
           [c32 1; st cm;
            g n; IIf0 (None,[g 4; g n; c32 1; sub; c32 16; mul; add; st last] @ kcmp @
                             [IEqz I32; IIf0 (None,[c32 0; st cm],[])],[]);
            g cm; IIf0 (None,
              [g n; c32 kmax; IRel (I32,REq); IIf0 (None,[c32 (kmax+1); st n; IBr 4],[]);
               g 4; g n; c32 16; mul; add; g pick; c32 16; IMemCopy] @ inc n,[])],[]);
         IBr 0])]);
      g n], c))
(* (keys, count, more keys, their count) -> the count after adding the second
   sorted set to the first in place; kmax+1 when it would exceed kmax *)
let union_fn a b =
  let g k = ILocalGet k and st k = ILocalSet k and c32 n = IConst (I32,z n) in
  let add = IBin (I32,BAdd0) and mul = IBin (I32,BMul0) in
  Oc_core.mkfn [I32;I32;I32;I32] [I32] (fun c ->
    let fresh c = Oc_core.fresh_vt I32 c in
    let i,c = fresh c in let j,c = fresh c in let o,c = fresh c in
    let x,c = fresh c in let y,c = fresh c in let cm,c = fresh c in
    let pick,c = fresh c in let tmp,c = fresh c in
    let cmp,c = Oc_core.cmp_code (YT [a;b]) x y c in
    let inc v = [g v; c32 1; add; st v] in
    (* the merge is written after the kmax entries of the first set, then copied back *)
    ([g 0; c32 (kmax * 16); add; st tmp; c32 0; st i; c32 0; st j; c32 0; st o;
      IBlock (None,[ILoop (None,
        [g i; g 1; IRel (I32,RGeU); g j; g 3; IRel (I32,RGeU); IBin (I32,BAnd); IBrIf 1;
         g o; c32 kmax; IRel (I32,REq); IIf0 (None,[c32 (kmax+1); st o; IBr 2],[]);
         g 0; g i; c32 16; mul; add; st x;
         g 2; g j; c32 16; mul; add; st y;
         g i; g 1; IRel (I32,RLtU); g j; g 3; IRel (I32,RLtU); IBin (I32,BAnd);
         IIf0 (None,
           cmp @ [st cm; g cm; IEqz I32;
             IIf0 (None,[g x; st pick] @ inc i @ inc j,
               [g cm; c32 0; IRel (I32,RLtS);
                IIf0 (None,[g x; st pick] @ inc i,[g y; st pick] @ inc j)])],
           [g i; g 1; IRel (I32,RLtU);
            IIf0 (None,[g x; st pick] @ inc i,[g y; st pick] @ inc j)]);
         g tmp; g o; c32 16; mul; add; g pick; c32 16; IMemCopy] @ inc o @ [IBr 0])]);
      g o; c32 kmax; IRel (I32,RLeU);
      IIf0 (None,[g 0; g tmp; g o; c32 16; mul; IMemCopy],[]);
      g o], c))
(* (old rows, count, partial of the old tables, count, partial of the new
   tables, count) -> the old rows without the first partial's, merged with the
   second partial's; all three sorted. Rows are copied as they are (their
   pointers still lead into the old result and the partials). *)
let splice_fn rowt =
  let g k = ILocalGet k and st k = ILocalSet k and c32 n = IConst (I32,z n) in
  let add = IBin (I32,BAdd0) and sub = IBin (I32,BSub) and mul = IBin (I32,BMul0) in
  Oc_core.mkfn [I32;I32;I32;I32;I32;I32;I32] [I32;I32] (fun c ->
    let fresh c = Oc_core.fresh_vt I32 c in
    let i,c = fresh c in let j,c = fresh c in let k,c = fresh c in let o,c = fresh c in
    let dst,c = fresh c in let x,c = fresh c in let y,c = fresh c in let ev,c = fresh c in
    let cm,c = fresh c in let rm,c = fresh c in
    let lo,c = fresh c in let hi,c = fresh c in let mid,c = fresh c in
    let rowsz = Big_int_Z.int_of_big_int (sz rowt) in
    let cmp,c = Oc_core.cmp_code rowt x y c in
    let inc v = [g v; c32 1; add; st v] in
    let at base ix = [g base; g ix; c32 rowsz; mul; add] in
    (* the old rows from i up to (not including) index lo *)
    let copy_to upto = at dst o @ at 0 i @ [g upto; g i; sub; c32 rowsz; mul; IMemCopy;
                                             g o; g upto; g i; sub; add; st o; g upto; st i] in
    ([g 6; st dst;
      c32 0; st i; c32 0; st j; c32 0; st k; c32 0; st o;
      IBlock (None,[ILoop (None,
        [g j; g 3; IRel (I32,RGeU); g k; g 5; IRel (I32,RGeU); IBin (I32,BAnd); IBrIf 1;
         (* the next event: a removal unless the next insertion sorts first *)
         g j; g 3; IRel (I32,RLtU); st rm;
         g rm; g k; g 5; IRel (I32,RLtU); IBin (I32,BAnd);
         IIf0 (None,at 2 j @ [st x] @ at 4 k @ [st y] @ cmp @ [c32 0; IRel (I32,RLeS); st rm],[]);
         g rm; IIf0 (None,at 2 j @ [st ev],at 4 k @ [st ev]);
         (* lo: the first old row from i on that is not below the event's row *)
         g i; st lo; g 1; st hi;
         IBlock (None,[ILoop (None,
           [g lo; g hi; IRel (I32,RGeU); IBrIf 1;
            g lo; g hi; add; c32 1; IBin (I32,BShrU); st mid] @
           at 0 mid @ [st x; g ev; st y] @ cmp @ [c32 0; IRel (I32,RLtS);
            IIf0 (None,[g mid; c32 1; add; st lo],[g mid; st hi]);
            IBr 0])])] @
        copy_to lo @
        [c32 1; st cm;
         g i; g 1; IRel (I32,RLtU); IIf0 (None,at 0 i @ [st x; g ev; st y] @ cmp @ [st cm],[]);
         g rm;
         IIf0 (None,
           [g cm; IEqz I32; IIf0 (None,inc i,[])] @ inc j,
           [g cm; IIf0 (None,at dst o @ [g ev; c32 rowsz; IMemCopy] @ inc o,[])] @ inc k);
         IBr 0])]);
      g 1; st lo] @ copy_to lo @ [g dst; g o], c))
(* (rows of t, count, changed keys of x, count, key buffer) -> the number of
   distinct keys (first two columns) of the rows of t whose columns i and j
   form one of the changed keys, written in order to the buffer; kmax+1 when
   there are more than kmax. An integer column is first tested against a
   4096-bit filter of the changed keys. *)
let scan_fn rowt i j a b =
  let g k = ILocalGet k and st k = ILocalSet k and c32 n = IConst (I32,z n) in
  let add = IBin (I32,BAdd0) and sub = IBin (I32,BSub) and mul = IBin (I32,BMul0) in
  let cols = match rowt with YT cols -> cols | _ -> failwith "scan: row type" in
  let offs = List.map Big_int_Z.int_of_big_int (List.map Z.of_N (offsets (z 0) cols)) in
  let ti = List.nth cols i and tj = List.nth cols j in
  let oi = List.nth offs i and oj = List.nth offs j in
  Oc_core.mkfn [I32;I32;I32;I32;I32] [I32] (fun c ->
    let fresh c = Oc_core.fresh_vt I32 c in
    let r,c = fresh c in let o,c = fresh c in let x,c = fresh c in
    let lo,c = fresh c in let hi,c = fresh c in let mid,c = fresh c in
    let cm,c = fresh c in let last,c = fresh c in let bm,c = fresh c in
    let h,c = fresh c in let w,c = fresh c in let q,c = fresh c in
    let p1,c = fresh c in let q1,c = fresh c in let p2,c = fresh c in let q2,c = fresh c in
    let found,c = fresh c in
    let rowsz = Big_int_Z.int_of_big_int (sz rowt) in
    let cmp_a,c = Oc_core.cmp_code ti p1 q1 c in
    let cmp_b,c = Oc_core.cmp_code tj p2 q2 c in
    let kcmp,c = Oc_core.cmp_code (YT [a;b]) x last c in
    let inc v = [g v; c32 1; add; st v] in
    let hash = [IWrap; c32 1640531527; mul; c32 20; IBin (I32,BShrU)] in
    let intcol = match tj, ti with YI, _ -> Some (oj,8) | _, YI -> Some (oi,0) | _ -> None in
    let word = [g bm; g h; c32 5; IBin (I32,BShrU); c32 4; mul; add] in
    let build, test = match intcol with
      | None -> [], []
      | Some (roff,koff) ->
          [c32 512; ICall 0; st bm; g bm; c32 0; c32 512; IMemFill; c32 0; st q;
           IBlock (None,[ILoop (None,
             [g q; g 3; IRel (I32,RGeU); IBrIf 1;
              g 2; g q; c32 16; mul; add; ILoad (I64,None,z koff)] @ hash @ [st h] @
             word @ [st w; g w; g w; ILoad (I32,None,z 0);
              c32 1; g h; c32 31; IBin (I32,BAnd); IBin (I32,BShl); IBin (I32,BOr); IStore (I32,None,z 0)] @
             inc q @ [IBr 0])])],
          [g x; ILoad (I64,None,z roff)] @ hash @ [st h] @ word @
          [ILoad (I32,None,z 0); g h; c32 31; IBin (I32,BAnd); IBin (I32,BShrU); c32 1; IBin (I32,BAnd);
           IEqz I32; IBrIf 0] in
    ([c32 0; st r; c32 0; st o] @ build @
     [IBlock (None,[ILoop (None,
        [g r; g 1; IRel (I32,RGeU); IBrIf 1;
         g 0; g r; c32 rowsz; mul; add; st x] @ inc r @ test @
        [c32 0; st lo; g 3; st hi; c32 0; st found;
         g x; c32 oi; add; st p1; g x; c32 oj; add; st p2;
         IBlock (None,[ILoop (None,
           [g lo; g hi; IRel (I32,RGeU); IBrIf 1;
            g lo; g hi; add; c32 1; IBin (I32,BShrU); st mid;
            g 2; g mid; c32 16; mul; add; st q1; g q1; c32 8; add; st q2] @
           cmp_a @ [st cm; g cm; IEqz I32; IIf0 (None,cmp_b @ [st cm],[]);
            g cm; IEqz I32; IIf0 (None,[c32 1; st found; IBr 2],[]);
            g cm; c32 0; IRel (I32,RLtS);
            IIf0 (None,[g mid; st hi],[g mid; c32 1; add; st lo]);
            IBr 0])]);
         g found;
         IIf0 (None,
           [c32 1; st cm;
            g o; IIf0 (None,[g 4; g o; c32 1; sub; c32 16; mul; add; st last] @ kcmp @
                             [IEqz I32; IIf0 (None,[c32 0; st cm],[])],[]);
            g cm; IIf0 (None,
              [g o; c32 kmax; IRel (I32,REq); IIf0 (None,[c32 (kmax+1); st o; IBr 4],[]);
               g 4; g o; c32 16; mul; add; g x; c32 16; IMemCopy] @ inc o,[])],[]);
         IBr 0])]);
      g o], c))
(* (keys, count, new rows, count, old rows, count): each key is replaced by
   the same key as stored in a row of the new table, else of the old one, so
   that its strings no longer point into scratch memory *)
let rebase_fn rowt a b =
  let g k = ILocalGet k and st k = ILocalSet k and c32 n = IConst (I32,z n) in
  let add = IBin (I32,BAdd0) and mul = IBin (I32,BMul0) in
  Oc_core.mkfn [I32;I32;I32;I32;I32;I32] [] (fun c ->
    let fresh c = Oc_core.fresh_vt I32 c in
    let q,c = fresh c in let key,c = fresh c in let x,c = fresh c in
    let lo,c = fresh c in let hi,c = fresh c in let mid,c = fresh c in let found,c = fresh c in
    let rowsz = Big_int_Z.int_of_big_int (sz rowt) in
    let cmp,c = Oc_core.cmp_code (YT [a;b]) x key c in
    let inc v = [g v; c32 1; add; st v] in
    let look tab len =
      [g found; IEqz I32;
       IIf0 (None,
         [c32 0; st lo; g len; st hi;
          IBlock (None,[ILoop (None,
            [g lo; g hi; IRel (I32,RGeU); IBrIf 1;
             g lo; g hi; add; c32 1; IBin (I32,BShrU); st mid;
             g tab; g mid; c32 rowsz; mul; add; st x] @ cmp @ [c32 0; IRel (I32,RLtS);
             IIf0 (None,[g mid; c32 1; add; st lo],[g mid; st hi]);
             IBr 0])]);
          g lo; g len; IRel (I32,RLtU);
          IIf0 (None,
            [g tab; g lo; c32 rowsz; mul; add; st x] @ cmp @
            [IEqz I32; IIf0 (None,[g key; g x; c32 16; IMemCopy; c32 1; st found],[])],[])],[])] in
    ([c32 0; st q;
      IBlock (None,[ILoop (None,
        [g q; g 1; IRel (I32,RGeU); IBrIf 1;
         g 0; g q; c32 16; mul; add; st key; c32 0; st found] @
        look 2 3 @ look 4 5 @ inc q @ [IBr 0])])], c))
let definition ?memo index lib db gs d c =
  let plain () =
    let* (t,code),c = call lib db gs d c in
    let k,c = fresh0 t c in
    Some ((gs @ [t,k], code @ set_vars k (nflat t)),c) in
  match memo with
  | None -> plain ()
  | Some m ->
    let used = used_globals gs d in
    (* keys over the outlined function's parameters, in [call]'s order *)
    let np,keys = List.fold_left (fun (n,keys) g ->
      let t,_ = List.nth gs g in
      let key = match t with
        | YRef _ -> if g >= m.m_ni && g < m.m_ni + m.m_ns then Some [KVer (g - m.m_ni)] else None
        | _ when has_ref t -> None
        | YS | YA _ | YV _ -> Some [KArr (n,n+1)]
        | _ -> Some (List.mapi (fun j vt -> KWord (vt,n+j)) (flat0 t)) in
      n + nflat t, key :: keys) (0,[]) used in
    let keys = List.rev keys in
    if np > max_function_params || impure d || List.mem None keys then (m.m_skipped <- m.m_skipped + 1; plain ()) else
    let keys_per = List.map Option.get keys in
    let keys = List.concat keys_per in
    let ngs = List.length gs in
    let kty = function YI | YS -> true | _ -> false in
    let key_ty g = match fst (List.nth gs g) with
      | YA (YT (a :: b :: _)) when kty a && kty b -> Some (a,b)
      | _ -> None in
    let dplan = if not delta_on then None else
      match Delta_plan.plan d with
      | Error _ -> None
      | Ok pl ->
          (match List.map key_ty pl.Delta_plan.drivers with
           | Some kt :: rest when List.for_all (fun x -> x = Some kt) rest ->
               let kdef g = g >= m.m_ni + m.m_ns && Hashtbl.mem m.m_kdefs (g - m.m_ni - m.m_ns) in
               let kdeps = List.filter (fun g -> kdef g && key_ty g = Some kt) pl.Delta_plan.keyed in
               (* a foreign-key read of x through columns i, j of t's rows *)
               let fk_ok (x,t,i,j) =
                 kdef x && key_ty t = Some kt &&
                 (match fst (List.nth gs t), key_ty x with
                  | YA (YT cols), Some (ax,bx) ->
                      i < List.length cols && j < List.length cols && List.nth cols i = ax && List.nth cols j = bx
                  | _ -> false) in
               let bad = List.filter_map (fun ((x,_,_,_) as f) -> if fk_ok f then None else Some x) pl.Delta_plan.fks in
               let fks = List.filter (fun (x,_,_,_) -> not (List.mem x bad)) pl.Delta_plan.fks in
               if kdeps = [] && fks = [] then None else Some (kt,kdeps,fks)
           | _ -> None) in
    let splice_on = Sys.getenv_opt "OL_WASM_DELTA_SPLICE" <> Some "0" in
    let outkey, _leading, bases = match dplan, Delta_plan.plan d with
      | Some _, Ok pl -> splice_on && pl.Delta_plan.outkey, splice_on && pl.Delta_plan.leading, pl.Delta_plan.bases
      | _ -> false, false, [] in
    let dplan,compiled = match dplan with
      | None -> None, None
      | Some ((a,b),_,_) ->
          let keyed_globals = gs @ [YA (YT [a;b]),0; YB,0] in
          let keyed = Delta_plan.rewrite ngs (ngs+1) d in
          let captures = used_globals keyed_globals keyed in
          if param_count keyed_globals captures > max_function_params then None, None else
          (match outline lib db keyed_globals captures keyed c with
           | Some ((t,code),c) ->
               (match List.rev code with
                | ICall ix :: _ :: _ :: _ :: rest -> dplan, Some ((t,List.rev rest @ [ICall ix]),c)
                | _ -> failwith "delta: call shape")
           | None ->
               Printf.eprintf "wasm delta: definition %d does not compile in keyed form
%!" index;
               None, None) in
    let* (t,code),c = match compiled with
      | Some r -> Some r
      | None -> outline lib db gs used d c in
    let rflat = flat0 t in
    let args,inner = match List.rev code with
      | ICall ix :: rest -> List.rev rest, ix
      | _ -> failwith "memo: outlined call expected" in
    if has_ref t || rflat = [] then begin
      m.m_skipped <- m.m_skipped + 1;
      let k,c = fresh0 t c in
      Some ((gs @ [t,k], code @ set_vars k (nflat t)),c) end else
    let params = List.concat_map (fun g -> flat0 (fst (List.nth gs g))) used in
    let nr = List.length rflat in
    let sp = np and valid = np + 1 and hp = np + 2 and k = np + 3 in
    let entry = Big_int_Z.add_big_int m.m_dir (z (8 * index)) in
    (* slot: key words (an array: pointer then length), then result words, 8 bytes each *)
    let nkey = List.fold_left (fun n -> function KArr _ -> n+2 | _ -> n+1) 0 keys in
    let roff j = 8 * (nkey + j) in
    let load vt off = [ILocalGet sp; ILoad (vt, None, z off)] in
    let _,compare,store_key = List.fold_left (fun (off,cmp,st) key ->
      match key with
      | KVer j ->
          let v = [i32c (ver_addr m j); ld32 0] in
          off+8, cmp @ v @ load I32 off @ [IRel (I32,RNe); IBrIf 0],
          st @ [ILocalGet sp] @ v @ [IStore (I32,None,z off)]
      | KWord (vt,l) ->
          off+8, cmp @ [ILocalGet l] @ load vt off @ [IRel (vt,RNe); IBrIf 0],
          st @ [ILocalGet sp; ILocalGet l; IStore (vt,None,z off)]
      | KArr (ptr,len) ->
          off+16, cmp @ [ILocalGet len] @ load I32 (off+8) @ [IRel (I32,RNe); IBrIf 0;
            ILocalGet len; IIf0 (None,[ILocalGet ptr] @ load I32 off @ [IRel (I32,RNe); IBrIf 1],[])],
          st @ [ILocalGet sp; ILocalGet ptr; IStore (I32,None,z off);
                ILocalGet sp; ILocalGet len; IStore (I32,None,z (off+8))])
      (0,[],[]) keys in
    let load_result = List.concat (List.mapi (fun j vt -> load vt (roff j) @ [ILocalSet (k+j)]) rflat) in
    let push_old = List.concat (List.mapi (fun j vt -> load vt (roff j)) rflat) in
    let store_result = List.concat (List.mapi (fun j vt -> [ILocalGet sp; ILocalGet (k+j); IStore (vt,None,z (roff j))]) rflat) in
    let add_fn f c = inst_base lib + List.length c.c_insts, {c with c_insts = c.c_insts @ [f]} in
    let equal,c =
      if not (memo_cut && comparable t) then None,c else
      let ix,c = add_fn (cmp2_fn (as_vec t) true) c in
      Some [ICall ix],c in
    (if Sys.getenv_opt "OL_WASM_MEMO_TRACE" = Some "1" then
      let name = (if equal = None then "no-eq " else "eq ") ^ gty_name t in
      Hashtbl.replace memo_types name (1 + Option.value ~default:0 (Hashtbl.find_opt memo_types name)));
    if equal = None then m.m_nocut <- m.m_nocut + 1;
    m.m_done <- m.m_done + 1;
    let tally j = if not memo_prof then [] else
      let at = i32c (z (m.m_free + 256 + 16 * index + 4 * j)) in
      [at; at; ld32 0; i32c (z 1); IBin (I32,BAdd0); st32 0] in
    let cutoff = match equal with
      | None -> []
      | Some eq -> push_old @ get_vars k nr @ eq @
          [IIf0 (None, tally 1 @ load_result @ [ILocalGet hp; IGlobalSet 0; IConst (I32,z 1); ILocalSet (k + nr + 5)], [])] in
    let compact,c =
      if not (compact_on && copyable t && has_ptr t) then [],c else
      let fix,c = fix_fn lib t c in
      let slot = k + nr and cnt = k + nr + 1 in
      let ms = round8i (bytes_of t) in
      let c32 n = IConst (I32,z n) and add = IBin (I32,BAdd0) and sub = IBin (I32,BSub) in
      let reload = match t with
        | YT _ -> [ILocalGet slot; c32 ms; add; IGlobalGet g_delta; sub; ILocalSet k]
        | _ -> load_at slot (N.of_nat ms) t @ set_vars k nr in
      [IGlobalGet 0; ILocalGet hp; IRel (I32,RNe);
       IIf0 (None,
         [ILocalGet hp; IGlobalSet g_mark; IGlobalGet 0; IGlobalSet g_lim;
          IGlobalGet 0; ILocalGet hp; sub; IGlobalSet g_delta;
          c32 (2 * ms); ICall 0; ILocalSet slot] @
         store_at slot (z 0) t k @
         [ILocalGet slot; c32 ms; add; ILocalGet slot; c32 ms; IMemCopy;
          ILocalGet slot; ILocalGet slot; c32 ms; add; ICall fix] @ reload @
         [ILocalGet hp; IGlobalGet g_lim; IGlobalGet 0; IGlobalGet g_lim; sub; ILocalTee cnt; IMemCopy;
          ILocalGet hp; ILocalGet cnt; add; IGlobalSet 0], [])], c in
    let boff = 8 * (nkey + nr) in
    let chain_cap = delta_on && chainmax >= 2 && outkey && dplan <> None
                    && (match t with YA _ -> true | _ -> false) in
    let chain_free =
      if not chain_cap then [] else
      let g x = ILocalGet x and st x = ILocalSet x and c32 n = IConst (I32,z n) in
      let ld off = ILoad (I32,None,z off) and sto off = IStore (I32,None,z off) in
      let boff = 8 * (nkey + nr) in
      let i = k + nr + 11 and e = k + nr + 12 and b = k + nr + 6 in
      let pb = m.m_free + 164 in
      [g valid; IIf0 (None,
         [c32 0; st i;
          IBlock (None,[ILoop (None,
            [g i; g sp; ld (boff + 8); IRel (I32,RGeU); IBrIf 1;
             g sp; g i; c32 8; IBin (I32,BMul0); IBin (I32,BAdd0); st e;
             g e; ld (boff + 16); st b;
             g b; c32 pb; ld 0; sto 0;
             g b; g e; ld (boff + 20); sto 4;
             c32 pb; g b; sto 0;
             g i; c32 1; IBin (I32,BAdd0); st i; IBr 0])]);
          g sp; c32 0; sto (boff + 8)],[])] in
    let own,store_block,c =
      if not own_on then [],[],c else
      if not (copyable t) then failwith ("owned blocks: a result type cannot be copied: " ^ gty_name t) else
      let slot = k + nr and cnt = k + nr + 1 and sz = k + nr + 2 and cls = k + nr + 3
      and blk = k + nr + 4 and eqd = k + nr + 5 and t0 = k + nr + 6 in
      let g x = ILocalGet x and st x = ILocalSet x and c32 n = IConst (I32,z n) in
      let add = IBin (I32,BAdd0) and sub = IBin (I32,BSub) and mul = IBin (I32,BMul0) in
      let ld off = ILoad (I32,None,z off) and sto off = IStore (I32,None,z off) in
      let store_block = [g eqd; IEqz I32; IIf0 (None,[g sp; g blk; sto boff; g sp; g cls; sto (boff + 4)],[])] in
      if not (has_ptr t) then
        [g eqd; IEqz I32; IIf0 (None,[c32 0; st blk; c32 0; st cls; g hp; IGlobalSet 0],[])], store_block, c
      else
      let fix,c = fix_fn lib t c in
      let size,c = size_fn lib t c in
      let ms = round8i (bytes_of t) in
      let root = match t with YT _ | YRaw _ -> true | _ -> false in
      let pre = if root then [IGlobalGet 2; st cnt; IGlobalGet 2; c32 ms; add; IGlobalSet 2] else [] in
      let copy = pre @ [g slot; g slot; c32 ms; add; ICall fix] @
        (if root then [g cnt; g slot; c32 ms; add; c32 ms; IMemCopy; g cnt; IGlobalGet 4; sub; st k]
         else load_at slot (N.of_nat ms) t @ set_vars k nr) in
      let heads = m.m_free in
      let count j by = [c32 (heads + 132 + 4 * j); c32 (heads + 132 + 4 * j); ld 0] @ by @ [add; sto 0] in
      let release =
        [g valid; IIf0 (None,
           [g sp; ld boff; st cnt;
            g cnt; IIf0 (None,
              count 3 [c32 1] @ [g sp; c32 16; sub; st t0;
               g t0; g cnt; sto 0;
               g t0; g sp; ld (boff + 4); sto 4;
               g t0; c32 (heads + 128); ld 0; sto 8;
               c32 (heads + 128); g sp; sto 0],[])],[])] in
      [g eqd; IEqz I32;
       IIf0 (None,
         [c32 (2 * ms); ICall 0; st slot] @ store_at slot (z 0) t k @
         [g slot; c32 ms; add; g slot; c32 ms; IMemCopy;
          g slot; ICall size; st sz] @ (if root then [g sz; c32 ms; add; st sz] else []) @
         [g sz; IEqz I32;
          IIf0 (None,
            [c32 0; st blk; c32 0; st cls; g hp; IGlobalSet 0],
            count 4 [g sz] @ [c32 5; st cls;
             IBlock (None,[ILoop (None,
               [c32 1; g cls; IBin (I32,BShl); g sz; IRel (I32,RGeU); IBrIf 1;
                g cls; c32 1; add; st cls; IBr 0])]);
             c32 heads; g cls; c32 4; mul; add; st cnt;
             g cnt; ld 0; st blk;
             g blk;
             IIf0 (None,
               (* a free block of the class: copy straight into it *)
               count 2 [c32 1] @ [g cnt; g blk; ld 0; sto 0;
                g blk; IGlobalSet 2; c32 0; IGlobalSet 4] @ copy @ [g hp; IGlobalSet 0],
               (* none: copy above the scratch, then move down to a new block at the mark *)
               count 0 [c32 1] @ count 1 [c32 1; g cls; IBin (I32,BShl)] @ [g sz; ICall 0; st t0;
                g hp; IGlobalSet 0; c32 1; g cls; IBin (I32,BShl); ICall 0; st blk;
                g t0; IGlobalSet 2; g t0; g blk; sub; IGlobalSet 4] @ copy @
               [g blk; g t0; g sz; IMemCopy])])] @ release @ chain_free, [])], store_block, c in
    let epoch = [i32c m.m_base; ld32 0; i32c (z 1); IBin (I32,BAdd0)] in
    let c32 n = IConst (I32,z n) and g x = ILocalGet x and st x = ILocalSet x in
    let sub = IBin (I32,BSub) in
    let has_k = delta_on && Hashtbl.mem m.m_kwanted index
                && (match t with YA (YT (a :: b :: _)) -> kty a && kty b | _ -> false) in
    let kb = kmax * 16 in
    let extra = if has_k then 8 + kb else 0 in
    (match t with
     | YA (YT (a :: b :: _)) when has_k ->
         if Big_int_Z.int_of_big_int (sz (YT [a;b])) <> 16 then failwith "delta: key size";
         Hashtbl.replace m.m_kdefs index (a,b)
     | _ -> ());
    let serial = [c32 (m.m_free + 160); ld32 0] in
    let new_slot = alloc_into (N.of_nat (8 * (nkey + nr) + 24 + extra + (if chain_cap then 8 + 8 * chainmax else 0))) sp @
      [ILocalGet sp; i32c (z (16 + extra)); IBin (I32,BAdd0); ILocalSet sp;
       i32c entry; ILocalGet sp; st32 0; i32c entry] @ epoch @ [st32 4] @
      (if chain_cap then [ILocalGet sp; i32c (z 0); IStore (I32,None,z (8 * (nkey + nr) + 8))] else []) in
    let eqd = k + nr + 5 in
    let did = k + nr + 7 and kacc = k + nr + 8 and kn = k + nr + 9 and ds = k + nr + 10
    and tmp = k + nr + 11 and tmp2 = k + nr + 12 and ko = k + nr + 13 in
    let base2 = k + 2 * nr + 13 in
    let chained = base2 and cP = base2 + 1 and bP = base2 + 2 and cA = base2 + 3 and bA = base2 + 4
    and wA = base2 + 5 and wP = base2 + 6 in
    (* a changed result: this step, keys not yet computed *)
    let unknown = [g sp; c32 20; sub; c32 (kmax + 2); st32 0] in
    let mark = if not has_k then [] else
      [g eqd; IEqz I32; IIf0 (None,
        [g sp; c32 24; sub] @ serial @ [st32 0] @
        (* a spliced result already wrote its changed keys *)
        (if outkey then [g chained; IEqz I32; IIf0 (None,unknown,[])] else unknown),[])] in
    let pad = match dplan with Some _ -> [c32 0; c32 0; c32 0] | None -> [] in
    let attempt,c = match dplan, equal with
      | Some ((a,b),kdeps,fks), Some eq ->
          m.m_delta <- m.m_delta + 1;
          if fks <> [] then m.m_fk <- m.m_fk + 1;
          let fkx = List.map (fun (x,_,_,_) -> x) fks in
          let union,c = fn_cached "union" (YT [a;b]) (fun () -> union_fn a b) lib c in
          let cref = ref c in
          (* per global read: its type, keys, first parameter, offset in the slot *)
          let _,_,info = List.fold_left2 (fun (n,off,acc) gl ks ->
            let t,_ = List.nth gs gl in
            let bytes = List.fold_left (fun s -> function KArr _ -> s + 16 | _ -> s + 8) 0 ks in
            n + nflat t, off + bytes, (gl,t,ks,n,off) :: acc) (0,0,[]) used keys_per in
          let info = List.rev info in
          let changed (_,_,ks,_,off) =
            let _,code = List.fold_left (fun (off,code) key ->
              let or_ = if code = [] then [] else [IBin (I32,BOr)] in
              match key with
              | KVer j -> off+8, code @ [i32c (ver_addr m j); ld32 0] @ load I32 off @ [IRel (I32,RNe)] @ or_
              | KWord (vt,l) -> off+8, code @ [g l] @ load vt off @ [IRel (vt,RNe)] @ or_
              | KArr (ptr,len) ->
                  off+16, code @ [g len] @ load I32 (off+8) @ [IRel (I32,RNe);
                    g len; c32 0; IRel (I32,RNe); g ptr] @ load I32 off @
                    [IRel (I32,RNe); IBin (I32,BAnd); IBin (I32,BOr)] @ or_)
              (off,[]) ks in
            if code = [] then [c32 0] else code in
          let old_args = List.concat_map (fun (_,t,ks,n,off) ->
            match ks with
            | [KVer _] -> get_vars n (nflat t)
            | _ ->
                snd (List.fold_left (fun (off,code) key -> match key with
                  | KWord (vt,_) -> off+8, code @ load vt off
                  | KArr _ -> off+16, code @ load I32 off @ load I32 (off+8)
                  | KVer _ -> off+8, code) (off,[]) ks)) info in
          let full_checks = List.concat_map (fun ((gl,_,_,_,_) as i) ->
            if List.mem gl kdeps || List.mem gl fkx then [] else changed i @ [IBrIf 0]) info in
          let find gl = List.find (fun (g',_,_,_,_) -> g' = gl) info in
          let out = [g kacc; c32 (2 * kb); IBin (I32,BAdd0)] in
          let foreign = List.concat_map (fun (x,t,i,j) ->
            let ((_,tx,_,nx,offx) as ix) = find x and ((_,tt,_,nt,offt) as it) = find t in
            let di = x - m.m_ni - m.m_ns in
            let dentry = Big_int_Z.add_big_int m.m_dir (z (8 * di)) in
            let rowx = match tx with YA r -> r | _ -> failwith "delta: table type" in
            let rowt = match tt with YA r -> r | _ -> failwith "delta: table type" in
            let diff,c' = fn_cached "diff" rowx (fun () ->
              match key_ty x with Some (ax,bx) -> diff_fn rowx ax bx | None -> failwith "delta: key") lib !cref in
            let scan,c' = fn_cached (Printf.sprintf "scan %d %d" i j) rowt (fun () -> scan_fn rowt i j a b) lib c' in
            cref := c';
            let kbuf = [g ds; c32 (24 + kb); sub] in
            let add_keys depth rows =
              rows @ kbuf @ [g tmp] @ out @ [ICall scan; st tmp2;
               g tmp2; c32 kmax; IRel (I32,RGtU); IBrIf depth;
               g kacc; g kn] @ out @ [g tmp2; ICall union; st kn;
               g kn; c32 kmax; IRel (I32,RGtU); IBrIf depth] in
            changed ix @ [IIf0 (None,
              [i32c dentry; ld32 4] @ epoch @ [IRel (I32,RNe); IBrIf 1;
               i32c dentry; ld32 0; st ds;
               g ds; c32 24; sub; ld32 0] @ serial @ [IRel (I32,RNe); IBrIf 1;
               g ds; c32 20; sub; ld32 0; st tmp;
               g tmp; c32 (kmax + 2); IRel (I32,REq);
               IIf0 (None,
                 load I32 offx @ load I32 (offx+8) @
                 [g nx; g (nx+1)] @ kbuf @ [ICall diff; st tmp;
                  g ds; c32 20; sub; g tmp; st32 0],[]);
               g tmp; c32 kmax; IRel (I32,RGtU); IBrIf 1] @
              add_keys 1 [g nt; g (nt+1)] @
              changed it @ [IIf0 (None,add_keys 2 (load I32 offt @ load I32 (offt+8)),[])],[])]) fks in
          let keyed = List.concat_map (fun ((gl,t,_,n,off) as i) ->
            if not (List.mem gl kdeps) then [] else
            let di = gl - m.m_ni - m.m_ns in
            let dentry = Big_int_Z.add_big_int m.m_dir (z (8 * di)) in
            let rowt = match t with YA r -> r | _ -> failwith "delta: table type" in
            let diff,c' = fn_cached "diff" rowt (fun () -> diff_fn rowt a b) lib !cref in
            cref := c';
            changed i @ [IIf0 (None,
              [i32c dentry; ld32 4] @ epoch @ [IRel (I32,RNe); IBrIf 1;
               i32c dentry; ld32 0; st ds;
               g ds; c32 24; sub; ld32 0] @ serial @ [IRel (I32,RNe); IBrIf 1;
               g ds; c32 20; sub; ld32 0; st tmp;
               g tmp; c32 (kmax + 2); IRel (I32,REq);
               IIf0 (None,
                 load I32 off @ load I32 (off+8) @
                 [g n; g (n+1); g ds; c32 (24 + kb); sub; ICall diff; st tmp;
                  g ds; c32 20; sub; g tmp; st32 0],[]);
               g tmp; c32 kmax; IRel (I32,RGtU); IBrIf 1;
               g kacc; g kn; g ds; c32 (24 + kb); sub; g tmp; ICall union; st kn;
               g kn; c32 kmax; IRel (I32,RGtU); IBrIf 1],[])]) info in
          let code =
            [IBlock (None,
               full_checks @
               [c32 (3 * kb); ICall 0; st kacc; c32 0; st kn] @ keyed @ foreign @ tally 2 @
               old_args @ [g kacc; g kn; c32 1; ICall inner] @ set_vars ko nr @
               get_vars 0 np @ [g kacc; g kn; c32 1; ICall inner] @ set_vars k nr @
               get_vars ko nr @ get_vars k nr @ eq @
               [IIf0 (None,
                  tally 3 @ load_result @ [c32 1; st eqd; c32 1; st did; g hp; IGlobalSet 0],
                  (match t with
                   | YA rowt when outkey ->
                       let splice,c' = fn_cached "splice" rowt (fun () -> splice_fn rowt) lib !cref in
                       cref := c';
                       let ld off = ILoad (I32,None,z off) and sto off = IStore (I32,None,z off) in
                       let add = IBin (I32,BAdd0) and mul = IBin (I32,BMul0) in
                       let heads = m.m_free in
                       let rowsz = Big_int_Z.int_of_big_int (sz rowt) in
                       let slot = k + nr and cnt = k + nr + 1 and szl = k + nr + 2 and cls = k + nr + 3
                       and blk = k + nr + 4 and szp = k + nr + 6 in
                       (* a row among the base facts could also be derived: only without base facts *)
                       let base_checks = List.concat_map (fun (gl,_,_,n,_) ->
                         if List.mem gl bases then [g (n+1); IBrIf 1] else []) info in
                       let chain_try =
                         if not chain_cap then [] else begin
                         let fixi,c' = fix_fn lib t !cref in
                         let sizei,c' = size_fn lib t c' in
                         cref := c';
                         let kdiff, krebase =
                           if not has_k then [], [] else begin
                             let ra,rb = match rowt with
                               | YT (ra :: rb :: _) -> ra,rb
                               | _ -> failwith "delta: row type" in
                             let diff,c' = fn_cached "diff" rowt (fun () -> diff_fn rowt ra rb) lib !cref in
                             let reb,c' = fn_cached "rebase" rowt (fun () -> rebase_fn rowt ra rb) lib c' in
                             cref := c';
                             (* the changed rows are those in one partial and not the other *)
                             get_vars ko nr @ get_vars k nr @ [g sp; c32 (24 + kb); sub; ICall diff; st tmp;
                              g sp; c32 20; sub; g tmp; st32 0],
                             [g tmp; c32 kmax; IRel (I32,RLeU);
                              IIf0 (None,[g sp; c32 (24 + kb); sub; g tmp] @ get_vars k nr @ push_old @ [ICall reb],[])]
                           end in
                         let class_of size cl =
                           [c32 5; st cl;
                            IBlock (None,[ILoop (None,
                              [c32 1; g cl; IBin (I32,BShl); g size; IRel (I32,RGeU); IBrIf 1;
                               g cl; c32 1; add; st cl; IBr 0])])] in
                         let head cl = [c32 heads; g cl; c32 4; mul; add] in
                         let success =
                           (* take the blocks off their free lists *)
                           [g szp; c32 0; IRel (I32,RNe); g cP; g cA; IRel (I32,REq); IBin (I32,BAnd);
                            IIf0 (None,
                              head cA @ [g bP; ld 0; sto 0],
                              head cA @ [g bA; ld 0; sto 0;
                               g szp; IIf0 (None,head cP @ [g bP; ld 0; sto 0],[])])] @
                           kdiff @
                           (* the new partial, with what it points to, into its own block *)
                           [g szp; IIf0 (None,
                              [g bP; IGlobalSet 2; c32 0; IGlobalSet 4;
                               g slot; g slot; c32 8; add; ICall fixi] @
                              load_at slot (N.of_nat 8) t @ set_vars k nr,[])] @
                           push_old @ get_vars ko nr @ get_vars k nr @ [g bA; ICall splice] @ set_vars k nr @
                           krebase @
                           (* the old block: kept in the chain when it holds strings, else freed *)
                           [g sp; ld boff; st blk;
                            g blk; IIf0 (None,
                              [g sp; ld (boff + 8); IEqz I32;
                               IIf0 (None,
                                 [g sp; g blk; sto (boff + 16);
                                  g sp; g sp; ld (boff + 4); sto (boff + 20);
                                  g sp; c32 1; sto (boff + 8)],
                                 [g sp; c32 16; sub; st tmp2;
                                  g tmp2; g blk; sto 0;
                                  g tmp2; g sp; ld (boff + 4); sto 4;
                                  g tmp2; c32 (heads + 128); ld 0; sto 8;
                                  c32 (heads + 128); g sp; sto 0])],[]);
                            g szp; IIf0 (None,
                              [g sp; g sp; ld (boff + 8); c32 8; mul; add; st cnt;
                               g cnt; g bP; sto (boff + 16);
                               g cnt; g cP; sto (boff + 20);
                               g sp; g sp; ld (boff + 8); c32 1; add; sto (boff + 8)],[]);
                            g bA; st blk; g cA; st cls;
                            c32 1; st chained; c32 1; st did; g hp; IGlobalSet 0;
                            c32 (heads + 152); c32 (heads + 152); ld 0; c32 1; add; sto 0] in
                         load I32 (roff 1) @ [g (k+1); add; c32 rowsz; mul; st szl;
                          g szl; IIf0 (None,
                            class_of szl cA @
                            [c32 0; st szp; c32 0; st cP; c32 0; st bP;
                             g (k+1); IIf0 (None,
                               [c32 16; ICall 0; st slot] @ store_at slot (z 0) t k @
                               [g slot; c32 8; add; g slot; c32 8; IMemCopy; g slot; ICall sizei; st szp],[]);
                             g szp; IIf0 (None,class_of szp cP,[])] @
                            head cA @ [ld 0; st bA;
                             g szp; IIf0 (None,
                               [g cP; g cA; IRel (I32,REq);
                                IIf0 (None,[g bA; IIf0 (None,[g bA; ld 0; st bP],[])],head cP @ [ld 0; st bP])],[]);
                             g bA; c32 0; IRel (I32,RNe);
                             g szp; IEqz I32; g bP; c32 0; IRel (I32,RNe); IBin (I32,BOr); IBin (I32,BAnd);
                             g sp; ld (boff + 8); c32 (chainmax - 1); IRel (I32,RLtU); IBin (I32,BAnd);
                             IIf0 (None,success,[g cA; st wA; g cP; st wP])],[])]
                         end in
                       base_checks @ chain_try @
                       [g chained; IEqz I32; IIf0 (None,
                          push_old @ get_vars ko nr @ get_vars k nr @
                          load I32 (roff 1) @ [g (k+1); add; c32 rowsz; mul; ICall 0; ICall splice] @ set_vars k nr @
                          [c32 1; st did],[])]
                   | _ -> []))]);
             g did; IEqz I32; IIf0 (None,[g hp; IGlobalSet 0],[])] in
          [g valid; IIf0 (None,code,[])], !cref
      | _ -> [],c in
    let seed =
      if not chain_cap then [] else
      let heads = m.m_free in
      let head cl = [c32 heads; g cl; c32 4; IBin (I32,BMul0); IBin (I32,BAdd0)] in
      List.concat_map (fun (w,twice) ->
        [g w; IIf0 (None,
           head w @ [ILoad (I32,None,z 0); IEqz I32] @ twice @
           [IIf0 (None,
              [c32 1; g w; IBin (I32,BShl); ICall 0; st tmp;
               g tmp] @ head w @ [ILoad (I32,None,z 0); IStore (I32,None,z 0)] @
              head w @ [g tmp; IStore (I32,None,z 0)],[])],[])])
        [wA,[]; wP,[g wP; g wA; IRel (I32,REq); IBin (I32,BOr)]] in
    let body =
      [i32c entry; ld32 4] @ epoch @ [IRel (I32,REq); ILocalSet valid;
       IBlock (None,
         [IBlock (None,
            [ILocalGet valid; IEqz I32; IBrIf 0; i32c entry; ld32 0; ILocalSet sp] @
            compare @ load_result @ [IBr 1]);
          IGlobalGet 0; ILocalSet hp] @ attempt @
         [g did; IEqz I32; IIf0 (None,
            tally 0 @ get_vars 0 np @ pad @ [ICall inner] @ set_vars k nr @
            [ILocalGet valid; IIf0 (None,cutoff,[])],[])] @ compact @
         [g chained; IEqz I32; IIf0 (None,own,[])] @ seed @
         [ILocalGet valid; IEqz I32; IIf0 (None,new_slot,[])] @
         store_key @ store_result @ store_block @ mark)] @ get_vars k nr in
    let wrapper = { fn_params = params; fn_results = rflat;
      fn_locals = [I32;I32;I32] @ rflat @ [I32;I32;I32;I32;I32;I32;I32] @ [I32;I32;I32;I32;I32;I32] @ rflat @
                  [I32;I32;I32;I32;I32;I32;I32];
      fn_body = body } in
    let wix,c = add_fn wrapper c in
    let kres,c = fresh0 t c in
    Some ((gs @ [t,kres], args @ [ICall wix] @ set_vars kres (nflat t)),c)

let definitions ?memo lib db gs defs c =
  (* Earlier entry points already refer to these function indices. *)
  let fixed = c.c_insts in
  let fixed_count = List.length fixed in
  (match memo with
   | Some m when delta_on ->
       List.iter (fun d ->
         match Delta_plan.plan d with
         | Ok pl ->
             List.iter (fun g -> Hashtbl.replace m.m_kwanted (g - m.m_ni - m.m_ns) ())
               (pl.Delta_plan.keyed @ List.map (fun (x,_,_,_) -> x) pl.Delta_plan.fks)
         | Error _ -> ()) defs
   | _ -> ());
  let rec go index gs chunks c = function
    | [] ->
        (match memo with
         | Some m ->
             Printf.eprintf "wasm memo: %d definitions memoized (%d without equality cutoff), %d not\n%!"
               m.m_done m.m_nocut m.m_skipped;
             if delta_on then Printf.eprintf "wasm delta: %d definitions re-evaluate by key (%d with foreign-key reads), %d relations track changed keys\n%!"
               m.m_delta m.m_fk (Hashtbl.length m.m_kdefs);
             Hashtbl.iter (fun name n -> Printf.eprintf "wasm memo type: %5d %s\n%!" n name) memo_types
         | None -> ());
        Some ((gs,List.concat (List.rev chunks)),c)
    | d::rest ->
        if Sys.getenv_opt "OL_WASM_COMPILE_TRACE" = Some "1" then
          Printf.eprintf "WASM compile definition %d/%d (%d locals, %d instances, %d data, %.1fs CPU)\n%!"
            index (List.length defs) (List.length c.c_locals) (List.length c.c_insts) (List.length c.c_data) (Sys.time ());
        let* (gs,code),c = definition ?memo index lib db gs d c in
        (* profiling build: trap before definition [limit-1] (word at memo base + 4; 0: never) *)
        let code = match memo with
          | Some m when Sys.getenv_opt "OL_WASM_MEMO_PROF" = Some "1" ->
              [i32c m.m_base; ld32 4; i32c (z (index+1)); IRel (I32,REq); IIf0 (None,[IUnreachable],[])] @ code
          | _ -> code in
        let chunks = code::chunks in
        let c,chunks = if index mod 50 = 49 then
          let tail = List.filteri (fun k _ -> k >= fixed_count) c.c_insts in
          let funcs,mapping,rewrite = unique_functions (inst_base lib + fixed_count) tail in
          Hashtbl.filter_map_inplace (fun _ ix -> Some (if ix < Array.length mapping then mapping.(ix) else ix)) fix_index;
          Hashtbl.filter_map_inplace (fun _ ix -> Some (if ix < Array.length mapping then mapping.(ix) else ix)) size_index;
          Hashtbl.filter_map_inplace (fun _ ix -> Some (if ix < Array.length mapping then mapping.(ix) else ix)) delta_fns;
          {c with c_insts=fixed @ funcs}, List.map (List.map rewrite) chunks
          else c,chunks in
        go (index+1) gs chunks c rest in
  go 0 gs [] c defs
let fn params results c body =
  { fn_params = params; fn_results = results;
    fn_locals = List.filteri (fun k _ -> k >= List.length params) (local_types c);
    fn_body = body }

let tick_entry lib db p ins outs =
  let (gs, pro), c0 = in_globals 0 ins (with_locals empty [I32]) in
  let* (gs, defs), c1 = definitions lib db gs p.gp_defs c0 in
  let* (rt, main), c2 = cexp0 lib db gs [] p.gp_main c1 in
  match rt with
  | YT ts when List.length ts = List.length outs ->
      let kr, c3 = fresh_vt I32 c2 in
      let* (epi, kh), c4 = rows_epi kr ts outs c3 in
      Some (fn [I32] [I32] c4 (pro @ defs @ main @ [ILocalSet kr] @ epi @ [ILocalGet kh]), c4)
  | _ -> None

let step_entry ?memo_base lib db p ins sts outs c00 =
  let (gi, pro), c0 = in_globals 0 ins (with_locals c00 [I32]) in
  let (gt, pro'), c1 = tab_globals 0 sts c0 in
  let counts, c2 = fresh_i32s (List.length sts) c1 in
  let memo, c2 = match memo_base with
    | None -> None, c2
    | Some base ->
        let sp, c = fresh_vt I32 c2 in
        let valid, c = fresh_vt I32 c in
        let hp, c = fresh_vt I32 c in
        let ns = List.length sts in
        Some { m_base = base; m_ni = List.length ins; m_ns = ns;
               m_dir = Big_int_Z.add_big_int base (z (8 + 8 * ((ns + 1) / 2)));
               m_free = Big_int_Z.int_of_big_int base + 8 + 8 * ((ns + 1) / 2) + 8 * List.length p.gp_defs;
               m_sp = sp; m_valid = valid; m_hp = hp; m_kdefs = Hashtbl.create 64; m_delta = 0; m_fk = 0; m_kwanted = Hashtbl.create 64; m_done = 0; m_skipped = 0; m_nocut = 0 }, c in
  let* (gs, defs), c3 = definitions ?memo lib db (gi @ gt) p.gp_defs c2 in
  let* (rt, main), c4 = cexp0 lib db gs [] p.gp_main c3 in
  match rt with
  | YT ts when List.length ts = List.length outs + List.length sts ->
      let tables = List.filteri (fun k _ -> k >= List.length outs) ts in
      if not (List.for_all tab_type_ok (List.combine tables sts) && List.for_all row_size_ok sts) then None else
      let kr, c5 = fresh_vt I32 c4 in
      let kf, c6 = fresh_vt I32 c5 in
      let* (epi, kh), c7 = rows_epi kr ts outs c6 in
      let offsets = List.filteri (fun k _ -> k >= List.length outs) (offsets (z 0) ts) in
      let* tabs = tabs_out kr kf 0 tables offsets in
      (* a state table changed exactly when the step reports additions or deletions for it *)
      let versions = match memo with
        | None -> []
        | Some m ->
            let ns = List.length sts in
            let no = List.length outs - 2 * ns in
            List.concat (List.init ns (fun j ->
              [ILocalGet kh; ld32 (8 * (no + j) + 4); ILocalGet kh; ld32 (8 * (no + ns + j) + 4);
               IBin (I32,BOr);
               IIf0 (None,[i32c (ver_addr m j); i32c (ver_addr m j); ld32 0; i32c (z 1);
                           IBin (I32,BAdd0); st32 0],[])])) in
      let ktop, c7 = fresh_vt I32 c7 in
      let keep_before, keep_after =
        if compact_mode > 0 && memo <> None then [IGlobalGet 0; ILocalSet ktop], [ILocalGet ktop; IGlobalSet 1]
        else [], [IGlobalGet 0; IGlobalSet 1] in
      let ci, c7 = fresh_vt I32 c7 in
      let hd, c7 = fresh_vt I32 c7 in
      let tl, c7 = fresh_vt I32 c7 in
      let splice = match memo with
        | Some m when own_on ->
            let g x = ILocalGet x and st x = ILocalSet x and c32 n = IConst (I32,z n) in
            let add = IBin (I32,BAdd0) and sub = IBin (I32,BSub) and mul = IBin (I32,BMul0) in
            let pending = m.m_free + 128 in
            (* ci: a slot; hd: its superseded block; tl: that block's free-list head *)
            [c32 pending; ld32 0; st ci; c32 pending; c32 0; st32 0;
             IBlock (None,[ILoop (None,
               [g ci; IEqz I32; IBrIf 1;
                g ci; c32 16; sub; ld32 0; st hd;
                c32 m.m_free; g ci; c32 16; sub; ld32 4; c32 4; mul; add; st tl;
                g hd; g tl; ld32 0; st32 0;
                g tl; g hd; st32 0;
                g ci; c32 16; sub; ld32 8; st ci; IBr 0])]);
             c32 (m.m_free + 164); ld32 0; st ci; c32 (m.m_free + 164); c32 0; st32 0;
             IBlock (None,[ILoop (None,
               [g ci; IEqz I32; IBrIf 1;
                g ci; ld32 0; st hd;
                c32 m.m_free; g ci; ld32 4; c32 4; mul; add; st tl;
                g ci; g tl; ld32 0; st32 0;
                g tl; g ci; st32 0;
                g hd; st ci; IBr 0])])]
        | _ -> [] in
      Some (fn [I32] [I32] c7
        (pro @ pro' @ counts_pro 0 counts @ splice @
         (match memo with
          | Some m -> [i32c (z (m.m_free + 160)); i32c (z (m.m_free + 160)); ld32 0; i32c (z 1); IBin (I32,BAdd0); st32 0]
          | None -> []) @ defs @ keep_before @ main @
         [ILocalSet kr; IConst (I32, z 0); ILocalSet kf] @ epi @ tabs @ versions @
         keep_after @ [ILocalGet kh]), c7)
  | _ -> None

let dump_entry lib db p sts c00 =
  let (gs, pro), c0 = tab_globals 0 sts (with_locals c00 []) in
  let* (gs, defs), c1 = definitions lib db gs p.gp_defs c0 in
  let* (rt, main), c2 = cexp0 lib db gs [] p.gp_main c1 in
  match rt with
  | YT ts when List.length ts = List.length sts ->
      let kr, c3 = fresh_vt I32 c2 in
      let* (epi, kh), c4 = rows_epi kr ts sts c3 in
      Some (fn [] [I32] c4 (pro @ defs @ main @ [ILocalSet kr] @ epi @ [ILocalGet kh]), c4)
  | _ -> None

let deduplicate m =
  let funcs,mapping,_ = unique_functions 0 m.wm_funcs in
  {m with wm_funcs=funcs;
    wm_exports=List.map (function name,EFunc k -> name,EFunc mapping.(k) | e -> e) m.wm_exports}

let module_of lib db c suffix carried exports =
  let top = round8 (Big_int_Z.add_big_int db (z (List.length c.c_data))) in
  let first = 1 + List.length lib.pl_funcs + List.length c.c_insts in
  let m = { wm_funcs = alloc :: lib.pl_funcs @ c.c_insts @ suffix top;
    wm_globals = List.init (if carried then 2 else 1)
      (fun _ -> { gl_type = I32; gl_mut = true; gl_init = top });
    wm_mem_min = Big_int_Z.succ_big_int (Big_int_Z.div_big_int top (z 65536));
    wm_mem_max = None; wm_data = [{ d_offset = db; d_bytes = c.c_data }];
    wm_exports = ["memory", EMem; "hp", EGlobal 0; "alloc", EFunc 0] @
      List.mapi (fun k name -> name, EFunc (first + k)) exports } in
  (* Profiling uses function positions as counter slots. *)
  if Option.fold ~none:false ~some:(fun s -> String.contains s 'p') (Sys.getenv_opt "OL_WASM_VARIANT")
  then m else
    let m = deduplicate m in
    if Sys.getenv_opt "OL_WASM_NOCOMPACT" = Some "1" || Sys.getenv_opt "OL_WASM_COMPACT" = Some "0"
    then m else {m with wm_funcs=List.map Local_alloc.compact m.wm_funcs}

let tick lib nt p ins outs =
  let db = heap_base nt in
  let* f, c = tick_entry lib db p ins outs in
  Some (module_of lib db c (fun top -> [reset_func top; f]) false ["reset"; "tick"])

(* ---- EXPERIMENT (unproved): narrow a join's index range by its later key
   columns (OL_WASM_NARROW=1). The generator searches a sorted table by its
   first column only and tests the other key columns row by row:
     range(bsearch(g; k0); bsearchU(g; k0); acc;
           let row = get(g; i) in if row.0 = k0 then if row.1 = k1 then ... else acc)
   With few distinct first-column values that loop visits most of the table.
   The rows of a sorted table that agree on columns 0..j are contiguous, so the
   bounds are narrowed by binary searches on columns 1.. within the range. The
   body keeps its tests: the rewrite only skips rows whose tests fail. ---- *)
let narrow_on = Sys.getenv_opt "OL_WASM_NARROW" = Some "1"
let narrow_count = ref 0
let rec map_ge f e =
  let r = map_ge f in
  f (match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail -> e
  | XLet0 (a,b) -> XLet0 (r a,r b)
  | XGLet (a,b) -> XGLet (r a,r b)
  | XCons (a,b) -> XCons (r a,r b)
  | XWith (es,b) -> XWith (List.map r es,r b)
  | XIf0 (a,b,c) -> XIf0 (r a,r b,r c)
  | XCase (a,b,c) -> XCase (r a,r b,r c)
  | XMatchL (a,b,c) -> XMatchL (r a,r b,r c)
  | XFoldR (a,b,c) -> XFoldR (r a,r b,r c)
  | XRange (a,b,c,d) -> XRange (r a,r b,r c,r d)
  | XWhile (a,b,c,d) -> XWhile (r a,r b,r c,r d)
  | XTup es -> XTup (List.map r es)
  | XPrim (p,es) -> XPrim (p,List.map r es)
  | XProj (n,i,a) -> XProj (n,i,r a)
  | XInl a -> XInl (r a)
  | XInr a -> XInr (r a))
(* a key expression of the loop body, as seen outside the loop (three binders up) *)
let rec lower3 = function
  | XVar k -> if k >= 3 then Some (XVar (k-3)) else None
  | (XConst _ | XGlob _) as e -> Some e
  | XProj (n,i,a) -> Option.map (fun a -> XProj (n,i,a)) (lower3 a)
  | _ -> None
(* ---- EXPERIMENT (unproved): OL_WASM_BCACHE (default on with the memo; 0 off).
   A lookup's first key column is often a string with few distinct values, and
   finding its range costs two binary searches of string comparisons per
   lookup. Each lookup site has a cell with the range it found last; the cell
   is used only after checking, against the table, that it is exactly the
   range of the key now asked for (the rows at both ends hold the key, the
   rows just outside do not), so a stale cell is never trusted. ---- *)
let bcache_on = memo_on && Sys.getenv_opt "OL_WASM_BCACHE" <> Some "0"
let cell_base = ref 0
let narrow_range = function
  | XRange ((XLet0 (k1,XPrim (PBsearch (_,false),[XGlob g1;XVar 0])) as lo),
            (XLet0 (k2,XPrim (PBsearch (_,true),[XGlob g2;XVar 0])) as hi),
            init, (XLet0 (XPrim (PGet,[XGlob g3;XVar 0]),chain) as body))
    when g1 = g2 && g2 = g3 && k1 = k2 ->
      let rec keys j = function
        | XIf0 (XPrim (PBin OEq,[XProj (_,c,XVar 0);e]),next,XVar 2) when c = j ->
            if j = 0 then keys 1 next else
            (match lower3 e with Some e -> e :: keys (j+1) next | None -> [])
        | _ -> [] in
      (match keys 0 chain with
       | [] -> XRange (lo,hi,init,body)
       | ks ->
           incr narrow_count;
           let cell = Delta_plan.next_site () in
           if bcache_on then
             (* both ends from one search; the range's own parts move under its binder *)
             (match Oc_core.ren (fun i -> i + 1) (XRange (XNil,XNil,init,body)) with
              | XRange (_,_,init,body) ->
                  XLet0 (XPrim (PBsearch (4000 + List.length ks,false),[XGlob g1;cell;k1] @ ks),
                    XRange (XProj (2,0,XVar 0),XProj (2,1,XVar 0),init,body))
              | _ -> assert false)
           else
           let bound upper = XPrim (PBsearch (1000 + List.length ks,upper),[XGlob g1;lo;hi] @ ks) in
           XRange (bound false,bound true,init,body))
  | e -> e
let narrow_fn cols upper kts =
  let g k = ILocalGet k and st k = ILocalSet k and c32 n = IConst (I32,z n) in
  Oc_core.mkfn ([I32;I32;I64;I64] @ List.concat_map flat0 kts) [I64] (fun c ->
    let lo,c = Oc_core.fresh_vt I32 c in
    let hi,c = Oc_core.fresh_vt I32 c in
    let a,c = Oc_core.fresh_vt I32 c in
    let b,c = Oc_core.fresh_vt I32 c in
    let mid,c = Oc_core.fresh_vt I32 c in
    let x,c = Oc_core.fresh_vt I32 c in
    let size = Big_int_Z.int_of_big_int (sz (YT cols)) in
    let offs = offsets (z 0) cols in
    let rec columns j param kts c = match kts with
      | [] -> [],c
      | kt :: rest ->
          (match List.nth_opt cols j, List.nth_opt offs j with
           | Some ct, Some off when gty_eqb ct kt ->
               let (spill,y),c = Oc_core.spill kt param c in
               let cmp,c = Oc_core.cmp_code ct x y c in
               (* a := the first index in [a,b) whose field is not below the key *)
               let search inclusive =
                 [IBlock (None,[ILoop (None,
                    [g a; g b; IRel (I32,RGeU); IBrIf 1;
                     g a; g b; IBin (I32,BAdd0); c32 1; IBin (I32,BShrU); st mid;
                     g 0; g mid; c32 size; IBin (I32,BMul0); IBin (I32,BAdd0);
                     IConst (I32,Z.of_N off); IBin (I32,BAdd0); st x] @ cmp @
                    [c32 0; IRel (I32,if inclusive then RLeS else RLtS);
                     IIf0 (None,[g mid; c32 1; IBin (I32,BAdd0); st a],[g mid; st b]);
                     IBr 0])])] in
               let code = spill @
                 [g lo; st a; g hi; st b] @ search false @ [g a; st lo;
                  g hi; st b] @ search true @ [g a; st hi] in
               let more,c = columns (j+1) (param + nflat kt) rest c in
               code @ more, c
           | _ -> [],c) in
    let code,c = columns 1 4 kts c in
    ([g 2; IWrap; st lo; g 3; IWrap; st hi] @ code @ [g (if upper then hi else lo); IExtendU], c))
(* (table, count, site, first key, later keys) -> the first (or one past the
   last) row with those keys *)
let bcache_fn ?(pair=false) cols upper k1t kts =
  let g k = ILocalGet k and st k = ILocalSet k and c32 n = IConst (I32,z n) in
  let add = IBin (I32,BAdd0) and sub = IBin (I32,BSub) and mul = IBin (I32,BMul0) in
  let ld off = ILoad (I32,None,z off) and sto off = IStore (I32,None,z off) in
  Oc_core.mkfn ([I32;I32;I64] @ flat0 k1t @ List.concat_map flat0 kts) (if pair then [I32] else [I64]) (fun c ->
    let fresh c = Oc_core.fresh_vt I32 c in
    let lo,c = fresh c in let hi,c = fresh c in let a,c = fresh c in let b,c = fresh c in
    let mid,c = fresh c in let x,c = fresh c in let cell,c = fresh c in let ok,c = fresh c in
    let size = Big_int_Z.int_of_big_int (sz (YT cols)) in
    let offs = offsets (z 0) cols in
    let (spill1,y1),c = Oc_core.spill k1t 3 c in
    let cmp1,c = Oc_core.cmp_code (List.hd cols) x y1 c in
    let row ix = ix @ [c32 size; mul; g 0; add; st x] in
    let is_key ix = row ix @ cmp1 @ [IEqz I32] in
    let search cmp inclusive =
      [IBlock (None,[ILoop (None,
         [g a; g b; IRel (I32,RGeU); IBrIf 1;
          g a; g b; add; c32 1; IBin (I32,BShrU); st mid] @ cmp @
         [c32 0; IRel (I32,if inclusive then RLeS else RLtS);
          IIf0 (None,[g mid; c32 1; add; st a],[g mid; st b]);
          IBr 0])])] in
    let first = row [g mid] @ cmp1 in
    let rec columns j param kts c = match kts with
      | [] -> [],c
      | kt :: rest ->
          (match List.nth_opt cols j, List.nth_opt offs j with
           | Some ct, Some off when gty_eqb ct kt ->
               let (spill,y),c = Oc_core.spill kt param c in
               let cmp,c = Oc_core.cmp_code ct x y c in
               let field = [g 0; g mid; c32 size; mul; add; IConst (I32,Z.of_N off); add; st x] @ cmp in
               let code = spill @
                 [g lo; st a; g hi; st b] @ search field false @ [g a; st lo;
                  g hi; st b] @ search field true @ [g a; st hi] in
               let more,c = columns (j+1) (param + nflat kt) rest c in
               code @ more, c
           | _ -> [],c) in
    let code,c = columns 1 (3 + nflat k1t) kts c in
    (spill1 @
     [c32 !cell_base; g 2; IWrap; c32 8; mul; add; st cell;
      g cell; ld 0; st lo; g cell; ld 4; st hi; c32 0; st ok;
      g hi; g 1; IRel (I32,RLeU); g lo; g hi; IRel (I32,RLtU); IBin (I32,BAnd);
      IIf0 (None,
        is_key [g lo] @
        [IIf0 (None,
           is_key [g hi; c32 1; sub] @
           [IIf0 (None,
              [c32 1; st ok;
               g lo; IIf0 (None,is_key [g lo; c32 1; sub] @ [IIf0 (None,[c32 0; st ok],[])],[]);
               g hi; g 1; IRel (I32,RLtU);
               IIf0 (None,is_key [g hi] @ [IIf0 (None,[c32 0; st ok],[])],[])],[])],[])],[]);
      g ok; IEqz I32;
      IIf0 (None,
        [c32 0; st a; g 1; st b] @ search first false @ [g a; st lo;
         g 1; st b] @ search first true @ [g a; st hi;
         g cell; g lo; sto 0; g cell; g hi; sto 4],[])] @
     code @ (if pair then [c32 16; ICall 0; st x;
                              g x; g lo; IExtendU; IStore (I64,None,z 0);
                              g x; g hi; IExtendU; IStore (I64,None,z 8); g x] else [g (if upper then hi else lo); IExtendU]), c))
let narrow_lib lib = { lib with pl_inst = (fun p ats ->
  match p, ats with
  | PBsearch (n,_), YA (YT cols) :: YI :: k1t :: kts when n >= 4000 && cols <> [] ->
      Some (YT [YI;YI],bcache_fn ~pair:true cols false k1t kts)
  | PBsearch (n,upper), YA (YT cols) :: YI :: k1t :: kts when n >= 3000 && cols <> [] ->
      Some (YI,bcache_fn cols upper k1t kts)
  | PBsearch (n,_), ats when n >= 3000 ->
      Printf.eprintf "bcache: no instance for %s
%!" (String.concat " ; " (List.map gty_name ats)); None
  | PBsearch (n,upper), YA (YT cols) :: YI :: YI :: kts when n >= 1000 -> Some (YI,narrow_fn cols upper kts)
  | _ -> lib.pl_inst p ats) }

let step_entry_flat ~keep_view lib db p ins sts outs c00 =
  if not (List.for_all (List.for_all flat_col) outs) then None else
  let (gi, pro), c0 = in_globals 0 ins (with_locals c00 [I32]) in
  let (gt, pro'), c1 = tab_globals 0 sts c0 in
  let kcs, c2 = fresh_i32s (List.length sts) c1 in
  let* (gs, defs), c3 = definitions lib db (gi @ gt) p.gp_defs c2 in
  let* (rt, main), c4 = cexp0 lib db gs [] p.gp_main c3 in
  match rt with
  | YT ts when List.length ts = List.length outs + List.length sts ->
      let tgs = List.filteri (fun k _ -> k >= List.length outs) ts in
      if not (List.for_all tab_type_ok (List.combine tgs sts) && List.for_all row_size_ok sts) then None else
      let kr, c5 = fresh_vt I32 c4 in
      let kf, c6 = fresh_vt I32 c5 in
      let* (epi, kh), c7 = rows_epi kr ts outs c6 in
      let offs = List.filteri (fun k _ -> k >= List.length outs) (offsets (z 0) ts) in
      let* te = tabs_out kr kf 0 tgs offs in
      let kp, c8 = fresh_vt I32 c7 in
      let ke, c9 = fresh_vt I32 c8 in
      let ks, c10 = fresh_vt I32 c9 in
      let kl, c11 = fresh_vt I32 c10 in
      let kd, c12 = fresh_vt I32 c11 in
      let kq, c13 = fresh_vt I32 c12 in
      let pre_saves, mid_lows, keep_inner, c14 =
        if keep_view then
          let kps, c14 = fresh_i32s (List.length sts) c13 in
          saves 0 kps,
          keep_lows 0 kps tgs,
          deep_keeps 0 kf sts @ keep_tabs kp ke ks kl kd kf kq 0 (List.map no_ya tgs) sts,
          c14
        else
          [], [], keep_tabs kp ke ks kl kd kf kq 0 tgs sts, c13
      in
      let keep =
        [IGlobalGet 1; ILocalSet kd; IConst (I32, z 0); ILocalSet kf;
         IGlobalGet 1; ILocalGet 0; IRel (I32, RGtU);
         IIf0 (None, [IConst (I32, z 1); ILocalSet kf], []);
         ILocalGet kf; IEqz I32;
         IIf0 (None, keep_inner, [])]
      in
      let body =
        pre_saves @ pro @ pro' @ counts_pro 0 kcs @ defs @ main @
        [ILocalSet kr; IConst (I32, z 0); ILocalSet kf] @
        epi @ te @ mid_lows @ keep @
        [ILocalGet kf; IIf0 (None, [IGlobalGet 0; IGlobalSet 1], [ILocalGet kd; IGlobalSet 1]);
         ILocalGet kh]
      in
      Some (fn [I32] [I32] c14 body, c14)
  | _ -> None

(* Flat-boundary carried compiler with per-definition outlining and function
   deduplication. Keeps the exact carried gap/low-water epilogue of
   [Oc_core.compile_carried]/[Oc_core.compile_carried_v] so in-module reclaim
   and carried-region growth bounds remain active, while avoiding the monolithic
   step() function that causes large Cranelift compile-time memory spikes. *)
let carried_flat ~keep_view lib step load dump ins sts dsts outs =
  if not (List.for_all (List.for_all flat_col) dsts) then None else
  let db = heap_base (List.length sts) in
  let* fs, c1 = step_entry_flat ~keep_view lib db step ins sts outs empty in
  let* fl, c2 = cload lib db load sts c1 in
  let* fd, c3 = dump_entry lib db dump dsts c2 in
  Some (module_of lib db c3 (fun top -> [reset_carried; clear_func top; fl; fs; fd]) true
    ["reset"; "clear"; "load"; "step"; "dump"])

let carried lib step load dump ins sts outs =
  Delta_plan.bcache := bcache_on && narrow_on;
  let lib,step = if not narrow_on then lib,step else begin
    let step = { gp_defs = List.map (map_ge narrow_range) step.gp_defs; gp_main = map_ge narrow_range step.gp_main } in
    Printf.eprintf "wasm narrow: %d join ranges narrowed by later key columns\n%!" !narrow_count;
    narrow_lib lib, step end in
  (* The step's result tuple decodes every output relation and computes every
     state table's additions and deletions. As definitions those are memoized
     like the rest; the tuple is then only references. *)
  let step = match step.gp_main with
    | XTup es when memo_on && Sys.getenv_opt "OL_WASM_HOIST" <> Some "0" ->
        let first = List.length ins + List.length sts + List.length step.gp_defs in
        let more,es = List.fold_left (fun (more,es) e ->
          match e with
          | XGlob _ | XConst _ | XNil -> more, e :: es
          | _ -> e :: more, XGlob (first + List.length more) :: es) ([],[]) es in
        Printf.eprintf "wasm hoist: %d result components became definitions\n%!" (List.length more);
        { gp_defs = step.gp_defs @ List.rev more; gp_main = XTup (List.rev es) }
    | _ -> step in
  let base = heap_base (List.length sts) in
  cell_base := Big_int_Z.int_of_big_int base + memo_bytes (List.length sts) (List.length step.gp_defs) - 65536;
  let memo_base = if memo_on then Some base else None in
  (* the memo's epoch, table versions and directory sit below the static data *)
  let db = if memo_on then Big_int_Z.add_big_int base (z (memo_bytes (List.length sts) (List.length step.gp_defs))) else base in
  let* fs, c1 = step_entry ?memo_base lib db step ins sts outs empty in
  let* fl, c2 = cload lib db load sts c1 in
  let* fd, c3 = dump_entry lib db dump sts c2 in
  let clear top =
    let f = clear_func top in
    if not memo_on then f else
    let heads = Big_int_Z.int_of_big_int base + 8 + 8 * ((List.length sts + 1) / 2) + 8 * List.length step.gp_defs in
    { f with fn_body = [i32c base; i32c base; ld32 0; i32c (z 1); IBin (I32,BAdd0); st32 0;
                        i32c (z heads); i32c (z 0); i32c (z 256); IMemFill] @ f.fn_body } in
  let m = module_of lib db c3 (fun top -> [reset_carried; clear top; fl; fs; fd]) true
    ["reset"; "clear"; "load"; "step"; "dump"] in
  Some (if not (compact_mode > 0 && memo_on) then m else
    { m with wm_globals = m.wm_globals @
        List.init 3 (fun j -> { gl_type = I32; gl_mut = true;
          gl_init = if own_on && j = 1 then (List.hd m.wm_globals).gl_init else Big_int_Z.zero_big_int }) })
