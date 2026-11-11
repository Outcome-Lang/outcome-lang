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

(* Compile definitions as separate functions. Each receives only the globals
   it reads. This bounds temporary-local growth and leaves their initial values
   zero, exactly as in a fresh Wasm function. The enclosing entry retains just
   the definition results; primitives still use the extracted compiler. *)
let rec call lib db gs d c =
  let started = Sys.time () in
  let trace = Sys.getenv_opt "OL_WASM_COMPILE_TRACE" = Some "1" in
  let bytes = if trace then String.length (Marshal.to_string d [Marshal.No_sharing]) else 0 in
  if trace && bytes > 5000 then Printf.eprintf "WASM expression start %d bytes, %.1fs CPU\n%!" bytes started;
  let used = List.sort compare (List.filter (fun g -> g < List.length gs) (globs [] d)) in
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

let definition lib db gs d c =
  let* (t,code),c = call lib db gs d c in
  let k,c = fresh0 t c in
  Some ((gs @ [t,k], code @ set_vars k (nflat t)),c)

let definitions lib db gs defs c =
  (* Earlier entry points already refer to these function indices. *)
  let fixed = c.c_insts in
  let fixed_count = List.length fixed in
  let rec go index gs chunks c = function
    | [] -> Some ((gs,List.concat (List.rev chunks)),c)
    | d::rest ->
        if Sys.getenv_opt "OL_WASM_COMPILE_TRACE" = Some "1" then
          Printf.eprintf "WASM compile definition %d/%d (%d locals, %d instances, %d data, %.1fs CPU)\n%!"
            index (List.length defs) (List.length c.c_locals) (List.length c.c_insts) (List.length c.c_data) (Sys.time ());
        let* (gs,code),c = definition lib db gs d c in
        let chunks = code::chunks in
        let c,chunks = if index mod 50 = 49 then
          let tail = List.filteri (fun k _ -> k >= fixed_count) c.c_insts in
          let funcs,_,rewrite = unique_functions (inst_base lib + fixed_count) tail in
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

let step_entry lib db p ins sts outs c00 =
  let (gi, pro), c0 = in_globals 0 ins (with_locals c00 [I32]) in
  let (gt, pro'), c1 = tab_globals 0 sts c0 in
  let counts, c2 = fresh_i32s (List.length sts) c1 in
  let* (gs, defs), c3 = definitions lib db (gi @ gt) p.gp_defs c2 in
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
      Some (fn [I32] [I32] c7
        (pro @ pro' @ counts_pro 0 counts @ defs @ main @
         [ILocalSet kr; IConst (I32, z 0); ILocalSet kf] @ epi @ tabs @
         [IGlobalGet 0; IGlobalSet 1; ILocalGet kh]), c7)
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
    {m with wm_funcs=List.map Local_alloc.compact m.wm_funcs}

let tick lib nt p ins outs =
  let db = heap_base nt in
  let* f, c = tick_entry lib db p ins outs in
  Some (module_of lib db c (fun top -> [reset_func top; f]) false ["reset"; "tick"])

let carried lib step load dump ins sts outs =
  let db = heap_base (List.length sts) in
  let* fs, c1 = step_entry lib db step ins sts outs empty in
  let* fl, c2 = cload lib db load sts c1 in
  let* fd, c3 = dump_entry lib db dump sts c2 in
  Some (module_of lib db c3 (fun top -> [reset_carried; clear_func top; fl; fs; fd]) true
    ["reset"; "clear"; "load"; "step"; "dump"])
