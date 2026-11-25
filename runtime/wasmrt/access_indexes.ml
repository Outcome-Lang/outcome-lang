(* Secondary access paths for compiled delta queries. Select from the actual
   GIR guards, before dsub expands state scans. All index data, maintenance
   and lookups live in the module. *)
module Integer = Z
open Oc_core

let ( let* ) = Option.bind
let ints n = List.init n Fun.id
let zero = XConst (GI Integer.zero)
let integer z = XConst (GI z)
let bin op a b = XPrim (PBin op, [a; b])

type binding = Row | Accumulator | Column of int | Outer of ge | Unknown

let binding env = function
  | XVar j -> env j
  | XConst (GI _ as value) -> Outer (XConst value)
  | XProj (_, j, XVar i) when env i = Row -> Column j
  | _ -> Unknown

(* Follow guards whose failure returns the scan accumulator. XWith replaces
   its environment, whereas XLet extends it. Only constants and variables
   available before the scan are usable bounds. *)
let guards body =
  let rec collect env found = function
    | XLet0 (value, rest) ->
      let v = binding env value in
      if v = Unknown then found else collect (fun i -> if i = 0 then v else env (i-1)) found rest
    | XWith (args, rest) ->
      let args = Array.of_list (List.map (binding env) args) in
      collect (fun i -> if i < Array.length args then args.(i) else Unknown) found rest
    | XIf0 (XPrim (PBin op, [a;b]), rest, reject) when binding env reject = Accumulator ->
      let found = match op, binding env a, binding env b with
        | (OEq | OLe | OLt), Column j, Outer k -> (op,j,k) :: found
        | OEq, Outer k, Column j -> (op,j,k) :: found
        | _ -> found in
      collect env found rest
    | _ -> found in
  collect (function 0 -> Row | 1 -> Unknown | 2 -> Accumulator | i -> Outer (XVar (i-3))) [] body

type source = { name : rel; types : ty list; columns : int list; inputs : int list }
type scan = { store : access_store; source : source; key : ge;
              cutoff : (binop * ge) option; init : ge; body : ge }

(* The compiler emits either a full scan or an exact first-column range.
   Never widen a scan with other bounds, or substitute a different row
   number into a body that observes its iterator. *)
let scan tables = function
  | XRange (lo, hi, init, XLet0 (XPrim (PGet,[XGlob t; XVar 0]), body)) ->
    let* source = List.assoc_opt t tables in
    let columns = source.columns in
    let constraints_ = guards body in
    let lookup = match lo, hi with
      | XConst (GI z), XPrim (PLen,[XGlob t']) when Integer.equal z Integer.zero && t = t' ->
        List.find_map (function OEq,j,k when j > 0 -> Some (j,k) | _ -> None) constraints_
      | XLet0 (k,XPrim (PBsearch (_,false),[XGlob a;XVar 0])),
        XLet0 (k',XPrim (PBsearch (_,true),[XGlob b;XVar 0])) when a=t && b=t && k=k' ->
        Some (0,k)
      | _ -> None in
    let* j,key = lookup in
    let range = List.find_map (function
      | ((OLt | OLe) as op),i,v when i <> j -> Some (i,(op,v)) | _ -> None) constraints_ in
    if (j = 0 && range = None) || ren (fun i -> if i = 1 then 2 else i) body <> body then None
    else
      let leading = j :: (match range with None -> [] | Some (i,_) -> [i]) in
      let order = leading @ List.filter (fun i -> not (List.mem i leading)) (ints (List.length columns)) in
      let store = {access_src=source.name; access_types=source.types;
                   access_order=List.map (List.nth columns) order} in
      Some {store; source; key; cutoff=Option.map snd range; init; body}
  | _ -> None

(* All supported columns are integers. The lower bound of
   (key, cutoff, min_int, ...) excludes cutoff itself. For an inclusive
   bound use its successor, or the end of the key at max_int. *)
let selected_rows s base op limit =
  let ts = access_key_types s.store in
  let n = List.length ts in
  let rows t =
    let key_bound upper = XPrim (PBsearch (n,upper),[XGlob t; s.key]) in
    let lower v = XPrim (PRBsearch ts,[XGlob t; XTup (s.key :: v ::
      List.init (n-2) (fun _ -> integer int_min))]) in
    let upper = if op = OLt then lower limit else
      XIf0 (bin OEq limit (integer int_max),key_bound true,lower (bin OAdd limit (integer Integer.one))) in
    rlist t (key_bound false) upper in
  let overlay = XPrim (PMergeRows ts,[XPrim (PMinusRows ts,[rows base; rows (base+2)]); rows (base+1)]) in
  let empty t = bin OEq (XPrim (PLen,[XGlob t])) zero in
  (* The Wasm merge returns an array-backed list. Join the branches at a
     common table representation before the consumer folds the rows. *)
  XPrim (PToList,[XIf0 (XIf0 (empty (base+1),empty (base+2),gfalse),
    XPrim (PArr,[rows base]),XPrim (PArr,[overlay]))])

let read s base original =
  let order = s.store.access_order in
  let n = List.length order in
  let positions = List.mapi (fun i c -> c,i) order in
  let row = XTup (List.map (fun c -> XProj (n,List.assoc c positions,XVar 0)) s.source.columns) in
  (* Moving an equality column first preserves the relative order inside
     that key. A second ordering column can change it, so restore the
     original order before evaluating the original body. *)
  let run = match s.cutoff with
    | None ->
      let ov = {ov_b=base; ov_p=base+1; ov_m=base+2; ov_ts=access_key_types s.store} in
      let body = XLet0 (row,ren (fun i -> if i=0 then 0 else i+1) s.body) in
      oscan (if gsize body > ocap then OOnce else OFive) ov (Some n) s.key s.key s.init body
    | Some (op,limit) ->
      let body = ren (fun i -> if i < 2 then i else i-1) s.body in
      let original_rows = XFoldR (selected_rows s base op limit,XNil,XCons (row,XVar 1)) in
      XFoldR (XPrim (PSortRows s.source.types,[original_rows]),s.init,body) in
  (* A tick may supply facts for state or derived relations directly.
     Their transient rows occur in the ordinary relation, outside the index. *)
  XIf0 (ne_any s.source.inputs,original,run)

let generate ~pages fuel p codec =
  let ordered = iord_prog p in
  let q = ix_prog ordered in
  (* Equality on a non-leading column, or a deadline on an already keyed
     scan. Other programs can keep the codec the caller already built. *)
  let potential = ix_sel_by true ordered in
  let eligible s = List.for_all ((=) TInt) s.ixs_ts in
  let range_rule (r : rule) =
    List.exists (function LGuard (EBin ((OLt | OLe),_,_)) -> true | _ -> false) r.body in
  if not (List.exists eligible potential || List.exists (List.exists range_rule) ordered.strata)
     || (not pages && pspecs q <> []) then None else
  let states = states_of q in
  let existing = ix_sel_by false ordered in
  let rels = List.mapi (fun i r -> r,i) codec.gk_rels in
  let sources = List.filter_map (fun name ->
    let r,columns = match List.find_opt (fun s -> s.ixs_x=name) existing with
      | Some s -> s.ixs_r, ixperm s.ixs_c (ints (List.length s.ixs_ts))
      | None -> name,ints (List.length (Option.value (cols q.decls name) ~default:[])) in
    let* ts = Oc_core.cols q.decls r in
    if not (List.mem r states && ts <> [] && List.for_all ((=) TInt) ts) then None else
    let* source_input = List.assoc_opt r rels in
    let* view_input = List.assoc_opt name rels in
    let inputs = List.sort_uniq compare [source_input;view_input] in
    Some (name,{name=r; types=ts; columns; inputs})) codec.gk_rels in
  let tables ctx = List.filter_map (fun (r,s) -> Option.map (fun t -> t,s) (tabof ctx r)) sources in
  let found = ref [] in
  let discover ctx _ defs =
    let access = scan (tables ctx) in
    List.iter (fun e -> ignore (Structured_codegen.map_ge (fun x ->
      (match access x with Some s when not (List.mem s.store !found) -> found := s.store :: !found | _ -> ()); x) e)) defs;
    defs in
  if sources=[] || not (ix_hyg ordered) then None else
  let* _ = gendk_with [] discover fuel q in
  let stores = List.rev !found in
  if stores=[] then None else
  let rewrite ctx first defs =
    let slots = List.mapi (fun i s -> s,first + 3*i) stores in
    let access = scan (tables ctx) in
    List.map (Structured_codegen.map_ge (fun x -> match access x with
      | Some s -> read s (List.assoc s.store slots) x | None -> x)) defs in
  let* m = gendk_with stores rewrite fuel q in
  let* sts = gendk_sts q in
  let sts = sts @ List.concat_map (fun s -> let ts = access_key_types s in [ts;ts;ts]) stores in
  Some (q,m,sts,stores)
