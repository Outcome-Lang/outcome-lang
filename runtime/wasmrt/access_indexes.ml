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
type scan = { store : access_store; source : source; key : ge; keyed_scan : bool;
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
      Some {store; source; key; keyed_scan=(j = 0); cutoff=Option.map snd range; init; body}
  | _ -> None

let key_bound n t key upper = XPrim (PBsearch (n,upper),[XGlob t; key])

(* All supported columns are integers. The lower bound of
   (key, cutoff, min_int, ...) excludes cutoff itself. For an inclusive
   bound use its successor, or the end of the key at max_int. *)
let cutoff_bound ts t key op limit =
  let n = List.length ts in
  let lower v = XPrim (PRBsearch ts,[XGlob t; XTup (key :: v ::
      List.init (n-2) (fun _ -> integer int_min))]) in
  if op = OLt then lower limit else
    XIf0 (bin OEq limit (integer int_max), key_bound n t key true,
          lower (bin OAdd limit (integer Integer.one)))

let selected_rows s base op limit =
  let ts = access_key_types s.store in
  let rows t = rlist t (key_bound (List.length ts) t s.key false) (cutoff_bound ts t s.key op limit) in
  let overlay = XPrim (PMergeRows ts,[XPrim (PMinusRows ts,[rows base; rows (base+2)]); rows (base+1)]) in
  (* The Wasm merge returns an array-backed list. Join the branches at a
     common table representation before the consumer folds the rows. *)
  XPrim (PToList,[XIf0 (XIf0 (ktable_empty (base+1),ktable_empty (base+2),gfalse),
    XPrim (PArr,[rows base]),XPrim (PArr,[overlay]))])

(* Both paths implement the same fold. Choose before copying or sorting any
   matches. Count only this key when the original scan is already keyed. *)
let prefer_scan ~keyed ts base key op limit =
  let n = List.length ts in
  let base_start = key_bound n base key false in
  (* Keep the base's lower rank in local 0 for both counts. *)
  let key = ren succ key and limit = ren succ limit in
  let start t = if t = base then XVar 0 else key_bound n t key false in
  let matches t = bin OSub (cutoff_bound ts t key op limit) (start t) in
  let candidates t = if keyed then bin OSub (key_bound n t key true) (start t)
                     else XPrim (PLen,[XGlob t]) in
  let visible count =
    let pending t = XIf0 (ktable_empty t, zero, count t) in
    bin OAdd (bin OSub (count base) (pending (base+2))) (pending (base+1)) in
  (* The queue sweep crossed over between 5% and 10%. Divide the candidate
     count so the comparison also works at the integer limit. *)
  XLet0 (base_start,
    bin OLt (bin ODiv (visible candidates) (integer (Integer.of_int 16))) (visible matches))

let read s base original =
  let order = s.store.access_order in
  let n = List.length order in
  let positions = List.mapi (fun i c -> c,i) order in
  let row = XTup (List.map (fun c -> XProj (n,List.assoc c positions,XVar 0)) s.source.columns) in
  (* Moving an equality column first preserves the relative order inside
     that key. A second ordering column can change it, so restore the
     original order before evaluating the original body. *)
  let transient = ne_any s.source.inputs in
  match s.cutoff with
    | None ->
      let ov = {ov_b=base; ov_p=base+1; ov_m=base+2; ov_ts=access_key_types s.store} in
      let body = XLet0 (row,ren (fun i -> if i=0 then 0 else i+1) s.body) in
      let run = oscan (if gsize body > ocap then OOnce else OFive) ov (Some n) s.key s.key s.init body in
      XIf0 (transient,original,run)
    | Some (op,limit) ->
      let body = ren (fun i -> if i < 2 then i else i-1) s.body in
      let original_rows = XFoldR (selected_rows s base op limit,XNil,XCons (row,XVar 1)) in
      let run = XFoldR (XPrim (PSortRows s.source.types,[original_rows]),s.init,body) in
      let broad = prefer_scan ~keyed:s.keyed_scan (access_key_types s.store) base s.key op limit in
      (* Input facts for the source or its view are outside the private index. *)
      XIf0 (XIf0 (transient,gtrue,broad),original,run)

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
