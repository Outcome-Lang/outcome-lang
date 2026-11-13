(* EXPERIMENT (unproved): key-partitioned re-evaluation of a relation's definition.

   A relation's definition is PArr of a merge of terms; a rule's term is
     PSortRows (with [nil] (range 0 (PLen driver) acc BODY)).
   When BODY, for the driver row at the loop index, reads other tables only
   through ranges narrowed to the driver row's first two columns (its key),
   never inspects the accumulator, and uses loop indices only to fetch rows,
   the rows a term adds for one driver row depend on: that row, the rows with
   the same key in the tables read that way ("keyed"), and everything else
   the body mentions ("full"). So if no full dependency changed and K holds
   the keys of every changed row of the keyed ones (the driver included), the
   rows derived from driver rows with a key outside K are the same before and
   after. [plan] recognises such definitions; [rewrite] makes the definition
   take K and a mode flag: with the flag off it is the original definition,
   with it on only driver rows whose key is in K are visited. *)
open Oc_core

(* ATRow g: a row of keyed table g with the driver row's key; ATCol (g,j): its
   column j; AFIdx g: an index into g within a range selected by a foreign key *)
type av = ARow | ACol of int | AAcc | ADIdx | AIdx of int | AFIdx of int
        | ATRow of int | ATCol of int * int | AOth | ABad
exception No of string
let no s = raise (No s)
let is_zero = function XConst (GI n) -> Big_int_Z.sign_big_int n = 0 | _ -> false

(* lookup sites of the cached form (PBsearch 3000+): each has a cell remembering
   the last range of the first key column *)
let bcache = ref false
let site = ref 0
let next_site () = incr site; XConst (GI (Big_int_Z.big_int_of_int (!site land 8191)))
(* a range narrowed by Structured_codegen.narrow_range: table, first key, later keys *)
let narrowed lo hi = match lo, hi with
  | XPrim (PBsearch (n1,false), XGlob g1 :: XConst _ :: k1 :: ks),
    XPrim (PBsearch (n2,true), XGlob g2 :: XConst _ :: k1' :: ks')
    when n1 >= 3000 && n1 = n2 && g1 = g2 && k1 = k1' && ks = ks' && ks <> [] -> Some (g1,k1,ks)
  | XPrim (PBsearch (n1,false), XGlob g1 :: XLet0 (k1,XPrim (PBsearch (_,false),[XGlob g1';XVar 0])) ::
                                 XLet0 (k2,XPrim (PBsearch (_,true),[XGlob g2';XVar 0])) :: ks),
    XPrim (PBsearch (n2,true), XGlob g2 :: XLet0 (k3,XPrim (PBsearch (_,false),[XGlob g3';XVar 0])) ::
                                XLet0 (k4,XPrim (PBsearch (_,true),[XGlob g4';XVar 0])) :: ks')
    when n1 >= 1000 && n1 = n2 && g1 = g2 && g1 = g1' && g1 = g2' && g1 = g3' && g1 = g4'
         && k1 = k2 && k1 = k3 && k1 = k4 && ks = ks' && ks <> [] -> Some (g1,k1,ks)
  | _ -> None

(* outkey: every derived row holds the driver key's two columns at the same
   positions in every term, so rows derived for different keys differ;
   leading: those positions are the row's first two columns *)
type plan = { keyed : int list; full : int list; drivers : int list; bases : int list;
              outkey : bool; leading : bool;
              (* (x, t, i, j): x is read at the key (column i, column j) of t's
                 rows with the driver key; t is a driver or keyed *)
              fks : (int * int * int * int) list }

let analyse outs fks driver body =
  let keyed = ref [] and full = ref [] in
  let plain = function ARow | ACol _ | ATRow _ | ATCol _ | AOth -> true | _ -> false in
  let add r g = if not (List.mem g !r) then r := g :: !r in
  let join a b = if a = b then a else match a, b with
    | (AAcc | ADIdx | AIdx _ | AFIdx _ | ABad), _ | _, (AAcc | ADIdx | AIdx _ | AFIdx _ | ABad) -> no "branches disagree"
    | _ -> AOth in
  let rec ev env e = match e with
    | XVar k -> (match List.nth_opt env k with Some ABad | None -> no "outer variable" | Some v -> v)
    | XGlob g -> add full g; AOth
    | XConst _ | XNil -> AOth
    | XBail -> no "bail"
    | XGLet _ -> no "glet"
    (* the paired form: one search gives both ends of the range *)
    | XLet0 (XPrim (PBsearch (n,false),XGlob g :: XConst _ :: k1 :: ks),
             XRange (XProj (2,0,XVar 0),XProj (2,1,XVar 0),init,body)) when n >= 4000 && ks <> [] ->
        range env (AOth :: env) (Some (g,k1,ks))
          (fun () -> value env k1; List.iter (value env) ks; add full g) init body
    | XLet0 (a,b) -> let va = ev env a in ev (va :: env) b
    | XWith (es,b) -> let vs = List.map (ev env) es in ev vs b
    | XIf0 (c,a,b) -> value env c; let va = ev env a in join va (ev env b)
    | XTup es -> List.iter (value env) es; AOth
    | XProj (_,i,a) ->
        (match ev env a with
         | ARow -> ACol i
         | ATRow g -> if i < 2 then ACol i else ATCol (g,i)
         | ACol _ | ATCol _ | AOth -> AOth
         | _ -> no "projection")
    | XInl a | XInr a -> value env a; AOth
    | XCase (a,l,r) -> value env a; let vl = ev (AOth :: env) l in join vl (ev (AOth :: env) r)
    | XCons (h,t) ->
        (match ev env t with
         | AAcc ->
             let avs = match h with
               | XTup es -> List.map (ev env) es
               | _ -> (match ev env h with ARow -> [ACol 0; ACol 1] | v -> [v]) in
             List.iter (fun v -> if not (plain v) then no "accumulator or index in a row") avs;
             let pos c = List.filter_map Fun.id (List.mapi (fun i v -> if v = ACol c then Some i else None) avs) in
             let p0 = pos 0 and p1 = pos 1 in
             outs := (match !outs with
               | None -> Some (p0,p1)
               | Some (q0,q1) -> Some (List.filter (fun x -> List.mem x q0) p0, List.filter (fun x -> List.mem x q1) p1));
             AAcc
         | v when plain v -> value env h; AOth
         | _ -> no "cons")
    | XFoldR (l,i,b) ->
        value env l;
        (match ev env i with
         | AAcc -> (match ev (AOth :: AAcc :: env) b with AAcc -> AAcc | _ -> no "fold drops the accumulator")
         | v when plain v -> value (AOth :: AOth :: env) b; AOth
         | _ -> no "fold")
    | XRange (lo,hi,init,body) ->
        range env env (narrowed lo hi) (fun () -> value env lo; value env hi) init body
    | XWhile (n,s,c,b) -> value env n; value env s; value (AOth :: env) c; value (AOth :: env) b; AOth
    | XMatchL (l,n,c) -> value env l; let vn = ev env n in join vn (ev (AOth :: AOth :: env) c)
    | XPrim (PGet,[XGlob g;XVar k]) when (match List.nth_opt env k with Some (AIdx _ | AFIdx _ | ADIdx) -> true | _ -> false) ->
        (match List.nth env k with
         | AIdx g' when g = g' -> ATRow g
         | AFIdx g' when g = g' -> AOth
         | ADIdx when g = driver -> ARow
         | _ -> no "index into another table")
    | XPrim (_,es) -> List.iter (value env) es; AOth
  and range env env' sel fallback init body =
        let fk_on = Sys.getenv_opt "OL_WASM_DELTA_FK" <> Some "0" in
        let idx = match sel with
          | Some (g,k0,k1 :: more) when (try ev env k0 = ACol 0 && ev env k1 = ACol 1 with No _ -> false) ->
              List.iter (value env) more; add keyed g; AIdx g
          | Some (g,k0,k1 :: more) when fk_on && (try
              (match ev env k0, ev env k1 with
               | ACol _, ACol _ -> true
               | ATCol (t,_), ATCol (t',_) -> t = t'
               | ACol i, ATCol _ | ATCol _, ACol i -> i < 2
               | _ -> false) with No _ -> false) ->
              List.iter (value env) more;
              let note f = if not (List.mem f !fks) then fks := f :: !fks in
              (match ev env k0, ev env k1 with
               | ACol i, ACol j -> note (g,driver,i,j)
               | ATCol (t,i), ATCol (_,j) | ACol i, ATCol (t,j) | ATCol (t,i), ACol j -> note (g,t,i,j)
               | _ -> ());
              AFIdx g
          | _ -> fallback (); AOth in
        (match ev env' init with
         | AAcc -> (match ev (idx :: AAcc :: env') body with AAcc -> AAcc | _ -> no "range drops the accumulator")
         | v when plain v -> value (idx :: AOth :: env') body; AOth
         | _ -> no "range")
  and value env e = if not (plain (ev env e)) then no "accumulator or index used as a value" in
  (match ev [ADIdx; AAcc; ABad] body with AAcc -> () | _ -> no "body does not return the accumulator");
  !keyed, !full

let rec terms = function
  | XPrim (PMergeRows _,[a;b]) -> terms a @ terms b
  | t -> [t]

let plan d =
  match d with
  | XPrim (PArr,[m]) ->
      (try
        let outs = ref None and bases = ref [] and fks = ref [] in
        let keyed, full, drivers = List.fold_left (fun (ks,fs,ds) t ->
          match t with
          | XPrim (PToList,[XGlob g]) -> bases := g :: !bases; ks, g :: fs, ds
          | XNil | XPrim (PSortRows _,[XNil]) -> ks, fs, ds
          | XPrim (PSortRows _,[XWith ([XNil],XRange (lo,XPrim (PLen,[XGlob g]),XVar 0,body))]) when is_zero lo ->
              let k,f = analyse outs fks g body in
              (g :: k) @ ks, f @ fs, g :: ds
          | _ -> no "term shape") ([],[],[]) (terms m) in
        if drivers = [] then no "no rule term";
        let uniq l = List.sort_uniq compare l in
        let full = uniq full in
        let outkey, leading = match !outs with
          | Some (p0,p1) -> p0 <> [] && p1 <> [], List.mem 0 p0 && List.mem 1 p1
          | None -> false, false in
        let drivers = uniq drivers in
        let keyed = List.filter (fun g -> not (List.mem g full)) (uniq keyed) in
        (* a foreign-key read is only usable when the table is read no other
           way than by keys, and its source rows are found by the driver key *)
        let usable (x,t,_,_) = not (List.mem x full) && (List.mem t keyed || List.mem t drivers) && not (List.mem t full) in
        let fks = uniq !fks in
        let full = uniq (full @ List.filter_map (fun ((x,_,_,_) as f) -> if usable f then None else Some x) fks) in
        let fks = List.filter (fun (x,_,_,_) -> not (List.mem x full)) fks in
        Ok { keyed = List.filter (fun g -> not (List.mem g full)) keyed; full; drivers;
             bases = uniq !bases; outkey; leading; fks }
      with No s -> Error s)
  | _ -> Error "not a relation"

(* gk: the global holding K (an array of key pairs); gm: the mode flag (a boolean) *)
let rewrite gk gm d =
  let zero = XConst (GI Big_int_Z.zero_big_int) and one = XConst (GI Big_int_Z.unit_big_int) in
  let bound cell g upper =
    (* env: k (a key pair) :: ... *)
    if !bcache then XPrim (PBsearch (3001,upper),[XGlob g;cell;XProj (2,0,XVar 0);XProj (2,1,XVar 0)]) else
    let first u = XLet0 (XProj (2,0,XVar 0),XPrim (PBsearch (2,u),[XGlob g;XVar 0])) in
    XPrim (PBsearch (1001,upper),[XGlob g;first false;first true;XProj (2,1,XVar 0)]) in
  let rec term ts0 t = match t with
    | XPrim (PMergeRows ts,[a;b]) -> XPrim (PMergeRows ts,[term (Some ts) a;term (Some ts) b])
    | XPrim (PToList,[XGlob _]) ->
        (match ts0 with
         | Some ts -> XIf0 (XGlob gm,XPrim (PSortRows ts,[XNil]),t)
         | None -> t)
    | XPrim (PSortRows ts,[XWith ([XNil],XRange (_,XPrim (PLen,[XGlob g]),XVar 0,body))]) ->
        let key = XPrim (PGet,[XGlob gk;XVar 0]) in
        let cell = next_site () in
        let bound = bound cell in
        XPrim (PSortRows ts,[XWith ([XNil],
          XRange (zero,XIf0 (XGlob gm,XPrim (PLen,[XGlob gk]),one),XVar 0,
            (* segment index; accumulator; nil *)
            (if !bcache then
               XLet0 (XIf0 (XGlob gm,
                        XLet0 (key,XPrim (PBsearch (4001,false),[XGlob g;cell;XProj (2,0,XVar 0);XProj (2,1,XVar 0)])),
                        XTup [zero;XPrim (PLen,[XGlob g])]),
                 XWith ([XVar 2;XProj (2,0,XVar 0);XProj (2,1,XVar 0)],
                   XRange (XVar 1,XVar 2,XVar 0,body)))
             else
             XWith ([XVar 1;
                    XIf0 (XGlob gm,XLet0 (key,bound g false),zero);
                    XIf0 (XGlob gm,XLet0 (key,bound g true),XPrim (PLen,[XGlob g]))],
              (* accumulator; first row; end row *)
              XRange (XVar 1,XVar 2,XVar 0,body)))))])
    | t -> t in
  match d with
  | XPrim (PArr,[m]) -> XPrim (PArr,[term None m])
  | d -> d
