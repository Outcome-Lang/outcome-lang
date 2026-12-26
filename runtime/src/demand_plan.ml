(* Views evaluated only for the keys a tick asks about (theories/Demand.v;
   opt-in: OL_DEMAND=1). Planned here, checked by the proved [dm_ok] and
   rewritten by the proved [dm_prog]: every run of the rewritten program has
   the states and outputs of the first one's ([ticks_dm]). Nothing here is
   trusted: a plan the check refuses leaves the program as it is. *)
open Oc_core

let atoms ls = List.filter_map (function LPos (x, ps) -> Some (true, x, ps) | LNeg (x, ps) -> Some (false, x, ps) | _ -> None) ls
let reads r = List.map (fun (_, x, _) -> x) (atoms r.body)
let mem = List.mem

(* An ask rule, before its group has a name: where it can be computed, the
   key and the body. *)
type ask = int * expr * literal list
type grp = { g_at : int; g_asks : ask list; g_views : string list }

(* The views a plan may ask by key: rows of key [k], the head's first
   argument, come from facts of key [k] of states and of views before. *)
let cluster (p : prog) role cols ty =
  let views = ref [] in
  List.iter (fun rs ->
    match List.sort_uniq compare (List.map (fun r -> r.head) rs) with
    | [ h ] when role h = Derived && (match cols h with t :: _ -> t = ty | [] -> false) ->
        let ok r = match r.head_args with
          | EVar k :: _ ->
              let ats = atoms r.body in
              List.for_all (fun (_, x, ps) -> x <> h && (role x = State || mem x !views)
                                              && (match ps with PVar y :: _ -> y = k | _ -> false)) ats
              && List.exists (fun (s, _, _) -> s) ats
          | _ -> false in
        if List.for_all ok rs then views := h :: !views
    | _ -> ()) p.strata;
  List.rev !views

let groups (p : prog) : ty * string list * string list * grp list =
  let decl x = List.find_opt (fun d -> d.rname = x) p.decls in
  let role x = match decl x with Some d -> d.rrole | None -> Derived in
  let cols x = match decl x with Some d -> d.rcols | None -> [] in
  let tys = List.sort_uniq compare (List.filter_map (fun d -> match d.rcols with t :: _ when d.rrole = State -> Some t | _ -> None) p.decls) in
  let ty, views = List.fold_left (fun a t -> let c = cluster p role cols t in if List.length c > List.length (snd a) then (t, c) else a) (TInt, []) tys in
  let is_view x = mem x views in
  let strata = Array.of_list p.strata in
  let ns = Array.length strata in
  let at = Hashtbl.create 64 in
  Array.iteri (fun i rs -> List.iter (fun r -> Hashtbl.replace at r.head (i + 1)) rs) strata;
  let avail x = Option.value ~default:0 (Hashtbl.find_opt at x) in
  let evented x = role x <> State in
  let is_keep r = match r.body with LPos (x, _) :: _ when r.rwhen = Next && x = r.head -> true | _ -> false in
  let ask r e : ask option = match e with
    | PConst c -> Some (0, EConst (c, ty), [])
    | PWild -> None
    | PVar y ->
        let pos = List.filter_map (function LPos (x, ps) when not (is_view x) -> Some (x, ps) | _ -> None) r.body in
        let has ps = mem (PVar y) ps in
        let one = List.filter (fun (x, ps) -> evented x && has ps) pos in
        (match List.sort (fun (a, _) (b, _) -> compare (avail a) (avail b)) one with
         | (x, ps) :: _ ->
             Some (avail x, EVar "k", [ LPos (x, List.map (function PVar z when z = y -> PVar "k" | PVar _ -> PWild | q -> q) ps) ])
         | [] when List.exists (fun (x, _) -> evented x) pos && List.exists (fun (_, ps) -> has ps) pos ->
             Some (List.fold_left (fun a (x, _) -> max a (avail x)) 0 pos, EVar y, List.map (fun (x, ps) -> LPos (x, ps)) pos)
         | [] -> None) in
  let whole = Hashtbl.create 8 in
  let uses = ref [] in
  let visit i r =
    let vs = List.filter (fun (_, x, _) -> is_view x) (atoms r.body) in
    if vs <> [] then begin
      let asks = List.map (fun (_, _, ps) -> match ps with e :: _ -> ask r e | [] -> None) vs in
      if is_keep r || mem None asks then List.iter (fun (_, x, _) -> Hashtbl.replace whole x ()) vs
      else uses := (i, List.map (fun (_, x, _) -> x) vs, List.filter_map Fun.id asks) :: !uses
    end in
  Array.iteri (fun i rs -> List.iter (fun r -> if not (is_view r.head) then visit i r) rs) strata;
  List.iter (visit ns) p.next_rules;
  let uses = List.stable_sort (fun (a, _, _) (b, _, _) -> compare a b) (List.rev !uses) in
  let deps h = List.concat_map (fun r -> if r.head = h then List.filter is_view (reads r) else []) (List.concat p.strata) in
  let rec close seen = function [] -> seen | h :: t -> if mem h seen then close seen t else close (h :: seen) (deps h @ t) in
  (* a group goes where every question it asks and every view it copies is finished *)
  let lo (_, vs, asks) =
    List.fold_left (fun a h -> max a (avail h)) (List.fold_left (fun a (l, _, _) -> max a l) 0 asks) (close [] vs) in
  let rec group = function
    | [] -> []
    | ((hi, _, _) :: _) as us ->
        let here, rest = List.partition (fun u -> lo u <= hi) us in
        let need = close [] (List.concat_map (fun (_, vs, _) -> vs) here) in
        { g_at = hi; g_asks = List.sort_uniq compare (List.concat_map (fun (_, _, a) -> a) here);
          g_views = List.filter (fun h -> mem h need) views } :: group rest in
  let kept = close [] (Hashtbl.fold (fun h () a -> h :: a) whole []) in
  ty, views, List.filter (fun h -> not (mem h kept)) views, group uses

let prog ?(say = prerr_endline) (p : prog) : prog =
  let ty, views, dropped, gs = groups p in
  if gs = [] then p else begin
    let mk i g =
      let m = Printf.sprintf "$m%d" i in
      { dg_m = m; dg_ty = ty;
        dg_asks = List.map (fun (_, e, b) -> { head = m; head_args = [ e ]; rwhen = Now; body = b; ragg = None }) g.g_asks;
        dg_views = List.map (fun h -> h, Printf.sprintf "$n%d.%s" i h) g.g_views } in
    let named = List.mapi (fun i g -> g.g_at, mk i g) gs in
    let plan = List.init (List.length p.strata + 1) (fun i -> List.filter_map (fun (a, g) -> if a = i then Some g else None) named) in
    if dm_ok p dropped plan then begin
      let q = dm_prog p dropped plan in
      say (Printf.sprintf "on demand: %d views in %d groups; strata %d -> %d" (List.length views) (List.length gs)
             (List.length p.strata) (List.length q.strata));
      q
    end
    else (say "on demand: the plan was refused; the program runs as it is"; p)
  end
