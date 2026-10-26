(* Finding liveness certificates (theories/Live.v checks them).

   The goal: from what the checks start with (the source fact, the tick, the
   conditions), show that in every case some goal fact is made. This search
   is untrusted: it only proposes a certificate, and [C.live_ok] (verified)
   decides. It keeps the same state the checker does: the facts introduced
   so far (their columns are the atoms), the facts known to be in the tick
   (or in the next state), patterns known absent, and conditions.

   In each state it tries, in order: a goal already known; a contradiction;
   deriving a goal (or a fact known absent: a contradiction) by rules whose
   bodies hold without splitting; and otherwise it splits on the first
   undecided literal of a rule that could make a goal (a condition, or
   whether a fact exists) and searches both cases. *)

module C = Oc_core

type st = {
  ats : string list; (* the relation of each introduced fact; its columns are AF j i *)
  kn : C.sfact list; (* facts of the tick *)
  kn' : C.sfact list; (* facts of the next state *)
  ab : C.spat list; (* patterns no fact of the tick matches *)
  hs : C.hf list; (* conditions *)
  memo : (C.tm, bool) Hashtbl.t; (* what is entailed here *)
  nod : (bool * string * C.tm option list, unit) Hashtbl.t; (* facts that could not be derived here *)
  unexplained : int list; (* known facts of views whose rule is not known (from splits) *)
}

let mk ~ats ~kn ~kn' ~ab ~hs = { ats; kn; kn'; ab; hs; memo = Hashtbl.create 64; nod = Hashtbl.create 16; unexplained = [] }

(* a changed state starts its memos afresh *)
let refresh (s : st) = { s with memo = Hashtbl.create 64; nod = Hashtbl.create 16 }

type ctx = {
  decls : C.reldecl list;
  props : C.props;
  nows : C.rule list;
  nexts : C.rule list;
  goals : C.goal list;
  derived : string -> bool; (* made by rules of the tick *)
  mutable nodes : int;
  budget : int;
  mutable failure : st option; (* a case no rule could be shown to cover *)
  by_head : (bool * string, (int * C.rule) list) Hashtbl.t; (* rules by (of the tick?, head) *)
  stop : float; (* CPU time to give up at *)
  mutable gave_up : bool;
}

(* The search gives up after [budget] nodes, and after OL_LIVE_SECS seconds of
   CPU (20 by default). [no_cpu_limit] (ol check --deterministic) drops the
   CPU limit, so whether a certificate is found depends only on the program. *)
let no_cpu_limit = ref false

let live_secs () = match Option.bind (Sys.getenv_opt "OL_LIVE_SECS") float_of_string_opt with Some s -> s | None -> 20.

let out_of_time ctx =if Sys.time () > ctx.stop || ctx.nodes > ctx.budget then (ctx.gave_up <- true; true) else false

let rules_for ctx here rel = Option.value ~default:[] (Hashtbl.find_opt ctx.by_head (here, rel))

let gam ctx st = C.gamma ctx.decls st.ats
let bnd st = List.length st.ats
let ent ctx st t =
  match Hashtbl.find_opt st.memo t with
  | Some b -> b
  | None ->
      let b =
        match t with
        | C.TBin (C.OEq, a, b) when a = b -> C.typed (gam ctx st) a
        | _ -> C.entails (gam ctx st) st.hs t
      in
      Hashtbl.replace st.memo t b;
      b
let eqent ctx st a b = ent ctx st (C.TBin (C.OEq, a, b))
let refuted ctx st t = ent ctx st (C.TUn (C.ONot, t))
let ok_term ctx st t = C.tm_bnd (bnd st) t && C.typed (gam ctx st) t

(* a pattern a known fact meets *)
let meets ctx st (ps : C.tm option list) (ts : C.tm list) = C.pat_entailed (gam ctx st) st.hs ps ts

let index_of p l =
  let rec go i = function [] -> None | x :: r -> if p x then Some i else go (i + 1) r in
  go 0 l

(* ---------- bodies ---------- *)

type inst = (string * C.tm) list

(* binds a body pattern against a known fact's columns *)
let bind_pats ctx st (inst : inst) (ps : C.pat list) (ts : C.tm list) : inst option =
  if List.length ps <> List.length ts then None
  else
    List.fold_left2
      (fun acc p t ->
        match acc with
        | None -> None
        | Some inst -> (
            match p with
            | C.PWild -> Some inst
            | C.PConst c -> if eqent ctx st (C.TC c) t then Some inst else None
            | C.PVar x -> (
                match List.assoc_opt x inst with
                | Some tx -> if eqent ctx st tx t then Some inst else None
                | None -> Some ((x, t) :: inst))))
      (Some inst) ps ts

let pattern_of (inst : inst) (ps : C.pat list) : C.tm option list =
  List.map (function C.PVar x -> List.assoc_opt x inst | C.PConst c -> Some (C.TC c) | C.PWild -> None) ps

(* a negated literal is covered by a pattern known absent *)
let covered ctx st (x : string) (q : C.tm option list) =
  List.exists
    (fun ((r, qs) : C.spat) ->
      r = x && List.length qs = List.length q
      && List.for_all2
           (fun a b -> match (a, b) with None, _ -> true | Some ta, Some tb -> eqent ctx st tb ta | Some _, None -> false)
           qs q)
    st.ab

(* some known fact matches the pattern for sure *)
let present ctx st (x : string) (q : C.tm option list) =
  List.exists (fun ((r, ts) : C.sfact) -> r = x && meets ctx st q ts) st.kn

let hf_ok_n n h =
  let rec go = function
    | C.HT | C.HF -> true
    | C.HL (C.LTrue t | C.LFalse t) -> C.tm_bnd n t
    | C.HA (a, b) | C.HO (a, b) -> go a && go b
  in
  go h

let hf_ok st h =
  let rec go = function
    | C.HT | C.HF -> true
    | C.HL (C.LTrue t | C.LFalse t) -> C.tm_bnd (bnd st) t
    | C.HA (a, b) | C.HO (a, b) -> go a && go b
  in
  go h

let add_fact ctx st here (f : C.sfact) : st * int * (C.cert -> C.cert) =
  if here then
    let i = List.length st.kn in
    let hs' = C.prop_hyps ctx.props st.ab (fst f) (snd f) in
    let st' = refresh { st with kn = st.kn @ [ f ] } in
    if hs' <> [] && List.for_all (fun h -> hf_ok st h) hs' then ({ st' with hs = st'.hs @ hs' }, i, fun k -> C.LProp (i, k))
    else (st', i, Fun.id)
  else (refresh { st with kn' = st.kn' @ [ f ] }, List.length st.kn', Fun.id)

(* the known facts whose properties mention relation [r]: their properties
   again (Live.prop_hyps uses what is known absent) *)
let reprops ctx st (r : string) : st * (C.cert -> C.cert) =
  let rec mentions (f : C.pf) =
    match f with
    | C.PfAtom (x, _) -> x = r
    | C.PfGuard _ -> false
    | C.PfAnd (a, b) | C.PfOr (a, b) -> mentions a || mentions b
  in
  List.fold_left
    (fun (st, pre) (j, ((rel, ts) : C.sfact)) ->
      if List.exists (fun (x, (pr : C.prop)) -> x = rel && mentions pr.C.pbody) ctx.props then
        let hs' = C.prop_hyps ctx.props st.ab rel ts in
        if hs' <> [] && List.for_all (hf_ok st) hs' then (refresh { st with hs = st.hs @ hs' }, fun k -> pre (C.LProp (j, k)))
        else (st, pre)
      else (st, pre))
    (st, Fun.id)
    (List.mapi (fun j f -> (j, f)) st.kn)

(* What blocks a rule: a condition or a fact the search may split on. *)
type blocker = Guard of C.tm | Fact of string * C.tm option list

(* Walks a rule's body: [Ok] with the instantiation, the facts its positive
   literals match, the certificate so far and the state (with any facts it
   derived on the way); [Blocked] with what is undecided; [Dead] if it
   cannot fire here. Facts of the tick a literal needs are derived (without
   splitting) when [depth] allows. *)
type walk = Ok of inst * int list * (C.cert -> C.cert) * st | Blocked of blocker * int | Dead

(* a later literal already fails: a [not] of a fact known present, or a
   condition known false *)
let dead_later ctx st (inst : inst) (ls : C.literal list) =
  List.exists
    (function
      | C.LNeg (x, ps) -> present ctx st x (pattern_of inst ps)
      | C.LGuard e -> (
          match C.trc (fun y -> List.assoc_opt y inst) e with Some t -> refuted ctx st t | None -> false)
      | _ -> false)
    ls

(* a head constant the pattern rules out *)
let head_clash ctx st (ru : C.rule) (pat : C.tm option list) =
  List.exists2
    (fun e p -> match (e, p) with C.EConst (v, _), Some t -> refuted ctx st (C.TBin (C.OEq, C.TC v, t)) | _ -> false)
    ru.C.head_args pat

let rec walk ctx st depth (inst : inst) (ls : C.literal list) (uses : int list) (pre : C.cert -> C.cert) : walk =
  match ls with
  | [] -> Ok (inst, List.rev uses, pre, st)
  | l :: rest -> (
      match l with
      | C.LPos (x, ps) -> (
          let cands =
            List.filter_map
              (fun (i, ((r, ts) : C.sfact)) ->
                if r = x then Option.map (fun inst' -> (i, inst')) (bind_pats ctx st inst ps ts) else None)
              (List.mapi (fun i f -> (i, f)) st.kn)
          in
          match cands with
          | (i, inst') :: _ -> walk ctx st depth inst' rest (i :: uses) pre
          | [] when covered ctx st x (pattern_of inst ps) -> Dead
          | [] -> (
              let q = pattern_of inst ps in
              let derived =
                if depth > 0 && ctx.derived x then derive ctx st (depth - 1) true (x, q) else None
              in
              match derived with
              | Some (pre', st', i) -> (
                  let _, ts = List.nth st'.kn i in
                  match bind_pats ctx st' inst ps ts with
                  | Some inst' -> walk ctx st' depth inst' rest (i :: uses) (fun k -> pre (pre' k))
                  | None -> Dead)
              | None -> if dead_later ctx st inst rest then Dead else Blocked (Fact (x, q), List.length rest)))
      | C.LNeg (x, ps) ->
          let q = pattern_of inst ps in
          if covered ctx st x q then walk ctx st depth inst rest uses pre
          else if present ctx st x q then Dead
          else if dead_later ctx st inst rest then Dead
          else Blocked (Fact (x, q), List.length rest)
      | C.LGuard e -> (
          match C.trc (fun y -> List.assoc_opt y inst) e with
          | None -> Dead
          | Some t ->
              if ent ctx st t then walk ctx st depth inst rest uses pre
              else if refuted ctx st t then Dead
              else if ok_term ctx st t then (if dead_later ctx st inst rest then Dead else Blocked (Guard t, List.length rest))
              else Dead)
      | C.LBind (x, e) -> (
          match C.trc (fun y -> List.assoc_opt y inst) e with
          | None -> Dead
          | Some t -> (
              match List.assoc_opt x inst with
              | None -> walk ctx st depth ((x, t) :: inst) rest uses pre
              | Some tx ->
                  let eq = C.TBin (C.OEq, tx, t) in
                  if ent ctx st eq then walk ctx st depth inst rest uses pre
                  else if refuted ctx st eq then Dead
                  else Blocked (Guard eq, List.length rest)))
      (* that a list has an element is not something this proves (Live.body_ok) *)
      | C.LIn _ -> Dead)

(* A fact like [pat] made by a rule (of the tick, or a next rule), without
   splitting: the certificate prefix, the new state, and the fact's index. *)
and derive ctx st depth here ((rel, pat) : string * C.tm option list) : ((C.cert -> C.cert) * st * int) option =
  if Hashtbl.mem st.nod (here, rel, pat) || out_of_time ctx then None
  else
  let r = derive_rules ctx st depth here (rel, pat) in
  if r = None then Hashtbl.replace st.nod (here, rel, pat) ();
  r

and derive_rules ctx st depth here ((rel, pat) : string * C.tm option list) : ((C.cert -> C.cert) * st * int) option =
  let rec try_rules = function
    | [] -> None
    | (ri, (ru : C.rule)) :: rest -> (
        let attempt =
          if ru.C.head <> rel || ru.C.ragg <> None || List.length ru.C.head_args <> List.length pat
             || head_clash ctx st ru pat then None
          else
            (* the head's variables, from the pattern *)
            let inst0 =
              List.fold_left2
                (fun acc e p -> match (e, p) with C.EVar x, Some t when not (List.mem_assoc x acc) -> (x, t) :: acc | _ -> acc)
                [] ru.C.head_args pat
            in
            match walk ctx st depth inst0 ru.C.body [] Fun.id with
            | Ok (inst, uses, pre, st1) -> (
                match C.trcs (fun y -> List.assoc_opt y inst) ru.C.head_args with
                | Some ts
                  when List.for_all (fun (_, t) -> ok_term ctx st1 t) inst
                       && List.for_all (ok_term ctx st1) ts
                       && C.pat_entailed (gam ctx st1) st1.hs pat ts ->
                    let st2, i, lp = add_fact ctx st1 here (rel, ts) in
                    Some ((fun k -> pre (C.LDerive (here, ri, List.rev inst, uses, lp k))), st2, i)
                | _ -> None)
            | _ -> None
        in
        match attempt with Some r -> Some r | None -> try_rules rest)
  in
  try_rules (rules_for ctx here rel)

(* the first undecided literal of each rule that could make the fact *)
let blockers ctx st depth here ((rel, pat) : string * C.tm option list) : (blocker * int) list =
  List.filter_map
    (fun ((_, ru) : int * C.rule) ->
      if ru.C.head <> rel || ru.C.ragg <> None || List.length ru.C.head_args <> List.length pat
         || head_clash ctx st ru pat then None
      else
        let inst0 =
          List.fold_left2
            (fun acc e p -> match (e, p) with C.EVar x, Some t when not (List.mem_assoc x acc) -> (x, t) :: acc | _ -> acc)
            [] ru.C.head_args pat
        in
        match walk ctx st depth inst0 ru.C.body [] Fun.id with Blocked (b, left) -> Some (b, left) | _ -> None)
    (rules_for ctx here rel)

(* ---------- the search ---------- *)

let depth = 4

let rec search ctx st (splits : int) : C.cert option =
  ctx.nodes <- ctx.nodes + 1;
  if out_of_time ctx then None
  else
    (* a goal is known *)
    let known =
      List.find_map
        (fun (gi, ((r, ps), w)) ->
          let l = match w with C.Here -> st.kn | C.After -> st.kn' in
          Option.map (fun i -> C.LDone (gi, i)) (index_of (fun ((r', ts) : C.sfact) -> r' = r && meets ctx st ps ts) l))
        (List.mapi (fun i g -> (i, g)) ctx.goals)
    in
    match known with
    | Some c -> Some c
    | None ->
        if C.refute (Ol_budget.fuel ()) (gam ctx st) [] st.hs = None then Some C.LContra
        else
          let clash =
            List.find_map
              (fun (k, ((r, ps) : C.spat)) ->
                Option.map (fun i -> C.LClash (i, k)) (index_of (fun ((r', ts) : C.sfact) -> r' = r && meets ctx st ps ts) st.kn))
              (List.mapi (fun i a -> (i, a)) st.ab)
          in
          match clash with
          | Some c -> Some c
          | None -> (
              (* derive a goal *)
              let made =
                List.find_map
                  (fun (gi, ((r, ps), w)) ->
                    Option.map (fun (pre, _, i) -> pre (C.LDone (gi, i))) (derive ctx st depth (w = C.Here) (r, ps)))
                  (List.mapi (fun i g -> (i, g)) ctx.goals)
              in
              match made with
              | Some c -> Some c
              | None -> (
                  (* derive a fact known absent: a contradiction *)
                  let contra =
                    List.find_map
                      (fun (k, ((r, ps) : C.spat)) ->
                        if ctx.derived r then Option.map (fun (pre, _, i) -> pre (C.LClash (i, k))) (derive ctx st depth true (r, ps))
                        else None)
                      (List.mapi (fun i a -> (i, a)) st.ab)
                  in
                  match contra with
                  | Some c -> Some c
                  | None -> split ctx st splits))

and split ctx st splits =
  if splits <= 0 then (if ctx.failure = None then ctx.failure <- Some st; None)
  else
    let from_goals =
      List.concat_map (fun ((r, ps), w) -> blockers ctx st depth (w = C.Here) (r, ps)) ctx.goals
    in
    let from_absent =
      List.concat_map (fun ((r, ps) : C.spat) -> if ctx.derived r then blockers ctx st depth true (r, ps) else []) st.ab
    in
    (* the rule closest to firing first: fewest literals left after the one
       that blocks it; then a condition before a fact, then the more specific *)
    let rank (b, left) =
      (left, (match b with Guard _ -> 0 | Fact _ -> 1), - (match b with Guard _ -> 0 | Fact (_, q) -> List.length (List.filter Option.is_some q)))
    in
    let cands = List.map fst (List.stable_sort (fun a b -> compare (rank a) (rank b)) (from_goals @ from_absent)) in
    let fresh_ok = function
      | Guard t -> ok_term ctx st t
      | Fact (r, q) ->
          List.for_all (function Some t -> C.tm_bnd (bnd st) t | None -> true) q
          && (match C.cols ctx.decls r with Some ts -> List.length ts = List.length q | None -> false)
    in
    let cands = List.filter fresh_ok cands in
    let rec dedup acc = function [] -> List.rev acc | x :: r -> if List.mem x acc then dedup acc r else dedup (x :: acc) r in
    let cands = dedup [] cands in

    (* which rule made a view fact that came from a split: often decides it *)
    match List.find_map (fun i -> cases ctx st i splits) st.unexplained with
    | Some c -> Some c
    | None ->
    if cands = [] then (if ctx.failure = None then ctx.failure <- Some st; None)
    else
      let try_cand = function
        | Guard t -> (
            match search ctx (refresh { st with hs = st.hs @ [ C.HL (C.LTrue t) ] })  (splits - 1) with
            | Some yes -> (
                match search ctx (refresh { st with hs = st.hs @ [ C.HL (C.LFalse t) ] })  (splits - 1) with
                | Some no -> Some (C.LSplit (t, yes, no))
                | None -> None)
            | None -> None)
        | Fact (r, q) -> (
            let n = bnd st in
            let k = List.length q in
            let st_yes =
              refresh
                { st with ats = st.ats @ [ r ]; hs = st.hs @ C.pat_hyps n q;
                  unexplained = (if ctx.derived r then List.length st.kn :: st.unexplained else st.unexplained) }
            in
            let st_yes, _, lp = add_fact ctx st_yes true (r, C.fresh_cols n k) in
            match search ctx st_yes (splits - 1) with
            | Some yes -> (
                let st_no = refresh { st with ab = st.ab @ [ (r, q) ] } in
                (* a property that needs such a fact may now say something *)
                let st_no, pre_no = reprops ctx st_no r in
                match search ctx st_no (splits - 1) with
                | Some no -> Some (C.LExists ((r, q), lp yes, pre_no no))
                | None -> None)
            | None -> None)
      in
      (* the first few candidates, most promising first *)
      List.find_map try_cand (List.filteri (fun i _ -> i < (if splits >= 3 then 2 else 1)) cands)

(* [LCases]: known fact [i] was made by one of its rules; a case for each. *)
and cases ctx st i splits : C.cert option =
  let r, ts = List.nth st.kn i in
  let st0 = refresh { st with unexplained = List.filter (( <> ) i) st.unexplained } in
  if not (C.made_by_rules ctx.decls r) then None
  else
    let rules = List.filter (fun (ru : C.rule) -> ru.C.head = r) ctx.nows in
    let branch (ru : C.rule) : C.cert option =
      match ru.C.ragg with
      | Some _ -> search ctx st0 (splits - 1)
      | None -> (
          match C.intro ctx.decls st0.ats st0.kn st0.ab st0.hs [] ru.C.body with
          | None -> None
          | Some ((((ats1, kn1), ab1), hs1), m1) ->
              let heqs = C.head_hyps m1 ru.C.head_args ts in
              let n1 = List.length ats1 in
              if not (List.for_all (hf_ok_n n1) heqs) then None
              else
                let n0 = List.length st0.kn in
                let added = List.init (List.length kn1 - n0) (fun k -> n0 + k) in
                let st1 =
                  refresh
                    { st0 with ats = ats1; kn = kn1; ab = ab1; hs = hs1 @ heqs;
                      unexplained = List.filter (fun j -> ctx.derived (fst (List.nth kn1 j))) added @ st0.unexplained }
                in
                (* what is known of the facts the rule read *)
                let st2, pre =
                  List.fold_left
                    (fun (st, pre) j ->
                      let r, ts = List.nth st.kn j in
                      let hs' = C.prop_hyps ctx.props st.ab r ts in
                      if hs' <> [] && List.for_all (hf_ok st) hs' then (refresh { st with hs = st.hs @ hs' }, fun k -> pre (C.LProp (j, k)))
                      else (st, pre))
                    (st1, Fun.id) added
                in
                Option.map pre (search ctx st2 (splits - 1)))
    in
    let rec chain = function
      | [] -> Some C.LNoAlt
      | ru :: rest -> (
          match branch ru with
          | Some c -> (match chain rest with Some k -> Some (C.LAlt (c, k)) | None -> None)
          | None -> None)
    in
    Option.map (fun ch -> C.LCases (i, ch)) (chain rules)

(* A certificate that a goal is made, from [start]. *)
let prove ~decls ~props ~(prog : C.prog) ~goals ~derived (start : st) : C.cert option * st option =
  let nows = List.concat prog.C.strata and nexts = prog.C.next_rules in
  let by_head = Hashtbl.create 64 in
  List.iter
    (fun (here, rs) ->
      List.iteri
        (fun i (r : C.rule) ->
          let k = (here, r.C.head) in
          Hashtbl.replace by_head k (Option.value ~default:[] (Hashtbl.find_opt by_head k) @ [ (i, r) ]))
        rs)
    [ (true, nows); (false, nexts) ];
  let secs = if !no_cpu_limit then infinity else live_secs () in
  let ctx =
    { decls; props; nows; nexts; goals; derived; nodes = 0; budget = 5_000; failure = None; by_head;
      stop = Sys.time () +. secs; gave_up = false }
  in
  (* what is known of the facts it starts from *)
  let st, pre =
    List.fold_left
      (fun (st, pre) i ->
        let r, ts = List.nth st.kn i in
        let hs' = C.prop_hyps props st.ab r ts in
        if hs' <> [] && List.for_all (hf_ok st) hs' then (refresh { st with hs = st.hs @ hs' }, fun k -> pre (C.LProp (i, k)))
        else (st, pre))
      (start, Fun.id)
      (List.init (List.length start.kn) Fun.id)
  in
  (* shallow proofs first *)
  let rec deepen = function
    | [] -> (None, ctx.failure)
    | k :: ks -> (
        ctx.failure <- None;
        match search ctx st k with
        | Some c -> (Some (pre c), None)
        | None -> if ctx.gave_up then (None, ctx.failure) else deepen ks)
  in
  deepen [ 0; 1; 2; 3; 4; 6; 8; 12 ]
