(* Concrete counterexamples. When the verified checker cannot rule out a case,
   it returns the case as literals over atoms (rule variables, columns of the
   facts the rules read, "there is a fact like ..."). This module looks for
   concrete values that satisfy those literals (Cexsolve), so the compiler
   can show the failing case as facts, and then runs the rules on those
   facts to confirm it. When the case reads derived facts (views), it works
   back to the input and state facts a whole tick makes them from, through
   as many levels of rules as it takes (Cexrun.support); when it needs state,
   it looks for events that reach that state from the program's initial
   state (Cexrun.find_trace).

   Nothing here is trusted: a counterexample only explains a failure the
   verified checker already reported, and it is shown only when running the
   rules (the extracted core) on it reproduces the failure: a trace by
   running every tick of it with the verified tick, from the initial state,
   on the input facts the platform (Platform.inputs_of) makes of each event. *)

module C = Oc_core
module S = Cexsolve
module R = Cexrun

let debug = S.debug
let dedup = S.dedup
let default_of = S.default_of

(* The facts a rule makes from [db], aggregates included. *)
let run_rule (db : C.db) (r : C.rule) : C.fact list option = Some (dedup (C.apply_rule (C.norm db) r))

(* ---------- examples of failures, confirmed by running the rules ---------- *)

let value_or look ty a = match look a with Some v -> v | None -> default_of ty

(* the facts the rules' body instances read, under the valuation *)
let read_facts look cols (all : (C.rel * C.pat list) list) : C.fact list =
  List.mapi (fun j (rel, _) -> (rel, List.mapi (fun i t -> value_or look t (C.AF (j, i))) (cols rel))) all

let query_fact look cols ((qr, args) : C.query) : C.fact =
  ( qr,
    List.mapi
      (fun i t ->
        match Option.bind (Option.join (List.nth_opt args i)) (S.ev look) with Some v -> v | None -> default_of t)
      (cols qr) )

let show_query look ((qr, args) : C.query) =
  qr ^ "("
  ^ String.concat ", "
      (List.map
         (function
           | Some t -> (match S.ev look t with Some v -> Zint.show_value v | None -> "_")
           | None -> "_")
         args)
  ^ ")"

(* facts asked for by queries the case says exist, and text for the ones it
   says do not (only the first [nneg] queries are the rules' own [not]s) *)
let query_parts look cols nneg (qs : C.query list) : C.fact list * string list =
  let pos = List.filteri (fun k _ -> look (C.AE k) = Some (C.VBool true)) qs in
  let neg = List.filteri (fun k _ -> k < nneg && look (C.AE k) = Some (C.VBool false)) qs in
  (* two rules' [not]s of one fact say it once *)
  let neg = List.fold_left (fun acc q -> let t = "no " ^ show_query look q in if List.mem t acc then acc else acc @ [ t ]) [] neg in
  (List.map (query_fact look cols) pos, neg)

let conflict ks (outs : (C.rule * C.fact) list) =
  let agree (f : C.fact) (g : C.fact) = List.for_all (fun i -> List.nth_opt (snd f) i = List.nth_opt (snd g) i) ks in
  let rec go = function
    | [] -> None
    | (r, f) :: rest -> (
        match List.find_opt (fun (_, g) -> g <> f && agree f g) rest with Some (r', g) -> Some ((r, f), (r', g)) | None -> go rest)
  in
  go outs

let made_text ~(line_of : C.rule -> int) (r, f, why) =
  if line_of r > 0 then Printf.sprintf "the rule at line %d makes %s%s" (line_of r) (Zint.show_fact f) why
  else Printf.sprintf "a rule makes %s%s" (Zint.show_fact f) why

let render ~(line_of : C.rule -> int) facts absent made tail =
  let lines = List.map Zint.show_fact facts @ absent in
  Printf.sprintf "\n  Nothing rules out this case (found by the compiler, and confirmed by running the rules on it):\n    %s\n%s%s"
    (if lines = [] then "(no facts at all)" else String.concat "\n    " lines)
    (String.concat "" (List.map (fun m -> "  " ^ made_text ~line_of m ^ "\n") made))
    tail

(* drop the facts a failure does not need, one at a time *)
let minimize (still : C.db -> bool) (db : C.db) : C.db =
  List.fold_left
    (fun kept f ->
      let without = List.filter (fun g -> g <> f) kept in
      if still without then without else kept)
    db db

let fuel = 100_000

let whole_text ?(stateless = false) ~all_base () =
  if stateless then
    Printf.sprintf "  A whole tick of the program on %s does the same: if they can come in one
  event, this is a bug.
"
      (if all_base then "these input facts" else "just the input facts above")
  else if all_base then
    "  A whole tick of the program on these facts does the same: unless the program can never reach\n  this state, this is a bug.\n"
  else
    "  A whole tick of the program on just the input and state facts above does the same: unless the\n  program can never reach this state, this is a bug.\n"

(* the case needs view facts the program's rules may never make together *)
let not_whole_text =
  "  But a whole tick of the program on just the input and state facts above does not do this: the\n\
  \  case needs the views to be as shown (present or absent), which the program may never make.\n\
  \  If so, state a property of those views that rules it out.\n"

(* the views of the case, made by a whole tick from the input and state facts
   shown instead *)
let views_text (views : C.fact list) =
  if views = [] then ""
  else
    Printf.sprintf "  (a whole tick makes %s from them, through the program's rules)\n"
      (String.concat ", " (List.map Zint.show_fact (S.take 4 views) @ if List.length views > 4 then [ "..." ] else []))

let trace_text (w : R.world) (evs : R.ev list) (msg : string) =
  let r0 = R.rid0 w.R.init in
  (* the platform's events are rebuilt through its own decoding; facts a
     host sends (and a host's boot tick) are only as possible as the host
     makes them *)
  let hosted = List.exists (function R.Facts _ -> true | R.Boot -> w.R.host | _ -> false) evs in
  Printf.sprintf
    "  It happens: the program gets there from its initial state with these events (found by the\n\
    \  compiler, and confirmed by running each tick of them with the verified tick):\n\
     %s  In the last tick, %s%s\n"
    (String.concat ""
       (List.mapi
          (fun k e ->
            let rid = Z.of_int (r0 + k + 1) in
            Printf.sprintf "    %d. tick %s: %s\n" (k + 1) (Z.to_string rid) (R.show_ev rid e))
          evs))
    msg
    (if hosted then ".\n  That is a bug if the host can send these input facts." else ": a bug.")

(* what the searches beyond the one-tick case give, or [default] if one
   raises: they only add to a message, and a bug in them must not take the
   message away *)
let guarded default f =
  try f () with
  | (Out_of_memory | Stack_overflow) as e -> raise e
  | e ->
      debug ("search failed: " ^ Printexc.to_string e);
      default

let model ~ty_of ?extra lits = guarded None (fun () -> S.model ~ty_of ?extra lits)

(* whether facts [base] are inputs only: a case of one event *)
let stateless (w : R.world option) (base : C.db) =
  match w with Some w -> List.for_all (fun (rel, _) -> R.is_input w.R.info rel) base | None -> false

(* Input and state facts for a case whose facts [db] include views: on them
   a whole tick ([bad_tick]) still goes wrong, and they are [valid]. *)
let to_base (w : R.world option) ~valid ~(bad_tick : C.db -> bool) (db : C.db) : (C.db * C.fact list) option =
  guarded None @@ fun () ->
  match w with
  | None -> None
  | Some w -> (
      let p = w.R.info in
      let views = List.filter (fun (rel, _) -> not (R.is_base p rel)) db in
      let keys_hold base = List.for_all (fun (r, ks) -> C.key_check (C.norm base) r ks) p.R.keys in
      let check base = valid base && keys_hold base && match R.run_tick p base with Some d -> bad_tick d | None -> false in
      if views = [] then if check db then Some (db, []) else None
      else
        match R.support p (List.filter (fun (rel, _) -> R.is_base p rel) db @ views) with
        | Some base when check base -> Some (base, views)
        | _ ->
            debug "no input and state facts make the case's views";
            None)

(* A trace from the initial state to a tick that goes wrong ([bad]), for a
   case whose input and state facts are [base]. *)
let trace (w : R.world option) ~(bad : C.db -> C.db -> string option) (base : C.db) : string option =
  guarded None @@ fun () ->
  match w with
  | None -> None
  | Some w -> (
      let p = w.R.info in
      let ins = List.filter (fun (rel, _) -> R.is_input p rel) base in
      let goal = List.filter (fun (rel, _) -> R.is_state p rel) base in
      let finals = R.aevs_of p ins in
      (* a one-event case of facts a host gives says no more than the facts *)
      let plain = goal = [] && List.for_all (fun (a : R.aev) -> match a.R.ev with R.Facts _ -> true | _ -> false) finals in
      if finals = [] || plain then None
      else
        let alphabet = R.regress p goal @ R.firing_events w in
        match R.find_trace w ~goal ~finals ~alphabet ~bad () with
        | Some (evs, msg) -> Some (trace_text w evs msg)
        | None -> None)

(* Each failure's search gets OL_CEX_SECS seconds (2 by default). *)
let secs = match Option.bind (Sys.getenv_opt "OL_CEX_SECS") float_of_string_opt with Some s -> s | None -> 2.0

let start () =
  R.deadline := Unix.gettimeofday () +. secs;
  Hashtbl.reset R.agg_memo

(* A concrete case of two facts that agree on key [ks] of [r] and differ:
   facts for the rules to read, on which [r1] and [r2] make two such facts. *)
let key_example ~(decls : C.reldecl list) ~(strata : C.rule list list) ~(next_rules : C.rule list)
    ~(is_base : string -> bool) ~(line_of : C.rule -> int) ?(valid = fun _ -> true) ?world (r : string) (ks : int list)
    (r1 : C.rule) (r2 : C.rule)
    (lits : C.lit list) : string option =
  let cols rel = match C.cols decls rel with Some ts -> ts | None -> [] in
  let defs = List.concat strata in
  let all = C.insts r1.C.body @ C.insts r2.C.body in
  let h2 = List.length all in
  let negs = C.neg_queries (fun x -> C.AV x) r1.C.body @ C.neg_queries (fun x -> C.AW x) r2.C.body in
  let qs = negs @ List.map (fun ((q, _), _) -> q) (C.closures defs all) in
  let ctx b = match C.check_body decls [] b with Some g -> g | None -> [] in
  let g1 = ctx r1.C.body and g2 = ctx r2.C.body in
  let col_ty rel i = List.nth_opt (cols rel) i in
  let ty_of = function
    | C.AV x -> List.assoc_opt x g1
    | C.AW x -> List.assoc_opt x g2
    | C.AH i -> col_ty r i
    | C.AF (j, i) -> if j = h2 then col_ty r i else Option.bind (List.nth_opt all j) (fun (rel, _) -> col_ty rel i)
    | C.AE _ -> Some C.TBool
  in
  let extra = List.concat (List.mapi (fun j (rel, _) -> List.mapi (fun i _ -> C.AF (j, i)) (cols rel)) all) in
  start ();
  match model ~ty_of ~extra lits with
  | None -> None
  | Some look -> (
      let qfacts, absent = query_parts look cols (List.length negs) qs in
      let made db =
        let outs rr = match run_rule db rr with Some fs -> List.map (fun f -> (rr, f)) fs | None -> [] in
        if r1 == r2 || r1 = r2 then outs r1 else outs r1 @ outs r2
      in
      let db = dedup (read_facts look cols all @ qfacts) in
      let bad d = valid d && conflict ks (made d) <> None in
      if not (bad db) then None
      else
        let db = minimize bad db in
        match conflict ks (made db) with
        | None -> None
        | Some ((ra, fa), (rb, fb)) -> (
            let next = r1.C.rwhen = C.Next in
            (* the facts of [r] a whole tick (its facts [d]) makes *)
            let whole_made d =
              if next then
                List.concat_map
                  (fun (nr : C.rule) ->
                    if nr.C.head = r then match run_rule d nr with Some fs -> List.map (fun f -> (nr, f)) fs | None -> []
                    else [])
                  next_rules
              else
                List.concat_map
                  (fun (ru : C.rule) ->
                    if ru.C.head = r then match run_rule d ru with Some fs -> List.map (fun f -> (ru, f)) fs | None -> []
                    else [])
                  defs
            in
            let base = List.filter (fun (rel, _) -> is_base rel) db in
            let whole =
              match C.run_strata fuel strata (C.norm base) with
              | Some d -> conflict ks (whole_made d) <> None
              | None -> false
            in
            let bad_tick d = conflict ks (whole_made d) <> None in
            let tick_msg d =
              match conflict ks (whole_made d) with
              | Some ((ra, fa), (rb, fb)) ->
                  Some (Printf.sprintf "%s
  and %s" (made_text ~line_of (ra, fa, "")) (made_text ~line_of (rb, fb, "")))
              | None -> None
            in
            if whole then
              let tail =
                match trace world ~bad:(fun d _ -> tick_msg d) base with
                | Some t -> t
                | None -> whole_text ~stateless:(stateless world base) ~all_base:(List.length base = List.length db) ()
              in
              Some (render ~line_of db absent [ (ra, fa, ""); (rb, fb, "") ] tail)
            else
              let fallback () = Some (render ~line_of db absent [ (ra, fa, ""); (rb, fb, "") ] not_whole_text) in
              match to_base world ~valid ~bad_tick db with
              | Some (base, views) -> (
                  match Option.bind (R.run_tick (Option.get world).R.info base) (fun d -> conflict ks (whole_made d)) with
                  | Some ((ra, fa), (rb, fb)) ->
                      let tail =
                        views_text views
                        ^
                        match trace world ~bad:(fun d _ -> tick_msg d) base with
                        | Some t -> t
                        | None -> whole_text ~stateless:(stateless world base) ~all_base:true ()
                      in
                      Some (render ~line_of base [] [ (ra, fa, ""); (rb, fb, "") ] tail)
                  | None -> fallback ())
              | None -> fallback ()))

(* A concrete case of a rule making a fact that breaks property [pr]. *)
let prop_example ~(decls : C.reldecl list) ~(line_of : C.rule -> int) ?(valid = fun _ -> true) ?world
    ((rel, pr) : C.rel * C.prop) (r : C.rule)
    (lits : C.lit list) : string option =
  let cols rel = match C.cols decls rel with Some ts -> ts | None -> [] in
  let all = C.insts r.C.body in
  let g = match C.check_body decls [] r.C.body with Some g -> g | None -> [] in
  let col_ty rel i = List.nth_opt (cols rel) i in
  let ty_of = function
    | C.AV x -> List.assoc_opt x g
    | C.AH i -> col_ty r.C.head i
    | C.AF (j, i) -> Option.bind (List.nth_opt all j) (fun (rel, _) -> col_ty rel i)
    | C.AW _ -> None
    | C.AE _ -> Some C.TBool
  in
  let extra = List.concat (List.mapi (fun j (rel, _) -> List.mapi (fun i _ -> C.AF (j, i)) (cols rel)) all) in
  (* a fact [r] makes from [db] that breaks the property *)
  let breaks db =
    match run_rule db r with
    | None -> None
    | Some fs -> List.find_opt (fun f -> not (C.inv_check [ (rel, pr) ] (C.norm db) [ f ])) fs
  in
  let bad db = if not (valid db) then None else breaks db in
  start ();
  match model ~ty_of ~extra lits with
  | None ->
      debug "prop_example: no model";
      None
  | Some look -> (
      let db = dedup (read_facts look cols all) in
      if S.debugging then
        debug
          (Printf.sprintf "prop_example: facts %s; valid %b; makes %s"
             (String.concat " " (List.map Zint.show_fact db))
             (valid db)
             (match run_rule db r with Some fs -> String.concat " " (List.map Zint.show_fact fs) | None -> "(nothing)"));
      if bad db = None then None
      else
        let db = minimize (fun d -> bad d <> None) db in
        match bad db with
        | None -> None
        | Some f -> (
            let tick_msg d = Option.map (fun f -> made_text ~line_of (r, f, ", which breaks it")) (breaks d) in
            match to_base world ~valid ~bad_tick:(fun d -> breaks d <> None) db with
            | Some (base, views) ->
                let f = match Option.bind (R.run_tick (Option.get world).R.info base) breaks with Some f -> f | None -> f in
                let tail =
                  views_text views
                  ^
                  match trace world ~bad:(fun d _ -> tick_msg d) base with
                  | Some t -> t
                  | None -> whole_text ~stateless:(stateless world base) ~all_base:true ()
                in
                Some (render ~line_of base [] [ (r, f, ", which breaks it") ] tail)
            | None ->
                let tail =
                  match world with
                  | Some w when List.exists (fun (x, _) -> not (R.is_base w.R.info x)) db -> not_whole_text
                  | _ -> ""
                in
                Some (render ~line_of db [] [ (r, f, ", which breaks it") ] tail)))

(* A concrete request no rule answers: the request, and facts (with [absent]
   ones) on which no rule makes an answer to it. [qs] are the checker's
   queries, numbered as its atoms [AE j]; the request's columns are [AF 0 i]. *)
let answer_example ~(decls : C.reldecl list) ~(strata : C.rule list list) ~(is_base : string -> bool)
    ?(valid = fun _ -> true) ?world
    (src : string) (k : int) (targets : (string * int) list) (qs : C.query list) (lits : C.lit list) : string option =
  let cols rel = match C.cols decls rel with Some ts -> ts | None -> [] in
  let ty_of = function C.AF (0, i) -> List.nth_opt (cols src) i | C.AE _ -> Some C.TBool | _ -> None in
  let extra = List.mapi (fun i _ -> C.AF (0, i)) (cols src) in
  start ();
  match model ~ty_of ~extra lits with
  | None -> None
  | Some look -> (
      let req = (src, List.mapi (fun i t -> value_or look t (C.AF (0, i))) (cols src)) in
      let key = List.nth_opt (snd req) k in
      let qfacts, absent = query_parts look cols (List.length qs) qs in
      let answered_for key (d : C.db) =
        List.exists (fun (rel, vs) -> match List.assoc_opt rel targets with Some kt -> List.nth_opt vs kt = key | None -> false) d
      in
      let answered = answered_for key in
      let rules = List.filter (fun (ru : C.rule) -> List.mem_assoc ru.C.head targets) (List.concat strata) in
      let unanswered db =
        valid db && List.mem req db
        && List.for_all (fun ru -> match run_rule db ru with Some fs -> not (answered fs) | None -> false) rules
      in
      let db = dedup (req :: qfacts) in
      if not (unanswered db) then None
      else
        let db = minimize unanswered db in
        let base = List.filter (fun (rel, _) -> is_base rel) db in
        (* a tick goes wrong if it makes the request and no answer to it *)
        let bad_tick d = List.mem req d && not (answered d) in
        let whole = match C.run_strata fuel strata (C.norm base) with Some d -> bad_tick d | None -> false in
        (* in a tick of a trace the request has that tick's id *)
        let tick_msg (d : C.db) =
          match List.find_opt (fun (rel, _) -> rel = src) d with
          | Some ((_, vs) as q) when not (answered_for (List.nth_opt vs k) d) ->
              Some (Printf.sprintf "no rule answers %s" (Zint.show_fact q))
          | _ -> None
        in
        let traced base all_base =
          match trace world ~bad:(fun d _ -> tick_msg d) base with
          | Some t -> t
          | None -> whole_text ~stateless:(stateless world base) ~all_base ()
        in
        (* a request that is a view (a route's): the input and state facts
           a whole tick makes it from *)
        let shown, tail =
          if whole then (List.map Zint.show_fact db @ absent, traced base (List.length base = List.length db))
          else
            match to_base world ~valid ~bad_tick db with
            | Some (base, views) -> (List.map Zint.show_fact base, views_text views ^ traced base true)
            | None -> (List.map Zint.show_fact db @ absent, not_whole_text)
        in
        let lines = shown in
        Some
          (Printf.sprintf
             "\n  Nothing rules out this case (found by the compiler, and confirmed by running the rules on it):\n    %s\n  and no rule answers it.\n%s"
             (String.concat "\n    " lines) tail))
