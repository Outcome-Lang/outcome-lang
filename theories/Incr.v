(** * Incremental ticks

    [Rules.tick] starts every reaction from a list of the whole state and
    rebuilds everything: the relation map, every first-key index, every
    stratum's facts, and the whole next state. An incremental tick ([itick])
    instead keeps, between ticks, one relation map ([pstate]) holding the
    state and the previous tick's derived facts, and:

    - adds the tick's inputs to the map (the inputs are the only facts that
      are new to the database, besides the state relations that changed);
    - re-evaluates only the strata that read a relation whose facts may
      differ from the previous tick's ("dirty"): a stratum whose relations
      all kept their facts keeps its own facts too, which are still in the
      map; a re-evaluated stratum whose facts came out the same makes no
      later stratum dirty;
    - computes the next state as a delta per state relation: facts the
      relation's other rules add, and facts its keep rules
      ([next R(xs) :- R(xs), ...]) stop keeping. When a keep rule's other
      literals are all negated, the facts it stops keeping are those that
      match a fact of a negated relation, found by joining from that
      relation's facts ([cand_rules]) instead of scanning [R];
    - updates the map with the changed relations only, so first-key
      indexes of relations that did not change carry over to the next tick.

    The result is the next state's map, the facts added to and removed from
    the state, and the outputs. [IncrProof.v] relates it to [tick]. *)

From Stdlib Require Import String List Bool.
From Stdlib Require Orders Mergesort.
From OC Require Import Types Order Expr Rules.
Import ListNotations.

(** ** Relation maps, one relation at a time *)

Definition rfacts (m : rmap) (r : rel) : list fact := rm_get m (VStr r).

(** Sets a relation's facts (without an index). *)
Definition rm_set (m : rmap) (r : rel) (fs : list fact) : rmap := RMap.add (VStr r) (Rows fs, None) m.

Definition rm_clear (rs : list rel) (m : rmap) : rmap := fold_left (fun m r => rm_set m r []) rs m.

Fixpoint facts_eqb (a b : list fact) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => match fact_cmp x y with Eq => facts_eqb a' b' | _ => false end
  | _, _ => false
  end.

Definition nonempty {A} (l : list A) : bool := match l with [] => false | _ => true end.

(** A map's entries in the order of their relations' names (the map's own
    key order, [rk_cmp], puts shorter names first). *)
Module EntryOrder <: Orders.TotalLeBool'.
  Definition t := (value * rentry)%type.
  Definition leb (a b : t) : bool := match value_cmp (fst a) (fst b) with Gt => false | _ => true end.
  Theorem leb_total : forall a b, leb a b = true \/ leb b a = true.
  Proof.
    intros a b. unfold leb. rewrite (value_cmp_antisym (fst a) (fst b)).
    destruct (value_cmp (fst a) (fst b)); auto.
  Qed.
End EntryOrder.

Module EntrySort := Mergesort.Sort EntryOrder.

(** Every fact of a map (of the relations [keep] accepts), sorted. The
    relations are taken in the order of their names (a sort of the map's
    entries, one per relation), so the list is already sorted when each
    relation's facts are (they always are in a map built by [rm_add]):
    [norm] then only checks it, instead of sorting the whole state. *)
Definition rm_facts (keep : rel -> bool) (m : rmap) : db :=
  norm (flat_map (fun p : value * rentry => match fst p with VStr r => if keep r then rows_force (fst (snd p)) else [] | _ => [] end)
                 (EntrySort.sort (RMap.elements m))).

(** ** Strata, re-evaluated only when what they read changed *)

Record splan : Type := mk_splan {
  sp_rules : list rule;
  sp_reads : list rel;   (* relations the stratum's bodies mention *)
  sp_heads : list rel;
  sp_ix : list rel;      (* relations it looks up by first key *)
  sp_own : bool;         (* reads its own relations (runs to a fixpoint) *)
  sp_all : list rel;     (* reads and heads, in order, without repeats *)
  sp_cix : list (rel * list nat);  (* relations its plans look up by other columns ([rules_cix]) *)
  sp_vix : list (rel * list nat)   (* and maintaining it incrementally does ([rules_vix]) *)
}.

(** Relation names in increasing order, without repeats (only for speed:
    their slices, laid end to end, are then already sorted). *)
Fixpoint ins_rel (x : rel) (l : list rel) : list rel :=
  match l with
  | [] => [x]
  | y :: l' => match str_cmp x y with Lt => x :: l | Eq => l | Gt => y :: ins_rel x l' end
  end.

Definition sort_rels (l : list rel) : list rel := fold_left (fun acc x => ins_rel x acc) l [].

(** *** The columns a stratum's atoms are looked up by

    A rule's body is evaluated with nothing bound first (a stratum
    computed), and, maintaining a stratum (IvmTick), with some variables
    bound first: the head's (to recheck a candidate), or one atom's (a
    changed fact it matches, to find candidates). Each atom is
    then looked up by the positions of its patterns that are bound; an
    index by those columns finds just its facts. Only a choice of indexes:
    any lookup finds the same facts with or without one. *)

Fixpoint bound_pos (B : list string) (ps : list pat) (i : nat) : list nat :=
  match ps with
  | [] => []
  | p :: ps' =>
      match p with
      | PVar x => if mem x B then i :: bound_pos B ps' (S i) else bound_pos B ps' (S i)
      | PConst _ => i :: bound_pos B ps' (S i)
      | PWild => bound_pos B ps' (S i)
      end
  end.

(** The columns of each atom, the variables [B] bound first (the atom at
    [skip] reads the changed facts instead). *)
Fixpoint body_cols (B : list string) (skip : option nat) (ls : list literal) : list (rel * list nat) :=
  let nx := match skip with Some (S k) => Some k | _ => None end in
  match ls with
  | [] => []
  | LPos r ps :: ls' =>
      match skip with Some 0 => [] | _ => [(r, bound_pos B ps 0)] end ++ body_cols (pat_vars ps ++ B) nx ls'
  | LNeg r ps :: ls' => match skip with Some 0 => [] | _ => [(r, bound_pos B ps 0)] end ++ body_cols B nx ls'
  | LBind x _ :: ls' => body_cols (x :: B) nx ls'
  | LIn x _ :: ls' => body_cols (x :: B) nx ls'
  | LGuard _ :: ls' => body_cols B nx ls'
  end.

Definition head_vars (r : rule) : list string :=
  flat_map (fun e => match e with EVar x => [x] | _ => [] end) (head_args r).

Definition rule_cols (r : rule) : list (rel * list nat) :=
  body_cols [] None (body r) ++ body_cols (head_vars r) None (body r) ++
  flat_map (fun k => match nth_error (body r) k with
                     | Some (LPos _ ps) | Some (LNeg _ ps) => body_cols (pat_vars ps) (Some k) (body r)
                     | _ => []
                     end) (seq 0 (length (body r))).

(** Indexes are by the first two columns, when both are bound (a page's
    elements share their first column, their kind, and differ in their key):
    one more index per relation at most, built in one pass. *)
Definition cols_worth (cs : list nat) : bool :=
  match cs with [] => false | [0] => false | _ => true end.

Definition cols_prefix (cs : list nat) : list nat := firstn (Nat.min 2 (prefix_len cs 0)) cs.

Fixpoint dedup_rc (l : list (rel * list nat)) : list (rel * list nat) :=
  match l with
  | [] => []
  | x :: l' =>
      let rest := dedup_rc l' in
      if existsb (fun y => String.eqb (fst x) (fst y) && (if list_eq_dec PeanoNat.Nat.eq_dec (snd x) (snd y) then true else false)) rest
      then rest else x :: rest
  end.

Definition cix_of (f : rule -> list (rel * list nat)) (s : list rule) : list (rel * list nat) :=
  dedup_rc (filter (fun rc => cols_worth (snd rc))
                   (map (fun rc => (fst rc, cols_prefix (snd rc))) (flat_map f s))).

(** The plans' lookups (each body from no bound variable): what every
    evaluation of the stratum uses. The other patterns of [rule_cols] (the
    head bound, one atom reading the changed facts) are incremental
    maintenance's only, so only it builds their indexes ([IvmTick.stratum_ivm]). *)
Definition rules_cix (s : list rule) : list (rel * list nat) := cix_of (fun r => body_cols [] None (body r)) s.
Definition rules_vix (s : list rule) : list (rel * list nat) := cix_of rule_cols s.

(** The relations indexed by first key alone: those without an index by
    two columns, which [rm_index_cols1] builds with their first-key index in
    one step. *)
Definition rules_ixo (s : list rule) : list rel :=
  let cix := rules_cix s in
  filter (fun r => negb (existsb (fun rc => String.eqb (fst rc) r) cix)) (rules_ix_rels s).

Definition splan_of (s : list rule) : splan :=
  let rd := flat_map (fun r => body_rels (body r)) s in
  mk_splan s rd (heads s) (rules_ixo s) (reads_own s) (sort_rels (rd ++ heads s)) (rules_cix s) (rules_vix s).

(** The indexes a stratum reads through. *)
Definition sp_index (sp : splan) (m : rmap) : rmap := rm_index_cols (sp_cix sp) (rm_index (sp_ix sp) m).

(** One stratum on a map whose entries for the stratum's heads are empty.
    A recursive stratum saturates the facts of just the relations it reads
    and defines. *)
Definition stratum_m (fuel : nat) (sp : splan) (m : rmap) : option rmap :=
  if sp_own sp then
    match saturate fuel (sp_rules sp) (norm (flat_map (rfacts m) (sp_all sp))) with
    | Some ds => Some (rm_add (filter_rel (fun x => mem x (sp_heads sp)) (fun _ => true) ds) m)
    | None => None
    end
  else
    match fuel with
    | O => None
    | S _ => let m1 := sp_index sp m in Some (rm_add (flat_map (flat_out m1) (sp_rules sp)) m1)
    end.

(** Sets of relation names. *)
Definition rset := RSet.t.
Definition rs_mem (x : rel) (s : rset) : bool := RSet.mem (VStr x) s.
Definition rs_add_all (l : list rel) (s : rset) : rset := fold_left (fun s x => RSet.add (VStr x) s) l s.
Definition rs_of (l : list rel) : rset := rs_add_all l RSet.empty.

(** [None]: every relation counts as changed. *)
Definition dirty_in (dirty : option rset) (rs : list rel) : bool :=
  match dirty with None => true | Some ch => existsb (fun x => rs_mem x ch) rs end.

Fixpoint run_strata_c (fuel : nat) (sps : list splan) (dirty : option rset) (m : rmap) : option rmap :=
  match sps with
  | [] => Some m
  | sp :: sps' =>
      if dirty_in dirty (sp_reads sp) then
        match stratum_m fuel sp (rm_clear (sp_heads sp) m) with
        | Some m1 =>
            let ch := filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp) in
            run_strata_c fuel sps' (option_map (rs_add_all ch) dirty) m1
        | None => None
        end
      else run_strata_c fuel sps' dirty m
  end.

(** ** The next state as a delta *)

(** [next R(x1, ..., xn) :- R(x1, ..., xn), B] with distinct variables (and
    no [x = e] in [B]) keeps the facts of [R] for which [B] holds. *)
Definition keep_of (r : rule) : option (list string * list literal) :=
  match ragg r, body r with
  | None, LPos x ps :: b =>
      match pvars ps, evars (head_args r) with
      | Some xs, Some ys =>
          if String.eqb (head r) x && distinct xs && negb (existsb is_bind b)
             && (if list_eq_dec string_dec xs ys then true else false)
          then Some (xs, b) else None
      | _, _ => None
      end
  | _, _ => None
  end.

Definition is_neg (l : literal) : bool := match l with LNeg _ _ => true | _ => false end.

(** For a keep rule whose other literals are all negated, the facts of [x]
    it does not keep: those matching a fact of a negated relation. *)
Definition cand_rules (x : rel) (xs : list string) (b : list literal) : list rule :=
  flat_map (fun l => match l with
                     | LNeg y ps => [mkRule x (map EVar xs) Next [LPos y ps; LPos x (map PVar xs)]]
                     | _ => []
                     end) b.

(** How to find the facts of a relation that may stop holding: none can
    ([KAll]: it has a plain copy rule), the candidates of a keep rule with
    only negated literals ([KAnti]), or all of its facts ([KScan]). *)
Inductive kmode : Type := KAll | KAnti (cs : list rule) | KScan.

Record nplan : Type := mk_nplan {
  np_rel : rel;
  np_keeps : list (list string * list literal);
  np_gens : list rule;    (* its other next rules *)
  np_mode : kmode
}.

Definition mode_of (x : rel) (ks : list (list string * list literal)) : kmode :=
  if existsb (fun k => negb (nonempty (snd k))) ks then KAll
  else match find (fun k => forallb is_neg (snd k)) ks with
       | Some (xs, b) => KAnti (cand_rules x xs b)
       | None => KScan
       end.

Definition nplan_of (rs : list rule) (x : rel) : nplan :=
  let rx := filter (fun r => String.eqb (head r) x) rs in
  let ks := flat_map (fun r => match keep_of r with Some k => [k] | None => [] end) rx in
  let gs := filter (fun r => match keep_of r with Some _ => false | None => true end) rx in
  mk_nplan x ks gs (mode_of x ks).

(** Does keep rule [k] keep fact [f]? *)
Definition keep_holds (m : rmap) (f : fact) (k : list string * list literal) : bool :=
  match match_pats [] (map PVar (fst k)) (snd f) with
  | Some E => nonempty (eval_body_ix (ix_rels (fst k) (snd k)) (body_rels (snd k)) (mk_index m []) [] (snd k) E)
  | None => false
  end.

(** Is [f] in the map? Through its relation's first-key index. *)
Definition in_rmap (m : rmap) (f : fact) : bool := existsb (fact_eqb f) (rm_first m (first_key f)).

(** The facts a relation gains and loses. *)
Definition rel_delta (m : rmap) (np : nplan) : db * db :=
  let gen := norm (flat_map (flat_out m) (np_gens np)) in
  let added := filter (fun f => negb (in_rmap m f)) gen in
  let lost := fun f => negb (existsb (keep_holds m f) (np_keeps np)) in
  let removed := match np_mode np with
    | KAll => []
    | KAnti cs => fresh (filter lost (norm (flat_map (flat_out m) cs))) gen
    | KScan => fresh (filter lost (norm (rfacts m (np_rel np)))) gen
    end in
  (added, removed).

(** Applies every relation's delta to [acc]; also collects what was added
    and removed, and the relations that changed. *)
Definition next_one (m : rmap) (st : rmap * db * db * list rel) (np : nplan) : rmap * db * db * list rel :=
  let '(acc, ad, rm, ch) := st in
  let (a, r) := rel_delta m np in
  if nonempty a || nonempty r then
    (rm_set acc (np_rel np) (fst (merge a (fresh (norm (rfacts m (np_rel np))) r))),
     a ++ ad, r ++ rm, np_rel np :: ch)
  else (acc, ad, rm, ch).

Definition next_step (m : rmap) (nps : list nplan) (acc : rmap) : rmap * db * db * list rel :=
  fold_left (next_one m) nps (acc, [], [], []).

(** ** Incremental ticks *)

(** What carries over between ticks: a relation map, and which relations
    may have facts different from the previous tick's database ([None]: no
    previous tick, so the map holds just the state). With [Some], the map
    holds the state and the facts the strata derived in the previous tick
    (input relations are emptied at the end of each tick). *)
Record pstate : Type := mk_pst {
  ps_map : rmap;
  ps_dirty : option (list rel)
}.

Definition pst_init (s : db) : pstate := mk_pst (build_rmap s) None.

(** Everything about a program an incremental tick needs, computed once. *)
Record iplan : Type := mk_iplan {
  ip_prog : prog;
  ip_ok : bool;
  ip_strata : list splan;
  ip_hs : list rel;     (* relations the strata define *)
  ip_nh : list rel;     (* relations the next rules define *)
  ip_next : list nplan;
  ip_nix : list rel;    (* relations the next step looks up by first key *)
  ip_outs : list rel    (* output relations *)
}.

(** Strata define disjoint relations, read no relation a later stratum
    defines, and define none of the next rules' relations. *)
Fixpoint strata_sep (ss : list (list rule)) (nh : list rel) : bool :=
  match ss with
  | [] => true
  | s :: ss' =>
      let later := flat_map heads ss' in
      forallb (fun h => negb (mem h later) && negb (mem h nh)) (heads s)
      && forallb (fun x => negb (mem x later)) (flat_map (fun r => body_rels (body r)) s)
      && strata_sep ss' nh
  end.

Fixpoint uniq (l : list rel) : list rel :=
  match l with [] => [] | x :: l' => if mem x l' then uniq l' else x :: uniq l' end.

Definition iplan_of (p : prog) : iplan :=
  let nh := uniq (heads (next_rules p)) in
  let nps := map (nplan_of (next_rules p)) nh in
  let cands := flat_map (fun np => match np_mode np with KAnti cs => cs | _ => [] end) nps in
  mk_iplan p (strata_sep (strata p) nh) (map splan_of (strata p)) (flat_map heads (strata p)) nh nps
    (nh ++ rules_ix_rels (next_rules p ++ cands))
    (filter (fun x => has_role (decls p) Output (x, [])) (map rname (decls p))).

Definition fact_rels (fs : db) : list rel := uniq (map fst fs).

(** The state a [pstate] stands for. *)
Definition pst_db (pl : iplan) (ps : pstate) : db :=
  match ps_dirty ps with
  | None => rm_facts (fun _ => true) (ps_map ps)
  | Some _ => rm_facts (fun r => negb (mem r (ip_hs pl))) (ps_map ps)
  end.

(** The reference tick on the whole state, for what the incremental one does
    not cover (never the case for checked programs and platform inputs). *)
Definition itick_full (pl : iplan) (fuel : nat) (ps : pstate) (inputs : db) : option (pstate * db * db * db) :=
  let s := pst_db pl ps in
  match tick fuel (ip_prog pl) s inputs with
  | Some (s', outs) => Some (pst_init s', fresh s' s, fresh s s', outs)
  | None => None
  end.

(** When an incremental tick applies: the program's strata are separate
    ([strata_sep]), the inputs are of no relation a rule defines, and
    (without a previous tick) the state has no facts of relations the strata
    define. Checked programs and platform inputs always pass. *)
Definition itick_ok (pl : iplan) (ps : pstate) (inputs : db) : bool :=
  ip_ok pl && negb (existsb (fun r => mem r (ip_hs pl) || mem r (ip_nh pl)) (fact_rels inputs))
  && match ps_dirty ps with
     | None => negb (existsb (fun r => nonempty (rfacts (ps_map ps) r)) (ip_hs pl))
     | Some _ => true
     end.

(** Without a previous tick, relations of the state that no next rule
    defines: they lose their facts. *)
Definition junk_of (pl : iplan) (ps : pstate) : list rel :=
  match ps_dirty ps with
  | None => filter (fun r => negb (mem r (ip_nh pl)) && nonempty (rfacts (ps_map ps) r))
              (RMap.fold (fun k _ acc => match k with VStr r => r :: acc | _ => acc end) (ps_map ps) [])
  | Some _ => []
  end.

Definition itick_go (pl : iplan) (fuel : nat) (ps : pstate) (inputs : db) : option (pstate * db * db * db) :=
  let irs := fact_rels inputs in
  let junk := junk_of pl ps in
  match run_strata_c fuel (ip_strata pl) (option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps))
                     (rm_add inputs (ps_map ps)) with
  | Some mf =>
      let m1 := rm_index (ip_nix pl) mf in
      let '(m2, ad, rm, ch) := next_step m1 (ip_next pl) m1 in
      Some (mk_pst (rm_clear (junk ++ irs) m2) (Some (junk ++ ch ++ irs)), norm ad,
            norm (flat_map (rfacts (ps_map ps)) junk ++ rm), norm (flat_map (rfacts mf) (ip_outs pl)))
  | None => None
  end.

(** One reaction: the next [pstate], the facts added to and removed from the
    state, and the outputs. *)
Definition itick (pl : iplan) (fuel : nat) (ps : pstate) (inputs : db) : option (pstate * db * db * db) :=
  if itick_ok pl ps inputs then itick_go pl fuel ps inputs else itick_full pl fuel ps inputs.
