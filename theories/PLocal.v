(** * Local ticks on the partitions they may touch.

    [Partition.tick_part] shows that a local tick, restricted to a set [R] of
    partitions (and the global facts), is the tick of the state restricted to
    them. So when every partition outside [R] keeps its state and makes no
    outputs, the tick is the tick of the state restricted to [R], spliced
    into the state. This file chooses such an [R] without running every
    partition's rules ([pl_tick]), and proves the result is the tick
    ([pl_tick_correct]).

    The "quiet tick" of partition [q] is the tick of the state restricted to
    [q] (its facts and the global ones) with no inputs at all. It depends on
    [q]'s state and the global state alone, so the runtime remembers it for
    each partition ([quiet_part]), and for the global state alone
    ([quiet_glob]). [q] is stable when its quiet tick keeps [q]'s state and
    makes no outputs in [q] (nor outputs made from [q] without naming it).

    The frame lemma ([frame]): in a local tick, partition [q]'s facts are
    those of its quiet tick, unless some rule instance at [q] reads a global
    relation whose truth, at that instance, differs between the tick and the
    quiet tick. Such an instance would have to fire first somewhere, at a
    point where [q]'s facts so far are quiet-tick facts and its global facts
    are the tick's or the quiet tick's. So it suffices to look for instances
    whose body holds over the remembered quiet facts of every partition and
    the global facts of both ticks, with its negated literals dropped (which
    only makes it hold more often), and at which a global literal differs
    ([plan], [sel_ok]). Rules whose global relations have the same facts in
    both ticks need no look at all.

    [R] is the partitions such instances are at, the unstable ones, and those
    where the quiet tick of the global state alone makes state or outputs.
    Outside [R], each partition is its quiet tick: it keeps its state and
    makes no outputs. What [pl_tick_correct] assumes of the runtime is that
    the remembered quiet ticks are those of the current state ([cache_ok]),
    and that [prep], [crels] and [tick_local] were computed for this program
    and these inputs.

    Main results:
    - [plan_sound]: what the selection guarantees ([sel_ok]) for every
      partition it leaves out.
    - [frame], [frame_next], [frame_proj]: the frame lemma, for derived
      facts, next state, and outputs made from one partition.
    - [pl_tick_correct]: [pl_tick] computes [tick]. *)

From Stdlib Require Import ZArith String List Bool Lia Arith Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination Parallel Partition.
From OC Require Static Props.
Import ListNotations.

(** ** The selection *)

(** A body with its negated literals dropped. *)
Definition relax (ls : list literal) : list literal :=
  filter (fun l => match l with LNeg _ _ => false | _ => true end) ls.

Definition relax_rule (r : rule) : rule := mkRuleA (head r) (head_args r) (rwhen r) (relax (body r)) None.

(** The atoms of a body (with or without [not]) over global relations. *)
Definition glob_atoms (sp : pspec) (ls : list literal) : list (rel * list pat) :=
  flat_map (fun l => match lit_atom l with
                     | Some (x, ps) => match pcol sp x with None => [(x, ps)] | Some _ => [] end
                     | None => []
                     end) ls.

(** Facts cut into runs of one relation, so that the facts of a few
    relations are found without a pass over all of them ([rels_facts_in]). *)
Fixpoint rel_runs (d : db) : list (rel * db) :=
  match d with
  | [] => []
  | f :: d' =>
      match rel_runs d' with
      | (x, fs) :: rs => if String.eqb (fst f) x then (x, f :: fs) :: rs else (fst f, [f]) :: (x, fs) :: rs
      | [] => [(fst f, [f])]
      end
  end.

Definition rels_facts (runs : list (rel * db)) (xs : list rel) : db :=
  flat_map (fun xr => if mem (fst xr) xs then snd xr else []) runs.

Lemma rel_runs_rel : forall d x fs g, In (x, fs) (rel_runs d) -> In g fs -> fst g = x /\ In g d.
Proof.
  induction d as [|f d IH]; intros x fs g Hin Hg; simpl in Hin; [destruct Hin |].
  destruct (rel_runs d) as [|[y gs] rs] eqn:Hr.
  - destruct Hin as [Heq | []]. inversion Heq; subst. destruct Hg as [<- | []]. split; [reflexivity | left; reflexivity].
  - destruct (String.eqb (fst f) y) eqn:E.
    + destruct Hin as [Heq | Hin].
      * inversion Heq; subst. destruct Hg as [<- | Hg].
        -- apply String.eqb_eq in E. split; [exact E | left; reflexivity].
        -- destruct (IH x gs g (or_introl eq_refl) Hg). split; [auto | right; auto].
      * destruct (IH x fs g (or_intror Hin) Hg). split; [auto | right; auto].
    + destruct Hin as [Heq | Hin].
      * inversion Heq; subst. destruct Hg as [<- | []]. split; [reflexivity | left; reflexivity].
      * destruct (IH x fs g Hin Hg). split; [auto | right; auto].
Qed.

Lemma rel_runs_spec : forall d f, In f d -> exists fs, In (fst f, fs) (rel_runs d) /\ In f fs.
Proof.
  induction d as [|g d IH]; intros f Hf; [destruct Hf |]. simpl.
  destruct (rel_runs d) as [|[y gs] rs] eqn:Hr.
  - destruct Hf as [<- | Hf]; [exists [g]; split; left; reflexivity |].
    destruct (IH f Hf) as [fs [Hin _]]. destruct Hin.
  - destruct (String.eqb (fst g) y) eqn:E.
    + apply String.eqb_eq in E. destruct Hf as [<- | Hf].
      * exists (g :: gs). rewrite E. split; left; reflexivity.
      * destruct (IH f Hf) as [fs [Hin Hfs]]. destruct Hin as [Heq | Hin].
        -- injection Heq as Hy Hgs. subst gs. exists (g :: fs). split; [left; f_equal; congruence | right; exact Hfs].
        -- exists fs. split; [right; exact Hin | exact Hfs].
    + destruct Hf as [<- | Hf]; [exists [g]; split; left; reflexivity |].
      destruct (IH f Hf) as [fs [Hin Hfs]]. exists fs. split; [right; exact Hin | exact Hfs].
Qed.

Lemma rels_facts_in : forall d xs f, In f (rels_facts (rel_runs d) xs) <-> In f d /\ mem (fst f) xs = true.
Proof.
  intros d xs f. unfold rels_facts. rewrite in_flat_map. split.
  - intros [[x fs] [Hin Hf]]. simpl in Hf. destruct (mem x xs) eqn:Hm; [| destruct Hf].
    destruct (rel_runs_rel d x fs f Hin Hf) as [Hx Hd]. subst x. auto.
  - intros [Hd Hm]. destruct (rel_runs_spec d f Hd) as [fs [Hin Hf]]. exists (fst f, fs). simpl. rewrite Hm. auto.
Qed.

(** The facts a relaxed body reads. *)
Definition rule_src (runs : list (rel * db)) (r : rule) : db := rels_facts runs (pos_rels (relax (body r))).

(** Does the atom's truth at [E] differ between [d1] and [d0]? *)
Definition differs (E : env) (d1 d0 : db) (a : rel * list pat) : bool :=
  negb (Bool.eqb (existsb (matches E (fst a) (snd a)) d1) (existsb (matches E (fst a) (snd a)) d0)).

(** The partition an instance is at: the rule's partition variable, or for a
    rule with a global body, the partition of its head. [None]: unknown. *)
Definition inst_val (sp : pspec) (r : rule) (E : env) : option (list value) :=
  match body_var sp (body r) with
  | Some (Some l) => match lookup E l with Some v => Some [v] | None => None end
  | Some None =>
      match pcol sp (head r) with
      | Some i =>
          match nth_error (head_args r) i with
          | Some e => match eval E e with Some v => Some [v] | None => None end
          | None => None
          end
      | None => Some []
      end
  | None => None
  end.

Definition is_nil {A} (l : list A) : bool := match l with [] => true | _ => false end.

Definition opt_cat (a b : option (list value)) : option (list value) :=
  match a, b with Some x, Some y => Some (x ++ y) | _, _ => None end.

(** The partitions where an instance of [r] whose relaxed body holds over
    [dev] reads a global atom whose truth differs between [d1] and [d0]. *)
Definition rule_sel (sp : pspec) (runs : list (rel * db)) (d1 d0 : db) (r : rule) (gas : list (rel * list pat)) : option (list value) :=
  let gx := map fst gas in
  let d1r := filter_rel (fun x => mem x gx) (fun _ => true) d1 in
  let d0r := filter_rel (fun x => mem x gx) (fun _ => true) d0 in
  fold_left (fun acc E => if existsb (differs E d1r d0r) gas then opt_cat (inst_val sp r E) acc else acc)
            (sols (rule_src runs r) (relax_rule r)) (Some []).

(** The relations with different facts in [d1] and [d0]. *)
Definition changed (d1 d0 : db) : list rel := map fst (fresh d1 d0 ++ fresh d0 d1).

(** The partitions where a rule may fire differently in the tick (global
    facts [d1]) than in the quiet tick (global facts [d0]); [dev] has the
    remembered quiet facts and both. *)
Definition plan (sp : pspec) (rs : list (rule * list (rel * list pat))) (qfs : list db) (d1 d0 : db)
    : option (list value) :=
  let ch := changed d1 d0 in
  let d1c := filter_rel (fun x => mem x ch) (fun _ => true) d1 in
  let d0c := filter_rel (fun x => mem x ch) (fun _ => true) d0 in
  let cands := filter (fun rg => existsb (fun a => mem (fst a) ch) (snd rg)) rs in
  (* the facts the candidate rules' relaxed bodies read *)
  let need := flat_map (fun rg => pos_rels (relax (body (fst rg)))) cands in
  let runs := rel_runs (flat_map (filter_rel (fun x => mem x need) (fun _ => true)) (qfs ++ [d1; d0])) in
  fold_left (fun acc rg =>
               if existsb (fun a => mem (fst a) ch) (snd rg)
               then opt_cat (rule_sel sp runs d1c d0c (fst rg) (snd rg)) acc else acc)
            cands (Some []).

(** The program's rules that read global relations, with their global atoms
    (computed once per program). *)
Definition prep (sp : pspec) (p : prog) : list (rule * list (rel * list pat)) :=
  filter (fun rg => negb (is_nil (snd rg))) (map (fun r => (r, glob_atoms sp (body r))) (all_rules p)).

(** ** Quiet ticks *)

Definition has_glob (sp : pspec) (r : rule) : bool :=
  match glob_atoms sp (body r) with [] => false | _ => true end.

(** The partitioned relations that rules with global atoms read positively:
    the facts of quiet ticks worth remembering. *)
Definition crels (sp : pspec) (p : prog) : list rel :=
  flat_map (fun r => if has_glob sp r
                     then filter (fun x => match pcol sp x with Some _ => true | None => false end) (pos_rels (body r))
                     else []) (all_rules p).

Definition no_part (sp : pspec) (f : fact) : bool := match part_of sp f with None => true | Some _ => false end.



(** The partitions of some facts. *)
Definition parts_in (sp : pspec) (fs : db) : list value :=
  flat_map (fun f => match part_of sp f with Some v => [v] | None => [] end) fs.

(** The partitions of the instances, holding in [d], of the rules making an
    output from one partition without naming it. *)
Definition proj_parts (sp : pspec) (p : prog) (d : db) : list value :=
  flat_map (fun r => if proj_head sp p (head r)
                     then flat_map (fun E => match inst_part sp r E with Some v => [v] | None => [] end) (sols d r)
                     else []) (concat (strata p)).

(** The quiet tick of the global state [G], which is the quiet tick of every
    partition without state: its derived facts, and the partitions where it
    makes state or outputs (those run in every tick). *)
Definition quiet_glob (fuel : nat) (p : prog) (sp : pspec) (G : db) : option (db * list value) :=
  match tick_d fuel p G [] with
  | Some (d, (st, out)) =>
      Some (d, parts_in sp st ++ parts_in sp out ++
               (if forallb (fun f => negb (proj_head sp p (fst f))) out then [] else proj_parts sp p d))
  | None => None
  end.

(** Filtering facts by their partition. Facts of one relation sit next to
    each other, so the partition column is looked up only when the relation
    changes ([part_filter_eq] shows this is plain [filter]). *)
Fixpoint part_filter_go (sp : pspec) (g : option value -> bool) (last : rel) (c : option nat) (d : db) : db :=
  match d with
  | [] => []
  | f :: d' =>
      let c' := if String.eqb (fst f) last then c else pcol sp (fst f) in
      if g (match c' with Some i => nth_error (snd f) i | None => None end)
      then f :: part_filter_go sp g (fst f) c' d' else part_filter_go sp g (fst f) c' d'
  end.

Definition part_filter (sp : pspec) (g : option value -> bool) (d : db) : db :=
  match d with [] => [] | f :: _ => part_filter_go sp g (fst f) (pcol sp (fst f)) d end.

Lemma part_filter_eq : forall sp g d, part_filter sp g d = filter (fun f => g (part_of sp f)) d.
Proof.
  intros sp g d. destruct d as [|f0 d]; [reflexivity |]. unfold part_filter.
  assert (H : forall d last c, c = pcol sp last -> part_filter_go sp g last c d = filter (fun f => g (part_of sp f)) d).
  { intros d1. induction d1 as [|f d2 IH]; intros last c Hc; [reflexivity |]. simpl.
    assert (Hc' : (if String.eqb (fst f) last then c else pcol sp (fst f)) = pcol sp (fst f)).
    { destruct (String.eqb (fst f) last) eqn:E; [apply String.eqb_eq in E; subst; reflexivity | reflexivity]. }
    rewrite Hc'. unfold part_of. destruct (g _); [f_equal |]; apply IH; reflexivity. }
  apply H. reflexivity.
Qed.

Definition globals_of (sp : pspec) (st : db) : db := part_filter sp (fun o => match o with None => true | Some _ => false end) st.

(** The quiet tick of partition [q], from [base] (its facts and the global
    ones): is [q] stable, and the facts to remember (those of the relations
    [cr], which is [crels sp p], computed once per program). *)
Definition quiet_part (fuel : nat) (p : prog) (sp : pspec) (cr : list rel) (q : value) (base : db) : bool * db :=
  match tick_d fuel p base [] with
  | Some (d, (st, out)) =>
      (db_eqb (part_filter sp (at_sel q) st) (part_filter sp (at_sel q) base)
       && forallb (fun f => negb (part_is sp q f)) out
       && (forallb (fun f => negb (proj_head sp p (fst f))) out || is_nil (proj_out sp p (at_sel q) d)),
       part_filter sp (at_sel q) (filter_rel (fun x => mem x cr) (fun _ => true) d))
  | None => (false, [])
  end.

Definition keep_in (sp : pspec) (R : list value) (f : fact) : bool :=
  match part_of sp f with Some v => in_vals v R | None => true end.

Definition sel_in (R : list value) (o : option value) : bool :=
  match o with Some v => in_vals v R | None => true end.

(** The tick of [S] with inputs [inp], run on the partitions it may touch
    (and the partitions it ran on), from the remembered quiet ticks: [ge] of
    the global state, [entries] of each partition. [loc] and [loc0] are
    [tick_local] of [inp] and of no inputs. Anything unusual runs the full
    tick. *)
Definition pl_tick (fuel : nat) (p : prog) (sp : pspec) (rs : list (rule * list (rel * list pat))) (loc loc0 : bool)
    (ge : option (db * list value))
    (entries : list (value * (bool * db))) (S inp : db) : option (list value) * option (db * db) :=
  match ge with
  | Some (d0, extra) =>
  if loc && loc0 && forallb (no_part sp) inp then
    match tick_d fuel p (globals_of sp S) inp with
    | Some (d1, _) =>
        match plan sp rs (map (fun e => snd (snd e)) entries) d1 d0 with
        | Some R0 =>
            let R := canon (R0 ++ extra ++ map fst (filter (fun e => negb (fst (snd e))) entries)) in
            match tick_d fuel p (part_filter sp (sel_in R) S) inp with
            | Some (dR, (stR, outR)) =>
                let pr := filter (fun f => proj_head sp p (fst f)) outR in
                (Some R,
                 Some (add_facts (filter (keep_in sp R) stR) (part_filter sp (fun o => negb (sel_in R o)) S),
                       add_facts (if is_nil pr then [] else proj_out sp p (sel_in R) dR)
                                 (filter (fun f => keep_in sp R f && negb (proj_head sp p (fst f))) outR)))
            | None => (None, tick fuel p S inp)
            end
        | None => (None, tick fuel p S inp)
        end
    | None => (None, tick fuel p S inp)
    end
  else (None, tick fuel p S inp)
  | None => (None, tick fuel p S inp)
  end.

(** ** What the selection guarantees *)

Definition matchex (s : env) (x : rel) (ps : list pat) (d : db) : Prop :=
  exists vs, In (x, vs) d /\ Forall2 (pmatch s) ps vs.

(** Instance [s] of [r] is at partition [q]. *)
Definition inst_at (sp : pspec) (r : rule) (s : env) (q : value) : Prop :=
  match body_var sp (body r) with
  | Some (Some l) => lookup s l = Some q
  | Some None =>
      match pcol sp (head r) with
      | Some i => match nth_error (head_args r) i with Some e => eval s e = Some q | None => True end
      | None => False
      end
  | None => True
  end.

(** No instance of [r] at [q] whose relaxed body holds in [src] reads a
    global atom whose truth differs between [d1] and [d0]. *)
Definition sel_ok (sp : pspec) (src : fset) (d1 d0 : db) (r : rule) (q : value) : Prop :=
  forall s, inst_at sp r s q -> Forall (holds src s) (relax (body r)) ->
  forall l x ps, In l (body r) -> lit_atom l = Some (x, ps) -> pcol sp x = None ->
  (matchex s x ps d1 <-> matchex s x ps d0).

Lemma fold_opt : forall {A} (g : A -> option (list value)) (c : A -> bool) l acc R,
  fold_left (fun acc a => if c a then opt_cat (g a) acc else acc) l acc = Some R ->
  (exists R0, acc = Some R0 /\ incl R0 R) /\
  (forall a, In a l -> c a = true -> exists vs, g a = Some vs /\ incl vs R).
Proof.
  intros A g c. induction l as [|a l IH]; intros acc R H; simpl in H.
  - subst acc. split; [exists R; split; [reflexivity | intros x Hx; exact Hx] | intros a []].
  - destruct (IH _ _ H) as [[R1 [Hacc HR1]] Hall]. split.
    + destruct (c a).
      * unfold opt_cat in Hacc. destruct (g a) as [vs|]; [| discriminate].
        destruct acc as [R0|]; [| discriminate]. inversion Hacc; subst R1.
        exists R0. split; [reflexivity |]. intros x Hx. apply HR1, in_or_app. right. exact Hx.
      * subst acc. exists R1. auto.
    + intros a' [<- | Ha'] Hc; [| apply Hall; auto].
      rewrite Hc in Hacc. unfold opt_cat in Hacc. destruct (g a) as [vs|]; [| discriminate].
      destruct acc as [R0|]; [| discriminate]. inversion Hacc; subst R1.
      exists vs. split; [reflexivity |]. intros x Hx. apply HR1, in_or_app. left. exact Hx.
Qed.

Lemma check_body_relax : forall D ls G G', check_body D G ls = Some G' -> check_body D G (relax ls) = Some G'.
Proof.
  intros D. induction ls as [|l ls IH]; intros G G' H; simpl in *; [exact H |].
  destruct l as [r ps | r ps | x e | e | x e]; simpl.
  - destruct (cols D r) as [ts|]; [| discriminate].
    destruct (check_pats G ps ts) as [G1|]; [| discriminate]. apply IH, H.
  - destruct (cols D r) as [ts|]; [| discriminate].
    destruct (check_neg_pats G ps ts); [| discriminate]. apply IH, H.
  - destruct (lookup G x); [discriminate |]. destruct (typeof G e); [| discriminate]. apply IH, H.
  - destruct (typeof G e) as [[]|]; try discriminate. apply IH, H.
  - destruct (lookup G x); [discriminate |].
    destruct (typeof G e) as [[| | | | ? ? | ? ? | t]|]; try discriminate. apply IH, H.
Qed.

Lemma relax_in : forall l ls, In l (relax ls) <-> In l ls /\ match l with LNeg _ _ => False | _ => True end.
Proof.
  intros l ls. unfold relax. rewrite filter_In. destruct l; split; intros [H1 H2]; auto; discriminate.
Qed.

Lemma check_exprs_nth : forall G es ts i e, check_exprs G es ts = true -> nth_error es i = Some e ->
  exists t, typeof G e = Some t.
Proof.
  intros G. induction es as [|e0 es IH]; intros ts i e H Hi; [destruct i; discriminate |].
  destruct ts as [|t ts]; simpl in H; [discriminate |].
  destruct (typeof G e0) as [t0|] eqn:Ht0; [| discriminate]. apply andb_true_iff in H as [_ H].
  destruct i as [|i]; simpl in Hi; [inversion Hi; subst; eauto | eapply IH; eauto].
Qed.

Lemma check_agg_nth : forall G es t ts i e, check_agg_cols G es t ts = true -> nth_error es i = Some e ->
  exists t', typeof G e = Some t'.
Proof.
  intros G. induction es as [|e0 es IH]; intros t ts i e H Hi; [destruct i; discriminate |].
  destruct ts as [|t1 ts]; simpl in H; [discriminate |].
  destruct (typeof G e0) as [t0|] eqn:Ht0; [| discriminate]. apply andb_true_iff in H as [_ H].
  destruct i as [|i]; simpl in Hi; [inversion Hi; subst; eauto | eapply IH; eauto].
Qed.

(** A checked rule's body context, and what it types. *)
Lemma rule_ctx : forall D r, check_rule D r = true ->
  exists G, check_body D [] (body r) = Some G /\
    (forall i e, nth_error (head_args r) i = Some e -> exists t, typeof G e = Some t).
Proof.
  intros D r H. unfold check_rule in H.
  destruct (find_decl D (head r)) as [dcl|]; [| discriminate].
  destruct (check_body D [] (body r)) as [G|]; [| discriminate].
  apply andb_true_iff in H as [_ H]. exists G. split; [reflexivity |].
  intros i e Hi. unfold check_head in H. destruct (ragg r) as [a|].
  - destruct (typeof G a) as [t|]; [| discriminate]. eapply check_agg_nth; eauto.
  - eapply check_exprs_nth; eauto.
Qed.

Lemma matches_iff : forall E s x ps f,
  (forall y, In (PVar y) ps -> lookup E y <> None /\ lookup E y = lookup s y) ->
  matches E x ps f = true <-> fst f = x /\ Forall2 (pmatch s) ps (snd f).
Proof.
  intros E s x ps [x0 vs] Hb. unfold matches. simpl. rewrite andb_true_iff, String.eqb_eq. split.
  - intros [Hx Hm]. split; [exact Hx |].
    destruct (match_pats E ps vs) as [E1|] eqn:Hm1; [| discriminate].
    destruct (match_pats_sound _ _ _ _ Hm1) as [Hext Hpm].
    eapply pmatch_transfer; [| exact Hpm]. intros y Hy. destruct (Hb y Hy) as [Hn He].
    destruct (lookup E y) as [v|] eqn:Hv; [| contradiction]. rewrite <- He. apply Hext, Hv.
  - intros [Hx Hm]. split; [exact Hx |].
    assert (Hm' : Forall2 (pmatch E) ps vs).
    { eapply pmatch_transfer; [| exact Hm]. intros y Hy. symmetry. apply (Hb y Hy). }
    rewrite (pmatch_match_pats _ _ _ Hm'). reflexivity.
Qed.

Lemma existsb_matches : forall E s x ps d,
  (forall y, In (PVar y) ps -> lookup E y <> None /\ lookup E y = lookup s y) ->
  existsb (matches E x ps) d = true <-> matchex s x ps d.
Proof.
  intros E s x ps d Hb. rewrite existsb_exists. unfold matchex. split.
  - intros [[x0 vs] [Hin Hm]]. apply (matches_iff E s x ps (x0, vs) Hb) in Hm as [Hx Hm]. simpl in *. subst.
    exists vs. auto.
  - intros [vs [Hin Hm]]. exists (x, vs). split; [exact Hin |]. apply (matches_iff E s); auto.
Qed.

Lemma glob_atoms_in : forall sp ls x ps, In (x, ps) (glob_atoms sp ls) <->
  exists l, In l ls /\ lit_atom l = Some (x, ps) /\ pcol sp x = None.
Proof.
  intros sp ls x ps. unfold glob_atoms. rewrite in_flat_map. split.
  - intros [l [Hl Hx]]. destruct (lit_atom l) as [[y qs]|] eqn:Ha; [| destruct Hx].
    destruct (pcol sp y) eqn:Hc; [destruct Hx |]. destruct Hx as [Heq | []]. inversion Heq; subst. eauto.
  - intros [l [Hl [Ha Hc]]]. exists l. rewrite Ha, Hc. split; [exact Hl | left; reflexivity].
Qed.

Lemma filter_rel_in : forall (pr : rel -> bool) d f, In f (filter_rel pr (fun _ => true) d) <-> In f d /\ pr (fst f) = true.
Proof. intros pr d f. rewrite filter_rel_eq1, filter_In. tauto. Qed.

Lemma matchex_filter : forall (pr : rel -> bool) s x ps d, pr x = true ->
  (matchex s x ps (filter_rel pr (fun _ => true) d) <-> matchex s x ps d).
Proof.
  intros pr s x ps d Hx. unfold matchex. split; intros [vs [Hin Hm]]; exists vs; split; auto.
  - apply filter_rel_in in Hin. tauto.
  - apply filter_rel_in. auto.
Qed.

Lemma eval_body_dom : forall D ls G0 G1 E1 d, check_body D G0 ls = Some G1 -> dom_eq G0 E1 ->
  forall E2, In E2 (eval_body d ls E1) -> dom_eq G1 E2.
Proof.
  intros D. induction ls as [|l1 ls IH]; intros G0 G1 E1 d Hc HD E2 Hin; simpl in *.
  - inversion Hc; subst. destruct Hin as [<- | []]. exact HD.
  - destruct l1 as [r1 ps1 | r1 ps1 | x1 e1 | e1 | x1 e1].
    + destruct (cols D r1) as [ts|]; [| discriminate].
      destruct (check_pats G0 ps1 ts) as [G2|] eqn:Hp; [| discriminate].
      apply in_flat_map in Hin as [f [_ Hin]]. destruct (String.eqb (fst f) r1); [| destruct Hin].
      destruct (match_pats E1 ps1 (snd f)) as [E3|] eqn:Hm; [| destruct Hin].
      eapply IH; [exact Hc | eapply match_pats_dom; eauto | exact Hin].
    + destruct (cols D r1) as [ts|]; [| discriminate].
      destruct (check_neg_pats G0 ps1 ts); [| discriminate].
      destruct (existsb (matches E1 r1 ps1) d); [destruct Hin |]. eapply IH; eauto.
    + destruct (lookup G0 x1); [discriminate |]. destruct (typeof G0 e1) as [t1|]; [| discriminate].
      destruct (eval E1 e1) as [v1|]; [| destruct Hin]. eapply IH; [exact Hc | apply dom_eq_cons, HD | exact Hin].
    + destruct (typeof G0 e1) as [[]|]; try discriminate.
      destruct (eval E1 e1) as [v|]; [| destruct Hin]. destruct v; try destruct Hin.
      destruct b; [| destruct Hin]. eapply IH; eauto.
    + destruct (lookup G0 x1); [discriminate |].
      destruct (typeof G0 e1) as [[| | | | ? ? | ? ? | t1]|]; try discriminate.
      destruct (eval E1 e1) as [v1|]; [| destruct Hin]. apply in_flat_map in Hin as [w [_ Hin]].
      eapply IH; [exact Hc | apply dom_eq_cons, HD | exact Hin].
Qed.

(** [rule_sel] finds every instance it is responsible for. *)
Lemma rule_sel_sound : forall D sp dev d1 d0 r R q, check_rule D r = true ->
  rule_sel sp (rel_runs dev) d1 d0 r (glob_atoms sp (body r)) = Some R -> ~ In q R -> sel_ok sp (in_db dev) d1 d0 r q.
Proof.
  intros D sp dev d1 d0 r R q Hc Hs Hq s Hat Hrel l x ps Hl Ha Hpc.
  destruct (rule_ctx D r Hc) as [G [Hb Hty]].
  assert (Hbr := check_body_relax _ _ _ _ Hb).
  (* the relaxed body holds over the facts [rule_src] picks *)
  assert (Hsrc : Forall (holds (in_db (rule_src (rel_runs dev) r)) s) (relax (body r))).
  { rewrite Forall_forall in *. intros l0 Hl0. specialize (Hrel l0 Hl0).
    destruct l0 as [y qs | y qs | y e | e | y e]; simpl in *; auto.
    - destruct Hrel as [vs [Hv Hm]]. exists vs. split; [| exact Hm].
      unfold in_db, rule_src. apply rels_facts_in. split; [exact Hv |]. simpl.
      apply mem_In. eapply pos_rels_in. exact Hl0.
    - apply relax_in in Hl0 as [_ []]. }
  destruct (eval_body_complete _ _ _ _ _ _ _ Hbr dom_eq_nil (agree_nil [] s) Hsrc) as [E [HE HA]].
  assert (HEs : In E (sols (rule_src (rel_runs dev) r) (relax_rule r))) by (apply sols_iff; exact HE).
  (* every variable of an atom is bound in [E], as in [s] *)
  assert (Hbound : forall l0 y qs, In l0 (body r) -> lit_atom l0 = Some (y, qs) ->
             forall z, In (PVar z) qs -> lookup E z <> None /\ lookup E z = lookup s z).
  { intros l0 y qs Hl0 Ha0 z Hz. pose proof (check_body_bound _ _ _ _ Hb l0 y qs Hl0 Ha0 z Hz) as Hg.
    destruct (lookup G z) as [t|] eqn:Hgz; [| contradiction]. rewrite (HA z t Hgz). split; [| reflexivity].
    rewrite <- (HA z t Hgz). intros Hn.
    apply (proj2 (eval_body_dom _ _ _ _ _ _ Hbr dom_eq_nil E HE z)) in Hn. congruence. }
  (* E's contribution *)
  unfold rule_sel in Hs.
  destruct (fold_opt _ _ _ _ _ Hs) as [_ Hall].
  set (gas := glob_atoms sp (body r)) in *.
  set (d1r := filter_rel (fun x0 => mem x0 (map fst gas)) (fun _ => true) d1) in *.
  set (d0r := filter_rel (fun x0 => mem x0 (map fst gas)) (fun _ => true) d0) in *.
  assert (Hgx : mem x (map fst gas) = true).
  { apply mem_In. apply in_map_iff. exists (x, ps). split; [reflexivity |]. apply glob_atoms_in. eauto. }
  destruct (existsb (differs E d1r d0r) gas) eqn:Hd.
  - exfalso. destruct (Hall E HEs Hd) as [vs [Hiv Hincl]]. apply Hq, Hincl.
    unfold inst_val, inst_at in *. destruct (body_var sp (body r)) as [[y|]|] eqn:Hbv.
    + destruct (body_var_occurs sp _ y Hbv) as [l1 [z [qs [Hl1 [Ha1 Hy]]]]].
      destruct (Hbound l1 z qs Hl1 Ha1 y Hy) as [_ Heq]. rewrite Heq, Hat in Hiv. inversion Hiv. left. reflexivity.
    + destruct (pcol sp (head r)) as [i|]; [| contradiction].
      destruct (nth_error (head_args r) i) as [e|] eqn:Hn; [| discriminate].
      destruct (Hty i e Hn) as [t Ht]. rewrite (eval_agree e G E s t Ht HA), Hat in Hiv.
      inversion Hiv. left. reflexivity.
    + discriminate.
  - assert (Hnd : differs E d1r d0r (x, ps) = false).
    { destruct (differs E d1r d0r (x, ps)) eqn:E1; [| reflexivity].
      assert (existsb (differs E d1r d0r) gas = true).
      { apply existsb_exists. exists (x, ps). split; [apply glob_atoms_in; eauto | exact E1]. }
      congruence. }
    unfold differs in Hnd. simpl in Hnd. apply negb_false_iff, Bool.eqb_prop in Hnd.
    rewrite <- (matchex_filter (fun x0 => mem x0 (map fst gas)) s x ps d1 Hgx), <- (matchex_filter (fun x0 => mem x0 (map fst gas)) s x ps d0 Hgx). fold d1r d0r.
    rewrite <- (existsb_matches E s x ps d1r (Hbound l x ps Hl Ha)),
            <- (existsb_matches E s x ps d0r (Hbound l x ps Hl Ha)), Hnd.
    reflexivity.
Qed.

Lemma changed_same : forall d1 d0 x vs, ~ In x (changed d1 d0) -> (In (x, vs) d1 <-> In (x, vs) d0).
Proof.
  intros d1 d0 x vs Hx. unfold changed in Hx. split; intros Hin.
  - destruct (in_dec fact_eq_dec (x, vs) d0) as [H | H]; [exact H |]. exfalso. apply Hx.
    apply in_map_iff. exists (x, vs). split; [reflexivity |]. apply in_or_app. left. apply fresh_complete; auto.
  - destruct (in_dec fact_eq_dec (x, vs) d1) as [H | H]; [exact H |]. exfalso. apply Hx.
    apply in_map_iff. exists (x, vs). split; [reflexivity |]. apply in_or_app. right. apply fresh_complete; auto.
Qed.

(** [plan] finds every partition where a rule may fire differently. *)
Theorem plan_sound : forall sp p qfs d1 d0 R q, wf_prog p = true ->
  plan sp (prep sp p) qfs d1 d0 = Some R -> ~ In q R ->
  forall r, In r (all_rules p) -> sel_ok sp (in_db (concat qfs ++ d1 ++ d0)) d1 d0 r q.
Proof.
  intros sp p qfs d1 d0 R q Hwf Hp Hq r Hr.
  assert (Hc : check_rule (decls p) r = true).
  { unfold all_rules in Hr. apply in_app_or in Hr as [Hr | Hr]; [apply rule_checked; auto |].
    unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf. destruct Hwf as [[[[_ _] Hn] _] _].
    rewrite forallb_forall in Hn. apply Hn, Hr. }
  unfold plan in Hp. destruct (fold_opt _ _ _ _ _ Hp) as [_ Hall].
  set (ch := changed d1 d0) in *.
  destruct (existsb (fun a => mem (fst a) ch) (glob_atoms sp (body r))) eqn:Hch.
  - assert (Hin : In (r, glob_atoms sp (body r)) (prep sp p)).
    { unfold prep. apply filter_In. split; [apply in_map_iff; exists r; split; [reflexivity | exact Hr] |]. simpl.
      destruct (glob_atoms sp (body r)); [discriminate | reflexivity]. }
    assert (Hinc : In (r, glob_atoms sp (body r)) (filter (fun rg => existsb (fun a => mem (fst a) ch) (snd rg)) (prep sp p)))
      by (apply filter_In; split; [exact Hin | exact Hch]).
    destruct (Hall _ Hinc Hch) as [vs [Hs Hincl]]. simpl in Hs.
    pose proof (rule_sel_sound _ _ _ _ _ _ _ q Hc Hs (fun H => Hq (Hincl q H))) as Hsel0.
    assert (Hsel : sel_ok sp (in_db (concat qfs ++ d1 ++ d0)) (filter_rel (fun x => mem x ch) (fun _ => true) d1)
                     (filter_rel (fun x => mem x ch) (fun _ => true) d0) r q).
    { intros s Hat Hrel l x ps Hl Ha Hpc. refine (Hsel0 s Hat _ l x ps Hl Ha Hpc).
    (* the facts the relaxed body reads are among those [plan] keeps *)
    rewrite Forall_forall in *. intros l0 Hl0. specialize (Hrel l0 Hl0).
    destruct l0 as [y qs | y qs | y e | e | y e]; try exact Hrel; [| apply relax_in in Hl0 as [_ []]].
    destruct Hrel as [ws [Hw Hm]]. exists ws. split; [| exact Hm].
    unfold in_db in *. apply in_flat_map.
    assert (Hy : mem y (flat_map (fun rg => pos_rels (relax (body (fst rg))))
                   (filter (fun rg => existsb (fun a => mem (fst a) ch) (snd rg)) (prep sp p))) = true).
    { apply mem_In, in_flat_map. exists (r, glob_atoms sp (body r)). split; [exact Hinc |]. eapply pos_rels_in. exact Hl0. }
    rewrite !in_app_iff in Hw. destruct Hw as [Hw | [Hw | Hw]].
    - apply in_concat in Hw as [dq [Hdq Hw]]. exists dq. split; [apply in_or_app; left; exact Hdq |].
      apply filter_rel_in. auto.
    - exists d1. split; [apply in_or_app; right; left; reflexivity | apply filter_rel_in; auto].
    - exists d0. split; [apply in_or_app; right; right; left; reflexivity | apply filter_rel_in; auto].
    }
    intros s Hat Hrel l x ps Hl Ha Hpc. specialize (Hsel s Hat Hrel l x ps Hl Ha Hpc).
    destruct (in_dec string_dec x ch) as [Hx | Hx].
    + assert (Hm : mem x ch = true) by (apply mem_In, Hx).
      rewrite <- (matchex_filter (fun x => mem x ch) s x ps d1 Hm), <- (matchex_filter (fun x => mem x ch) s x ps d0 Hm).
      exact Hsel.
    + unfold matchex. split; intros [ws [Hin' Hm]]; exists ws; split; auto; apply (changed_same d1 d0 x ws Hx); auto.
  - intros s _ _ l x ps Hl Ha Hpc.
    assert (Hx : ~ In x ch).
    { intros Hin. assert (existsb (fun a => mem (fst a) ch) (glob_atoms sp (body r)) = true).
      { apply existsb_exists. exists (x, ps). split; [apply glob_atoms_in; eauto | apply mem_In, Hin]. }
      congruence. }
    unfold matchex. split; intros [vs [Hin Hm]]; exists vs; split; auto; apply (changed_same d1 d0 x vs Hx); auto.
Qed.

(** ** One instance

    An instance at [q] whose global literals have the same truth in [dX] and
    [dY] holds in [Q] when it holds in [P], given how [P] and [Q] relate to
    them. *)

Lemma body_xfer : forall sp q r s (P Q : fset) dX dY,
  (forall l x ps vs, In l (body r) -> lit_atom l = Some (x, ps) -> pcol sp x <> None ->
     Forall2 (pmatch s) ps vs -> part_of sp (x, vs) = Some q) ->
  (forall x ps vs, In (LPos x ps) (body r) -> part_of sp (x, vs) = Some q -> P (x, vs) -> Q (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) (body r) -> part_of sp (x, vs) = Some q -> Q (x, vs) -> P (x, vs)) ->
  (forall x ps vs, In (LPos x ps) (body r) -> pcol sp x = None -> P (x, vs) -> In (x, vs) dX) ->
  (forall x ps vs, In (LPos x ps) (body r) -> pcol sp x = None -> In (x, vs) dY -> Q (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) (body r) -> pcol sp x = None -> In (x, vs) dX -> P (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) (body r) -> pcol sp x = None -> Q (x, vs) -> In (x, vs) dY) ->
  (forall l x ps, In l (body r) -> lit_atom l = Some (x, ps) -> pcol sp x = None ->
     (matchex s x ps dX <-> matchex s x ps dY)) ->
  Forall (holds P s) (body r) -> Forall (holds Q s) (body r).
Proof.
  intros sp q r s P Q dX dY Hq Hpk Hnk Hpg Hpg' Hng Hng' Hga Hall.
  rewrite Forall_forall in *. intros l Hl. specialize (Hall l Hl).
  destruct l as [x ps | x ps | y e | e | y e]; simpl in *; auto.
  - destruct Hall as [vs [Hv Hm]]. destruct (pcol sp x) as [i|] eqn:Hc.
    + exists vs. split; [| exact Hm]. eapply Hpk; [exact Hl | | exact Hv].
      eapply Hq; [exact Hl | reflexivity | rewrite Hc; discriminate | exact Hm].
    + assert (Hx : matchex s x ps dX) by (exists vs; split; [eapply Hpg; eauto | exact Hm]).
      apply (Hga _ x ps Hl eq_refl Hc) in Hx as [ws [Hw Hm']]. exists ws. split; [eapply Hpg'; eauto | exact Hm'].
  - intros [vs [Hv Hm]]. apply Hall. destruct (pcol sp x) as [i|] eqn:Hc.
    + exists vs. split; [| exact Hm]. eapply Hnk; [exact Hl | | exact Hv].
      eapply Hq; [exact Hl | reflexivity | rewrite Hc; discriminate | exact Hm].
    + assert (Hx : matchex s x ps dY) by (exists vs; split; [eapply Hng'; eauto | exact Hm]).
      apply (Hga _ x ps Hl eq_refl Hc) in Hx as [ws [Hw Hm']]. exists ws. split; [eapply Hng; eauto | exact Hm'].
Qed.

Lemma has_glob_false : forall sp r, has_glob sp r = false ->
  forall l x ps, In l (body r) -> lit_atom l = Some (x, ps) -> pcol sp x = None -> False.
Proof.
  intros sp r H l x ps Hl Ha Hc. unfold has_glob in H.
  assert (Hin : In (x, ps) (glob_atoms sp (body r))) by (apply glob_atoms_in; eauto).
  destruct (glob_atoms sp (body r)); [destruct Hin | discriminate].
Qed.

Lemma crels_in : forall sp p r x ps, In r (all_rules p) -> has_glob sp r = true ->
  In (LPos x ps) (body r) -> pcol sp x <> None -> mem x (crels sp p) = true.
Proof.
  intros sp p r x ps Hr Hg Hl Hc. apply mem_In. unfold crels. apply in_flat_map. exists r.
  split; [exact Hr |]. rewrite Hg. apply filter_In. split; [eapply pos_rels_in; eauto |].
  destruct (pcol sp x); [reflexivity | contradiction].
Qed.

Lemma inst_parts : forall sp r s q, inst_at sp r s q -> body_var sp (body r) <> None ->
  forall l x ps vs, In l (body r) -> lit_atom l = Some (x, ps) -> pcol sp x <> None ->
  Forall2 (pmatch s) ps vs -> part_of sp (x, vs) = Some q.
Proof.
  intros sp r s q Hat Hbv l x ps vs Hl Ha Hc Hm. unfold inst_at in Hat.
  destruct (body_var sp (body r)) as [[y|]|] eqn:Hb; [| | contradiction].
  - destruct (pcol sp x) as [i|] eqn:Hci; [| contradiction].
    pose proof (body_var_some sp _ l x ps i y Hb Hl Ha Hci) as Hpi.
    destruct (forall2_nth _ _ _ _ _ Hm Hpi) as [w [Hw Hpw]]. simpl in Hpw.
    unfold part_of. simpl. rewrite Hci, Hw. congruence.
  - exfalso. apply Hc. eapply body_var_none; eauto.
Qed.

(** An instance at [q]: the selection says its global literals agree, so it
    transfers. *)
Lemma inst_xfer : forall sp p q src d1 d0 r s (P Q : fset) dX dY,
  In r (all_rules p) -> inst_at sp r s q -> body_var sp (body r) <> None ->
  sel_ok sp src d1 d0 r q -> ((dX = d1 /\ dY = d0) \/ (dX = d0 /\ dY = d1)) ->
  (forall x ps vs, In (LPos x ps) (body r) -> part_of sp (x, vs) = Some q -> P (x, vs) -> Q (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) (body r) -> part_of sp (x, vs) = Some q -> Q (x, vs) -> P (x, vs)) ->
  (forall x ps vs, In (LPos x ps) (body r) -> pcol sp x = None -> P (x, vs) -> In (x, vs) dX) ->
  (forall x ps vs, In (LPos x ps) (body r) -> pcol sp x = None -> In (x, vs) dY -> Q (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) (body r) -> pcol sp x = None -> In (x, vs) dX -> P (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) (body r) -> pcol sp x = None -> Q (x, vs) -> In (x, vs) dY) ->
  (forall g, In g dX -> src g) ->
  (forall x ps vs, In (LPos x ps) (body r) -> mem x (crels sp p) = true -> part_of sp (x, vs) = Some q -> P (x, vs) -> src (x, vs)) ->
  Forall (holds P s) (body r) -> Forall (holds Q s) (body r).
Proof.
  intros sp p q src d1 d0 r s P Q dX dY Hr Hat Hbv Hsel Hor Hpk Hnk Hpg Hpg' Hng Hng' HsX HsK Hall.
  assert (Hq := inst_parts sp r s q Hat Hbv).
  eapply body_xfer; [exact Hq | exact Hpk | exact Hnk | exact Hpg | exact Hpg' | exact Hng | exact Hng' | | exact Hall].
  intros l x ps Hl Ha Hc.
  destruct (has_glob sp r) eqn:Hg; [| exfalso; eapply has_glob_false; eauto].
  assert (Hrel : Forall (holds src s) (relax (body r))).
  { rewrite Forall_forall in *. intros l0 Hl0. apply relax_in in Hl0 as [Hl0 Hn].
    specialize (Hall l0 Hl0). destruct l0 as [y qs | y qs | y e | e | y e]; simpl in *; try contradiction; try exact Hall.
    destruct Hall as [vs [Hv Hm]]. exists vs. split; [| exact Hm].
    destruct (pcol sp y) as [i|] eqn:Hcy.
    - apply (HsK y qs); [exact Hl0 | eapply crels_in; eauto; rewrite Hcy; discriminate | | exact Hv].
      eapply Hq; [exact Hl0 | reflexivity | rewrite Hcy; discriminate | exact Hm].
    - apply HsX. eapply Hpg; eauto. }
  pose proof (Hsel s Hat Hrel l x ps Hl Ha Hc) as H.
  destruct Hor as [[-> ->] | [-> ->]]; [exact H | symmetry; exact H].
Qed.

(** An instance of a local rule making a fact of [q] is at [q]. *)
Lemma inst_at_local : forall sp r s vs ext q,
  rule_local sp r = true -> eval_exprs s (head_args r) = Some vs ->
  part_of sp (head r, vs ++ ext) = Some q -> inst_at sp r s q.
Proof.
  intros sp r s vs ext q Hloc Hvs Hp. unfold rule_local in Hloc. unfold inst_at. unfold part_of in Hp. simpl in Hp.
  destruct (body_var sp (body r)) as [[y|]|]; [| | discriminate].
  - destruct (pcol sp (head r)) as [i|]; [| discriminate].
    destruct (nth_error (head_args r) i) as [e|] eqn:Hn; [| discriminate].
    destruct e; try discriminate. apply String.eqb_eq in Hloc. subst.
    destruct (eval_exprs_nth _ _ _ _ _ Hvs Hn) as [v [Hev Hv]]. simpl in Hev.
    rewrite (nth_error_app_l _ ext _ _ Hv) in Hp. congruence.
  - destruct (pcol sp (head r)) as [i|]; [| discriminate].
    destruct (nth_error (head_args r) i) as [e|] eqn:Hn; [| exact I].
    destruct (eval_exprs_nth _ _ _ _ _ Hvs Hn) as [v [Hev Hv]].
    rewrite (nth_error_app_l _ ext _ _ Hv) in Hp. congruence.
Qed.

(** ** One stratum, then all of them *)

Lemma lm_agree : forall (K : fact -> Prop) rs B B' M M',
  least_model rs B M -> least_model rs B' M' -> neg_frozen rs ->
  (forall f, K f -> B f -> B' f) ->
  (forall r f P, In r rs -> K f -> sub P M -> (forall g, K g -> P g -> M' g) ->
     (forall x vs, ~ In x (heads rs) -> M (x, vs) -> P (x, vs)) ->
     consequence P r f -> consequence M' r f) ->
  forall f, K f -> M f -> M' f.
Proof.
  intros K rs B B' M M' [HB [HC [HF Hmin]]] [HB' [HC' [HF' _]]] Hfz HBB Hr.
  set (N := fun f => M f /\ (K f -> M' f)).
  assert (Hfr : forall x vs, ~ In x (heads rs) -> M (x, vs) -> N (x, vs)).
  { intros x vs Hx Hm. split; [exact Hm |]. intros Hk.
    destruct (HF _ Hm) as [Hb | Hb]; [apply HB', HBB; [exact Hk | exact Hb] | contradiction]. }
  assert (Hsub : sub M N).
  { apply Hmin.
    - intros f Hf. split; [apply HB, Hf | intros Hk; apply HB', HBB; [exact Hk | exact Hf]].
    - intros r f Hrr Hc. split.
      + apply (HC r f Hrr). eapply consequence_transfer; [| | | exact Hc].
        * intros x ps vs _ [Hm _]. exact Hm.
        * intros x ps vs Hn Hm. apply Hfr; [eapply frozen_neg; eauto | exact Hm].
        * intros Ha x ps vs Hl. split; [intros [Hm _]; exact Hm |].
          intros Hm. apply Hfr; [eapply frozen_agg; eauto | exact Hm].
      + intros Hk. apply (HC' r f Hrr). eapply (Hr r f N Hrr Hk); [intros g [Hg _]; exact Hg | | | exact Hc].
        * intros g Hg [_ Hm]. apply Hm, Hg.
        * intros x vs Hx Hm. apply Hfr; auto.
    - intros f [Hf _]. apply HF, Hf. }
  intros f Hk Hf. apply (Hsub f Hf), Hk.
Qed.

(** What the transfer of a rule needs: [M] and [M'] are the final models,
    [P] is below [M], [Q] is the stratum model on the other side. *)
Definition xfer_hyp (K : fact -> Prop) (rs : list rule) (M M' : fset) : Prop :=
  forall r f (P Q : fset), In r rs -> K f ->
    sub P M -> (forall g, K g -> P g -> Q g) -> sub Q M' ->
    (forall x ps vs, In (LNeg x ps) (body r) \/ (ragg r <> None /\ In (LPos x ps) (body r)) -> M (x, vs) -> P (x, vs)) ->
    (forall x ps vs, In (LNeg x ps) (body r) \/ (ragg r <> None /\ In (LPos x ps) (body r)) ->
       K (x, vs) -> Q (x, vs) -> P (x, vs)) ->
    (forall x ps vs, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> M' (x, vs) -> Q (x, vs)) ->
    consequence P r f -> consequence Q r f.

Lemma framed_rest : forall s ss M1 M, strat_ok (s :: ss) = true -> strata_model ss M1 M ->
  forall r x ps vs, In r s -> In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> M (x, vs) -> M1 (x, vs).
Proof.
  intros s ss M1 M Hok Hm r x ps vs Hr Hl Hf.
  destruct (Static.strata_model_framed _ _ _ Hm _ Hf) as [H | H]; [exact H |].
  exfalso. eapply (Static.strat_ok_reads s ss r Hok Hr x ps Hl). exact H.
Qed.

Lemma frozen_lit : forall rs r x ps, neg_frozen rs -> In r rs ->
  In (LNeg x ps) (body r) \/ (ragg r <> None /\ In (LPos x ps) (body r)) -> ~ In x (heads rs).
Proof.
  intros rs r x ps Hfz Hr [Hl | [Ha Hl]]; [eapply frozen_neg | eapply frozen_agg]; eauto.
Qed.

Lemma base_frozen : forall (K : fact -> Prop) rs BX BY X1 Y1, least_model rs BX X1 -> least_model rs BY Y1 ->
  (forall g, K g -> BY g -> BX g) ->
  forall x vs, ~ In x (heads rs) -> K (x, vs) -> Y1 (x, vs) -> X1 (x, vs).
Proof.
  intros K rs BX BY X1 Y1 [HBX _] [_ [_ [HFY _]]] HBY x vs Hx Hkx Hy.
  destruct (HFY _ Hy) as [H | H]; [apply HBX, HBY; auto | contradiction].
Qed.

Lemma sm_agree : forall (K : fact -> Prop) ss B B' M M',
  strata_model ss B M -> strata_model ss B' M' -> strat_ok ss = true -> Forall neg_frozen ss ->
  xfer_hyp K (concat ss) M M' -> xfer_hyp K (concat ss) M' M ->
  (forall f, K f -> (B f <-> B' f)) ->
  forall f, K f -> (M f <-> M' f).
Proof.
  intros K ss B B' M M' Hsm. revert B'.
  induction Hsm as [B M HS | s ss B M1 M Hl Hm IH]; intros B' H2 Hok Hfz HA HB HBB f Hk;
    inversion H2 as [B0 M0 HS2 | s0 ss0 B0 M12 M0 Hl2 Hm2]; subst.
  - rewrite <- (HS f), <- (HS2 f). apply HBB, Hk.
  - inversion Hfz as [| s1 ss1 Hfz0 Hfz1]; subst.
    assert (Hok' : strat_ok ss = true) by (simpl in Hok; apply andb_true_iff in Hok as [_ Hok]; exact Hok).
    assert (HAs : xfer_hyp K (concat ss) M M').
    { intros r; intros. eapply HA; eauto. simpl. apply in_or_app. right. auto. }
    assert (HBs : xfer_hyp K (concat ss) M' M).
    { intros r; intros. eapply HB; eauto. simpl. apply in_or_app. right. auto. }
    assert (Hsub1 := Props.strata_model_sub _ _ _ Hm).
    assert (Hsub2 := Props.strata_model_sub _ _ _ Hm2).
    assert (Hfr1 := framed_rest s ss M1 M Hok Hm).
    assert (Hfr2 := framed_rest s ss M12 M' Hok Hm2).
    apply (IH M12 Hm2 Hok' Hfz1 HAs HBs); [| exact Hk].
    intros g Hg. split.
    + apply (lm_agree K s B B' M1 M12 Hl Hl2 Hfz0); [intros h Hh Hb; apply HBB; auto | | exact Hg].
      intros r f0 P Hr Hk0 HPM HPK HPfz Hc.
      eapply (HA r f0 P M12); [simpl; apply in_or_app; left; exact Hr | exact Hk0 | | exact HPK | exact Hsub2 | | | | exact Hc].
      * intros h Hh. apply Hsub1, HPM, Hh.
      * intros x ps vs Hl0 Hmx. apply HPfz; [eapply frozen_lit; eauto |].
        apply (Hfr1 r x ps vs Hr); [tauto | exact Hmx].
      * intros x ps vs Hl0 Hkx Hq. apply HPfz; [eapply frozen_lit; eauto |].
        apply (base_frozen K s B B' M1 M12 Hl Hl2); [intros h Hh Hb; apply HBB; auto | eapply frozen_lit; eauto | exact Hkx | exact Hq].
      * intros x ps vs Hl0 Hmx. apply (Hfr2 r x ps vs Hr Hl0 Hmx).
    + apply (lm_agree K s B' B M12 M1 Hl2 Hl Hfz0); [intros h Hh Hb; apply HBB; auto | | exact Hg].
      intros r f0 P Hr Hk0 HPM HPK HPfz Hc.
      eapply (HB r f0 P M1); [simpl; apply in_or_app; left; exact Hr | exact Hk0 | | exact HPK | exact Hsub1 | | | | exact Hc].
      * intros h Hh. apply Hsub2, HPM, Hh.
      * intros x ps vs Hl0 Hmx. apply HPfz; [eapply frozen_lit; eauto |].
        apply (Hfr2 r x ps vs Hr); [tauto | exact Hmx].
      * intros x ps vs Hl0 Hkx Hq. apply HPfz; [eapply frozen_lit; eauto |].
        apply (base_frozen K s B' B M12 M1 Hl2 Hl); [intros h Hh Hb; apply HBB; auto | eapply frozen_lit; eauto | exact Hkx | exact Hq].
      * intros x ps vs Hl0 Hmx. apply (Hfr1 r x ps vs Hr Hl0 Hmx).
Qed.

(** ** The rules of a local tick transfer *)

Lemma part_of_glob : forall sp x vs, pcol sp x = None -> part_of sp (x, vs) = None.
Proof. intros sp x vs H. unfold part_of. simpl. rewrite H. reflexivity. Qed.

Lemma swap_or : forall (A : Type) (a b c d : A), (a = c /\ b = d) \/ (a = d /\ b = c) -> (b = c /\ a = d) \/ (b = d /\ a = c).
Proof. intros A a b c d [[H1 H2] | [H1 H2]]; [right | left]; auto. Qed.

Lemma xfer_rules : forall sp p q rs src d1 d0 (M M' : fset) dX dY LX,
  wf_prog p = true -> (forall r, In r rs -> In r (all_rules p)) ->
  (forall r, In r rs -> rule_local sp r = true \/ proj_head sp p (head r) = true \/ blocked LX r = true) ->
  (forall g, M g -> In (fst g) LX) ->
  (forall r, In r (all_rules p) -> sel_ok sp src d1 d0 r q) ->
  ((dX = d1 /\ dY = d0) \/ (dX = d0 /\ dY = d1)) ->
  (forall g, part_of sp g = None -> proj_head sp p (fst g) = false -> (M g <-> In g dX)) ->
  (forall g, part_of sp g = None -> proj_head sp p (fst g) = false -> (M' g <-> In g dY)) ->
  (forall g, In g d1 -> src g) -> (forall g, In g d0 -> src g) ->
  ((forall g, part_of sp g = Some q -> mem (fst g) (crels sp p) = true -> M' g -> src g) \/
   (forall g, part_of sp g = Some q -> mem (fst g) (crels sp p) = true -> M g -> src g)) ->
  xfer_hyp (fun g => part_of sp g = Some q) rs M M'.
Proof.
  intros sp p q rs src d1 d0 M M' dX dY LX Hwf Hrs Hcls HML Hsel Hor HMX HMY Hs1 Hs0 HsQ.
  intros r f P Q Hr Hk HPM HPK HQM Hfz Hfzk Hrd Hc.
  assert (Hra := Hrs r Hr).
  assert (Hun : forall x ps, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> proj_head sp p x = false)
    by (intros x ps Hl; eapply proj_head_unread; eauto).
  assert (HsX : forall g, In g dX -> src g) by (destruct Hor as [[-> _] | [-> _]]; auto).
  assert (HsY : forall g, In g dY -> src g) by (destruct Hor as [[_ ->] | [_ ->]]; auto).
  assert (HsP : forall x ps vs, In (LPos x ps) (body r) -> mem x (crels sp p) = true -> part_of sp (x, vs) = Some q ->
                  P (x, vs) -> src (x, vs)).
  { intros x ps vs _ Hm Hkx Hp. destruct HsQ as [H | H]; apply H; auto. }
  (* global facts of the rule's relations, on each side *)
  assert (HgX : forall x ps vs, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> pcol sp x = None ->
                  (M (x, vs) <-> In (x, vs) dX)).
  { intros x ps vs Hl Hc0. apply HMX; [apply part_of_glob, Hc0 | apply (Hun x ps Hl)]. }
  assert (HgY : forall x ps vs, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> pcol sp x = None ->
                  (M' (x, vs) <-> In (x, vs) dY)).
  { intros x ps vs Hl Hc0. apply HMY; [apply part_of_glob, Hc0 | apply (Hun x ps Hl)]. }
  destruct (Hcls r Hr) as [Hloc | [Hph | Hbl]].
  2: { exfalso. rewrite <- (consequence_head _ _ _ Hc) in Hph.
       destruct (proj_head_parts sp p (fst f) Hph) as [_ [Hpc _]].
       unfold part_of in Hk. rewrite Hpc in Hk. discriminate. }
  2: { exfalso. destruct (blocked_inv _ _ Hbl) as [x [ps [Hin Hx]]].
       destruct (consequence_pos _ _ _ Hc x ps Hin) as [vs Hvs]. apply Hx, (HML (x, vs)), HPM, Hvs. }
  assert (Hbv : body_var sp (body r) <> None).
  { unfold rule_local in Hloc. destruct (body_var sp (body r)); [discriminate | discriminate]. }
  (* P to Q, for an instance at q *)
  assert (Hfw : forall s, inst_at sp r s q -> Forall (holds P s) (body r) -> Forall (holds Q s) (body r)).
  { intros s Hat Hall. refine (inst_xfer sp p q src d1 d0 r s P Q dX dY Hra Hat Hbv (Hsel r Hra) Hor _ _ _ _ _ _ HsX HsP Hall).
    - intros x ps vs _ Hkx Hp. apply HPK; auto.
    - intros x ps vs Hl Hkx Hq. eapply Hfzk; [left; exact Hl | exact Hkx | exact Hq].
    - intros x ps vs Hl Hc0 Hp. apply (HgX x ps vs (or_introl Hl) Hc0), HPM, Hp.
    - intros x ps vs Hl Hc0 Hy. apply (Hrd x ps); [left; exact Hl |]. apply (HgY x ps vs (or_introl Hl) Hc0), Hy.
    - intros x ps vs Hl Hc0 Hx. apply (Hfz x ps); [left; exact Hl |]. apply (HgX x ps vs (or_intror Hl) Hc0), Hx.
    - intros x ps vs Hl Hc0 Hq. apply (HgY x ps vs (or_intror Hl) Hc0), HQM, Hq. }
  unfold consequence in Hc |- *. destruct (ragg r) as [e|] eqn:Hag.
  - assert (Hne : Some e <> None) by discriminate.
    destruct Hc as [k [l [[v Hv] [Hs [Hmem Hf]]]]]. subst f.
    assert (Hiff : forall s, eval_exprs s (head_args r) = Some k ->
              (Forall (holds P s) (body r) <-> Forall (holds Q s) (body r))).
    { intros s Hks. assert (Hat := inst_at_local sp r s k [list_to_value l] q Hloc Hks Hk).
      split; [apply Hfw, Hat |]. intros Hall.
      refine (inst_xfer sp p q src d1 d0 r s Q P dY dX Hra Hat Hbv (Hsel r Hra) (swap_or _ _ _ _ _ Hor) _ _ _ _ _ _ HsY _ Hall).
      - intros x ps vs Hl Hkx Hq. eapply Hfzk; [right; split; [exact Hne | exact Hl] | exact Hkx | exact Hq].
      - intros x ps vs _ Hkx Hp. apply HPK; auto.
      - intros x ps vs Hl Hc0 Hq. apply (HgY x ps vs (or_introl Hl) Hc0), HQM, Hq.
      - intros x ps vs Hl Hc0 Hx. apply (Hfz x ps); [right; split; [exact Hne | exact Hl] |].
        apply (HgX x ps vs (or_introl Hl) Hc0), Hx.
      - intros x ps vs Hl Hc0 Hy. apply (Hrd x ps); [right; exact Hl |]. apply (HgY x ps vs (or_intror Hl) Hc0), Hy.
      - intros x ps vs Hl Hc0 Hp. apply (HgX x ps vs (or_intror Hl) Hc0), HPM, Hp.
      - intros x ps vs Hl Hm Hkx Hq. apply (HsP x ps vs Hl Hm Hkx).
        eapply Hfzk; [right; split; [exact Hne | exact Hl] | exact Hkx | exact Hq]. }
    assert (Hg : forall w, agg_group P r e k w <-> agg_group Q r e k w).
    { intros w. unfold agg_group. split; intros [s [Hb [Hk' He]]]; exists s; repeat split; auto;
        apply (Hiff s Hk'); exact Hb. }
    exists k, l. repeat split; auto.
    + exists v. apply Hg, Hv.
    + intros Hw. apply Hg, Hmem, Hw.
    + intros Hw. apply Hmem, Hg, Hw.
  - destruct Hc as [s [vs [Hall [Hvs Hf]]]]. subst f.
    assert (Hk' : part_of sp (head r, vs ++ []) = Some q) by (rewrite app_nil_r; exact Hk).
    exists s, vs. split; [| split; auto]. apply Hfw; [eapply inst_at_local; eauto | exact Hall].
Qed.

(** ** The frame lemma *)

Definition same_db (a b : db) : Prop := forall f, In f a <-> In f b.

Lemma globals_in : forall sp st f, In f (globals_of sp st) <-> In f st /\ part_of sp f = None.
Proof.
  intros sp st f. unfold globals_of. rewrite part_filter_eq, filter_In.
  destruct (part_of sp f); split; intros [H1 H2]; auto; discriminate.
Qed.

Lemma kept_none : forall sp f, kept sp (fun _ => False) f <-> part_of sp f = None.
Proof. intros sp f. unfold kept. destruct (part_of sp f); split; intros H; try contradiction; try discriminate; auto. Qed.

Lemma kept_at : forall sp q f, part_of sp f = Some q -> kept sp (eq q) f.
Proof. intros sp q f H. unfold kept. rewrite H. reflexivity. Qed.

(** Each rule of a local tick (with inputs, and with none) is local, makes
    an output from one partition, or is blocked in both. *)
Lemma local_cls : forall sp p inp, tick_local sp p inp = true -> tick_local sp p [] = true ->
  forall r, In r (all_rules p) ->
    rule_local sp r = true \/ proj_head sp p (head r) = true \/
    (blocked (live p inp) r = true /\ blocked (live p []) r = true).
Proof.
  intros sp p inp H1 H0 r Hr.
  destruct (tick_local_parts sp p inp H1) as [Ha _]. destruct (tick_local_parts sp p [] H0) as [Hb _].
  destruct (Ha r Hr) as [? | [? | Hx]]; auto. destruct (Hb r Hr) as [? | [? | Hy]]; auto.
Qed.

Section Frame.
  Variables (fuel : nat) (p : prog) (sp : pspec) (q : value) (S inp base G0 : db).
  Variables (d d1 d0 dq0 stq outq : db) (x1 y0 : db * db) (src : fset).
  Hypothesis Hwf : wf_prog p = true.
  Hypothesis HS : state_only (decls p) S.
  Hypothesis Hloc : tick_local sp p inp = true.
  Hypothesis Hloc0 : tick_local sp p [] = true.
  Hypothesis Hinp : forallb (no_part sp) inp = true.
  Hypothesis Hrun : run_strata fuel (strata p) (add_facts inp S) = Some d.
  Hypothesis Hd1 : tick_d fuel p (globals_of sp S) inp = Some (d1, x1).
  Hypothesis HG0 : same_db G0 (globals_of sp S).
  Hypothesis Hd0 : tick_d fuel p G0 [] = Some (d0, y0).
  Hypothesis Hbase : same_db base (part_restrict sp q S).
  Hypothesis Hdq : tick_d fuel p base [] = Some (dq0, (stq, outq)).
  Hypothesis HsK : forall g, part_of sp g = Some q -> mem (fst g) (crels sp p) = true -> In g dq0 -> src g.
  Hypothesis Hs1 : forall g, In g d1 -> src g.
  Hypothesis Hs0 : forall g, In g d0 -> src g.
  Hypothesis Hsel : forall r, In r (all_rules p) -> sel_ok sp src d1 d0 r q.

  Lemma so_glob : state_only (decls p) (globals_of sp S).
  Proof. intros f Hf. apply globals_in in Hf as [Hf _]. apply HS, Hf. Qed.

  Lemma so_base : state_only (decls p) base.
  Proof. intros f Hf. apply Hbase, part_restrict_in in Hf as [Hf _]. apply HS, Hf. Qed.

  Lemma so_G0 : state_only (decls p) G0.
  Proof. intros f Hf. apply HG0 in Hf. apply so_glob, Hf. Qed.

  Lemma run1 : run_strata fuel (strata p) (add_facts inp (globals_of sp S)) = Some d1.
  Proof.
    unfold tick_d in Hd1. destruct (run_strata fuel (strata p) (add_facts inp (globals_of sp S))); [| discriminate].
    inversion Hd1; subst. reflexivity.
  Qed.

  Lemma run0 : run_strata fuel (strata p) (add_facts [] G0) = Some d0.
  Proof.
    unfold tick_d in Hd0. destruct (run_strata fuel (strata p) (add_facts [] G0)); [| discriminate].
    inversion Hd0; subst. reflexivity.
  Qed.

  Lemma runq : run_strata fuel (strata p) (add_facts [] base) = Some dq0.
  Proof.
    unfold tick_d in Hdq. destruct (run_strata fuel (strata p) (add_facts [] base)); [| discriminate].
    inversion Hdq; subst. reflexivity.
  Qed.

  Lemma stq_eq : stq = fst (apply_all dq0 (next_rules p) []).
  Proof.
    unfold tick_d in Hdq. destruct (run_strata fuel (strata p) (add_facts [] base)); [| discriminate].
    inversion Hdq; subst. reflexivity.
  Qed.

  Lemma outq_eq : outq = outputs (decls p) dq0.
  Proof.
    unfold tick_d in Hdq. destruct (run_strata fuel (strata p) (add_facts [] base)); [| discriminate].
    inversion Hdq; subst. reflexivity.
  Qed.

  (** The tick's global facts are those of the tick of the global state. *)
  Lemma glob1 : forall g, part_of sp g = None -> proj_head sp p (fst g) = false -> (In g d <-> In g d1).
  Proof.
    intros g Hg Hh.
    apply (run_part sp (fun _ => False) fuel p inp S (globals_of sp S) d d1 Hwf Hloc HS so_glob); auto.
    - intros f Hk. apply kept_none in Hk. rewrite globals_in. tauto.
    - apply run1.
    - apply kept_none, Hg.
  Qed.

  (** The quiet tick's global facts are those of the quiet tick of the global
      state. *)
  Lemma glob0 : forall g, part_of sp g = None -> proj_head sp p (fst g) = false -> (In g dq0 <-> In g d0).
  Proof.
    intros g Hg Hh.
    apply (run_part sp (fun _ => False) fuel p [] base G0 dq0 d0 Hwf Hloc0 so_base so_G0); auto.
    - intros f Hk. apply kept_none in Hk. rewrite (Hbase f), (HG0 f), part_restrict_in, globals_in.
      unfold kept. rewrite Hk. tauto.
    - apply runq.
    - apply run0.
    - apply kept_none, Hg.
  Qed.

  Lemma live_d : forall g, In g d -> In (fst g) (live p inp).
  Proof. apply (live_run sp fuel p inp S d Hwf Hloc HS Hrun). Qed.

  Lemma live_q : forall g, In g dq0 -> In (fst g) (live p []).
  Proof. apply (live_run sp fuel p [] base dq0 Hwf Hloc0 so_base runq). Qed.

  (** The frame lemma: the tick's facts in [q] are its quiet tick's. *)
  Theorem frame : forall f, part_of sp f = Some q -> (In f d <-> In f dq0).
  Proof.
    assert (Hm := run_strata_model _ _ _ _ _ (wf_strata_ok p Hwf) Hrun).
    assert (Hmq := run_strata_model _ _ _ _ _ (wf_strata_ok p Hwf) runq).
    assert (Hfz : Forall neg_frozen (strata p)) by (eapply Props.strata_frozen; apply wf_strata_ok, Hwf).
    assert (Hst : forall r, In r (concat (strata p)) -> In r (all_rules p))
      by (intros r Hr; unfold all_rules; apply in_or_app; left; exact Hr).
    apply (sm_agree (fun g => part_of sp g = Some q) (strata p) _ _ _ _ Hm Hmq (Static.wf_strat p Hwf) Hfz).
    - eapply (xfer_rules sp p q (concat (strata p)) src d1 d0 _ _ d1 d0 (live p inp) Hwf Hst); auto.
      + intros r Hr. destruct (local_cls sp p inp Hloc Hloc0 r (Hst r Hr)) as [H | [H | [H _]]]; auto.
      + exact live_d.
      + apply glob1.
      + intros g Hg Hh. apply glob0; auto.
    - eapply (xfer_rules sp p q (concat (strata p)) src d1 d0 _ _ d0 d1 (live p []) Hwf Hst); auto.
      + intros r Hr. destruct (local_cls sp p inp Hloc Hloc0 r (Hst r Hr)) as [H | [H | [_ H]]]; auto.
      + exact live_q.
      + intros g Hg Hh. apply glob0; auto.
      + apply glob1.
    - intros f Hk. unfold in_db. split; intros Hf; apply in_add_facts in Hf as [Hf | Hf].
      + exfalso. rewrite forallb_forall in Hinp. specialize (Hinp f Hf). unfold no_part in Hinp.
        rewrite Hk in Hinp. discriminate.
      + apply add_facts_keep, Hbase, part_restrict_in. split; [exact Hf | apply kept_at, Hk].
      + destruct Hf.
      + apply add_facts_keep. apply Hbase, part_restrict_in in Hf as [Hf _]. exact Hf.
  Qed.

  Lemma next_iff : forall dd f, In f (fst (apply_all dd (next_rules p) [])) <->
    exists r, In r (next_rules p) /\ consequence (in_db dd) r f.
  Proof.
    assert (Hnext_ok : rules_ok (decls p) (next_rules p)).
    { pose proof Hwf as Hw. unfold wf_prog in Hw. repeat rewrite andb_true_iff in Hw.
      destruct Hw as [[[[_ _] Hn] _] _]. rewrite forallb_forall in Hn. intros r Hr. apply Hn, Hr. }
    intros dd f. rewrite (proj1 (apply_all_spec dd (next_rules p) [])). simpl. split.
    - intros [[] | Hf]. apply in_flat_map in Hf as [r [Hr Hf]]. exists r. split; [exact Hr |].
      apply (apply_rule_iff (decls p)); [apply Hnext_ok, Hr | exact Hf].
    - intros [r [Hr Hc]]. right. apply in_flat_map. exists r. split; [exact Hr |].
      apply (apply_rule_iff (decls p)); [apply Hnext_ok, Hr | exact Hc].
  Qed.

  (** The next state in [q] is its quiet tick's. *)
  Theorem frame_next : forall f, part_of sp f = Some q ->
    (In f (fst (apply_all d (next_rules p) [])) <-> In f stq).
  Proof.
    intros f Hk. rewrite stq_eq, !next_iff.
    assert (Hn : forall r, In r (next_rules p) -> In r (all_rules p))
      by (intros r Hr; unfold all_rules; apply in_or_app; right; exact Hr).
    assert (HA : xfer_hyp (fun g => part_of sp g = Some q) (next_rules p) (in_db d) (in_db dq0)).
    { eapply (xfer_rules sp p q (next_rules p) src d1 d0 _ _ d1 d0 (live p inp) Hwf Hn); auto.
      - intros r Hr. destruct (local_cls sp p inp Hloc Hloc0 r (Hn r Hr)) as [H | [H | [H _]]]; auto.
      - exact live_d.
      - apply glob1.
      - intros g Hg Hh. apply glob0; auto. }
    assert (HB : xfer_hyp (fun g => part_of sp g = Some q) (next_rules p) (in_db dq0) (in_db d)).
    { eapply (xfer_rules sp p q (next_rules p) src d1 d0 _ _ d0 d1 (live p []) Hwf Hn); auto.
      - intros r Hr. destruct (local_cls sp p inp Hloc Hloc0 r (Hn r Hr)) as [H | [H | [_ H]]]; auto.
      - exact live_q.
      - intros g Hg Hh. apply glob0; auto.
      - apply glob1. }
    split; intros [r [Hr Hc]]; exists r; split; auto.
    - eapply (HA r f (in_db d) (in_db dq0)); eauto; try (intros g Hg; exact Hg); try (intros; assumption).
      + intros g Hg Hgd. apply frame; auto.
      + intros x ps vs _ Hkx Hq. apply frame; auto.
    - eapply (HB r f (in_db dq0) (in_db d)); eauto; try (intros g Hg; exact Hg); try (intros; assumption).
      + intros g Hg Hgd. apply frame; auto.
      + intros x ps vs _ Hkx Hq. apply frame; auto.
  Qed.

  (** An instance at [q] of a rule making an output from one partition
      holds in the tick exactly when it holds in the quiet tick. *)
  Theorem frame_proj : forall r s, In r (concat (strata p)) -> inst_part sp r s = Some q ->
    (Forall (holds (in_db d) s) (body r) <-> Forall (holds (in_db dq0) s) (body r)).
  Proof.
    intros r s Hr Hip.
    assert (Hra : In r (all_rules p)) by (unfold all_rules; apply in_or_app; left; exact Hr).
    assert (Hun : forall x ps, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> proj_head sp p x = false)
      by (intros x ps Hl; eapply proj_head_unread; eauto).
    unfold inst_part in Hip. assert (Hat : inst_at sp r s q /\ body_var sp (body r) <> None).
    { unfold inst_at. destruct (body_var sp (body r)) as [[y|]|]; try discriminate. split; [exact Hip | discriminate]. }
    destruct Hat as [Hat Hbv].
    split; intros Hall.
    - refine (inst_xfer sp p q src d1 d0 r s (in_db d) (in_db dq0) d1 d0 Hra Hat Hbv (Hsel r Hra) (or_introl (conj eq_refl eq_refl)) _ _ _ _ _ _ Hs1 _ Hall).
      + intros x ps vs _ Hkx Hf. apply frame; auto.
      + intros x ps vs _ Hkx Hf. apply frame; auto.
      + intros x ps vs Hl Hc Hf. apply glob1; [apply part_of_glob, Hc | eapply Hun; left; eauto | exact Hf].
      + intros x ps vs Hl Hc Hf. apply glob0; [apply part_of_glob, Hc | eapply Hun; left; eauto | exact Hf].
      + intros x ps vs Hl Hc Hf. apply glob1; [apply part_of_glob, Hc | eapply Hun; right; eauto | exact Hf].
      + intros x ps vs Hl Hc Hf. apply glob0; [apply part_of_glob, Hc | eapply Hun; right; eauto | exact Hf].
      + intros x ps vs _ Hm Hkx Hf. apply HsK; auto. apply frame; auto.
    - refine (inst_xfer sp p q src d1 d0 r s (in_db dq0) (in_db d) d0 d1 Hra Hat Hbv (Hsel r Hra) (or_intror (conj eq_refl eq_refl)) _ _ _ _ _ _ Hs0 _ Hall).
      + intros x ps vs _ Hkx Hf. apply frame; auto.
      + intros x ps vs _ Hkx Hf. apply frame; auto.
      + intros x ps vs Hl Hc Hf. apply glob0; [apply part_of_glob, Hc | eapply Hun; left; eauto | exact Hf].
      + intros x ps vs Hl Hc Hf. apply glob1; [apply part_of_glob, Hc | eapply Hun; left; eauto | exact Hf].
      + intros x ps vs Hl Hc Hf. apply glob0; [apply part_of_glob, Hc | eapply Hun; right; eauto | exact Hf].
      + intros x ps vs Hl Hc Hf. apply glob1; [apply part_of_glob, Hc | eapply Hun; right; eauto | exact Hf].
      + intros x ps vs _ Hm Hkx Hf. apply HsK; auto.
  Qed.
End Frame.

(** ** Outside the selection, a partition keeps its state and makes no outputs *)

Lemma parts_in_in : forall sp fs f q, In f fs -> part_of sp f = Some q -> In q (parts_in sp fs).
Proof.
  intros sp fs f q Hf Hq. unfold parts_in. apply in_flat_map. exists f. rewrite Hq. split; [exact Hf | left; reflexivity].
Qed.

(** What [proj_out] finds in a tick's facts is among its outputs. *)
Lemma proj_out_outs : forall fuel p sp st inp d st' out sel f, wf_prog p = true ->
  tick_d fuel p st inp = Some (d, (st', out)) -> In f (proj_out sp p sel d) ->
  In f out /\ proj_head sp p (fst f) = true.
Proof.
  intros fuel p sp st inp d st' out sel f Hwf Ht Hin.
  destruct (tick_d_run _ _ _ _ _ _ _ Ht) as [Hrun [Hout _]].
  split; [| apply (proj_out_head _ _ _ _ _ Hin)].
  apply proj_out_iff in Hin as [r [Hr [Hh [s [vs [Hall [Hvs [Hf _]]]]]]]]; [| exact Hwf]. subst f out.
  destruct (proj_head_parts sp p (head r) Hh) as [Hro [_ Hpl]].
  rewrite outputs_eq, filter_In. split; [| rewrite has_role_fst; exact Hro].
  apply (Static.strata_closed _ _ _ (run_strata_model _ _ _ _ _ (wf_strata_ok p Hwf) Hrun) (Static.wf_strat p Hwf) r);
    [exact Hr |].
  unfold consequence. rewrite (Hpl r Hr eq_refl). exists s, vs. auto.
Qed.

(** Every instance at [q] of a rule making an output from one partition,
    holding in [d], is found by [proj_parts]. *)
Lemma proj_parts_complete : forall sp p d f q, wf_prog p = true ->
  In f (proj_out sp p (at_sel q) d) -> In q (proj_parts sp p d).
Proof.
  intros sp p d f q Hwf H. apply proj_out_iff in H as [r [Hr [Hh [s [vs [Hall [Hvs [Hf Hs]]]]]]]]; [| exact Hwf].
  unfold at_sel in Hs. destruct (inst_part sp r s) as [v|] eqn:Hip; [| discriminate].
  apply value_eqb_eq in Hs. subst v.
  pose proof (rule_checked p r Hwf Hr) as Hc. unfold check_rule in Hc.
  destruct (find_decl (decls p) (head r)) as [dcl|]; [| discriminate].
  destruct (check_body (decls p) [] (body r)) as [G|] eqn:Hb; [| discriminate].
  destruct (eval_body_complete _ _ _ _ _ _ _ Hb dom_eq_nil (agree_nil [] s) Hall) as [E [HE HA]].
  unfold proj_parts. apply in_flat_map. exists r. split; [exact Hr |]. rewrite Hh.
  apply in_flat_map. exists E. split; [apply sols_iff, HE |].
  assert (Hip' : inst_part sp r E = inst_part sp r s).
  { unfold inst_part. destruct (body_var sp (body r)) as [[x|]|] eqn:Hbx; [| reflexivity | reflexivity].
    destruct (body_var_occurs sp _ x Hbx) as [l [y [ps [Hl [Ha Hx]]]]].
    pose proof (check_body_bound _ _ _ _ Hb l y ps Hl Ha x Hx) as Hg.
    destruct (lookup G x) as [t|] eqn:Hgx; [| contradiction]. apply (HA x t Hgx). }
  rewrite Hip', Hip. left. reflexivity.
Qed.

Section Outside.
  Variables (fuel : nat) (p : prog) (sp : pspec) (q : value) (S inp base G0 : db).
  Variables (d d1 d0 dq0 stq outq : db) (x1 y0 : db * db) (src : fset).
  Hypothesis Hwf : wf_prog p = true.
  Hypothesis HS : state_only (decls p) S.
  Hypothesis Hloc : tick_local sp p inp = true.
  Hypothesis Hloc0 : tick_local sp p [] = true.
  Hypothesis Hinp : forallb (no_part sp) inp = true.
  Hypothesis Hrun : run_strata fuel (strata p) (add_facts inp S) = Some d.
  Hypothesis Hd1 : tick_d fuel p (globals_of sp S) inp = Some (d1, x1).
  Hypothesis HG0 : same_db G0 (globals_of sp S).
  Hypothesis Hd0 : tick_d fuel p G0 [] = Some (d0, y0).
  Hypothesis Hbase : same_db base (part_restrict sp q S).
  Hypothesis Hdq : tick_d fuel p base [] = Some (dq0, (stq, outq)).
  Hypothesis HsK : forall g, part_of sp g = Some q -> mem (fst g) (crels sp p) = true -> In g dq0 -> src g.
  Hypothesis Hs1 : forall g, In g d1 -> src g.
  Hypothesis Hs0 : forall g, In g d0 -> src g.
  Hypothesis Hsel : forall r, In r (all_rules p) -> sel_ok sp src d1 d0 r q.
  (* q's quiet tick is stable *)
  Hypothesis Hstq : forall f, part_of sp f = Some q -> (In f stq <-> In f S).
  Hypothesis Houtq : forall f, part_of sp f = Some q -> ~ In f outq.
  Hypothesis Hprq : forall f, ~ In f (proj_out sp p (at_sel q) dq0).

  Lemma out_state : forall f, part_of sp f = Some q -> (In f (fst (apply_all d (next_rules p) [])) <-> In f S).
  Proof.
    intros f Hk. rewrite (frame_next fuel p sp q S inp base G0 d d1 d0 dq0 stq outq x1 y0 src); auto.
  Qed.

  Lemma out_outs : forall f, part_of sp f = Some q -> ~ In f (outputs (decls p) d).
  Proof.
    intros f Hk Hf. rewrite outputs_eq, filter_In in Hf. destruct Hf as [Hf Hr].
    apply (frame fuel p sp q S inp base G0 d d1 d0 dq0 stq outq x1 y0 src) in Hf; auto.
    apply (Houtq f Hk). rewrite (outq_eq fuel p base dq0 stq outq Hdq), outputs_eq, filter_In. auto.
  Qed.

  Lemma out_proj : forall r s vs, In r (concat (strata p)) -> proj_head sp p (head r) = true ->
    inst_part sp r s = Some q -> Forall (holds (in_db d) s) (body r) -> eval_exprs s (head_args r) = Some vs -> False.
  Proof.
    intros r s vs Hr Hh Hip Hall Hvs.
    apply (frame_proj fuel p sp q S inp base G0 d d1 d0 dq0 stq outq x1 y0 src) in Hall; auto.
    apply (Hprq (head r, vs)). apply proj_out_iff; [exact Hwf |]. exists r. split; [exact Hr | split; [exact Hh |]].
    exists s, vs. repeat split; auto. rewrite Hip. apply value_eqb_refl'.
  Qed.
End Outside.

(** ** The tick on the partitions it may touch is the tick *)

(** What [pl_tick] assumes of the runtime: the remembered quiet ticks are
    those of the current state [S], one for each partition it has facts in. *)
Definition cache_ok (fuel : nat) (p : prog) (sp : pspec) (ge : option (db * list value))
    (entries : list (value * (bool * db))) (S : db) : Prop :=
  (exists G, same_db G (globals_of sp S) /\ ge = quiet_glob fuel p sp G) /\
  (forall q e, In (q, e) entries -> exists base, same_db base (part_restrict sp q S) /\ e = quiet_part fuel p sp (crels sp p) q base) /\
  (forall f q, In f S -> part_of sp f = Some q -> exists e, In (q, e) entries).

Lemma keep_in_kept : forall sp R f, keep_in sp R f = true <-> kept sp (fun v => In v R) f.
Proof.
  intros sp R f. unfold keep_in, kept. destruct (part_of sp f); [apply in_vals_iff | tauto].
Qed.

Lemma db_eqb_refl : forall a, db_eqb a a = true.
Proof. induction a as [|f a IH]; simpl; [reflexivity | rewrite fact_cmp_refl; exact IH]. Qed.

Theorem pl_tick_correct : forall fuel p sp rs loc loc0 ge entries S inp x,
  wf_prog p = true -> state_only (decls p) S -> StronglySorted flt S -> rs = prep sp p ->
  (loc = true -> tick_local sp p inp = true) -> (loc0 = true -> tick_local sp p [] = true) ->
  cache_ok fuel p sp ge entries S ->
  tick fuel p S inp = Some x ->
  snd (pl_tick fuel p sp rs loc loc0 ge entries S inp) = Some x.
Proof.
  intros fuel p sp rs loc loc0 ge entries S inp x Hwf HS Hsort Hrs Hl Hl0 [[G0 [HG0 Hge]] [Hent Hcov]] Ht. subst rs.
  unfold pl_tick.
  (* the global quiet tick *)
  unfold quiet_glob in Hge.
  destruct (tick_d fuel p G0 []) as [[d0 [st0 out0]]|] eqn:Hd0; [| subst ge; exact Ht].
  subst ge.
  destruct (loc && loc0 && forallb (no_part sp) inp) eqn:Hc; [| exact Ht].
  repeat rewrite andb_true_iff in Hc. destruct Hc as [[Hc1 Hc2] Hinp].
  assert (Hloc := Hl Hc1). assert (Hloc0 := Hl0 Hc2). clear Hl Hl0 Hc1 Hc2.
  destruct (tick_d fuel p (globals_of sp S) inp) as [[d1 x1]|] eqn:Hd1; [| exact Ht].
  set (extra := parts_in sp st0 ++ parts_in sp out0 ++
                 (if forallb (fun f => negb (proj_head sp p (fst f))) out0 then [] else proj_parts sp p d0)).
  set (qfs := map (fun e => snd (snd e)) entries).
  set (dev := concat qfs ++ d1 ++ d0).
  destruct (plan sp (prep sp p) qfs d1 d0) as [R0|] eqn:Hplan; [| exact Ht].
  set (R := canon (R0 ++ extra ++ map fst (filter (fun e => negb (fst (snd e))) entries))).
  rewrite !part_filter_eq.
  change (filter (fun f => sel_in R (part_of sp f)) S) with (filter (keep_in sp R) S).
  change (filter (fun f => negb (sel_in R (part_of sp f))) S) with (filter (fun f => negb (keep_in sp R f)) S).
  destruct (tick_d fuel p (filter (keep_in sp R) S) inp) as [[dR [stR outR]]|] eqn:HdR; [| exact Ht].
  simpl. f_equal.
  (* the full tick *)
  pose proof (tick_tick_d fuel p S inp) as Htd. rewrite Ht in Htd.
  destruct (tick_d fuel p S inp) as [[d [st' out]]|] eqn:Hd; [| discriminate]. simpl in Htd. inversion Htd; subst x. clear Htd.
  destruct (tick_d_run _ _ _ _ _ _ _ Hd) as [Hrun [Hout0 _]].
  assert (Hst' : st' = fst (apply_all d (next_rules p) [])).
  { unfold tick_d in Hd. rewrite Hrun in Hd. inversion Hd. reflexivity. }
  destruct (tick_d_run _ _ _ _ _ _ _ HdR) as [HrunR [HoutR HtR]].
  set (SR := filter (keep_in sp R) S) in *.
  assert (HSR : state_only (decls p) SR) by (intros f Hf; apply filter_In in Hf as [Hf _]; apply HS, Hf).
  assert (HsortR : StronglySorted flt SR) by (apply ssorted_filter, Hsort).
  assert (Hkeep : forall f, kept sp (fun v => In v R) f -> (In f S <-> In f SR)).
  { intros f Hk. unfold SR. rewrite filter_In, keep_in_kept. tauto. }
  destruct (tick_part sp (fun v => In v R) fuel p inp S SR st' out stR outR Hwf Hloc HS HSR Hkeep Ht HtR)
    as [HpS HpO].
  pose proof (run_part sp (fun v => In v R) fuel p inp S SR d dR Hwf Hloc HS HSR Hkeep Hrun HrunR) as HpD.
  (* every partition outside R keeps its state and makes no outputs *)
  assert (Hout : forall q, ~ In q R ->
            (forall f, part_of sp f = Some q -> (In f st' <-> In f S)) /\
            (forall f, part_of sp f = Some q -> ~ In f out) /\
            (forall r s vs, In r (concat (strata p)) -> proj_head sp p (head r) = true ->
               inst_part sp r s = Some q -> Forall (holds (in_db d) s) (body r) ->
               eval_exprs s (head_args r) = Some vs -> False)).
  { intros q Hq.
    assert (HqR0 : ~ In q R0) by (intros H; apply Hq; unfold R; apply canon_in, in_or_app; left; exact H).
    assert (Hsel := plan_sound sp p qfs d1 d0 R0 q Hwf Hplan HqR0).
    assert (Hs1 : forall g, In g d1 -> in_db dev g) by (intros g Hg; unfold in_db, dev; rewrite !in_app_iff; tauto).
    assert (Hs0 : forall g, In g d0 -> in_db dev g) by (intros g Hg; unfold in_db, dev; rewrite !in_app_iff; tauto).
    rewrite Hst', Hout0.
    destruct (in_dec value_eq_dec q (map fst entries)) as [Hin | Hnin].
    - apply in_map_iff in Hin as [[q' e] [Heq Hqe]]. simpl in Heq. subst q'.
      destruct (Hent q e Hqe) as [base [Hbase He]].
      assert (Hstab : fst e = true).
      { destruct (fst e) eqn:E; [reflexivity |]. exfalso. apply Hq. unfold R. apply canon_in, in_or_app. right.
        apply in_or_app. right. apply in_map_iff. exists (q, e). split; [reflexivity |]. apply filter_In. simpl. rewrite E. auto. }
      subst e. unfold quiet_part in Hstab, Hqe |- *.
      destruct (tick_d fuel p base []) as [[dq0 [stq outq]]|] eqn:Hdq; [| discriminate].
      simpl in Hstab. repeat rewrite andb_true_iff in Hstab. destruct Hstab as [[Heqs Hnoout] Hnopr].
      rewrite !part_filter_eq in Heqs. change (fun f => at_sel q (part_of sp f)) with (part_is sp q) in Heqs.
      apply db_eqb_eq in Heqs. rewrite forallb_forall in Hnoout.
      assert (HsK : forall g, part_of sp g = Some q -> mem (fst g) (crels sp p) = true -> In g dq0 -> in_db dev g).
      { intros g Hg Hm Hgq. unfold in_db, dev, qfs. apply in_or_app. left. apply in_concat. setoid_rewrite in_map_iff.
        eexists. split; [eexists; split; [reflexivity | exact Hqe] |]. simpl. rewrite part_filter_eq, filter_In, filter_rel_in. simpl.
        rewrite Hg. simpl. rewrite value_eqb_refl'. auto. }
      assert (Hpis : forall f, part_of sp f = Some q -> part_is sp q f = true)
        by (intros f Hf; unfold part_is; rewrite Hf; apply value_eqb_refl').
      assert (Hstq : forall f, part_of sp f = Some q -> (In f stq <-> In f S)).
      { intros f Hf.
        assert (H1 : In f stq <-> In f (filter (part_is sp q) stq)) by (rewrite filter_In; pose proof (Hpis f Hf); tauto).
        rewrite H1, Heqs, filter_In.
        rewrite (Hbase f), part_restrict_in. pose proof (kept_at sp q f Hf). pose proof (Hpis f Hf). tauto. }
      assert (Houtq : forall f, part_of sp f = Some q -> ~ In f outq).
      { intros f Hf Hin. specialize (Hnoout f Hin). rewrite (Hpis f Hf) in Hnoout. discriminate. }
      assert (Hprq : forall f, ~ In f (proj_out sp p (at_sel q) dq0)).
      { intros f Hin. destruct (proj_out_outs fuel p sp base [] dq0 stq outq (at_sel q) f Hwf Hdq Hin) as [Hfo Hfp].
        apply orb_true_iff in Hnopr as [Hn | Hn].
        - rewrite forallb_forall in Hn. specialize (Hn f Hfo). rewrite Hfp in Hn. discriminate.
        - destruct (proj_out sp p (at_sel q) dq0); [destruct Hin | discriminate]. }
      split; [| split].
      + eapply out_state with (src := in_db dev) (x1 := x1) (y0 := (st0, out0)) (inp := inp) (d := d) (d1 := d1) (d0 := d0) (base := base) (G0 := G0) (S := S) (dq0 := dq0) (stq := stq) (outq := outq); eauto.
      + eapply out_outs with (src := in_db dev) (x1 := x1) (y0 := (st0, out0)) (inp := inp) (d := d) (d1 := d1) (d0 := d0) (base := base) (G0 := G0) (S := S) (dq0 := dq0) (stq := stq) (outq := outq); eauto.
      + intros r s vs Hr Hh Hip Hall Hvs. eapply out_proj with (src := in_db dev) (x1 := x1) (y0 := (st0, out0)) (inp := inp) (d := d) (d1 := d1) (d0 := d0) (base := base) (G0 := G0) (S := S) (dq0 := dq0) (stq := stq) (outq := outq); eauto.
    - (* no state in q: its quiet tick is the global state's *)
      assert (HnoS : forall f, In f S -> part_of sp f <> Some q).
      { intros f Hf Hp. destruct (Hcov f q Hf Hp) as [e He]. apply Hnin. apply in_map_iff. exists (q, e). auto. }
      assert (Hbase : same_db G0 (part_restrict sp q S)).
      { intros f. rewrite (HG0 f), globals_in, part_restrict_in. unfold kept.
        destruct (part_of sp f) as [v|] eqn:Hv; [| tauto]. split; [intros [_ H]; discriminate |].
        intros [Hf Hqv]. subst v. exfalso. apply (HnoS f Hf Hv). }
      assert (HsK : forall g, part_of sp g = Some q -> mem (fst g) (crels sp p) = true -> In g d0 -> in_db dev g)
        by (intros g _ _ Hg; apply Hs0, Hg).
      assert (Hnp : forall f, part_of sp f = Some q -> no_part sp f = false)
        by (intros f Hf; unfold no_part; rewrite Hf; reflexivity).
      assert (HqX : ~ In q extra)
        by (intros H; apply Hq; unfold R; apply canon_in, in_or_app; right; apply in_or_app; left; exact H).
      unfold extra in HqX. rewrite !in_app_iff in HqX.
      assert (Hstq : forall f, part_of sp f = Some q -> (In f st0 <-> In f S)).
      { intros f Hf. split; intros Hin; exfalso.
        - apply HqX. left. eapply parts_in_in; eauto.
        - apply (HnoS f Hin Hf). }
      assert (Houtq : forall f, part_of sp f = Some q -> ~ In f out0).
      { intros f Hf Hin. apply HqX. right. left. eapply parts_in_in; eauto. }
      assert (Hprq : forall f, ~ In f (proj_out sp p (at_sel q) d0)).
      { intros f Hin. destruct (proj_out_outs fuel p sp G0 [] d0 st0 out0 (at_sel q) f Hwf Hd0 Hin) as [Hfo Hfp].
        destruct (forallb (fun f => negb (proj_head sp p (fst f))) out0) eqn:Hfa.
        - rewrite forallb_forall in Hfa. specialize (Hfa f Hfo). rewrite Hfp in Hfa. discriminate.
        - try rewrite Hfa in HqX. apply HqX. right. right. eapply proj_parts_complete; eauto. }
      split; [| split].
      + eapply (out_state fuel p sp q S inp G0 G0 d d1 d0 d0 st0 out0); eauto.
      + eapply (out_outs fuel p sp q S inp G0 G0 d d1 d0 d0 st0 out0); eauto.
      + intros r s vs Hr Hh Hip Hall Hvs. eapply (out_proj fuel p sp q S inp G0 G0 d d1 d0 d0 st0 out0); eauto. }
  assert (Hnk : forall f, keep_in sp R f = false -> exists q, part_of sp f = Some q /\ ~ In q R).
  { intros f Hf. unfold keep_in in Hf. destruct (part_of sp f) as [v|]; [| discriminate].
    exists v. split; [reflexivity |]. intros H. apply in_vals_iff in H. congruence. }
  assert (Hun : forall r x ps, In r (concat (strata p)) -> In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) ->
             proj_head sp p x = false).
  { intros r x ps Hr Hl. eapply proj_head_unread; [unfold all_rules; apply in_or_app; left; exact Hr | exact Hl]. }
  f_equal.
  - (* the next state *)
    apply add_facts_eq; [apply ssorted_filter, Hsort | eapply tick_state_sorted; eauto |].
    intros f. rewrite !filter_In. destruct (keep_in sp R f) eqn:Hk.
    + rewrite <- (HpS f (proj1 (keep_in_kept sp R f) Hk)). simpl. split; [intros [[_ H] | [H _]]; [discriminate | exact H] | intros H; right; auto].
    + destruct (Hnk f Hk) as [q [Hq HqR]]. destruct (Hout q HqR) as [Hs _].
      rewrite (Hs f Hq). simpl. split; [intros [[Hf _] | [_ H]]; [exact Hf | discriminate] | intros Hf; left; auto].
  - (* the outputs *)
    apply add_facts_eq.
    { apply ssorted_filter. eapply tick_out_sorted; [exact HsortR | exact HtR]. }
    { eapply tick_out_sorted; [exact Hsort | exact Ht]. }
    assert (Hm := fun st dd (H : run_strata fuel (strata p) (add_facts inp st) = Some dd) =>
                    run_strata_model _ _ _ _ _ (wf_strata_ok p Hwf) H).
    (* an instance making an output from one partition moves between the
       runs when the partition is in R, or it has none *)
    assert (Hmv : forall r s, In r (concat (strata p)) -> sel_in R (inst_part sp r s) = true ->
              (Forall (holds (in_db d) s) (body r) <-> Forall (holds (in_db dR) s) (body r))).
    { intros r s Hr Hsl.
      assert (Hpi : match inst_part sp r s with Some v => In v R | None => True end).
      { unfold sel_in in Hsl. destruct (inst_part sp r s); [apply in_vals_iff, Hsl | exact I]. }
      split; intros Hall.
      - assert (Hph : proj_head sp p (head r) = true \/ proj_head sp p (head r) = false) by (destruct (proj_head sp p (head r)); auto).
        eapply (inst_transfer sp (fun v => In v R)); [| exact Hpi | | exact Hall].
        + destruct (body_var sp (body r)) eqn:Hb; [discriminate |].
          destruct (tick_local_parts sp p inp Hloc) as [_ [_ [_ H4]]].
          destruct (H4 r (in_or_app _ _ _ (or_introl Hr))) as [Hlc | [[_ Hbv] | Hbl]].
          * unfold rule_local in Hlc. rewrite Hb in Hlc. discriminate.
          * exfalso. apply Hbv, Hb.
          * exfalso. destruct (blocked_inv _ _ Hbl) as [x [ps [Hin Hx]]]. rewrite Forall_forall in Hall.
            destruct (Hall _ Hin) as [vs [Hf _]]. apply Hx.
            apply (live_run sp fuel p inp S d Hwf Hloc HS Hrun (x, vs) Hf).
        + intros x ps vs Hl Hk. unfold in_db. apply HpD; [exact Hk | eapply Hun; eauto].
      - eapply (inst_transfer sp (fun v => In v R)); [| exact Hpi | | exact Hall].
        + destruct (body_var sp (body r)) eqn:Hb; [discriminate |].
          destruct (tick_local_parts sp p inp Hloc) as [_ [_ [_ H4]]].
          destruct (H4 r (in_or_app _ _ _ (or_introl Hr))) as [Hlc | [[_ Hbv] | Hbl]].
          * unfold rule_local in Hlc. rewrite Hb in Hlc. discriminate.
          * exfalso. apply Hbv, Hb.
          * exfalso. destruct (blocked_inv _ _ Hbl) as [x [ps [Hin Hx]]]. rewrite Forall_forall in Hall.
            destruct (Hall _ Hin) as [vs [Hf _]]. apply Hx.
            apply (live_run sp fuel p inp SR dR Hwf Hloc HSR HrunR (x, vs) Hf).
        + intros x ps vs Hl Hk. unfold in_db. symmetry. apply HpD; [exact Hk | eapply Hun; eauto]. }
    assert (Hpf : forall st dd h vs, state_only (decls p) st -> run_strata fuel (strata p) (add_facts inp st) = Some dd ->
               proj_head sp p h = true ->
               (In (h, vs) dd <-> exists r, In r (concat (strata p)) /\ head r = h /\ plain_consequence (in_db dd) r (h, vs))).
    { intros st dd h vs Hst Hrd Hh. apply (proj_facts sp p (in_db (add_facts inp st)) (in_db dd) h vs Hwf (Hm st dd Hrd)); [| exact Hh].
      apply base_unproj; assumption. }
    intros [h vs]. symmetry. rewrite or_comm, Hout0, outputs_eq, !filter_In.
    destruct (proj_head sp p h) eqn:Hh.
    + destruct (proj_head_parts sp p h Hh) as [Hro [Hpc Hpl]].
      assert (Hro' : forall ws, has_role (decls p) Output (h, ws) = true) by (intros ws; rewrite has_role_fst; exact Hro).
      simpl. rewrite Hh, andb_false_r.
      (* a fact of the full tick from an instance at v: v is in R or none *)
      assert (Hfw : In (h, vs) d -> In (h, vs) dR /\ In (h, vs) (proj_out sp p (sel_in R) dR)).
      { intros Hf. apply (Hpf S d h vs HS Hrun Hh) in Hf as [r [Hr [Hhd [s [ws [Hall [Hws Heq]]]]]]].
        injection Heq as Hvs. subst ws h.
        assert (Hsl : sel_in R (inst_part sp r s) = true).
        { destruct (inst_part sp r s) as [v|] eqn:Hip; [| reflexivity]. simpl.
          destruct (in_vals v R) eqn:Hv; [reflexivity |]. exfalso.
          assert (HvR : ~ In v R) by (intros H; apply in_vals_iff in H; congruence).
          destruct (Hout v HvR) as [_ [_ Hpr]]. exact (Hpr r s vs Hr Hh Hip Hall Hws). }
        apply (Hmv r s Hr Hsl) in Hall. split.
        - apply (Hpf SR dR (head r) vs HSR HrunR Hh). exists r. split; [exact Hr | split; [reflexivity |]].
          exists s, vs. auto.
        - apply proj_out_iff; [exact Hwf |]. exists r. split; [exact Hr | split; [exact Hh |]]. exists s, vs. auto. }
      destruct (is_nil (filter (fun f => proj_head sp p (fst f)) outR)) eqn:Hnil.
      * simpl. split; [| intros [[] | [_ H]]; discriminate].
        intros [Hf _]. exfalso. destruct (Hfw Hf) as [HfR _].
        assert (Hin : In (h, vs) (filter (fun f => proj_head sp p (fst f)) outR)).
        { apply filter_In. split; [| exact Hh]. rewrite HoutR, outputs_eq, filter_In. auto. }
        destruct (filter (fun f => proj_head sp p (fst f)) outR); [destruct Hin | discriminate].
      * split.
        -- intros [Hf _]. left. apply (Hfw Hf).
        -- intros [Hf | [_ H]]; [| discriminate]. split; [| apply Hro'].
           apply proj_out_iff in Hf as [r [Hr [Hhr [s [ws [Hall [Hws [Heq Hsl]]]]]]]]; [| exact Hwf].
           injection Heq as Hhd Hvs. subst ws h.
           apply (Hmv r s Hr Hsl) in Hall.
           apply (Hpf S d (head r) vs HS Hrun Hh). exists r. split; [exact Hr | split; [reflexivity |]]. exists s, vs. auto.
    + assert (Hnp : ~ In (h, vs) (if is_nil (filter (fun f => proj_head sp p (fst f)) outR) then []
                                   else proj_out sp p (sel_in R) dR)).
      { destruct (is_nil (filter (fun f => proj_head sp p (fst f)) outR)); [intros [] |].
        intros Hin. apply proj_out_head in Hin. simpl in Hin. congruence. }
      simpl. rewrite Hh. simpl. rewrite andb_true_r.
      destruct (keep_in sp R (h, vs)) eqn:Hk.
      * pose proof (HpO (h, vs) (proj1 (keep_in_kept sp R _) Hk) Hh) as Ho.
        rewrite Hout0, outputs_eq, filter_In in Ho. split.
        -- intros Hf. right. split; [apply Ho, Hf | reflexivity].
        -- intros [Hf | [Hf _]]; [contradiction | apply Ho, Hf].
      * destruct (Hnk (h, vs) Hk) as [q [Hq HqR]]. destruct (Hout q HqR) as [_ [Ho _]].
        split; [intros Hf; exfalso; apply (Ho (h, vs) Hq); rewrite Hout0, outputs_eq, filter_In; exact Hf |].
        intros [Hf | [_ H]]; [contradiction | discriminate].
Qed.
