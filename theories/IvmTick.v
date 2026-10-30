(** * Incremental ticks that maintain non-recursive strata

    [Ivm.ivm_m_spec] computes a stratum's new output from its old output,
    the previous database and the new one. This file uses it in incremental
    ticks: the carried state keeps the previous tick's final relation map
    [P] (the database its strata were evaluated on); a re-evaluated
    non-recursive stratum whose rules qualify ([sp_ivm]) is maintained
    instead of recomputed ([stratum_ivm]), with exactly the map the
    recomputation gives ([stratum_ivm_eq]). *)

From Stdlib Require Import String List Bool Lia Setoid Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan Ivm.
Import ListNotations.

(** ** Maps whose entries hold facts of their relation *)

Definition keyed (m : rmap) : Prop := forall r f, In f (rm_get m (VStr r)) -> fst f = r.

Lemma keyed_add : forall nd m, rm_wf m -> keyed m -> keyed (rm_add nd m).
Proof.
  intros nd m W K r f H. apply (in_rm_add nd m r f W) in H as [H | [_ H]]; [apply (K r f H) | exact H].
Qed.

Lemma keyed_clear : forall rs m, keyed m -> keyed (rm_clear rs m).
Proof.
  intros rs m K r f H. rewrite rm_get_clear in H. destruct (mem r rs); [destruct H | apply (K r f H)].
Qed.

Lemma keyed_index : forall rels m, keyed m -> keyed (rm_index rels m).
Proof. intros rels m K r f H. rewrite rm_get_index in H. apply (K r f H). Qed.

Lemma keyed_sp_index : forall sp m, keyed m -> keyed (sp_index sp m).
Proof. intros sp m K r f H. rewrite rm_get_sp_index in H. apply (K r f H). Qed.

(** A database with a map's facts of some relations. *)
Definition db_of (m : rmap) (xs : list rel) : db := norm (flat_map (fun x => rm_get m (VStr x)) xs).

Lemma db_of_in : forall m xs f, In f (db_of m xs) <-> exists x, In x xs /\ In f (rm_get m (VStr x)).
Proof. intros m xs f. unfold db_of. rewrite (proj1 (norm_spec _)), in_flat_map. tauto. Qed.

Lemma db_of_sorted : forall m xs, StronglySorted flt (db_of m xs).
Proof. intros m xs. apply norm_spec. Qed.

Lemma db_of_agree : forall m (xs : list rel), keyed m -> agree_on (fun x => In x xs) m (db_of m xs).
Proof.
  intros m xs K r f Hr. rewrite db_of_in. split.
  - intros H. split; [exists r; split; assumption | apply (K r f H)].
  - intros [[x [Hx H]] Hfr]. rewrite <- Hfr. rewrite (K x f H). exact H.
Qed.

(** ** Sorted entries

    The strata's head relations are only ever written by [rm_add] (merges
    of sorted runs), so their lists stay sorted ([hsorted]): a maintained
    stratum and the per-tick differences then need not sort them again. *)

Definition hsorted (xs : list rel) (m : rmap) : Prop := forall x, In x xs -> StronglySorted flt (rm_get m (VStr x)).

Lemma sorted_sorted_b : forall l, StronglySorted flt l -> sorted_b l = true.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity |].
  destruct l as [|y l]; [reflexivity |]. apply StronglySorted_inv in H as [Hs Hf].
  inversion Hf as [| ? ? Hxy _]. unfold flt in Hxy. simpl. rewrite Hxy. apply IH, Hs.
Qed.

Lemma norm_sorted_id : forall l, StronglySorted flt l -> norm l = l.
Proof. intros l H. unfold norm. rewrite (sorted_sorted_b l H). reflexivity. Qed.

Lemma key_runs_sorted : forall key d k fs, StronglySorted flt d -> In (k, fs) (key_runs key d) -> StronglySorted flt fs.
Proof.
  intros key. induction d as [|f d IH]; intros k fs Hs Hin; [destruct Hin |].
  apply StronglySorted_inv in Hs as [Hs Hf]. cbn [key_runs] in Hin.
  destruct (key_runs key d) as [|[k0 fs0] rs] eqn:R.
  - destruct Hin as [Hin | []]. injection Hin as _ <-. repeat constructor.
  - assert (H0 : StronglySorted flt fs0) by (apply (IH k0 fs0 Hs); left; reflexivity).
    destruct (value_cmp (key f) k0); destruct Hin as [Hin | Hin];
      try (injection Hin as _ <-; repeat constructor; fail);
      try (apply (IH k fs Hs); first [exact Hin | right; exact Hin]).
    injection Hin as _ <-. constructor; [exact H0 |]. apply Forall_forall. intros g Hg.
    assert (Hgd : In g d).
    { assert (Hk : exists fs1, In (k0, fs1) (key_runs key d) /\ In g fs1)
        by (exists fs0; rewrite R; split; [left; reflexivity | exact Hg]).
      exact (proj1 (proj1 (key_runs_spec key d k0 g) Hk)). }
    apply (proj1 (Forall_forall _ _) Hf g Hgd).
Qed.

Lemma rm_merge_sorted : forall m kr k, StronglySorted flt (snd kr) -> StronglySorted flt (rm_get m k) ->
  StronglySorted flt (rm_get (rm_merge m kr) k).
Proof.
  intros m [k0 fs] k Hs Ho. unfold rm_merge. cbn [fst snd]. unfold rm_get at 1. rewrite RMapF.add_o.
  destruct (RMap.E.eq_dec k0 k) as [He | Hne].
  - unfold RMap.E.eq, RelKeyOTF.eq in He. subst k0. cbn [fst]. apply merge_sorted; assumption.
  - exact Ho.
Qed.

Lemma rm_add_sorted : forall fs m k, StronglySorted flt (rm_get m k) -> StronglySorted flt (rm_get (rm_add fs m) k).
Proof.
  intros fs m k H. unfold rm_add.
  assert (G : forall L m, (forall k0 l, In (k0, l) L -> StronglySorted flt l) ->
                StronglySorted flt (rm_get m k) -> StronglySorted flt (rm_get (fold_left rm_merge L m) k)).
  { induction L as [|[k0 l] L IH]; intros m0 Hr Hm; cbn [fold_left]; [exact Hm |].
    apply IH; [intros k1 l1 Hk; apply (Hr k1 l1); right; exact Hk |].
    apply rm_merge_sorted; [apply (Hr k0 l); left; reflexivity | exact Hm]. }
  apply G; [| exact H]. intros k0 l Hin. apply (key_runs_sorted rel_key (norm fs) k0 l (proj2 (norm_spec fs)) Hin).
Qed.

Lemma clear_sorted : forall rs m x, (In x rs \/ StronglySorted flt (rm_get m (VStr x))) ->
  StronglySorted flt (rm_get (rm_clear rs m) (VStr x)).
Proof.
  intros rs m x H. rewrite rm_get_clear. destruct (mem x rs) eqn:E; [constructor |].
  destruct H as [H | H]; [apply mem_iff in H; congruence | exact H].
Qed.

Lemma stratum_m_sorted : forall fuel sp m m1 k, stratum_m fuel sp m = Some m1 ->
  StronglySorted flt (rm_get m k) -> StronglySorted flt (rm_get m1 k).
Proof.
  intros fuel sp m m1 k Hs H. revert Hs. unfold stratum_m. destruct (sp_own sp).
  - destruct (saturate _ _ _); intros Hs; [| discriminate]. injection Hs as <-. apply rm_add_sorted, H.
  - destruct fuel; intros Hs; [discriminate |]. injection Hs as <-. cbv zeta.
    apply rm_add_sorted. rewrite rm_get_sp_index. exact H.
Qed.

(** [rm_add] of facts already sorted, without checking that they are. *)
Definition rm_add_s (fs : db) (m : rmap) : rmap := fold_left rm_merge (key_runs rel_key fs) m.

Lemma rm_add_s_eq : forall fs m, StronglySorted flt fs -> rm_add_s fs m = rm_add fs m.
Proof. intros fs m H. unfold rm_add_s, rm_add. rewrite (norm_sorted_id fs H). reflexivity. Qed.

(** Facts of one relation are one run. *)
Lemma key_runs_one : forall h f l, (forall g, In g (f :: l) -> fst g = h) ->
  key_runs rel_key (f :: l) = [(VStr h, f :: l)].
Proof.
  intros h f l. revert f. induction l as [|g l IH]; intros f H.
  - cbn. unfold rel_key. rewrite (H f (or_introl eq_refl)). reflexivity.
  - change (key_runs rel_key (f :: g :: l)) with
      (match key_runs rel_key (g :: l) with
       | (k, fs) :: rs => match value_cmp (rel_key f) k with
                          | Eq => (k, f :: fs) :: rs
                          | _ => (rel_key f, [f]) :: (k, fs) :: rs
                          end
       | [] => [(rel_key f, [f])]
       end).
    rewrite (IH g (fun x Hx => H x (or_intror Hx))).
    unfold rel_key. rewrite (H f (or_introl eq_refl)), value_cmp_refl. reflexivity.
Qed.

(** A single-head stratum's new output, put in as its one run. *)
Definition rm_out (hs : list rel) (fs : db) (m : rmap) : rmap :=
  match uniq hs, fs with
  | [h], _ :: _ => rm_merge m (VStr h, fs)
  | _, _ => rm_add_s fs m
  end.

Lemma rm_out_eq : forall hs fs m, (forall f, In f fs -> In (fst f) (uniq hs)) -> rm_out hs fs m = rm_add_s fs m.
Proof.
  intros hs fs m H. unfold rm_out. destruct (uniq hs) as [|h [|h2 l]] eqn:E; try reflexivity.
  destruct fs as [|f fs]; [reflexivity |].
  unfold rm_add_s. rewrite (key_runs_one h f fs). { reflexivity. }
  intros g Hg. specialize (H g Hg). destruct H as [H | []]. symmetry. exact H.
Qed.

(** A stratum's previous output, sorted: a single head's list as it is. *)
Definition old_out (m : rmap) (hs : list rel) : db :=
  match uniq hs with [h] => rfacts m h | l => norm (flat_map (rfacts m) l) end.

Lemma old_out_eq : forall m hs, hsorted hs m ->
  old_out m hs = norm (flat_map (rfacts m) (uniq hs)) /\ StronglySorted flt (old_out m hs).
Proof.
  intros m hs H. unfold old_out. destruct (uniq hs) as [|h [|h2 l]] eqn:E; try (split; [reflexivity | apply norm_spec]).
  assert (Hh : StronglySorted flt (rfacts m h)) by (apply H, (proj1 (uniq_In hs h)); rewrite E; left; reflexivity).
  cbn [flat_map]. rewrite app_nil_r, (norm_sorted_id _ Hh). split; [reflexivity | exact Hh].
Qed.

(** [ivm_out_cs] with the previous output already sorted. *)
Definition ivm_out_cs2 (m : rmap) (rs : list rule) (On C : db) : db :=
  fst (merge (filter (fun h => existsb (fun r => recheck_m m r h) rs) C) (fresh On C)).

Lemma ivm_out_cs2_sorted : forall m rs On C, StronglySorted flt On -> StronglySorted flt C ->
  StronglySorted flt (ivm_out_cs2 m rs On C).
Proof. intros m rs On C Ho Hc. unfold ivm_out_cs2. apply merge_sorted; [apply sorted_filter, Hc | apply fresh_sorted, Ho]. Qed.

(** ** One stratum *)

(** A stratum of one aggregate rule, maintained group by group. *)
Definition agg_one (rs : list rule) : bool := match rs with [r] => ivm_agg_ok r | _ => false end.

Definition sp_ivm (sp : splan) : bool := negb (sp_own sp) && (forallb ivm_ok (sp_rules sp) || agg_one (sp_rules sp)).

(** The previous map is a model of the stratum: its heads hold exactly
    what the rules derive from its facts. *)
Definition consistent (P : rmap) (sp : splan) : Prop :=
  forall f, In f (flat_map (rfacts P) (sp_heads sp)) <->
            In f (flat_map (rule_out (db_of P (sp_reads sp))) (sp_rules sp)).

(** A stratum that is re-evaluated, given the previous final map [P] and the
    relations [D] that may have changed since it. The map passed in still
    holds the stratum's previous output. *)
(** Does [l] have at least [n] elements? (Stops after [n].) *)
Fixpoint at_least {A} (n : nat) (l : list A) : bool :=
  match n, l with
  | O, _ => true
  | S _, [] => false
  | S n', _ :: l' => at_least n' l'
  end.

(** Maintaining pays unless many facts a stratum reads changed (at least
    [ivm_min], and one per [ivm_ratio] of its output). Either way gives the
    same map ([stratum_ivm_eq]); this only chooses. *)
Definition ivm_min : nat := 32.

(** Maintenance pays when the stratum's previous output is large and few
    facts it reads changed (at most one per [ivm_ratio] of its output). *)
Definition ivm_ratio : nat := 8.

(** Whether to maintain strata at all. Every theorem here holds for either
    value: it only chooses between two computations of the same map. The
    extracted code reads it from the environment (OL_IVM=1 turns it on). *)
Definition ivm_enabled : bool := false.

(** [sp_ivm], from the compiled rules (decided once, when compiled). *)
Definition sp_ivm_p (sp : splan) (prs : list prule) : bool :=
  negb (sp_own sp) && (forallb pr_ivm prs || agg_one (sp_rules sp)).

Lemma pr_ivm_map : forall rs, forallb pr_ivm (map compile_rule rs) = forallb ivm_ok rs.
Proof.
  induction rs as [|r rs IH]; [reflexivity |].
  cbn [map forallb]. rewrite IH. f_equal. unfold compile_rule. destruct (cbody _ _ _). reflexivity.
Qed.

Lemma sp_ivm_p_eq : forall sp, sp_ivm_p sp (map compile_rule (sp_rules sp)) = sp_ivm sp.
Proof. intros sp. unfold sp_ivm_p, sp_ivm. rewrite pr_ivm_map. reflexivity. Qed.

(** A maintained stratum: its candidates found once, the stratum recomputed
    when they are many (a rule reading one fact that lists many, say: each
    candidate would evaluate it again). *)
Definition stratum_ivm (fuel : nat) (sp : splan) (prs : list prule) (P : rmap) (D : rset) (m : rmap)
    (dlf : rel -> db) : option rmap :=
  if ivm_enabled && sp_ivm_p sp prs && existsb pr_join prs then
    (* the previous output, each head relation once *)
    let O := flat_map (rfacts m) (uniq (sp_heads sp)) in
      let m0 := rm_clear (sp_heads sp) m in
      let m1 := sp_index sp m0 in
      (* looked up through the indexes maintenance also uses *)
      let mv := rm_index_cols (sp_vix sp) m1 in
      let chs := filter (fun x => rs_mem x D) (uniq (sp_reads sp)) in
      (* each changed relation's difference, as [dl1] gives it *)
      let dl := flat_map dlf chs in
      let lim := Nat.max (S (Nat.div (length O) ivm_ratio)) ivm_min in
      if negb (at_least lim dl) then
        if forallb pr_ivm prs then
          let C := norm (flat_map (cand_rule_s (cUd mv (dl_map dl chs)) dl chs) (sp_rules sp)) in
          if at_least lim C then stratum_mp fuel sp prs m0
          else
            match fuel with
            | O => None
            | S _ => Some (rm_out (sp_heads sp) (ivm_out_cs2 mv (sp_rules sp) (old_out m (sp_heads sp)) C) m1)
            end
        else
          match sp_rules sp with
          | [r] =>
              match ragg r with
              | Some e =>
                  let C := norm (cand_rule_s (cUd mv (dl_map dl chs)) dl chs r) in
                  if at_least lim C then stratum_mp fuel sp prs m0
                  else
                    match fuel with
                    | O => None
                    | S _ => Some (rm_add (ivm_agg_out_cs mv r e O C) m1)
                    end
              | None => stratum_mp fuel sp prs m0
              end
          | _ => stratum_mp fuel sp prs m0
          end
      else stratum_mp fuel sp prs m0
  else stratum_mp fuel sp prs (rm_clear (sp_heads sp) m).

Lemma rm_add_norm : forall nd1 nd2 m, (forall f, In f nd1 <-> In f nd2) -> rm_add nd1 m = rm_add nd2 m.
Proof. intros nd1 nd2 m H. unfold rm_add. rewrite (norm_ext nd1 nd2 H). reflexivity. Qed.

Lemma body_rels_lit_ex : forall ls x, In x (body_rels ls) ->
  exists l, In l ls /\ match l with LPos y _ | LNeg y _ => y = x | _ => False end.
Proof.
  induction ls as [|l ls IH]; intros x Hx; [destruct Hx |].
  destruct l as [y ps | y ps | y e | e | y e]; cbn in Hx.
  - destruct Hx as [<- | Hx]; [exists (LPos y ps); split; [left; reflexivity | reflexivity] |].
    destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
  - destruct Hx as [<- | Hx]; [exists (LNeg y ps); split; [left; reflexivity | reflexivity] |].
    destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
  - destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
  - destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
  - destruct (IH x Hx) as [l' [H1 H2]]. exists l'. split; [right; exact H1 | exact H2].
Qed.

Lemma reads_not_heads : forall s x, reads_own s = false -> In x (flat_map (fun r => body_rels (body r)) s) ->
  ~ In x (heads s).
Proof.
  intros s x Ho Hx Hh. apply in_flat_map in Hx as [r [Hr Hx]].
  destruct (body_rels_lit_ex (body r) x Hx) as [l [Hl Hlx]].
  assert (existsb (fun r => existsb (fun l => match l with LPos x _ | LNeg x _ => mem x (heads s) | _ => false end) (body r)) s = true).
  { apply existsb_exists. exists r. split; [exact Hr |]. apply existsb_exists. exists l. split; [exact Hl |].
    destruct l as [y ps | y ps | | |]; try contradiction; subst y; apply mem_iff, Hh. }
  unfold reads_own in Ho. congruence.
Qed.

Theorem stratum_ivm_eq : forall fuel s P D m dlf,
  rm_wf P -> rm_wf m -> keyed P -> keyed m -> hsorted (heads s) m -> (forall x, dlf x = dl1 P m x) ->
  (sp_ivm (splan_of s) = true ->
     consistent P (splan_of s) /\
     (forall x, In x (sp_reads (splan_of s)) -> rs_mem x D = false ->
        forall f, In f (rm_get P (VStr x)) <-> In f (rm_get m (VStr x))) /\
     (forall h f, In h (heads s) -> (In f (rm_get m (VStr h)) <-> In f (rm_get P (VStr h))))) ->
  stratum_ivm fuel (splan_of s) (map compile_rule s) P D m dlf =
  stratum_mp fuel (splan_of s) (map compile_rule s) (rm_clear (heads s) m).
Proof.
  intros fuel s P D m dlf WP Wm KP Km HSo Hdl Hc. unfold stratum_ivm.
  destruct ivm_enabled; [| reflexivity]. cbn [andb].
  change (map compile_rule s) with (map compile_rule (sp_rules (splan_of s))). rewrite sp_ivm_p_eq.
  destruct (sp_ivm (splan_of s)) eqn:Hiv; [| reflexivity]. cbn [andb].
  destruct (existsb pr_join _); [| reflexivity]. cbv zeta.
  destruct (negb (at_least _ _)); [| reflexivity].
  rewrite pr_ivm_map.
  destruct (Hc eq_refl) as [Hcons [Hsame Hheads]]. clear Hc.
  unfold sp_ivm in Hiv. apply andb_true_iff in Hiv as [Hown Hok]. apply negb_true_iff in Hown.
  cbn [sp_own sp_rules sp_heads sp_reads sp_ix splan_of] in *.
  assert (W1 : rm_wf (sp_index (splan_of s) (rm_clear (heads s) m))) by (apply rm_wf_sp_index, rm_wf_clear, Wm).
  assert (K1 : keyed (sp_index (splan_of s) (rm_clear (heads s) m))) by (apply keyed_sp_index, keyed_clear, Km).
  set (reads := flat_map (fun r => body_rels (body r)) s) in *.
  set (m1 := sp_index (splan_of s) (rm_clear (heads s) m)) in *.
  set (mv := rm_index_cols (sp_vix (splan_of s)) m1) in *.
  assert (Wv : rm_wf mv) by (apply rm_wf_index_cols, W1).
  assert (Hmv : forall k, rm_get mv k = rm_get m1 k) by (intros k; apply rm_get_index_cols).
  set (chs := filter (fun x => rs_mem x D) (uniq reads)) in *.
  assert (Hm1 : forall x, In x reads -> rm_get m1 (VStr x) = rm_get m (VStr x)).
  { intros x Hx. unfold m1. rewrite rm_get_sp_index, rm_get_clear.
    destruct (mem x (heads s)) eqn:E; [| reflexivity]. exfalso. apply (reads_not_heads s x Hown Hx), mem_iff, E. }
  assert (Hm1v : forall x, In x reads -> rm_get mv (VStr x) = rm_get m (VStr x)) by (intros x Hx; rewrite Hmv; apply Hm1, Hx).
  set (dnew := db_of m1 reads). set (dold := db_of P reads).
  assert (An : agree_on (fun x => In x reads) m1 dnew) by (apply db_of_agree, K1).
  assert (Anv : agree_on (fun x => In x reads) mv dnew) by (intros x f Hx; rewrite Hmv; apply An, Hx).
  assert (Ao : agree_on (fun x => In x reads) P dold) by (apply db_of_agree, KP).
  assert (Hq : forall r x, In r s -> In x (body_rels (body r)) -> In x reads) by (intros r x Hr Hx; apply in_flat_map; eauto).
  assert (Hch : forall x, In x chs -> In x reads) by (intros x Hx; apply filter_In in Hx; apply uniq_In, Hx).
  assert (Edl : flat_map dlf chs = dl_of P mv chs).
  { rewrite dl_of_dl1. apply flat_map_ext_in. intros x Hx. rewrite Hdl. unfold dl1.
    rewrite (Hm1v x (Hch x Hx)). reflexivity. }
  rewrite Edl.
  assert (Hsm : forall x f', In x reads -> ~ In x chs -> (In f' (rm_get P (VStr x)) <-> In f' (rm_get mv (VStr x)))).
  { intros x f' Hx Hn. rewrite Hm1v by exact Hx. apply Hsame; [exact Hx |].
    destruct (rs_mem x D) eqn:E; [| reflexivity]. exfalso. apply Hn. apply filter_In. split; [apply uniq_In, Hx | exact E]. }
  assert (HOall : forall f', In f' (flat_map (rfacts m) (uniq (heads s))) <-> In f' (flat_map (rule_out dold) s)).
  { intros f'. transitivity (In f' (flat_map (rfacts P) (heads s))); [| exact (Hcons f')]. rewrite !in_flat_map. unfold rfacts.
    split; intros [h [Hh Hf]]; exists h.
    + apply (proj1 (uniq_In _ _)) in Hh. split; [exact Hh |]. apply (Hheads h f' Hh); exact Hf.
    + split; [apply (proj2 (uniq_In _ _)), Hh |]. apply (Hheads h f' Hh); exact Hf. }
  assert (Hfin : forall f, In f (flat_map (plan_out m1) (map compile_rule s)) <-> In f (flat_map (rule_out dnew) s)).
  { intros f. rewrite flat_map_map, !in_flat_map. split; intros [r [Hr Hf]]; exists r; split; auto.
    + rewrite plan_out_eq in Hf. apply (flat_out_agree m1 dnew r f W1) in Hf; [exact Hf |].
      intros x f' Hx. apply An, (Hq r x Hr Hx).
    + rewrite plan_out_eq. apply (flat_out_agree m1 dnew r f W1); [| exact Hf].
      intros x f' Hx. apply An, (Hq r x Hr Hx). }
  destruct (forallb ivm_ok s) eqn:Hall; cbv beta iota.
  - destruct (at_least _ _); [reflexivity |].
    unfold stratum_mp. cbn [sp_own splan_of]. rewrite Hown.
    destruct fuel as [|fuel']; [reflexivity |]. f_equal.
    destruct (old_out_eq m (heads s) HSo) as [Eo So].
    rewrite Eo.
    assert (Hout : forall f, In f (ivm_out_cs2 mv s (norm (flat_map (rfacts m) (uniq (heads s))))
                                  (norm (flat_map (cand_rule_s (cUd mv (dl_map (dl_of P mv chs) chs)) (dl_of P mv chs) chs) s)))
                             <-> In f (flat_map (plan_out m1) (map compile_rule s))).
    { intros f.
      change (In f (ivm_out_m P mv chs s (flat_map (rfacts m) (uniq (heads s)))) <->
              In f (flat_map (plan_out m1) (map compile_rule s))).
      rewrite (ivm_m_spec s P mv dold dnew reads chs _ Hall WP Wv Ao Anv Hq Hch Hsm HOall).
      symmetry. apply Hfin. }
    rewrite rm_out_eq.
    2: { intros f Hf. apply Hout, Hfin in Hf. apply in_flat_map in Hf as [r [Hr Hf]].
         apply rule_out_iff, apply_rule_head in Hf. rewrite Hf. apply uniq_In, in_heads, Hr. }
    rewrite <- Eo.
    rewrite rm_add_s_eq by (apply ivm_out_cs2_sorted; [exact So | apply norm_spec]).
    rewrite Eo. apply rm_add_norm. intros f.
    change (In f (ivm_out_m P mv chs s (flat_map (rfacts m) (uniq (heads s)))) <->
            In f (flat_map (plan_out m1) (map compile_rule s))).
    rewrite (ivm_m_spec s P mv dold dnew reads chs _ Hall WP Wv Ao Anv Hq Hch Hsm HOall).
    symmetry. apply Hfin.
  - cbn [orb] in Hok.
    assert (Hone : exists r, s = [r] /\ ivm_agg_ok r = true).
    { destruct s as [|r [|r2 s1]]; try discriminate. exists r. split; [reflexivity | exact Hok]. }
    destruct Hone as [r [Es Hokr]].
    assert (He : exists e, ragg r = Some e).
    { unfold ivm_agg_ok in Hokr. destruct (ragg r) as [e|]; [exists e; reflexivity | discriminate]. }
    destruct He as [e He].
    subst s. cbv beta iota. rewrite He. cbv zeta.
    destruct (at_least _ _); [reflexivity |].
    unfold stratum_mp. cbn [sp_own splan_of]. rewrite Hown.
    destruct fuel as [|fuel']; [reflexivity |]. f_equal.
    apply rm_add_norm. intros f.
    change (In f (ivm_agg_out_m P mv chs r e (flat_map (rfacts m) (uniq (heads [r])))) <->
            In f (flat_map (plan_out m1) (map compile_rule [r]))).
    rewrite (ivm_agg_m_spec r e P mv dold dnew reads chs _ Hokr He WP Wv Ao Anv
               (fun x Hx => Hq r x (or_introl eq_refl) Hx) Hch Hsm).
    + rewrite Hfin. cbn [flat_map]. rewrite app_nil_r. reflexivity.
    + intros f'. rewrite HOall. cbn [flat_map]. rewrite app_nil_r. reflexivity.
Qed.

(** ** What one re-evaluated stratum does to the map *)

Lemma stratum_step : forall fuel s m m1, rm_wf m -> keyed m ->
  stratum_m fuel (splan_of s) (rm_clear (heads s) m) = Some m1 ->
  rm_wf m1 /\ keyed m1 /\
  (forall x, ~ In x (heads s) -> forall f, In f (rm_get m1 (VStr x)) <-> In f (rm_get m (VStr x))) /\
  (reads_own s = false -> consistent m1 (splan_of s)).
Proof.
  intros fuel s m m1 W K Hs.
  set (m0 := rm_clear (heads s) m) in *.
  assert (W0 : rm_wf m0) by (apply rm_wf_clear, W).
  assert (K0 : keyed m0) by (apply keyed_clear, K).
  set (reads := flat_map (fun r => body_rels (body r)) s).
  set (d := db_of m0 (reads ++ heads s)).
  assert (A0 : agree_on (rs_rels s) m0 d) by (apply db_of_agree, K0).
  pose proof (stratum_m_spec fuel s m0 d W0 (db_of_sorted _ _) A0) as Hsp. rewrite Hs in Hsp.
  destruct Hsp as [d1 [Hd1 [W1 H1]]].
  assert (Hm0h : forall h, In h (heads s) -> rm_get m0 (VStr h) = []).
  { intros h Hh. unfold m0. rewrite rm_get_clear. destruct (mem h (heads s)) eqn:E; [reflexivity |].
    exfalso. apply mem_iff in Hh. congruence. }
  assert (Hm0x : forall x, ~ In x (heads s) -> rm_get m0 (VStr x) = rm_get m (VStr x)).
  { intros x Hx. unfold m0. rewrite rm_get_clear. destruct (mem x (heads s)) eqn:E; [| reflexivity].
    exfalso. apply Hx, mem_iff, E. }
  assert (K1 : keyed m1).
  { intros r f Hf. apply H1 in Hf as [Hf | [_ [Hfr _]]]; [apply (K0 r f Hf) | exact Hfr]. }
  assert (F1 : forall x, ~ In x (heads s) -> forall f, In f (rm_get m1 (VStr x)) <-> In f (rm_get m (VStr x))).
  { intros x Hx f. rewrite H1, Hm0x by exact Hx. split; [intros [H | [_ [_ H]]]; [exact H | contradiction] | auto]. }
  split; [exact W1 |]. split; [exact K1 |]. split; [exact F1 |].
  intros Hown.
  assert (Hd1s : forall f, In f d1 <-> In f d \/ In f (flat_map (apply_rule d) s)).
  { rewrite saturate_eq in Hd1. destruct fuel as [|n]; [discriminate |]. cbn [saturate_ref] in Hd1.
    destruct (apply_all d s d) as [d' ch] eqn:Ea. rewrite Hown in Hd1. cbn in Hd1. injection Hd1 as <-.
    intros f. pose proof (proj1 (apply_all_spec d s d) f) as H. rewrite Ea in H. exact H. }
  assert (Hsame : forall r, In r s -> same_on (rule_rels r) d (db_of m1 reads)).
  { intros r Hr x vs Hx. assert (Hxr : In x reads) by (apply in_flat_map; exists r; split; [exact Hr | exact Hx]).
    assert (Hxh : ~ In x (heads s)) by (apply (reads_not_heads s x Hown), Hxr).
    assert (E1 : In (x, vs) d <-> In (x, vs) (rm_get m0 (VStr x))).
    { rewrite (A0 x (x, vs)) by (unfold rs_rels; apply in_app_iff; left; exact Hxr). cbn. tauto. }
    assert (E2 : In (x, vs) (db_of m1 reads) <-> In (x, vs) (rm_get m1 (VStr x))).
    { rewrite (db_of_agree m1 reads K1 x (x, vs) Hxr). cbn. tauto. }
    rewrite E1, E2, (F1 x Hxh), (Hm0x x Hxh). reflexivity. }
  intros f. cbn [sp_heads sp_rules sp_reads splan_of]. rewrite !in_flat_map. split.
  - intros [h [Hh Hf]]. unfold rfacts in Hf. apply H1 in Hf. rewrite (Hm0h h Hh) in Hf.
    destruct Hf as [[] | [Hf [Hfh _]]]. apply Hd1s in Hf as [Hf | Hf].
    + exfalso. apply db_of_in in Hf as [y [Hy Hfy]]. pose proof (K0 y f Hfy) as Hy'.
      apply in_app_iff in Hy as [Hy | Hy].
      * apply (reads_not_heads s y Hown Hy). rewrite <- Hy', Hfh. exact Hh.
      * rewrite (Hm0h y Hy) in Hfy. destruct Hfy.
    + apply in_flat_map in Hf as [r [Hr Hf]]. exists r. split; [exact Hr |].
      apply rule_out_iff. apply (apply_rule_same d (db_of m1 reads) r f (Hsame r Hr)), Hf.
  - intros [r [Hr Hf]]. apply rule_out_iff in Hf.
    apply (apply_rule_same d (db_of m1 reads) r f (Hsame r Hr)) in Hf.
    exists (head r). split; [apply in_heads, Hr |]. unfold rfacts. apply H1. right.
    split; [apply Hd1s; right; apply in_flat_map; exists r; split; assumption |].
    split; [apply (apply_rule_head d r f Hf) | apply in_heads, Hr].
Qed.

Lemma consistent_ext : forall s M1 M2, keyed M1 -> keyed M2 ->
  (forall x, In x (heads s) \/ In x (flat_map (fun r => body_rels (body r)) s) ->
     forall f, In f (rm_get M1 (VStr x)) <-> In f (rm_get M2 (VStr x))) ->
  consistent M1 (splan_of s) -> consistent M2 (splan_of s).
Proof.
  intros s M1 M2 K1 K2 H C f. cbn [sp_heads sp_reads sp_rules splan_of] in *.
  set (reads := flat_map (fun r => body_rels (body r)) s) in *.
  assert (Hh : In f (flat_map (rfacts M2) (heads s)) <-> In f (flat_map (rfacts M1) (heads s))).
  { rewrite !in_flat_map. unfold rfacts. split; intros [h [Hh' Hf]]; exists h; split; auto; apply (H h (or_introl Hh')); auto. }
  assert (Hr : In f (flat_map (rule_out (db_of M1 reads)) s) <-> In f (flat_map (rule_out (db_of M2 reads)) s)).
  { rewrite !in_flat_map. split; intros [r [Hr' Hf]]; exists r; split; auto; apply rule_out_iff; apply rule_out_iff in Hf;
      revert Hf; apply apply_rule_same; intros x vs Hx;
      (assert (Hxr : In x reads) by (apply in_flat_map; exists r; split; [exact Hr' | exact Hx]));
      (assert (E1 : In (x, vs) (db_of M1 reads) <-> In (x, vs) (rm_get M1 (VStr x)))
         by (rewrite (db_of_agree M1 reads K1 x (x, vs) Hxr); cbn; tauto));
      (assert (E2 : In (x, vs) (db_of M2 reads) <-> In (x, vs) (rm_get M2 (VStr x)))
         by (rewrite (db_of_agree M2 reads K2 x (x, vs) Hxr); cbn; tauto));
      rewrite E1, E2, (H x (or_intror Hxr)); tauto. }
  rewrite Hh, (C f). exact Hr.
Qed.

(** ** All strata *)

(** The differences of relations worked out this tick, by relation. *)
Fixpoint cfind (x : rel) (c : list (rel * db)) : option db :=
  match c with
  | [] => None
  | (y, d) :: c' => if String.eqb x y then Some d else cfind x c'
  end.

Definition cdl (P m : rmap) (c : list (rel * db)) (x : rel) : db :=
  match cfind x c with Some d => d | None => dl1 P m x end.

(** [dl1] of a relation whose lists are sorted in both maps (a stratum's
    head), without checking that they are. *)
Definition dl1s (P m : rmap) (x : rel) : db :=
  let o := rm_get P (VStr x) in let n := rm_get m (VStr x) in fresh o n ++ fresh n o.

Lemma dl1s_eq : forall P m x, StronglySorted flt (rm_get P (VStr x)) -> StronglySorted flt (rm_get m (VStr x)) ->
  dl1s P m x = dl1 P m x.
Proof. intros P m x H1 H2. unfold dl1s, dl1. rewrite (norm_sorted_id _ H1), (norm_sorted_id _ H2). reflexivity. Qed.

(** The strata, each changed relation's difference worked out once, when
    its stratum makes it ([c]), for the strata that read it. *)
(** The cache of differences after a stratum: the differences of the heads
    it changed, in front (only with IVM on; off, nothing reads it). *)
Definition cache_next (P m1 : rmap) (ch : list rel) (c : list (rel * db)) : list (rel * db) :=
  if ivm_enabled then map (fun h => (h, dl1s P m1 h)) (uniq ch) ++ c else [].

Fixpoint run_strata_ivm (fuel : nat) (sps : list (splan * list prule)) (D : rset) (P m : rmap)
    (c : list (rel * db)) : option rmap :=
  match sps with
  | [] => Some m
  | (sp, prs) :: sps' =>
      if dirty_in (Some D) (sp_reads sp) then
        match stratum_ivm fuel sp prs P D m (cdl P m c) with
        | Some m1 =>
            let ch := filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp) in
            run_strata_ivm fuel sps' (rs_add_all ch D) P m1 (cache_next P m1 ch c)
        | None => None
        end
      else run_strata_ivm fuel sps' D P m c
  end.

Definition cache_ok (P m : rmap) (c : list (rel * db)) : Prop := forall x d, cfind x c = Some d -> d = dl1 P m x.

Lemma cdl_ok : forall P m c, cache_ok P m c -> forall x, cdl P m c x = dl1 P m x.
Proof. intros P m c H x. unfold cdl. destruct (cfind x c) as [d|] eqn:E; [exact (H x d E) | reflexivity]. Qed.

Lemma cfind_app : forall x c1 c2, cfind x (c1 ++ c2) = match cfind x c1 with Some d => Some d | None => cfind x c2 end.
Proof. intros x c1 c2. induction c1 as [|[y d] c1 IH]; [reflexivity |]. cbn. destruct (String.eqb x y); [reflexivity | exact IH]. Qed.

Lemma cfind_map : forall x g l d, cfind x (map (fun h => (h, g h)) l) = Some d -> d = g x /\ In x l.
Proof.
  intros x g l d. induction l as [|h l IH]; [discriminate |]. cbn. destruct (String.eqb x h) eqn:E.
  - apply String.eqb_eq in E. subst h. intros H. injection H as <-. split; [reflexivity | left; reflexivity].
  - intros H. destruct (IH H) as [H1 H2]. split; [exact H1 | right; exact H2].
Qed.

Lemma cfind_map_none : forall x g l, cfind x (map (fun h => (h, g h)) l) = None -> ~ In x l.
Proof.
  intros x g l. induction l as [|h l IH]; [intros _ [] |]. cbn. destruct (String.eqb x h) eqn:E; [discriminate |].
  intros H [C | C]; [subst h; rewrite String.eqb_refl in E; discriminate | exact (IH H C)].
Qed.

(** The cache after a stratum: what it made is new, the rest unchanged. *)
Lemma cache_step : forall P m m1 c hs g, cache_ok P m c ->
  (forall x, ~ In x hs -> forall f, In f (rm_get m1 (VStr x)) <-> In f (rm_get m (VStr x))) ->
  (forall h, In h hs -> g h = dl1 P m1 h) ->
  cache_ok P m1 (map (fun h => (h, g h)) (uniq (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) hs)) ++ c).
Proof.
  intros P m m1 c hs g Hc Hf Hg x d H. rewrite cfind_app in H.
  destruct (cfind x (map (fun h => (h, g h)) _)) as [d1|] eqn:E1.
  - injection H as <-. destruct (cfind_map x g _ d1 E1) as [-> Hx]. apply Hg.
    apply (proj1 (uniq_In _ _)) in Hx. apply filter_In in Hx. exact (proj1 Hx).
  - apply cfind_map_none in E1. rewrite (Hc x d H). unfold dl1.
    assert (Hn : norm (rm_get m (VStr x)) = norm (rm_get m1 (VStr x))).
    { destruct (in_dec string_dec x hs) as [Hx | Hx].
      - assert (Ht : facts_eqb (rfacts m x) (rfacts m1 x) = true).
        { destruct (facts_eqb (rfacts m x) (rfacts m1 x)) eqn:Ee; [reflexivity |].
          exfalso. apply E1, uniq_In, filter_In. rewrite Ee. auto. }
        apply facts_eqb_eq in Ht. unfold rfacts in Ht. rewrite Ht. reflexivity.
      - apply norm_ext. intros f. symmetry. exact (Hf x Hx f). }
    rewrite Hn. reflexivity.
Qed.

Definition srels (ss : list (list rule)) (x : rel) : Prop :=
  In x (flat_map heads ss) \/ In x (flat_map (fun s => flat_map (fun r => body_rels (body r)) s) ss).

(** What the strata still to run need of the previous map, the dirty set
    and the current map. *)
Definition inv_r (P : rmap) (D : rset) (m : rmap) (ss : list (list rule)) : Prop :=
  rm_wf P /\ rm_wf m /\ keyed P /\ keyed m /\
  (forall s, In s ss -> sp_ivm (splan_of s) = true -> consistent P (splan_of s)) /\
  (forall x, In x (flat_map heads ss) -> ~ RSet.In (VStr x) D) /\
  (forall x, srels ss x -> ~ RSet.In (VStr x) D ->
     forall f, In f (rm_get m (VStr x)) <-> In f (rm_get P (VStr x))).

Lemma dirty_some : forall D l, dirty_in (Some D) l = false -> forall x, In x l -> ~ RSet.In (VStr x) D.
Proof.
  intros D l H x Hx C. cbn in H. assert (existsb (fun y => rs_mem y D) l = true).
  { apply existsb_exists. exists x. split; [exact Hx | apply rs_mem_spec, C]. }
  congruence.
Qed.

Lemma facts_eqb_refl_local : forall a, facts_eqb a a = true.
Proof. induction a as [|x a IH]; [reflexivity |]. cbn. rewrite fact_cmp_refl. exact IH. Qed.

Lemma inv_r_step : forall fuel s ss nh P D m m1,
  strata_sep (s :: ss) nh = true -> inv_r P D m (s :: ss) ->
  stratum_m fuel (splan_of s) (rm_clear (heads s) m) = Some m1 ->
  inv_r P (rs_add_all (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (heads s)) D) m1 ss.
Proof.
  intros fuel s ss nh P D m m1 Hsep [WP [Wm [KP [Km [Hc [Hh Hx]]]]]] Hs.
  destruct (strata_sep_cons s ss nh Hsep) as [Hsh [Hsr _]].
  destruct (stratum_step fuel s m m1 Wm Km Hs) as [W1 [K1 [F1 _]]].
  set (ch := filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (heads s)).
  split; [exact WP |]. split; [exact W1 |]. split; [exact KP |]. split; [exact K1 |].
  split; [intros s' Hs' Hi; apply Hc; [right; exact Hs' | exact Hi] |].
  split.
  - intros x Hx' C. apply rs_add_all_spec in C as [C | C].
    + apply (Hh x); [cbn [flat_map]; apply in_app_iff; right; exact Hx' | exact C].
    + apply filter_In in C as [C _]. apply (proj1 (Hsh x C)), Hx'.
  - intros x Hx' HD f. rewrite rs_add_all_spec in HD.
    assert (HD0 : ~ RSet.In (VStr x) D) by tauto.
    assert (Hrel : srels (s :: ss) x).
    { unfold srels in *. cbn [flat_map]. rewrite !in_app_iff. tauto. }
    destruct (in_dec string_dec x (heads s)) as [Hxs | Hxs].
    + assert (Hnc : ~ In x ch) by tauto.
      assert (He : facts_eqb (rfacts m x) (rfacts m1 x) = true).
      { destruct (facts_eqb (rfacts m x) (rfacts m1 x)) eqn:E; [reflexivity |].
        exfalso. apply Hnc. apply filter_In. rewrite E. auto. }
      apply facts_eqb_eq in He. unfold rfacts in He. rewrite <- He. exact (Hx x Hrel HD0 f).
    + rewrite (F1 x Hxs). exact (Hx x Hrel HD0 f).
Qed.

Theorem run_strata_ivm_eq_c : forall fuel ss nh D P m c, strata_sep ss nh = true -> inv_r P D m ss ->
  hsorted (flat_map heads ss) P -> hsorted (flat_map heads ss) m -> cache_ok P m c ->
  run_strata_ivm fuel (plans_of (map splan_of ss)) D P m c = run_strata_cp fuel (plans_of (map splan_of ss)) (Some D) m.
Proof.
  intros fuel ss nh. induction ss as [|s ss IH]; intros D P m c Hsep Hinv HSP HSm Hca; [reflexivity |].
  cbn [map plans_of run_strata_ivm run_strata_cp]. fold (plans_of (map splan_of ss)).
  replace (map compile_rule (sp_rules (splan_of s))) with (map compile_rule s) by reflexivity.
  destruct (strata_sep_cons s ss nh Hsep) as [Hsh [Hsr Hsep']].
  pose proof Hinv as [WP [Wm [KP [Km [Hc [Hh Hx]]]]]].
  destruct (dirty_in (Some D) (sp_reads (splan_of s))) eqn:Hdi.
  - assert (HSo : hsorted (heads s) m) by (intros y Hy; apply HSm; cbn [flat_map]; apply in_app_iff; left; exact Hy).
    rewrite (stratum_ivm_eq fuel s P D m (cdl P m c) WP Wm KP Km HSo (cdl_ok P m c Hca)).
    + replace (rm_clear (sp_heads (splan_of s)) m) with (rm_clear (heads s) m) by reflexivity.
      rewrite stratum_mp_eq.
      destruct (stratum_m fuel (splan_of s) (rm_clear (heads s) m)) as [m1|] eqn:Hs; [| reflexivity].
      assert (HS1 : forall y, In y (heads s) \/ In y (flat_map heads ss) -> StronglySorted flt (rm_get m1 (VStr y))).
      { intros y Hy. apply (stratum_m_sorted fuel (splan_of s) (rm_clear (heads s) m) m1 (VStr y) Hs).
        apply clear_sorted. destruct Hy as [Hy | Hy]; [left; exact Hy |].
        right. apply HSm. cbn [flat_map]. apply in_app_iff. right. exact Hy. }
      apply (IH _ P m1 _ Hsep'); [exact (inv_r_step fuel s ss nh P D m m1 Hsep Hinv Hs) | | |].
      * intros y Hy. apply HSP. cbn [flat_map]. apply in_app_iff. right. exact Hy.
      * intros y Hy. apply HS1. right. exact Hy.
      * destruct (stratum_step fuel s m m1 Wm Km Hs) as [_ [_ [Hfr _]]].
        unfold cache_next. destruct ivm_enabled; [| intros x d Hxd; discriminate Hxd].
        apply (cache_step P m m1 c (sp_heads (splan_of s)) (dl1s P m1) Hca Hfr).
        intros h Hh0. apply dl1s_eq; [apply HSP; cbn [flat_map]; apply in_app_iff; left; exact Hh0 | apply HS1; left; exact Hh0].
    + intros Hiv. split; [apply Hc; [left; reflexivity | exact Hiv] |]. split.
      * intros x Hxr HD f. symmetry. apply Hx.
        -- right. cbn [flat_map]. apply in_app_iff. left. exact Hxr.
        -- intros C. apply rs_mem_spec in C. congruence.
      * intros h f Hh'. apply Hx; [left; cbn [flat_map]; apply in_app_iff; left; exact Hh' |].
        apply Hh. cbn [flat_map]. apply in_app_iff. left. exact Hh'.
  - apply (IH D P m c Hsep'); [| intros y Hy; apply HSP; cbn [flat_map]; apply in_app_iff; right; exact Hy
                              | intros y Hy; apply HSm; cbn [flat_map]; apply in_app_iff; right; exact Hy | exact Hca].
    split; [exact WP |]. split; [exact Wm |]. split; [exact KP |]. split; [exact Km |].
    split; [intros s' Hs' Hi; apply Hc; [right; exact Hs' | exact Hi] |].
    split; [intros x Hx'; apply Hh; cbn [flat_map]; apply in_app_iff; right; exact Hx' |].
    intros x Hx' HD. apply Hx; [| exact HD]. unfold srels in *. cbn [flat_map]. rewrite !in_app_iff. tauto.
Qed.

Theorem run_strata_ivm_eq : forall fuel ss nh D P m, strata_sep ss nh = true -> inv_r P D m ss ->
  hsorted (flat_map heads ss) P -> hsorted (flat_map heads ss) m ->
  run_strata_ivm fuel (plans_of (map splan_of ss)) D P m [] = run_strata_cp fuel (plans_of (map splan_of ss)) (Some D) m.
Proof.
  intros fuel ss nh D P m Hsep Hinv HSP HSm. apply (run_strata_ivm_eq_c fuel ss nh D P m [] Hsep Hinv HSP HSm).
  intros x d H. discriminate.
Qed.

(** The strata keep a relation's list sorted. *)
Lemma run_sorted : forall fuel ss Dopt m mf x, run_strata_cp fuel (plans_of (map splan_of ss)) Dopt m = Some mf ->
  StronglySorted flt (rm_get m (VStr x)) -> StronglySorted flt (rm_get mf (VStr x)).
Proof.
  intros fuel ss. induction ss as [|s ss IH]; intros Dopt m mf x Hr H.
  { cbn in Hr. injection Hr as <-. exact H. }
  cbn [map plans_of run_strata_cp] in Hr. fold (plans_of (map splan_of ss)) in Hr.
  replace (map compile_rule (sp_rules (splan_of s))) with (map compile_rule s) in Hr by reflexivity.
  destruct (dirty_in Dopt (sp_reads (splan_of s))).
  - replace (rm_clear (sp_heads (splan_of s)) m) with (rm_clear (heads s) m) in Hr by reflexivity.
    rewrite stratum_mp_eq in Hr.
    destruct (stratum_m fuel (splan_of s) (rm_clear (heads s) m)) as [m1|] eqn:Hs; [| discriminate].
    apply (IH _ m1 mf x Hr). apply (stratum_m_sorted fuel (splan_of s) (rm_clear (heads s) m) m1 (VStr x) Hs).
    apply clear_sorted. right. exact H.
  - exact (IH _ m mf x Hr H).
Qed.

(** After the strata, the final map is a model of every maintained stratum:
    a re-evaluated one was just computed from facts no later stratum
    changes; a skipped one read nothing that changed since [P], of which it
    was a model. *)
Theorem run_cons : forall fuel ss nh Dopt P m mf,
  strata_sep ss nh = true -> rm_wf m -> keyed m ->
  (forall D, Dopt = Some D -> inv_r P D m ss) ->
  run_strata_cp fuel (plans_of (map splan_of ss)) Dopt m = Some mf ->
  rm_wf mf /\ keyed mf /\
  (forall x, ~ In x (flat_map heads ss) -> forall f, In f (rm_get mf (VStr x)) <-> In f (rm_get m (VStr x))) /\
  (forall s, In s ss -> sp_ivm (splan_of s) = true -> consistent mf (splan_of s)).
Proof.
  intros fuel ss nh. induction ss as [|s ss IH]; intros Dopt P m mf Hsep W K Hinv Hr.
  { cbn in Hr. injection Hr as <-. split; [exact W |]. split; [exact K |]. split; [intros; reflexivity | intros s []]. }
  cbn [map plans_of run_strata_cp] in Hr. fold (plans_of (map splan_of ss)) in Hr.
  replace (map compile_rule (sp_rules (splan_of s))) with (map compile_rule s) in Hr by reflexivity.
  destruct (strata_sep_cons s ss nh Hsep) as [Hsh [Hsr Hsep']].
  assert (Hfr : forall x, In x (heads s) \/ In x (flat_map (fun r => body_rels (body r)) s) -> ~ In x (flat_map heads ss)).
  { intros x [Hx | Hx]; [apply (Hsh x Hx) | apply (Hsr x Hx)]. }
  destruct (dirty_in Dopt (sp_reads (splan_of s))) eqn:Hdi.
  - replace (rm_clear (sp_heads (splan_of s)) m) with (rm_clear (heads s) m) in Hr by reflexivity.
    rewrite stratum_mp_eq in Hr.
    destruct (stratum_m fuel (splan_of s) (rm_clear (heads s) m)) as [m1|] eqn:Hs; [| discriminate].
    destruct (stratum_step fuel s m m1 W K Hs) as [W1 [K1 [F1 C1]]].
    destruct (IH (option_map (rs_add_all (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (heads s))) Dopt) P m1 mf Hsep' W1 K1) as [Wf [Kf [Ff Cf]]]; [| exact Hr |].
    + intros D' HD'. destruct Dopt as [D|]; [| discriminate]. cbn in HD'. injection HD' as <-.
      exact (inv_r_step fuel s ss nh P D m m1 Hsep (Hinv D eq_refl) Hs).
    + split; [exact Wf |]. split; [exact Kf |]. split.
      * intros x Hx f. cbn [flat_map] in Hx. rewrite in_app_iff in Hx.
        rewrite (Ff x) by tauto. apply F1. tauto.
      * intros s' [<- | Hs'] Hiv; [| exact (Cf s' Hs' Hiv)].
        apply (consistent_ext s m1 mf K1 Kf); [| apply C1; unfold sp_ivm in Hiv; apply andb_true_iff in Hiv as [H _];
                                                   apply negb_true_iff in H; exact H].
        intros x Hx f. symmetry. apply Ff, Hfr, Hx.
  - destruct Dopt as [D|]; [| discriminate]. pose proof (Hinv D eq_refl) as Hi.
    pose proof Hi as [WP [_ [KP [_ [Hc [Hh Hx]]]]]].
    destruct (IH (Some D) P m mf Hsep' W K) as [Wf [Kf [Ff Cf]]]; [| exact Hr |].
    + intros D' HD'. injection HD' as <-. split; [exact WP |]. split; [exact W |]. split; [exact KP |]. split; [exact K |].
      split; [intros s' Hs' Hiv; apply Hc; [right; exact Hs' | exact Hiv] |].
      split; [intros x Hx'; apply Hh; cbn [flat_map]; apply in_app_iff; right; exact Hx' |].
      intros x Hx' HD. apply Hx; [| exact HD]. unfold srels in *. cbn [flat_map]. rewrite !in_app_iff. tauto.
    + split; [exact Wf |]. split; [exact Kf |]. split.
      * intros x Hx' f. apply Ff. intros C. apply Hx'. cbn [flat_map]. apply in_app_iff. right. exact C.
      * intros s' [<- | Hs'] Hiv; [| exact (Cf s' Hs' Hiv)].
        apply (consistent_ext s P mf KP Kf); [| apply Hc; [left; reflexivity | exact Hiv]].
        intros x Hx' f. rewrite (Ff x (Hfr x Hx')). symmetry. apply Hx.
        -- unfold srels. cbn [flat_map]. rewrite !in_app_iff. tauto.
        -- destruct Hx' as [Hx' | Hx']; [apply Hh; cbn [flat_map]; apply in_app_iff; left; exact Hx' |].
           apply (dirty_some D _ Hdi x Hx').
Qed.

(** ** The next step keeps relations it does not change, and keyed maps *)

Lemma apply_agg_ps_head : forall h ps f, In f (apply_agg_ps h ps) -> fst f = h.
Proof.
  intros h ps f H. unfold apply_agg_ps in H. destruct ps as [|[k0 v0] ps]; [destruct H |].
  destruct (forallb _ _); [destruct H as [<- | []]; reflexivity |].
  apply in_map_iff in H as [kvs [<- _]]. reflexivity.
Qed.

Lemma flat_out_head : forall m r f, keyed m -> In f (flat_out m r) -> fst f = head r.
Proof.
  intros m r f K H. unfold flat_out in H. destruct (copy_of r) as [[x n]|] eqn:Hc.
  - apply filter_In in H as [H _]. rewrite (K x f H).
    unfold copy_of in Hc. destruct (ragg r); [discriminate |]. destruct (body r) as [|[y ps| | | |] [|]]; try discriminate.
    destruct (Rules.pvars ps) as [l|]; [| discriminate]. destruct (Rules.evars (head_args r)); [| discriminate].
    destruct (String.eqb (head r) y && Rules.distinct l && _) eqn:E; [| discriminate].
    injection Hc as <- _. apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [E _].
    symmetry. apply String.eqb_eq, E.
  - unfold rule_of in H. destruct (ragg r) as [e|].
    + apply (apply_agg_ps_head _ _ _ H).
    + unfold plain_of in H. apply in_flat_map in H as [E [_ H]].
      destruct (eval_exprs E (head_args r)); [destruct H as [<- | []]; reflexivity | destruct H].
Qed.

Lemma next_fold_props : forall rs m xs acc ad rm ch acc' ad' rm' ch', keyed m ->
  fold_left (next_one m) (map (nplan_of rs) xs) (acc, ad, rm, ch) = (acc', ad', rm', ch') ->
  (forall x, In x ch -> In x ch') /\
  (forall x, In x ch' -> In x ch \/ In x xs) /\
  (forall x, ~ In x ch' -> rm_get acc' (VStr x) = rm_get acc (VStr x)) /\
  (rm_wf acc -> rm_wf acc') /\ (keyed acc -> keyed acc').
Proof.
  intros rs m. induction xs as [|x xs IH]; intros acc ad rm ch acc' ad' rm' ch' K H.
  { cbn in H. injection H as <- <- <- <-. split; [auto |]. split; [auto |]. split; [auto |]. split; auto. }
  cbn [map fold_left] in H. unfold next_one at 2 in H.
  destruct (rel_delta m (nplan_of rs x)) as [a r] eqn:Hd.
  destruct (nonempty a || nonempty r) eqn:Hn.
  - destruct (IH _ _ _ _ _ _ _ _ K H) as [M [C [F [W Kp]]]].
    cbn [np_rel nplan_of] in *.
    split; [intros y Hy; apply M; right; exact Hy |].
    split; [intros y Hy; destruct (C y Hy) as [[<- | Hy'] | Hy']; [right; left; reflexivity | left; exact Hy' | right; right; exact Hy'] |].
    split.
    + intros y Hy. rewrite (F y Hy). rewrite rm_get_set. destruct (String.eqb x y) eqn:E; [| reflexivity].
      exfalso. apply Hy, M. left. apply String.eqb_eq, E.
    + split; [intros Wa; apply W, rm_wf_set, Wa |].
      intros Ka. apply Kp. intros y f Hf. rewrite rm_get_set in Hf. destruct (String.eqb x y) eqn:E; [| exact (Ka y f Hf)].
      apply String.eqb_eq in E. subst y.
      apply (proj1 (merge_spec _ _)) in Hf as [Hf | Hf].
      * unfold rel_delta in Hd. injection Hd as <- _. apply filter_In in Hf as [Hf _].
        apply (proj1 (proj1 (norm_spec _) f)) in Hf. apply in_flat_map in Hf as [g [Hg Hf]].
        rewrite (flat_out_head m g f K Hf). apply np_gens_iff in Hg. apply Hg.
      * apply fresh_incl in Hf. apply (proj1 (proj1 (norm_spec _) f)) in Hf. unfold rfacts in Hf. exact (K x f Hf).
  - destruct (IH _ _ _ _ _ _ _ _ K H) as [M [C [F [W Kp]]]].
    split; [exact M |]. split; [intros y Hy; destruct (C y Hy) as [Hy' | Hy']; [left; exact Hy' | right; right; exact Hy'] |].
    split; [exact F |]. split; assumption.
Qed.

(** ** Next-step relations that cannot change

    A relation's delta ([rel_delta]) depends only on the facts of the
    relations its next rules read ([np_reads], [rel_delta_char]). When the
    previous tick's next step left a relation unchanged (its delta was
    empty), and every relation it reads has the same facts as then, its
    delta is empty again ([rel_delta_nil]): the next step skips it
    ([next_step_q_eq]). Done for relations whose removed facts come from a
    scan of all their facts ([KScan]), where the delta costs the most. *)

Lemma in_rmap_local : forall m f, rm_wf m -> (in_rmap m f = true <-> In f (rm_get m (VStr (fst f)))).
Proof.
  intros m f W. unfold in_rmap. rewrite existsb_exists. unfold first_key. split.
  - intros [g [Hg Heq]]. unfold fact_eqb in Heq. destruct (fact_eq_dec f g) as [<-|]; [| discriminate].
    apply (rm_first_spec m (fst f) _ f W) in Hg as [Hg _]. exact Hg.
  - intros Hf. exists f. split; [| unfold fact_eqb; destruct (fact_eq_dec f f); congruence].
    apply (rm_first_spec m (fst f) _ f W). split; [exact Hf | reflexivity].
Qed.

Lemma keep_holds_agree : forall m d f xs b, rm_wf m -> agree_on (fun y => In y (body_rels b)) m d ->
  (keep_holds m f (xs, b) = true <-> keep_sem d xs b f).
Proof.
  intros m d f xs b W A. unfold keep_holds, keep_sem. cbn [fst snd].
  destruct (match_pats [] (map PVar xs) (snd f)) as [E|] eqn:HE.
  - rewrite (eval_body_ix_cov _ _ _ [] d) by (intros x Hx; apply mem_iff; exact Hx).
    assert (Hix : ix_ok2 (ix_rels xs b) (body_rels b) (mk_index m []) d).
    { apply ix_ok_agree; [exact W | |].
      - intros x Hx. apply (proj2 (mem_iff _ _)). apply (ix_rels_body b xs x). apply (proj1 (mem_iff _ _)), Hx.
      - intros r g Hr. apply A. apply (proj1 (mem_iff _ _)), Hr. }
    split.
    + intros H. exists E. split; [reflexivity |].
      destruct (eval_body_ix (ix_rels xs b) (body_rels b) (mk_index m []) d b E) as [|E' l] eqn:Hl; [discriminate |].
      exists E'. apply (eval_body_ix_iff _ _ _ _ Hix). rewrite Hl. left. reflexivity.
    + intros [E0 [HE0 [E' HE']]]. injection HE0 as <-. apply (eval_body_ix_iff _ _ _ _ Hix) in HE'.
      destruct (eval_body_ix (ix_rels xs b) (body_rels b) (mk_index m []) d b E); [contradiction | reflexivity].
  - split; [discriminate | intros [E0 [HE0 _]]; discriminate].
Qed.

(** The relations a relation's next rules read, itself included. *)
Definition np_reads (np : nplan) : list rel :=
  np_rel np :: flat_map (fun r => body_rels (body r)) (np_gens np)
    ++ flat_map (fun k => body_rels (snd k)) (np_keeps np)
    ++ match np_mode np with KAnti cs => flat_map (fun r => body_rels (body r)) cs | _ => [] end.

Definition gen_d (np : nplan) (d : db) (f : fact) : Prop := exists g, In g (np_gens np) /\ In f (rule_out d g).
Definition lost_d (np : nplan) (d : db) (f : fact) : Prop := ~ exists k, In k (np_keeps np) /\ keep_sem d (fst k) (snd k) f.
Definition rem_d (np : nplan) (d : db) (f : fact) : Prop :=
  match np_mode np with
  | KAll => False
  | KAnti cs => (exists c, In c cs /\ In f (rule_out d c)) /\ lost_d np d f /\ ~ gen_d np d f
  | KScan => (In f d /\ fst f = np_rel np) /\ lost_d np d f /\ ~ gen_d np d f
  end.

(** A relation's delta, from a database that agrees with the map on what it reads. *)
Lemma rel_delta_char : forall rs x m d, rm_wf m -> keyed m ->
  agree_on (fun y => In y (np_reads (nplan_of rs x))) m d ->
  (forall f, In f (fst (rel_delta m (nplan_of rs x))) <-> gen_d (nplan_of rs x) d f /\ ~ (In f d /\ fst f = x)) /\
  (forall f, In f (snd (rel_delta m (nplan_of rs x))) <-> rem_d (nplan_of rs x) d f).
Proof.
  intros rs x m d W K A. set (np := nplan_of rs x) in *.
  assert (Ag : forall g, In g (np_gens np) -> agree_on (rule_rels g) m d).
  { intros g Hg r h Hr. apply A. unfold np_reads. right. apply in_app_iff. left. apply in_flat_map. exists g. auto. }
  assert (Ak : forall k, In k (np_keeps np) -> agree_on (fun y => In y (body_rels (snd k))) m d).
  { intros k Hk r h Hr. apply A. unfold np_reads. right. apply in_app_iff. right. apply in_app_iff. left.
    apply in_flat_map. exists k. auto. }
  assert (Hgen : forall f, In f (norm (flat_map (flat_out m) (np_gens np))) <-> gen_d np d f).
  { intros f. rewrite (proj1 (norm_spec _)), in_flat_map. unfold gen_d.
    split; intros [g [Hg Hf]]; exists g; split; auto; apply (flat_out_agree m d g f W (Ag g Hg)); exact Hf. }
  assert (Hgx : forall f, gen_d np d f -> fst f = x).
  { intros f [g [Hg Hf]]. apply rule_out_iff, apply_rule_head in Hf. rewrite Hf. apply np_gens_iff in Hg. apply Hg. }
  assert (Hlost : forall f, negb (existsb (keep_holds m f) (np_keeps np)) = true <-> lost_d np d f).
  { intros f. rewrite negb_true_iff. unfold lost_d. split.
    - intros H [[xs b] [Hk Hs]]. assert (existsb (keep_holds m f) (np_keeps np) = true).
      { apply existsb_exists. exists (xs, b). split; [exact Hk |].
        apply (keep_holds_agree m d f xs b W (Ak (xs, b) Hk)), Hs. }
      congruence.
    - intros H. destruct (existsb (keep_holds m f) (np_keeps np)) eqn:E; [| reflexivity]. exfalso. apply H.
      apply existsb_exists in E as [[xs b] [Hk Hs]]. exists (xs, b). split; [exact Hk |].
      apply (keep_holds_agree m d f xs b W (Ak (xs, b) Hk)), Hs. }
  assert (Hx : In x (np_reads np)) by (left; reflexivity).
  split.
  - intros f. unfold rel_delta. cbn [fst]. rewrite filter_In, negb_true_iff, Hgen. split.
    + intros [Hg Hi]. split; [exact Hg |]. intros [Hf Hfx].
      assert (in_rmap m f = true).
      { apply (in_rmap_local m f W). apply (proj2 (A (fst f) f ltac:(rewrite Hfx; exact Hx))). auto. }
      congruence.
    + intros [Hg Hn]. split; [exact Hg |]. destruct (in_rmap m f) eqn:E; [| reflexivity]. exfalso. apply Hn.
      apply (in_rmap_local m f W) in E. pose proof (Hgx f Hg) as Hfx.
      apply (proj1 (A (fst f) f ltac:(rewrite Hfx; exact Hx))) in E. rewrite <- Hfx. exact E.
  - intros f. unfold rel_delta, rem_d. cbn [snd].
    assert (Sg : StronglySorted flt (norm (flat_map (flat_out m) (np_gens np)))) by apply norm_spec.
    destruct (np_mode np) as [|cs|] eqn:Em.
    + split; intros [].
    + rewrite (fresh_iff _ _ f (sorted_filter _ _ (proj2 (norm_spec _))) Sg), filter_In, Hlost, Hgen,
        (proj1 (norm_spec _)), in_flat_map.
      assert (Hc : (exists c, In c cs /\ In f (flat_out m c)) <-> (exists c, In c cs /\ In f (rule_out d c))).
      { split; intros [c [Hc Hf]]; exists c; split; auto; apply (flat_out_agree m d c f W); auto;
          intros r h Hr; apply A; unfold np_reads; rewrite Em; right; apply in_app_iff; right; apply in_app_iff; right;
          apply in_flat_map; exists c; auto. }
      rewrite Hc. tauto.
    + rewrite (fresh_iff _ _ f (sorted_filter _ _ (proj2 (norm_spec _))) Sg), filter_In, Hlost, Hgen,
        (proj1 (norm_spec _)).
      unfold rfacts. change (np_rel np) with x. rewrite (A x f Hx). tauto.
Qed.

(** A map that agrees with one whose delta is empty on what a relation reads. *)
Lemma rel_delta_nil : forall rs x m m', rm_wf m -> keyed m -> rm_wf m' -> keyed m' ->
  (forall y, In y (np_reads (nplan_of rs x)) -> rm_get m (VStr y) = rm_get m' (VStr y)) ->
  rel_delta m' (nplan_of rs x) = ([], []) -> rel_delta m (nplan_of rs x) = ([], []).
Proof.
  intros rs x m m' W K W' K' H Hd.
  set (d := db_of m' (np_reads (nplan_of rs x))).
  assert (A' : agree_on (fun y => In y (np_reads (nplan_of rs x))) m' d) by (apply db_of_agree, K').
  assert (A : agree_on (fun y => In y (np_reads (nplan_of rs x))) m d) by (intros r f Hr; rewrite (H r Hr); apply A', Hr).
  destruct (rel_delta_char rs x m d W K A) as [Ha Hr]. destruct (rel_delta_char rs x m' d W' K' A') as [Ha' Hr'].
  rewrite Hd in Ha', Hr'. cbn [fst snd] in Ha', Hr'.
  destruct (rel_delta m (nplan_of rs x)) as [a r]. cbn [fst snd] in Ha, Hr.
  destruct a as [|f a]; [| exfalso; apply (proj2 (Ha' f)), Ha; left; reflexivity].
  destruct r as [|f r]; [reflexivity | exfalso; apply (proj2 (Hr' f)), Hr; left; reflexivity].
Qed.

(** The next step, skipping the relations [q] picks. *)
Definition next_step_q (q : nplan -> bool) (m : rmap) (nps : list nplan) (acc : rmap) : rmap * db * db * list rel :=
  fold_left (fun st np => if q np then st else next_one m st np) nps (acc, [], [], []).

Lemma next_step_q_eq : forall q m nps acc, (forall np, In np nps -> q np = true -> rel_delta m np = ([], [])) ->
  next_step_q q m nps acc = next_step m nps acc.
Proof.
  intros q m nps acc. unfold next_step_q, next_step. generalize (acc, @nil fact, @nil fact, @nil rel) as st.
  induction nps as [|np nps IH]; intros st H; [reflexivity |]. cbn [fold_left].
  rewrite IH by (intros np' Hn; apply H; right; exact Hn). f_equal.
  destruct (q np) eqn:Eq; [| reflexivity]. destruct st as [[[a1 b1] c1] e1]. unfold next_one.
  rewrite (H np (or_introl eq_refl) Eq). reflexivity.
Qed.

(** After the next step, a relation it did not change had an empty delta. *)
Lemma next_ch_nil : forall rs m xs acc ad rm ch acc' ad' rm' ch', keyed m ->
  fold_left (next_one m) (map (nplan_of rs) xs) (acc, ad, rm, ch) = (acc', ad', rm', ch') ->
  forall x, In x xs -> ~ In x ch' -> rel_delta m (nplan_of rs x) = ([], []).
Proof.
  intros rs m. induction xs as [|y xs IH]; intros acc ad rm ch acc' ad' rm' ch' K H x Hx Hc; [destruct Hx |].
  cbn [map fold_left] in H.
  destruct (next_one m (acc, ad, rm, ch) (nplan_of rs y)) as [[[acc1 ad1] rm1] ch1] eqn:E1.
  destruct Hx as [<- | Hx]; [| exact (IH _ _ _ _ _ _ _ _ K H x Hx Hc)].
  destruct (next_fold_props rs m xs _ _ _ _ _ _ _ _ K H) as [M _].
  unfold next_one in E1. destruct (rel_delta m (nplan_of rs y)) as [a r] eqn:Hd.
  destruct (nonempty a || nonempty r) eqn:Hn.
  - injection E1 as _ _ _ <-. exfalso. apply Hc, M. left. reflexivity.
  - apply orb_false_iff in Hn as [Ha Hr]. destruct a; [| discriminate]. destruct r; [reflexivity | discriminate].
Qed.

(** Which relations the next step may skip: with a previous final map [P]
    and the relations [chp] the previous tick may have changed, a relation
    scanned for removals that the previous next step left alone, and whose
    relations read have the same facts in [mf] as in [P]. *)
Definition skip_q (P : rmap) (chp : list rel) (mf : rmap) (np : nplan) : bool :=
  match np_mode np with
  | KScan => negb (mem (np_rel np) chp) &&
             forallb (fun y => facts_eqb (rm_get mf (VStr y)) (rm_get P (VStr y))) (np_reads np)
  | _ => false
  end.

Definition nskip (Po : option rmap) (ps : pstate) (mf : rmap) : nplan -> bool :=
  match Po, ps_dirty ps with
  | Some P, Some chp => skip_q P chp mf
  | _, _ => fun _ => false
  end.

(** ** Dirty strata by position

    [run_strata_ivm] decides for every stratum whether it is dirty by testing
    each relation it reads against the changed ones, by name. Here the strata
    a change makes dirty are collected as positions ([NatSet], compared as
    machine integers) from the readers table [readers_of], once per changed
    relation; a stratum is then dirty when its position is in the set. The
    result is the same map ([run_strata_ivm_r_top]). *)

Definition ds_add1 (rd : rdmap) (x : rel) (ds : NatSet.t) : NatSet.t :=
  fold_left (fun ds j => NatSet.add j ds) (rd_get rd x) ds.

Definition ds_add (rd : rdmap) (l : list rel) (ds : NatSet.t) : NatSet.t :=
  fold_left (fun ds x => ds_add1 rd x ds) l ds.

Definition ds_of (rd : rdmap) (D : rset) : NatSet.t :=
  RSet.fold (fun v ds => match v with VStr x => ds_add1 rd x ds | _ => ds end) D NatSet.empty.

Fixpoint run_strata_ivm_r (fuel : nat) (rd : rdmap) (i : nat) (sps : list (splan * list prule))
    (DS : NatSet.t) (D : rset) (P m : rmap) (c : list (rel * db)) : option rmap :=
  match sps with
  | [] => Some m
  | (sp, prs) :: sps' =>
      if NatSet.mem i DS then
        match stratum_ivm fuel sp prs P D m (cdl P m c) with
        | Some m1 =>
            let ch := filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp) in
            run_strata_ivm_r fuel rd (S i) sps' (ds_add rd ch DS) (rs_add_all ch D) P m1 (cache_next P m1 ch c)
        | None => None
        end
      else run_strata_ivm_r fuel rd (S i) sps' DS D P m c
  end.

Lemma ds_add1_spec : forall rd x ds j, NatSet.In j (ds_add1 rd x ds) <-> NatSet.In j ds \/ In j (rd_get rd x).
Proof.
  intros rd x. unfold ds_add1. induction (rd_get rd x) as [|k l IH]; intros ds j; cbn [fold_left In]; [tauto |].
  rewrite IH, NatSet.add_spec. intuition.
Qed.

Lemma ds_add_spec : forall rd l ds j,
  NatSet.In j (ds_add rd l ds) <-> NatSet.In j ds \/ exists x, In x l /\ In j (rd_get rd x).
Proof.
  intros rd l. unfold ds_add. induction l as [|x l IH]; intros ds j; cbn [fold_left In].
  - split; [tauto |]. intros [H | [x [[] _]]]. exact H.
  - rewrite IH, ds_add1_spec. split.
    + intros [[H | H] | [y [Hy Hj]]]; [tauto | right; eauto | right; eauto].
    + intros [H | [y [[<- | Hy] Hj]]]; [tauto | tauto | right; eauto].
Qed.

Lemma ds_of_spec : forall rd D j,
  NatSet.In j (ds_of rd D) <-> exists x, RSet.In (VStr x) D /\ In j (rd_get rd x).
Proof.
  intros rd D j. unfold ds_of. rewrite RSet.fold_spec.
  assert (G : forall l ds, NatSet.In j (fold_left (fun a e => match e with VStr x => ds_add1 rd x a | _ => a end) l ds) <->
                           NatSet.In j ds \/ exists x, In (VStr x) l /\ In j (rd_get rd x)).
  { induction l as [|v l IH]; intros ds; cbn [fold_left In].
    - split; [tauto |]. intros [H | [x [[] _]]]. exact H.
    - rewrite IH. destruct v; try (split; [intros [H | [x [Hx Hj]]]; [tauto | right; eauto] |
                                          intros [H | [x [[C | Hx] Hj]]]; [tauto | discriminate | right; eauto]]).
      rewrite ds_add1_spec. split.
      + intros [[H | H] | [x [Hx Hj]]]; [tauto | right; exists s; auto | right; eauto].
      + intros [H | [x [[C | Hx] Hj]]]; [tauto | injection C as ->; tauto | right; eauto]. }
  rewrite G. split.
  - intros [H | [x [Hx Hj]]]; [apply NatSet.empty_spec in H; contradiction |].
    exists x. split; [| exact Hj]. apply RSet.elements_spec1. apply SetoidList.In_InA; [exact eq_equivalence | exact Hx].
  - intros [x [Hx Hj]]. right. exists x. split; [| exact Hj].
    apply RSet.elements_spec1 in Hx. apply SetoidList.InA_alt in Hx as [y [-> Hy]]. exact Hy.
Qed.

Lemma run_strata_ivm_r_eq : forall fuel rd sps i DS D P m c,
  (forall k e x, nth_error sps k = Some e -> (In (i + k) (rd_get rd x) <-> In x (sp_reads (fst e)))) ->
  (forall k e, nth_error sps k = Some e ->
     (NatSet.In (i + k) DS <-> exists x, RSet.In (VStr x) D /\ In x (sp_reads (fst e)))) ->
  run_strata_ivm_r fuel rd i sps DS D P m c = run_strata_ivm fuel sps D P m c.
Proof.
  intros fuel rd. induction sps as [|[sp prs] sps IH]; intros i DS D P m c Hrd Hds; [reflexivity |].
  cbn [run_strata_ivm_r run_strata_ivm].
  assert (Hm : NatSet.mem i DS = dirty_in (@Some rset D) (sp_reads sp)).
  { cbn [dirty_in]. specialize (Hds 0 (sp, prs) eq_refl). rewrite <- plus_n_O in Hds. cbn [fst] in Hds.
    destruct (NatSet.mem i DS) eqn:E; symmetry.
    - apply NatSet.mem_spec, Hds in E as [x [HD Hx]]. apply existsb_exists. exists x. split; [exact Hx |]. apply rs_mem_spec, HD.
    - apply Bool.not_true_iff_false. intros C. apply existsb_exists in C as [x [Hx HD]].
      apply rs_mem_spec in HD. assert (NatSet.In i DS) by (apply Hds; eauto). apply NatSet.mem_spec in H. congruence. }
  rewrite Hm.
  assert (Hrd' : forall k e x, nth_error sps k = Some e -> (In (S i + k) (rd_get rd x) <-> In x (sp_reads (fst e)))).
  { intros k e x Hk. replace (S i + k) with (i + S k) by lia. apply (Hrd (S k)). exact Hk. }
  destruct (dirty_in (@Some rset D) (sp_reads sp)).
  - destruct (stratum_ivm fuel sp prs P D m (cdl P m c)) as [m1|]; [| reflexivity].
    apply IH; [exact Hrd' |]. intros k e Hk.
    rewrite ds_add_spec. replace (S i + k) with (i + S k) by lia. rewrite (Hds (S k) e Hk). split.
    + intros [[x [HD Hx]] | [x [Hx Hj]]].
      * exists x. split; [| exact Hx]. apply rs_add_all_spec. left. exact HD.
      * exists x. split; [apply rs_add_all_spec; right; exact Hx |]. apply (Hrd (S k) e x Hk), Hj.
    + intros [x [HD Hx]]. apply rs_add_all_spec in HD as [HD | HD]; [left; eauto |].
      right. exists x. split; [exact HD |]. apply (Hrd (S k) e x Hk), Hx.
  - apply IH; [exact Hrd' |]. intros k e Hk. replace (S i + k) with (i + S k) by lia. apply (Hds (S k) e Hk).
Qed.

Theorem run_strata_ivm_r_top : forall fuel sps D P m c,
  run_strata_ivm_r fuel (readers_of sps) 0 sps (ds_of (readers_of sps) D) D P m c = run_strata_ivm fuel sps D P m c.
Proof.
  intros fuel sps D P m c. apply run_strata_ivm_r_eq.
  - intros k e x Hk. change (0 + k) with k. rewrite readers_of_spec. split.
    + intros [e' [He' Hx]]. rewrite Hk in He'. injection He' as <-. exact Hx.
    + intros Hx. exists e. auto.
  - intros k e Hk. change (0 + k) with k. rewrite ds_of_spec. split.
    + intros [x [HD Hj]]. apply readers_of_spec in Hj as [e' [He' Hx]]. rewrite Hk in He'. injection He' as <-. eauto.
    + intros [x [HD Hx]]. exists x. split; [exact HD |]. apply readers_of_spec. eauto.
Qed.

(** [next_step_q] over the compiled next step ([Plan.cnplan]). *)
Definition next_step_qc (q : nplan -> bool) (m : rmap) (cns : list cnplan) (acc : rmap) : rmap * db * db * list rel :=
  fold_left (fun st cn => if q (cn_np cn) then st else next_one_c m st cn) cns (acc, [], [], []).

Lemma next_step_qc_eq : forall q m nps acc, next_step_qc q m (map cnplan_of nps) acc = next_step_q q m nps acc.
Proof.
  intros q m nps acc. unfold next_step_qc, next_step_q. generalize (acc, @nil fact, @nil fact, @nil rel) as st.
  induction nps as [|np nps IH]; intros st; [reflexivity |]. cbn [map fold_left].
  replace (cn_np (cnplan_of np)) with np by reflexivity. rewrite next_one_c_eq. apply IH.
Qed.

(** ** Incremental ticks that maintain strata *)

Definition citick_go_ivm (cp : cplan) (Po : option rmap) (fuel : nat) (ps : pstate) (inputs : db)
    : option (pstate * db * db * db * rmap) :=
  let pl := cp_ip cp in
  let irs := fact_rels inputs in
  let junk := junk_of pl ps in
  let m := rm_add inputs (ps_map ps) in
  let dirty := option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps) in
  match (match Po, dirty with
         | Some P, Some D => run_strata_ivm_r fuel (cp_rd cp) 0 (cp_strata cp) (ds_of (cp_rd cp) D) D P m []
         | _, _ => run_strata_cp fuel (cp_strata cp) dirty m
         end) with
  | Some mf =>
      let m1 := rm_index (ip_nix pl) mf in
      let '(m2, ad, rm, ch) := next_step_qc (nskip Po ps mf) m1 (cp_next cp) m1 in
      Some (mk_pst (rm_clear (junk ++ irs) m2) (Some (junk ++ ch ++ irs)), norm ad,
            norm (flat_map (rfacts (ps_map ps)) junk ++ rm), norm (flat_map (rfacts mf) (ip_outs pl)), mf)
  | None => None
  end.

(** One reaction, with the previous final map when there is one; also the
    final map for the next reaction ([None] after a full tick). *)
Definition citick_ivm (cp : cplan) (Po : option rmap) (fuel : nat) (ps : pstate) (inputs : db)
    : option (pstate * db * db * db * option rmap) :=
  if itick_ok_c cp ps inputs then
    match citick_go_ivm cp Po fuel ps inputs with
    | Some (ps', a, d, o, mf) =>
        (* without a previous map, strata skipped as clean may not be models of it *)
        Some (ps', a, d, o, match Po, ps_dirty ps with None, Some _ => None | _, _ => Some mf end)
    | None => None
    end
  else
    match itick_full (cp_ip cp) fuel ps inputs with
    | Some (ps', a, d, o) => Some (ps', a, d, o, None)
    | None => None
    end.

Definition drop5 {A B C E F} (x : option (A * B * C * E * F)) : option (A * B * C * E) :=
  match x with Some (a, b, c, e, _) => Some (a, b, c, e) | None => None end.

(** What the carried previous map must satisfy. *)
Definition cinv (p : prog) (P : rmap) (ps : pstate) : Prop :=
  rm_wf (ps_map ps) /\ keyed (ps_map ps) /\
  match ps_dirty ps with
  | Some ch =>
      rm_wf P /\ keyed P /\
      (forall s, In s (strata p) -> sp_ivm (splan_of s) = true -> consistent P (splan_of s)) /\
      (forall x, In x ch -> ~ In x (flat_map heads (strata p))) /\
      (forall x, srels (strata p) x -> ~ In x ch ->
         forall f, In f (rm_get (ps_map ps) (VStr x)) <-> In f (rm_get P (VStr x))) /\
      (forall x, In x (ip_nh (iplan_of p)) -> ~ In x ch ->
         rel_delta (rm_index (ip_nix (iplan_of p)) P) (nplan_of (next_rules p) x) = ([], [])) /\
      hsorted (flat_map heads (strata p)) P /\ hsorted (flat_map heads (strata p)) (ps_map ps)
  | None => True
  end.

(** The strata's heads are sorted at the start of a tick. *)
Lemma tick_hsorted : forall p P ps inputs ch, cinv p P ps -> ps_dirty ps = Some ch ->
  hsorted (flat_map heads (strata p)) P /\ hsorted (flat_map heads (strata p)) (rm_add inputs (ps_map ps)).
Proof.
  intros p P ps inputs ch [_ [_ Hc]] Hd. rewrite Hd in Hc. destruct Hc as [_ [_ [_ [_ [_ [_ [HP Hm]]]]]]].
  split; [exact HP |]. intros x Hx. apply rm_add_sorted, Hm, Hx.
Qed.

Lemma ps_heads_sorted : forall p P ps, cinv p P ps ->
  (ps_dirty ps = None -> forall x, In x (flat_map heads (strata p)) -> rfacts (ps_map ps) x = []) ->
  hsorted (flat_map heads (strata p)) (ps_map ps).
Proof.
  intros p P ps [_ [_ Hc]] Hb x Hx. revert Hc Hb. destruct (ps_dirty ps) as [ch|]; intros Hc Hb.
  - destruct Hc as [_ [_ [_ [_ [_ [_ [_ Hm]]]]]]]. exact (Hm x Hx).
  - pose proof (Hb eq_refl x Hx) as E. unfold rfacts in E. rewrite E. constructor.
Qed.

(** The relations [nskip] skips have an empty delta. *)
Lemma skip_sound : forall p P ps chp mf x, cinv p P ps -> ps_dirty ps = Some chp -> rm_wf mf -> keyed mf ->
  In x (ip_nh (iplan_of p)) -> skip_q P chp mf (nplan_of (next_rules p) x) = true ->
  rel_delta (rm_index (ip_nix (iplan_of p)) mf) (nplan_of (next_rules p) x) = ([], []).
Proof.
  intros p P ps chp mf x [_ [_ Hc]] Hd W K Hx Hq. rewrite Hd in Hc. destruct Hc as [WP [KP [_ [_ [_ [Hn _]]]]]].
  unfold skip_q in Hq. destruct (np_mode (nplan_of (next_rules p) x)); try discriminate.
  apply andb_true_iff in Hq as [Hm Hq]. apply negb_true_iff in Hm. rewrite forallb_forall in Hq.
  apply (rel_delta_nil (next_rules p) x _ (rm_index (ip_nix (iplan_of p)) P)).
  - apply rm_wf_index, W.
  - apply keyed_index, K.
  - apply rm_wf_index, WP.
  - apply keyed_index, KP.
  - intros y Hy. rewrite !rm_get_index. apply facts_eqb_eq, Hq, Hy.
  - apply Hn; [exact Hx |]. intros C. apply (proj2 (mem_iff _ _)) in C. cbn [np_rel nplan_of] in Hm. congruence.
Qed.

Lemma next_q_eq : forall p Po ps mf,
  (match Po with Some P => cinv p P ps /\ rm_wf mf /\ keyed mf | None => True end) ->
  next_step_q (nskip Po ps mf) (rm_index (ip_nix (iplan_of p)) mf) (ip_next (iplan_of p)) (rm_index (ip_nix (iplan_of p)) mf)
  = next_step (rm_index (ip_nix (iplan_of p)) mf) (ip_next (iplan_of p)) (rm_index (ip_nix (iplan_of p)) mf).
Proof.
  intros p Po ps mf HQ. apply next_step_q_eq. intros np Hnp Hq. unfold nskip in Hq.
  destruct Po as [P|]; [| discriminate]. destruct (ps_dirty ps) as [chp|] eqn:Hd; [| discriminate].
  destruct HQ as [HP [W K]].
  change (ip_next (iplan_of p)) with (map (nplan_of (next_rules p)) (ip_nh (iplan_of p))) in Hnp.
  apply in_map_iff in Hnp as [x [<- Hx]]. exact (skip_sound p P ps chp mf x HP Hd W K Hx Hq).
Qed.

Lemma itick_ok_parts : forall p ps inputs, itick_ok (iplan_of p) ps inputs = true ->
  strata_sep (strata p) (uniq (heads (next_rules p))) = true /\
  (forall x, In x (fact_rels inputs) -> ~ In x (flat_map heads (strata p)) /\ ~ In x (uniq (heads (next_rules p)))) /\
  (ps_dirty ps = None -> forall x, In x (flat_map heads (strata p)) -> rfacts (ps_map ps) x = []).
Proof.
  intros p ps inputs H. unfold itick_ok in H. apply andb_true_iff in H as [H Hb]. apply andb_true_iff in H as [Hs Hi].
  split; [exact Hs |]. split.
  - intros x Hx. apply negb_true_iff in Hi. split; intros C;
      (assert (existsb (fun r => mem r (ip_hs (iplan_of p)) || mem r (ip_nh (iplan_of p))) (fact_rels inputs) = true)
         by (apply existsb_exists; exists x; split; [exact Hx |]; apply orb_true_iff; (left + right); apply mem_iff; exact C));
      congruence.
  - intros Hd x Hx. rewrite Hd in Hb. apply negb_true_iff in Hb.
    destruct (rfacts (ps_map ps) x) eqn:E; [reflexivity | exfalso].
    assert (existsb (fun r => nonempty (rfacts (ps_map ps) r)) (ip_hs (iplan_of p)) = true).
    { apply existsb_exists. exists x. split; [exact Hx | rewrite E; reflexivity]. }
    congruence.
Qed.

(** The run of the strata, at the start of a tick. *)
Lemma tick_inv_r : forall p P ps inputs ch, itick_ok (iplan_of p) ps inputs = true -> cinv p P ps ->
  ps_dirty ps = Some ch -> inv_r P (rs_of (fact_rels inputs ++ ch)) (rm_add inputs (ps_map ps)) (strata p).
Proof.
  intros p P ps inputs ch Hok [Wm [Km Hc]] Hd. rewrite Hd in Hc. destruct Hc as [WP [KP [Hcons [Hch [Hx _]]]]].
  destruct (itick_ok_parts p ps inputs Hok) as [_ [Hirs _]].
  split; [exact WP |]. split; [apply rm_wf_add, Wm |]. split; [exact KP |]. split; [apply keyed_add; assumption |].
  split; [exact Hcons |]. split.
  - intros x Hx0 C. apply rs_of_In, in_app_iff in C as [C | C]; [apply (proj1 (Hirs x C)), Hx0 | apply (Hch x C), Hx0].
  - intros x Hs HD f. rewrite rs_of_In, in_app_iff in HD.
    rewrite (in_rm_add inputs (ps_map ps) x f Wm). rewrite <- (Hx x Hs) by tauto.
    split; [intros [H | [Hf Hfx]]; [exact H | exfalso; apply HD; left; apply fact_rels_In; exists f; auto] | auto].
Qed.

Lemma run_keyed : forall fuel ss Dopt m mf, rm_wf m -> keyed m ->
  run_strata_cp fuel (plans_of (map splan_of ss)) Dopt m = Some mf -> rm_wf mf /\ keyed mf.
Proof.
  intros fuel ss. induction ss as [|s ss IH]; intros Dopt m mf W K Hr.
  { cbn in Hr. injection Hr as <-. split; assumption. }
  cbn [map plans_of run_strata_cp] in Hr. fold (plans_of (map splan_of ss)) in Hr.
  replace (map compile_rule (sp_rules (splan_of s))) with (map compile_rule s) in Hr by reflexivity.
  destruct (dirty_in Dopt (sp_reads (splan_of s))).
  - replace (rm_clear (sp_heads (splan_of s)) m) with (rm_clear (heads s) m) in Hr by reflexivity.
    rewrite stratum_mp_eq in Hr.
    destruct (stratum_m fuel (splan_of s) (rm_clear (heads s) m)) as [m1|] eqn:Hs; [| discriminate].
    destruct (stratum_step fuel s m m1 W K Hs) as [W1 [K1 _]]. exact (IH _ m1 mf W1 K1 Hr).
  - exact (IH _ m mf W K Hr).
Qed.

Theorem citick_ivm_eq : forall p Po fuel ps inputs, (match Po with Some P => cinv p P ps | None => True end) ->
  drop5 (citick_ivm (cplan_of p) Po fuel ps inputs) = citick (cplan_of p) fuel ps inputs.
Proof.
  intros p Po fuel ps inputs HP. unfold citick_ivm, citick. rewrite itick_ok_c_eq. cbn [cp_ip cplan_of].
  destruct (itick_ok (iplan_of p) ps inputs) eqn:Hok.
  2: { destruct (itick_full (iplan_of p) fuel ps inputs) as [[[[? ?] ?] ?]|]; reflexivity. }
  unfold citick_go_ivm, citick_go. cbn [cp_ip cp_strata cp_rd cp_next cplan_of].
  assert (Hrun : match Po, option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps) with
                 | Some P, Some D => run_strata_ivm_r fuel (readers_of (plans_of (ip_strata (iplan_of p)))) 0 (plans_of (ip_strata (iplan_of p))) (ds_of (readers_of (plans_of (ip_strata (iplan_of p)))) D) D P (rm_add inputs (ps_map ps)) []
                 | _, _ => run_strata_cp fuel (plans_of (ip_strata (iplan_of p))) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) (rm_add inputs (ps_map ps))
                 end = run_strata_cp fuel (plans_of (ip_strata (iplan_of p))) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) (rm_add inputs (ps_map ps))).
  { destruct Po as [P|]; [| reflexivity]. destruct (ps_dirty ps) as [ch|] eqn:Hd; [| reflexivity]. cbn [option_map].
    destruct (itick_ok_parts p ps inputs Hok) as [Hsep _]. rewrite run_strata_ivm_r_top.
    apply (run_strata_ivm_eq fuel (strata p) _ _ P _ Hsep);
      [exact (tick_inv_r p P ps inputs ch Hok HP Hd) | exact (proj1 (tick_hsorted p P ps inputs ch HP Hd))
      | exact (proj2 (tick_hsorted p P ps inputs ch HP Hd))]. }
  rewrite Hrun.
  destruct (run_strata_cp _ _ _ _) as [mf|] eqn:Hr; [| reflexivity].
  assert (HQ : match Po with Some P => cinv p P ps /\ rm_wf mf /\ keyed mf | None => True end).
  { destruct Po as [P|]; [| exact I]. pose proof HP as [Wm [Km _]].
    split; [exact HP |]. apply (run_keyed fuel (strata p) (option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)) (rm_add inputs (ps_map ps)) mf); [apply rm_wf_add, Wm | apply keyed_add; assumption | exact Hr]. }
  rewrite next_step_qc_eq, (next_q_eq p Po ps mf HQ).
  destruct (next_step _ _ _) as [[[m2 ad] rm] ch]. reflexivity.
Qed.

(** After a maintaining tick, its final map may serve the next one. *)
Theorem citick_ivm_next : forall p Po fuel ps inputs ps' a d o P',
  rm_wf (ps_map ps) -> keyed (ps_map ps) ->
  (match Po with Some P => cinv p P ps | None => True end) ->
  citick_ivm (cplan_of p) Po fuel ps inputs = Some (ps', a, d, o, Some P') -> cinv p P' ps'.
Proof.
  intros p Po fuel ps inputs ps' a d o P' Wm Km HP H. unfold citick_ivm in H. rewrite itick_ok_c_eq in H. cbn [cp_ip cplan_of] in H.
  destruct (itick_ok (iplan_of p) ps inputs) eqn:Hok.
  2: { destruct (itick_full _ _ _ _) as [[[[? ?] ?] ?]|]; discriminate. }
  destruct (citick_go_ivm (cplan_of p) Po fuel ps inputs) as [[[[[ps1 a1] d1] o1] mf]|] eqn:Hg; [| discriminate].
  assert (HPo : Po = None -> ps_dirty ps = None).
  { intros E. subst Po. destruct (ps_dirty ps); [discriminate | reflexivity]. }
  assert (Hmf : mf = P') by (destruct Po, (ps_dirty ps); injection H; auto; discriminate).
  injection H as <- _ _ _ _. subst P'.
  destruct (itick_ok_parts p ps inputs Hok) as [Hsep [Hirs Hbase]].
  set (m := rm_add inputs (ps_map ps)) in *.
  assert (W0 : rm_wf m) by (apply rm_wf_add, Wm).
  assert (K0 : keyed m) by (apply keyed_add; assumption).
  set (dirty := option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)).
  assert (Hrun_eq : match Po, dirty with
                    | Some P, Some D => run_strata_ivm_r fuel (readers_of (plans_of (map splan_of (strata p)))) 0 (plans_of (map splan_of (strata p))) (ds_of (readers_of (plans_of (map splan_of (strata p)))) D) D P m []
                    | _, _ => run_strata_cp fuel (plans_of (map splan_of (strata p))) dirty m
                    end = run_strata_cp fuel (plans_of (map splan_of (strata p))) dirty m).
  { destruct Po as [P|]; [| reflexivity]. unfold dirty. destruct (ps_dirty ps) as [ch|] eqn:Hd; [| reflexivity]. cbn [option_map]. rewrite run_strata_ivm_r_top.
    apply (run_strata_ivm_eq fuel (strata p) _ _ P _ Hsep);
      [exact (tick_inv_r p P ps inputs ch Hok HP Hd) | exact (proj1 (tick_hsorted p P ps inputs ch HP Hd))
      | exact (proj2 (tick_hsorted p P ps inputs ch HP Hd))]. }
  unfold citick_go_ivm in Hg. cbn [cp_ip cp_strata cp_rd cp_next cplan_of] in Hg.
  change (ip_strata (iplan_of p)) with (map splan_of (strata p)) in Hg. fold m dirty in Hg. rewrite Hrun_eq in Hg.
  destruct (run_strata_cp fuel (plans_of (map splan_of (strata p))) dirty m) as [mf'|] eqn:Hr; [| discriminate].
  assert (HQ : match Po with Some P => cinv p P ps /\ rm_wf mf' /\ keyed mf' | None => True end).
  { destruct Po as [P|]; [| exact I]. split; [exact HP |]. exact (run_keyed fuel (strata p) dirty m mf' W0 K0 Hr). }
  rewrite next_step_qc_eq in Hg. rewrite (next_q_eq p Po ps mf' HQ) in Hg.
  set (nh := uniq (heads (next_rules p))) in *.
  change (ip_next (iplan_of p)) with (map (nplan_of (next_rules p)) nh) in Hg.
  destruct (next_step (rm_index (ip_nix (iplan_of p)) mf') (map (nplan_of (next_rules p)) nh) (rm_index (ip_nix (iplan_of p)) mf'))
    as [[[m2 ad] rm] ch] eqn:Hn.
  injection Hg as <- _ _ _ <-.
  destruct (run_cons fuel (strata p) nh dirty (match Po with Some P => P | None => mf' end) m mf' Hsep W0 K0) as [Wf [Kf [Ff Cf]]].
  { intros D HD. destruct Po as [P|].
    - unfold dirty in HD. destruct (ps_dirty ps) as [ch0|] eqn:Hd; [| discriminate]. cbn in HD. injection HD as <-.
      exact (tick_inv_r p P ps inputs ch0 Hok HP Hd).
    - unfold dirty in HD. rewrite (HPo eq_refl) in HD. discriminate. }
  { exact Hr. }
  set (m1 := rm_index (ip_nix (iplan_of p)) mf') in *.
  assert (K1 : keyed m1) by (apply keyed_index, Kf).
  assert (W1 : rm_wf m1) by (apply rm_wf_index, Wf).
  destruct (next_fold_props (next_rules p) m1 nh m1 [] [] [] m2 ad rm ch K1 Hn) as [_ [Cn [Fn [Wn Kn]]]].
  assert (HSps : hsorted (flat_map heads (strata p)) (ps_map ps)).
  { destruct Po as [P|]; [exact (ps_heads_sorted p P ps HP Hbase) |].
    intros x Hx. pose proof (Hbase (HPo eq_refl) x Hx) as E. unfold rfacts in E. rewrite E. constructor. }
  assert (HSf : hsorted (flat_map heads (strata p)) mf').
  { intros x Hx. apply (run_sorted fuel (strata p) dirty m mf' x Hr). apply rm_add_sorted, HSps, Hx. }
  unfold cinv. cbn [ps_map ps_dirty].
  split; [apply rm_wf_clear, Wn, W1 |]. split; [apply keyed_clear, Kn, K1 |].
  split; [exact Wf |]. split; [exact Kf |]. split; [exact Cf |]. split; [| split; [| split; [| split]]].
  - intros x Hx Hh. apply in_app_iff in Hx as [Hx | Hx].
    + unfold junk_of in Hx. destruct (ps_dirty ps) eqn:Hd; [destruct Hx |].
      apply filter_In in Hx as [_ Hx]. apply andb_true_iff in Hx as [_ Hx].
      rewrite (Hbase eq_refl x Hh) in Hx. discriminate.
    + apply in_app_iff in Hx as [Hx | Hx].
      * destruct (Cn x Hx) as [[] | Hx']. apply (strata_sep_nh _ _ _ Hsep Hh), Hx'.
      * apply (proj1 (Hirs x Hx)), Hh.
  - intros x Hs Hx f. rewrite rm_get_clear.
    destruct (mem x (junk_of (iplan_of p) ps ++ fact_rels inputs)) eqn:E.
    + exfalso. apply mem_iff, in_app_iff in E. apply Hx, in_app_iff. destruct E as [E | E]; [left | right; apply in_app_iff; right]; exact E.
    + rewrite Fn by (intros C; apply Hx, in_app_iff; right; apply in_app_iff; left; exact C).
      unfold m1. rewrite rm_get_index. reflexivity.
  - intros x Hx Hc. apply (next_ch_nil (next_rules p) m1 nh m1 [] [] [] m2 ad rm ch K1 Hn x Hx).
    intros C. apply Hc, in_app_iff. right. apply in_app_iff. left. exact C.
  - exact HSf.
  - intros x Hx. apply clear_sorted. right.
    rewrite Fn by (intros C; destruct (Cn x C) as [[] | C']; apply (strata_sep_nh _ _ _ Hsep Hx), C').
    unfold m1. rewrite rm_get_index. apply HSf, Hx.
Qed.


Lemma keyed_build_rmap : forall d, keyed (build_rmap d).
Proof. intros d r f H. apply (proj2 (build_rmap_ok d)) in H. apply H. Qed.

Theorem citick_ivm_keyed : forall p Po fuel ps inputs ps' a d o P',
  rm_wf (ps_map ps) -> keyed (ps_map ps) ->
  (match Po with Some P => cinv p P ps | None => True end) ->
  citick_ivm (cplan_of p) Po fuel ps inputs = Some (ps', a, d, o, P') -> keyed (ps_map ps').
Proof.
  intros p Po fuel ps inputs ps' a d o P' Wm Km HP H. unfold citick_ivm in H. rewrite itick_ok_c_eq in H. cbn [cp_ip cplan_of] in H.
  destruct (itick_ok (iplan_of p) ps inputs) eqn:Hok.
  2: { unfold itick_full in H. destruct (tick _ _ _ _) as [[s' outs]|]; [| discriminate].
       injection H as <- _ _ _ _. apply keyed_build_rmap. }
  destruct (citick_go_ivm (cplan_of p) Po fuel ps inputs) as [[[[[ps1 a1] d1] o1] mf]|] eqn:Hg; [| discriminate].
  injection H as <- _ _ _ _.
  destruct (itick_ok_parts p ps inputs Hok) as [Hsep _].
  set (m := rm_add inputs (ps_map ps)) in *.
  assert (W0 : rm_wf m) by (apply rm_wf_add, Wm).
  assert (K0 : keyed m) by (apply keyed_add; assumption).
  set (dirty := option_map (fun ch => rs_of (fact_rels inputs ++ ch)) (ps_dirty ps)).
  assert (Hrun_eq : match Po, dirty with
                    | Some P, Some D => run_strata_ivm_r fuel (readers_of (plans_of (map splan_of (strata p)))) 0 (plans_of (map splan_of (strata p))) (ds_of (readers_of (plans_of (map splan_of (strata p)))) D) D P m []
                    | _, _ => run_strata_cp fuel (plans_of (map splan_of (strata p))) dirty m
                    end = run_strata_cp fuel (plans_of (map splan_of (strata p))) dirty m).
  { destruct Po as [P|]; [| reflexivity]. unfold dirty. destruct (ps_dirty ps) as [ch|] eqn:Hd; [| reflexivity]. cbn [option_map]. rewrite run_strata_ivm_r_top.
    apply (run_strata_ivm_eq fuel (strata p) _ _ P _ Hsep);
      [exact (tick_inv_r p P ps inputs ch Hok HP Hd) | exact (proj1 (tick_hsorted p P ps inputs ch HP Hd))
      | exact (proj2 (tick_hsorted p P ps inputs ch HP Hd))]. }
  unfold citick_go_ivm in Hg. cbn [cp_ip cp_strata cp_rd cp_next cplan_of] in Hg.
  change (ip_strata (iplan_of p)) with (map splan_of (strata p)) in Hg. fold m dirty in Hg. rewrite Hrun_eq in Hg.
  destruct (run_strata_cp fuel (plans_of (map splan_of (strata p))) dirty m) as [mf'|] eqn:Hr; [| discriminate].
  destruct (run_keyed fuel (strata p) dirty m mf' W0 K0 Hr) as [Wf Kf].
  assert (HQ : match Po with Some P => cinv p P ps /\ rm_wf mf' /\ keyed mf' | None => True end).
  { destruct Po as [P|]; [| exact I]. split; [exact HP |]. split; assumption. }
  rewrite next_step_qc_eq in Hg. rewrite (next_q_eq p Po ps mf' HQ) in Hg.
  set (nh := uniq (heads (next_rules p))) in *.
  change (ip_next (iplan_of p)) with (map (nplan_of (next_rules p)) nh) in Hg.
  destruct (next_step (rm_index (ip_nix (iplan_of p)) mf') (map (nplan_of (next_rules p)) nh) (rm_index (ip_nix (iplan_of p)) mf'))
    as [[[m2 ad] rm] ch] eqn:Hn.
  injection Hg as <- _ _ _ _.
  assert (K1 : keyed (rm_index (ip_nix (iplan_of p)) mf')) by (apply keyed_index, Kf).
  destruct (next_fold_props (next_rules p) _ nh _ [] [] [] m2 ad rm ch K1 Hn) as [_ [_ [_ [_ Kn]]]].
  cbn [ps_map]. apply keyed_clear, Kn, K1.
Qed.
