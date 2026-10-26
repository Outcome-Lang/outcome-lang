(** * Counts: how many facts a tick can derive.

    Termination.v shows that every fact a stratum derives lies in a finite
    [universe]. Here the universe's value-creating part is replaced by any
    list [G] that covers what the value-creating rules derive from the base
    ([universe_with]); with [G] built from [eval_body]'s solutions its length
    can be counted, so the number of facts a stratum derives is bounded by
    the base's size ([saturate_ref_count]). *)

From Stdlib Require Import String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination.
Import ListNotations.

(** ** Solutions of a body *)

Fixpoint npos (ls : list literal) : nat :=
  match ls with
  | [] => 0
  | LPos _ _ :: ls' => S (npos ls')
  | _ :: ls' => npos ls'
  end.

Lemma flat_map_length_le : forall A B (g : A -> list B) l k,
  (forall a, In a l -> length (g a) <= k) -> length (flat_map g l) <= length l * k.
Proof.
  induction l as [|a l IH]; intros k H; simpl; [lia |].
  rewrite length_app. pose proof (H a (or_introl eq_refl)).
  pose proof (IH k (fun b Hb => H b (or_intror Hb))). lia.
Qed.

Lemma eval_body_length : forall ls d E, length (eval_body d ls E) <= length d ^ npos ls.
Proof.
  induction ls as [|l ls IH]; intros d E; [simpl; lia |].
  destruct l as [r ps | r ps | x e | e]; cbn [eval_body npos].
  - apply (flat_map_length_le _ _ _ _ (length d ^ npos ls)). intros f _.
    destruct (String.eqb (fst f) r); [| simpl; lia].
    destruct (match_pats E ps (snd f)); [apply IH | simpl; lia].
  - destruct (existsb _ d); [simpl; lia | apply IH].
  - destruct (eval E e); [apply IH | simpl; lia].
  - destruct (eval E e) as [[]|]; try (simpl; lia). destruct b; [apply IH | simpl; lia].
Qed.

(** ** A countable universe *)

Definition universe_with (G : db) (rs : list rule) (B : db) : db :=
  B ++ G ++
  flat_map (fun r => map (fun vs => (head r, vs))
                         (tuples (length (head_args r)) (vals B ++ vals G ++ consts rs)))
           (filter (fun r => negb (generative r)) rs).

(** [G] covers what the value-creating rules derive from [B]. *)
Definition covers (G : db) (rs : list rule) (B : db) : Prop :=
  forall r, In r rs -> generative r = true -> incl (apply_rule B r) G.

Lemma universe_with_vals : forall G rs B f v,
  In f (universe_with G rs B) -> In v (snd f) -> In v (vals B ++ vals G ++ consts rs).
Proof.
  unfold universe_with. intros G rs B f v Hf Hv.
  apply in_app_or in Hf as [Hf | Hf]; [apply in_or_app; left; eapply in_vals; eauto |].
  apply in_app_or in Hf as [Hf | Hf].
  - apply in_or_app. right. apply in_or_app. left. eapply in_vals; eauto.
  - apply in_flat_map in Hf as [r [_ Hf]].
    apply in_map_iff in Hf as [vs [<- Hvs]].
    eapply tuples_sound; eauto.
Qed.

Lemma step_in_universe_with : forall D rs B G d r f,
  rules_ok D rs -> gen_isolated rs -> covers G rs B ->
  sub (in_db B) (in_db d) -> framed rs (in_db B) (in_db d) ->
  incl d (universe_with G rs B) ->
  In r rs -> In f (apply_rule d r) -> In f (universe_with G rs B).
Proof.
  intros D rs B G d r f Hok Hiso HG HBd HFd Hinc Hr Hf.
  unfold universe_with. apply in_or_app. right. apply in_or_app.
  destruct (generative r) eqn:Hg.
  - (* value-creating rule: same result as on the base *)
    left. apply (HG r Hr Hg).
    apply (apply_rule_iff D r d f (Hok r Hr)) in Hf.
    apply (apply_rule_iff D r B f (Hok r Hr)).
    eapply consequence_transfer; [| | | exact Hf].
    + intros x ps vs Hx Hd. destruct (HFd _ Hd) as [H | H]; auto.
      exfalso. eapply Hiso; eauto.
    + intros x ps vs _ HB. apply HBd. auto.
    + intros _ x ps vs Hx. split; [| apply HBd].
      intros Hd. destruct (HFd _ Hd) as [H | H]; auto.
      exfalso. eapply Hiso; eauto.
  - (* copying rule: every value is already in the universe *)
    right. pose proof Hg as Hg'. unfold generative in Hg'.
    apply orb_false_iff in Hg' as [Hg' Hagg].
    apply orb_false_iff in Hg' as [Hcopy Hnb].
    apply negb_false_iff in Hcopy.
    unfold apply_rule in Hf. destruct (ragg r); try discriminate.
    unfold apply_plain in Hf. apply in_flat_map in Hf as [E [HE Hf]]. apply sols_iff in HE.
    destruct (eval_exprs E (head_args r)) as [vs|] eqn:Hvs; [|contradiction].
    destruct Hf as [<- | []].
    destruct (eval_exprs_copy _ _ _ Hcopy Hvs) as [Hlen Hin].
    apply in_flat_map. exists r. split; [apply filter_In; rewrite Hg; auto |].
    apply in_map. apply tuples_complete; auto.
    intros v Hv. destruct (Hin v Hv) as [[x Hx] | Hc].
    + pose proof (eval_body_vals (body r) d [] E Hnb ltac:(intros y w Hy; discriminate) HE x v Hx) as Hvd.
      apply in_flat_map in Hvd as [g [Hgd Hvg]].
      eapply universe_with_vals; [apply Hinc; exact Hgd | exact Hvg].
    + apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. eauto.
Qed.

Lemma saturate_ref_in : forall D rs B G n d M,
  rules_ok D rs -> gen_isolated rs -> covers G rs B -> StronglySorted flt d ->
  sub (in_db B) (in_db d) -> framed rs (in_db B) (in_db d) ->
  incl d (universe_with G rs B) ->
  saturate_ref n rs d = Some M -> incl M (universe_with G rs B).
Proof.
  intros D rs B G n. induction n as [|n IH]; intros d M Hok Hiso HG Hsd HBd HFd Hinc Hs;
    simpl in Hs; [discriminate |].
  pose proof (step_framed rs B d HFd) as HFd'.
  destruct (apply_all_spec d rs d) as [Hall [_ [Hsort [_ Hgrow]]]].
  destruct (apply_all d rs d) as [d' ch]. simpl in *.
  assert (Hinc' : incl d' (universe_with G rs B)).
  { intros f Hf. apply Hall in Hf as [Hf | Hf]; auto.
    apply in_flat_map in Hf as [r [Hr Hf]]. eapply step_in_universe_with; eauto. }
  destruct (negb (reads_own rs)); [inversion Hs; subst; exact Hinc' |].
  destruct ch; [| inversion Hs; subst; exact Hinc].
  eapply IH; [exact Hok | exact Hiso | exact HG | auto | | exact HFd' | exact Hinc' | exact Hs].
  intros f Hf. apply Hall. left. apply HBd. exact Hf.
Qed.

(** A stratum's result has at most as many facts as the universe has. *)
Corollary saturate_ref_count : forall D rs B G n M,
  rules_ok D rs -> gen_isolated rs -> covers G rs B -> StronglySorted flt B ->
  saturate_ref n rs B = Some M ->
  incl M (universe_with G rs B) /\ length M <= length (universe_with G rs B).
Proof.
  intros D rs B G n M Hok Hiso HG HsB Hs.
  assert (Hin : incl M (universe_with G rs B)).
  { eapply saturate_ref_in; eauto.
    - intros f H. exact H.
    - intros f H. auto.
    - intros f Hf. unfold universe_with. apply in_or_app. auto. }
  split; [exact Hin |].
  apply NoDup_incl_length; [| exact Hin].
  apply sorted_nodup. eapply saturate_ref_sorted; eauto.
Qed.

(** ** What value-creating rules derive, counted from [eval_body] *)

Definition gplain (B : db) (r : rule) : db :=
  flat_map (fun E => match eval_exprs E (head_args r) with Some vs => [(head r, vs)] | None => [] end)
           (eval_body B (body r) []).

Definition gkeys (B : db) (r : rule) (e : expr) : list (list value) :=
  flat_map (fun E => match eval_exprs E (head_args r), eval E e with Some k, Some _ => [k] | _, _ => [] end)
           (eval_body B (body r) []).

Definition gagg (B : db) (r : rule) (e : expr) : db :=
  map (fun k => (head r, k ++ [list_to_value (group (agg_pairs B r e) k)])) (gkeys B r e).

Definition gcover (B : db) (r : rule) : db :=
  match ragg r with None => gplain B r | Some e => gagg B r e end.

Definition gens (rs : list rule) (B : db) : db := flat_map (gcover B) (filter generative rs).

Lemma gcover_incl : forall B r, incl (apply_rule B r) (gcover B r).
Proof.
  intros B r f Hf. unfold apply_rule, gcover in *. destruct (ragg r) as [e|].
  - apply in_apply_agg in Hf as [k [Hk ->]]. unfold gagg. apply in_map_iff. exists k. split; [reflexivity |].
    apply in_map_iff in Hk as [[k' v] [Ek Hkv]]. simpl in Ek. subst k'.
    unfold agg_pairs in Hkv. apply in_flat_map in Hkv as [E [HE Hkv]].
    unfold gkeys. apply in_flat_map. exists E. split; [apply sols_iff; exact HE |].
    destruct (eval_exprs E (head_args r)), (eval E e); try contradiction.
    destruct Hkv as [Hkv | []]. inversion Hkv; subst. left. reflexivity.
  - unfold apply_plain in Hf. apply in_flat_map in Hf as [E [HE Hf]].
    unfold gplain. apply in_flat_map. exists E. split; [apply sols_iff; exact HE | exact Hf].
Qed.

Lemma gens_covers : forall rs B, covers (gens rs B) rs B.
Proof.
  intros rs B r Hr Hg f Hf. unfold gens. apply in_flat_map. exists r.
  split; [apply filter_In; auto | apply gcover_incl; exact Hf].
Qed.

Lemma gcover_length : forall B r, length (gcover B r) <= length B ^ npos (body r).
Proof.
  intros B r. pose proof (eval_body_length (body r) B []) as L.
  unfold gcover. destruct (ragg r) as [e|].
  - unfold gagg, gkeys. rewrite length_map. eapply Nat.le_trans; [| exact L].
    rewrite <- (Nat.mul_1_r (length (eval_body B (body r) []))).
    apply flat_map_length_le. intros E _.
    destruct (eval_exprs E (head_args r)), (eval E e); simpl; lia.
  - unfold gplain. eapply Nat.le_trans; [| exact L].
    rewrite <- (Nat.mul_1_r (length (eval_body B (body r) []))).
    apply flat_map_length_le. intros E _.
    destruct (eval_exprs E (head_args r)); simpl; lia.
Qed.

(** ** Counting the universe *)

Definition gcount (rs : list rule) (nB : nat) : nat :=
  list_sum (map (fun r => nB ^ npos (body r)) (filter generative rs)).

Lemma list_sum_map_le : forall A (f g : A -> nat) l, (forall a, In a l -> f a <= g a) ->
  list_sum (map f l) <= list_sum (map g l).
Proof.
  induction l as [|a l IH]; intros H; simpl; [lia |].
  pose proof (H a (or_introl eq_refl)). pose proof (IH (fun b Hb => H b (or_intror Hb))). lia.
Qed.

Lemma length_flat_map : forall A B (g : A -> list B) l,
  length (flat_map g l) = list_sum (map (fun a => length (g a)) l).
Proof. induction l as [|a l IH]; simpl; [reflexivity |]. rewrite length_app, IH. reflexivity. Qed.

Lemma gens_length : forall rs B, length (gens rs B) <= gcount rs (length B).
Proof.
  intros rs B. unfold gens, gcount. rewrite length_flat_map.
  apply list_sum_map_le. intros r _. apply gcover_length.
Qed.

(** The widest fact of a database. *)
Definition amax (d : db) : nat := fold_right (fun f m => Nat.max (length (snd f)) m) 0 d.

Lemma amax_in : forall d f, In f d -> length (snd f) <= amax d.
Proof.
  induction d as [|g d IH]; simpl; intros f H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH f H). lia.
Qed.

Lemma amax_le : forall d k, (forall f, In f d -> length (snd f) <= k) -> amax d <= k.
Proof.
  induction d as [|g d IH]; simpl; intros k H; [lia |].
  pose proof (H g (or_introl eq_refl)). pose proof (IH k (fun f Hf => H f (or_intror Hf))). lia.
Qed.

Lemma vals_length_le : forall d k, (forall f, In f d -> length (snd f) <= k) -> length (vals d) <= k * length d.
Proof.
  induction d as [|f d IH]; intros k H; unfold vals in *; simpl; [lia |].
  rewrite length_app. pose proof (H f (or_introl eq_refl)).
  pose proof (IH k (fun g Hg => H g (or_intror Hg))). nia.
Qed.

Lemma vals_length : forall d, length (vals d) <= amax d * length d.
Proof. intro d. apply vals_length_le. apply amax_in. Qed.

(** The widest head of a stratum's rules (an aggregate adds its list). *)
Definition harity (r : rule) : nat := length (head_args r) + match ragg r with Some _ => 1 | None => 0 end.
Definition hmax (rs : list rule) : nat := fold_right (fun r m => Nat.max (harity r) m) 0 rs.

Lemma hmax_in : forall rs r, In r rs -> harity r <= hmax rs.
Proof.
  induction rs as [|a rs IH]; simpl; intros r H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH r H). lia.
Qed.

Lemma eval_exprs_length : forall E es vs, eval_exprs E es = Some vs -> length vs = length es.
Proof.
  induction es as [|e es IH]; simpl; intros vs H; [inversion H; reflexivity |].
  destruct (eval E e), (eval_exprs E es) eqn:Hes; try discriminate. inversion H; subst. simpl. f_equal. auto.
Qed.

Lemma gens_amax : forall rs B, amax (gens rs B) <= hmax rs.
Proof.
  intros rs B. apply amax_le. intros f Hf. unfold gens in Hf.
  apply in_flat_map in Hf as [r [Hr Hf]]. apply filter_In in Hr as [Hr _].
  pose proof (hmax_in rs r Hr) as Hh. unfold harity in Hh. unfold gcover in Hf.
  destruct (ragg r) as [e|].
  - unfold gagg in Hf. apply in_map_iff in Hf as [k [<- Hk]]. simpl.
    unfold gkeys in Hk. apply in_flat_map in Hk as [E [_ Hk]].
    destruct (eval_exprs E (head_args r)) eqn:He, (eval E e); try contradiction.
    destruct Hk as [<- | []]. apply eval_exprs_length in He. rewrite length_app. simpl. lia.
  - unfold gplain in Hf. apply in_flat_map in Hf as [E [_ Hf]].
    destruct (eval_exprs E (head_args r)) eqn:He; [| contradiction].
    destruct Hf as [<- | []]. apply eval_exprs_length in He. simpl. lia.
Qed.

Lemma tuples_length : forall n V, length (tuples n V) = length V ^ n.
Proof.
  induction n as [|n IH]; intros V; simpl; [reflexivity |].
  rewrite length_flat_map.
  rewrite (map_ext _ (fun _ => length V ^ n)) by (intro; rewrite length_map; apply IH).
  assert (C : forall A (l : list A) c, list_sum (map (fun _ => c) l) = length l * c).
  { induction l as [|a l IHl]; intros c; simpl; [reflexivity |]. rewrite IHl. lia. }
  rewrite C. reflexivity.
Qed.

Lemma tuples_len : forall n V vs, In vs (tuples n V) -> length vs = n.
Proof.
  induction n as [|n IH]; simpl; intros V vs H.
  - destruct H as [<- | []]. reflexivity.
  - apply in_flat_map in H as [v [_ H]]. apply in_map_iff in H as [ws [<- Hws]]. simpl. f_equal. eauto.
Qed.

(** How many facts a stratum can have, from its base's size and width. *)
Definition ucount (rs : list rule) (nB aB : nat) : nat :=
  nB + gcount rs nB +
  list_sum (map (fun r => (aB * nB + hmax rs * gcount rs nB + length (consts rs)) ^ length (head_args r))
                (filter (fun r => negb (generative r)) rs)).

Lemma universe_with_length : forall rs B,
  length (universe_with (gens rs B) rs B) <= ucount rs (length B) (amax B).
Proof.
  intros rs B. unfold universe_with, ucount. rewrite !length_app. rewrite length_flat_map.
  pose proof (gens_length rs B) as HG.
  assert (HV : length (vals B ++ vals (gens rs B) ++ consts rs) <=
               amax B * length B + hmax rs * gcount rs (length B) + length (consts rs)).
  { rewrite !length_app. pose proof (vals_length B). pose proof (vals_length (gens rs B)).
    pose proof (gens_amax rs B). nia. }
  rewrite <- Nat.add_assoc. apply Nat.add_le_mono_l. apply Nat.add_le_mono; [exact HG |].
  apply list_sum_map_le. intros r _. rewrite length_map, tuples_length.
  apply Nat.pow_le_mono_l. exact HV.
Qed.

(** A stratum derives at most [ucount] facts, none wider than its base's
    widest or its widest head. *)
Theorem stratum_count : forall D rs B n M,
  rules_ok D rs -> gen_isolated rs -> StronglySorted flt B ->
  saturate_ref n rs B = Some M ->
  length M <= ucount rs (length B) (amax B) /\ amax M <= Nat.max (amax B) (hmax rs).
Proof.
  intros D rs B n M Hok Hiso HsB Hs.
  destruct (saturate_ref_count D rs B (gens rs B) n M Hok Hiso (gens_covers rs B) HsB Hs) as [Hin Hlen].
  split; [pose proof (universe_with_length rs B); lia |].
  apply amax_le. intros f Hf. specialize (Hin f Hf). unfold universe_with in Hin.
  apply in_app_or in Hin as [Hin | Hin]; [pose proof (amax_in B f Hin); lia |].
  apply in_app_or in Hin as [Hin | Hin]; [pose proof (amax_in _ f Hin); pose proof (gens_amax rs B); lia |].
  apply in_flat_map in Hin as [r [Hr Hin]]. apply filter_In in Hr as [Hr _].
  apply in_map_iff in Hin as [vs [<- Hvs]]. simpl.
  pose proof (hmax_in rs r Hr) as Hh. unfold harity in Hh.
  rewrite (tuples_len _ _ _ Hvs). lia.
Qed.

(** ** Over all strata, and a whole tick *)

Fixpoint scount (ss : list (list rule)) (n a : nat) : nat :=
  match ss with
  | [] => n
  | s :: ss' => scount ss' (ucount s n a) (Nat.max a (hmax s))
  end.

Fixpoint swidth (ss : list (list rule)) (a : nat) : nat :=
  match ss with
  | [] => a
  | s :: ss' => swidth ss' (Nat.max a (hmax s))
  end.

Lemma ucount_mono : forall rs n n' a a', n <= n' -> a <= a' -> ucount rs n a <= ucount rs n' a'.
Proof.
  intros rs n n' a a' Hn Ha. unfold ucount, gcount.
  assert (G : list_sum (map (fun r => n ^ npos (body r)) (filter generative rs)) <=
              list_sum (map (fun r => n' ^ npos (body r)) (filter generative rs))).
  { apply list_sum_map_le. intros r _. apply Nat.pow_le_mono_l. exact Hn. }
  apply Nat.add_le_mono; [lia |].
  apply list_sum_map_le. intros r _. apply Nat.pow_le_mono_l. nia.
Qed.

Lemma scount_mono : forall ss n n' a a', n <= n' -> a <= a' -> scount ss n a <= scount ss n' a'.
Proof.
  induction ss as [|s ss IH]; simpl; intros n n' a a' Hn Ha; [exact Hn |].
  apply IH; [apply ucount_mono; auto | lia].
Qed.

Theorem run_strata_count : forall D ss B n M,
  strata_term_ok D ss -> StronglySorted flt B -> run_strata n ss B = Some M ->
  length M <= scount ss (length B) (amax B) /\ amax M <= swidth ss (amax B).
Proof.
  intros D ss. induction ss as [|s ss IH]; intros B n M Hok HsB Hr; simpl in Hr.
  - inversion Hr; subst. simpl. lia.
  - inversion Hok as [|s' ss' [Hrs [Hfz Hiso]] Hok']; subst.
    destruct (saturate n s B) as [M1|] eqn:Hs; [| discriminate].
    rewrite saturate_eq in Hs.
    destruct (stratum_count D s B n M1 Hrs Hiso HsB Hs) as [C1 A1].
    assert (Hs1 : StronglySorted flt M1) by (eapply saturate_ref_sorted; eauto).
    destruct (IH M1 n M Hok' Hs1 Hr) as [C2 A2]. simpl.
    split.
    + eapply Nat.le_trans; [exact C2 |]. apply scount_mono; [exact C1 | exact A1].
    + eapply Nat.le_trans; [exact A2 |].
      clear -A1. revert A1. generalize (amax M1) (Nat.max (amax B) (hmax s)).
      induction ss as [|t ss IHs]; simpl; intros x y H; [exact H | apply IHs; lia].
Qed.

(** The next state: one application of the [next] rules. *)
Definition ncount (rs : list rule) (n : nat) : nat := list_sum (map (fun r => n ^ npos (body r)) rs).

Lemma apply_all_count : forall d rs,
  length (fst (apply_all d rs [])) <= ncount rs (length d).
Proof.
  intros d rs. destruct (apply_all_spec d rs []) as [Hall [_ [Hsort _]]].
  set (C := flat_map (gcover d) rs).
  assert (Hin : incl (fst (apply_all d rs [])) C).
  { intros f Hf. apply Hall in Hf as [[] | Hf]. apply in_flat_map in Hf as [r [Hr Hf]].
    apply in_flat_map. exists r. split; [exact Hr | apply gcover_incl; exact Hf]. }
  eapply Nat.le_trans; [apply NoDup_incl_length; [apply sorted_nodup; apply Hsort; constructor | exact Hin] |].
  unfold C, ncount. rewrite length_flat_map. apply list_sum_map_le. intros r _. apply gcover_length.
Qed.

Lemma add_facts_count : forall inp st, StronglySorted flt st ->
  length (add_facts inp st) <= length inp + length st /\
  amax (add_facts inp st) <= Nat.max (amax inp) (amax st).
Proof.
  intros inp st Hst. split.
  - rewrite <- length_app. apply NoDup_incl_length.
    + apply sorted_nodup. apply add_facts_sorted. exact Hst.
    + intros f Hf. apply in_add_facts in Hf. apply in_or_app. tauto.
  - apply amax_le. intros f Hf. apply in_add_facts in Hf as [Hf | Hf].
    + pose proof (amax_in inp f Hf). lia.
    + pose proof (amax_in st f Hf). lia.
Qed.

(** A tick of a checked program on inputs and a state of [N] facts in all,
    none wider than [A], derives at most [scount] facts, and its next state
    and outputs have at most [ncount] and [scount] facts. *)
Theorem tick_count : forall fuel p st inp st' out N A,
  wf_prog p = true -> StronglySorted flt st ->
  length inp + length st <= N -> amax inp <= A -> amax st <= A ->
  tick fuel p st inp = Some (st', out) ->
  exists M, length M <= scount (strata p) N A /\ amax M <= swidth (strata p) A /\
    length st' <= ncount (next_rules p) (scount (strata p) N A) /\
    length out <= scount (strata p) N A.
Proof.
  intros fuel p st inp st' out N A Hwf Hst HN HA1 HA2 Ht.
  rewrite tick_eq in Ht.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [M|] eqn:Hr; [| discriminate].
  inversion Ht; subst st' out; clear Ht.
  destruct (add_facts_count inp st Hst) as [C0 A0].
  destruct (run_strata_count _ _ _ _ _ (wf_strata_term_ok p Hwf) (add_facts_sorted inp st Hst) Hr) as [C1 A1].
  assert (CM : length M <= scount (strata p) N A).
  { eapply Nat.le_trans; [exact C1 |]. apply scount_mono; lia. }
  assert (AM : amax M <= swidth (strata p) A).
  { eapply Nat.le_trans; [exact A1 |]. clear -A0 HA1 HA2.
    assert (amax (add_facts inp st) <= A) by lia. revert H.
    generalize (amax (add_facts inp st)) as x. generalize A.
    induction (strata p) as [|s ss IH]; simpl; intros a x H; [exact H | apply IH; lia]. }
  exists M. split; [exact CM |]. split; [exact AM |]. split.
  - eapply Nat.le_trans; [apply apply_all_count |].
    unfold ncount. apply list_sum_map_le. intros r _. apply Nat.pow_le_mono_l. exact CM.
  - eapply Nat.le_trans; [| exact CM]. rewrite outputs_eq. apply filter_length_le.
Qed.
