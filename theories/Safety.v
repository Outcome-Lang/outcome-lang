(** * Safety of well-formed programs.

    Main result ([tick_sound]): if a program passes the static checker and the
    platform supplies well-typed facts, then every tick produces a well-typed
    next state and well-typed outputs, the next state contains only facts of
    [state] relations, and every output fact is of an [output] relation.

    Separately, no checked rule silently drops a solution because a head
    expression failed to evaluate: every solution of a plain rule's body
    gives its head fact's columns ([head_total]), and every solution of an
    aggregate rule's body gives its group key and the value it adds to the
    group ([head_total_agg]). *)

From Stdlib Require Import String List Bool.
From Stdlib Require Import Arith Lia Sorting.Sorted Sorting.Permutation SetoidList.
From OC Require Import Types Order Expr Rules.
Import ListNotations.

(** Every fact belongs to a declared relation and matches its column types. *)
Definition db_ok (D : list reldecl) (d : db) : Prop :=
  forall f, In f d -> exists ts, cols D (fst f) = Some ts /\ check_values (snd f) ts = true.

Lemma match_pats_ok : forall ps vs ts G G' E E',
  check_pats G ps ts = Some G' -> env_ok G E -> check_values vs ts = true ->
  match_pats E ps vs = Some E' -> env_ok G' E'.
Proof.
  induction ps as [|p ps IH]; intros vs ts G G' E E' Hc HE Hv Hm;
    destruct vs as [|v vs]; destruct ts as [|t ts]; simpl in *; try discriminate.
  - inversion Hc; inversion Hm; subst; auto.
  - apply andb_true_iff in Hv as [Hv Hvs].
    destruct p as [x| |c].
    + destruct (lookup G x) as [t'|] eqn:HG.
      * destruct (ty_eqb t' t) eqn:Heq; try discriminate.
        apply ty_eqb_eq in Heq; subst.
        destruct (HE x t HG) as [v' [HEx Hv']]. rewrite HEx in Hm.
        destruct (value_eqb v' v); try discriminate. eauto.
      * destruct (lookup E x) as [v'|] eqn:HEx.
        -- destruct (value_eqb v' v) eqn:Hvv; try discriminate.
           apply value_eqb_eq in Hvv; subst.
           eapply IH; eauto.
           intros y ty Hy. simpl in Hy. destruct (String.eqb y x) eqn:Hyx.
           ++ apply String.eqb_eq in Hyx; subst y. inversion Hy; subst. eauto.
           ++ eauto.
        -- eapply IH; eauto using env_ok_cons.
    + eapply IH; eauto.
    + destruct (check_value c t); try discriminate.
      destruct (value_eqb c v); try discriminate. eauto.
Qed.

Lemma eval_body_ok : forall ls D G G' E d E',
  check_body D G ls = Some G' -> env_ok G E -> db_ok D d ->
  In E' (eval_body d ls E) -> env_ok G' E'.
Proof.
  induction ls as [|l ls IH]; intros D G G' E d E' Hc HE Hd Hin; simpl in *.
  - inversion Hc; subst. destruct Hin as [<- | []]. auto.
  - destruct l as [r ps | r ps | x e | e | x e].
    + (* positive atom *)
      destruct (cols D r) as [ts|] eqn:Hcols; try discriminate.
      destruct (check_pats G ps ts) as [G1|] eqn:Hps; try discriminate.
      apply in_flat_map in Hin as [[fr fvs] [Hf Hin]]. simpl in Hin.
      destruct (String.eqb fr r) eqn:Hr; [|contradiction].
      apply String.eqb_eq in Hr. subst fr.
      destruct (match_pats E ps fvs) as [E1|] eqn:Hm; [|contradiction].
      destruct (Hd _ Hf) as [ts' [Hcols' Hvs]]. simpl in Hcols', Hvs.
      rewrite Hcols in Hcols'. inversion Hcols'; subst ts'.
      eapply IH; eauto using match_pats_ok.
    + (* negated atom *)
      destruct (cols D r) as [ts|]; try discriminate.
      destruct (check_neg_pats G ps ts); try discriminate.
      destruct (existsb (matches E r ps) d); [contradiction|].
      eapply IH; eauto.
    + (* binding *)
      destruct (lookup G x); try discriminate.
      destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
      destruct (eval_sound e G E t Ht HE) as [v [Hv Hvt]].
      rewrite Hv in Hin.
      eapply IH; eauto using env_ok_cons.
    + (* guard *)
      destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
      destruct t; try discriminate.
      destruct (eval_sound e G E TBool Ht HE) as [v [Hv Hvt]].
      destruct (canon_bool v Hvt) as [[|] ->]; rewrite Hv in Hin; [|contradiction].
      eapply IH; eauto.
    + (* an element of a list *)
      destruct (lookup G x); try discriminate.
      destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
      destruct t as [| | | | ? ? | ? ? | t]; try discriminate.
      destruct (eval_sound e G E (TList t) Ht HE) as [v [Hv Hvt]].
      rewrite Hv in Hin. apply in_flat_map in Hin as [w [Hw Hin]].
      eapply IH; eauto using env_ok_cons, elems_typed.
Qed.

Lemma eval_exprs_ok : forall es ts G E,
  check_exprs G es ts = true -> env_ok G E ->
  exists vs, eval_exprs E es = Some vs /\ check_values vs ts = true.
Proof.
  induction es as [|e es IH]; intros ts G E Hc HE; destruct ts as [|t ts];
    simpl in *; try discriminate.
  - eauto.
  - destruct (typeof G e) as [t'|] eqn:Ht; try discriminate.
    apply andb_true_iff in Hc as [Heq Hc]. apply ty_eqb_eq in Heq; subst.
    destruct (eval_sound e G E t Ht HE) as [v [-> Hv]].
    destruct (IH ts G E Hc HE) as [vs [-> Hvs]].
    eexists; split; [reflexivity | simpl; rewrite Hv, Hvs; reflexivity].
Qed.

Lemma env_ok_nil : env_ok [] [].
Proof. intros x t H. discriminate. Qed.

(** ** Indexes *)

(** *** The join index *)

Fixpoint inorder (t : ixt) : list (value * list fact) :=
  match t with IxLeaf => [] | IxNode l k fs r => inorder l ++ (k, fs) :: inorder r end.

Definition klt (a b : value * list fact) : Prop := value_cmp (fst a) (fst b) = Lt.

Lemma ss_app : forall {A} (R : A -> A -> Prop) l1 l2, StronglySorted R (l1 ++ l2) ->
  StronglySorted R l1 /\ StronglySorted R l2 /\ forall x y, In x l1 -> In y l2 -> R x y.
Proof.
  intros A R l1. induction l1 as [|a l1 IH]; intros l2 S; simpl in *.
  - split; [constructor | split; [exact S | intros x y []]].
  - inversion S as [|a' l' S' F]; subst. rewrite Forall_forall in F.
    destruct (IH l2 S') as [S1 [S2 H]]. split; [| split; [exact S2 |]].
    + constructor; [exact S1 |]. apply Forall_forall. intros x Hx. apply F, in_or_app. auto.
    + intros x y [<- | Hx] Hy; [apply F, in_or_app; auto | auto].
Qed.

Lemma runs_find_spec : forall k f l,
  In f (runs_find k l) <-> exists fs, In (k, fs) l /\ In f fs.
Proof.
  intros k f. induction l as [|[k' fs] l IH]; simpl.
  - split; [tauto | intros [fs [[] _]]].
  - destruct (value_cmp k k') eqn:E.
    + apply value_cmp_eq in E. subst k'. rewrite in_app_iff, IH. split.
      * intros [H | [fs' [H1 H2]]]; [exists fs; auto | exists fs'; auto].
      * intros [fs' [[H | H] H2]]; [injection H as <-; auto | right; exists fs'; auto].
    + rewrite IH. split; intros [fs' [H1 H2]]; exists fs'; split; auto.
      destruct H1 as [H | H]; auto. injection H as <- <-. rewrite value_cmp_refl in E. discriminate.
    + rewrite IH. split; intros [fs' [H1 H2]]; exists fs'; split; auto.
      destruct H1 as [H | H]; auto. injection H as <- <-. rewrite value_cmp_refl in E. discriminate.
Qed.

Lemma ixt_find_spec : forall t k f, StronglySorted klt (inorder t) ->
  (In f (ixt_find k t) <-> exists fs, In (k, fs) (inorder t) /\ In f fs).
Proof.
  induction t as [|l IHl k' fs r IHr]; intros k f S; simpl.
  - split; [tauto | intros [fs [[] _]]].
  - destruct (ss_app klt _ _ S) as [Sl [Sr0 Hlr]].
    inversion Sr0 as [|x' y' Sr F]; subst. rewrite Forall_forall in F.
    assert (Hl : forall fs0, In (k, fs0) (inorder l) -> value_cmp k k' = Lt).
    { intros fs0 H. apply (Hlr _ (k', fs) H (or_introl eq_refl)). }
    assert (Hr : forall fs0, In (k, fs0) (inorder r) -> value_cmp k' k = Lt).
    { intros fs0 H. apply (F _ H). }
    destruct (value_cmp k k') eqn:E.
    + apply value_cmp_eq in E. subst k'. split.
      * intros H. exists fs. split; auto. apply in_or_app. right. left. reflexivity.
      * intros [fs0 [H Hf]]. apply in_app_or in H as [H | [H | H]].
        -- apply Hl in H. discriminate.
        -- injection H as <-. exact Hf.
        -- apply Hr in H. rewrite value_cmp_refl in H. discriminate.
    + rewrite (IHl k f Sl). split.
      * intros [fs0 [H Hf]]. exists fs0. split; auto. apply in_or_app. auto.
      * intros [fs0 [H Hf]]. exists fs0. split; auto. apply in_app_or in H as [H | [H | H]]; auto.
        -- injection H as <- <-. rewrite value_cmp_refl in E. discriminate.
        -- apply Hr in H. rewrite value_cmp_antisym, E in H. discriminate.
    + rewrite (IHr k f Sr). split.
      * intros [fs0 [H Hf]]. exists fs0. split; auto. apply in_or_app. right. right. exact H.
      * intros [fs0 [H Hf]]. exists fs0. split; auto. apply in_app_or in H as [H | [H | H]]; auto.
        -- apply Hl in H. discriminate.
        -- injection H as <- <-. rewrite value_cmp_refl in E. discriminate.
Qed.

Lemma ixt_mk_inorder : forall fuel n l,
  inorder (fst (ixt_mk fuel n l)) ++ snd (ixt_mk fuel n l) = l.
Proof.
  induction fuel as [|fuel IH]; intros n l; [reflexivity |].
  destruct n as [|n']; [reflexivity |]. cbn [ixt_mk].
  pose proof (IH (Nat.div2 (S n')) l) as H1.
  destruct (ixt_mk fuel (Nat.div2 (S n')) l) as [lt rest]. simpl in H1.
  destruct rest as [|[k fs] rest']; [simpl; rewrite app_nil_r in H1; rewrite app_nil_r; exact H1 |].
  pose proof (IH (S n' - 1 - Nat.div2 (S n')) rest') as H2.
  destruct (ixt_mk fuel (S n' - 1 - Nat.div2 (S n')) rest') as [rt rest'']. simpl in *.
  rewrite <- app_assoc. simpl. rewrite H2. exact H1.
Qed.

Lemma key_runs_spec : forall key d k f,
  (exists fs, In (k, fs) (key_runs key d) /\ In f fs) <-> In f d /\ key f = k.
Proof.
  intros key.
  assert (Hkeys : forall d k fs f, In (k, fs) (key_runs key d) -> In f fs -> key f = k /\ In f d).
  { induction d as [|g d IH]; intros k fs f Hk Hf; [contradiction |].
    cbn [key_runs] in Hk. revert Hk.
    destruct (key_runs key d) as [|[k0 fs0] rs] eqn:R; rewrite ?R in IH.
    - intros [Hk | []]. injection Hk as <- <-. destruct Hf as [<- | []]. simpl. auto.
    - destruct (value_cmp (key g) k0) eqn:E; intros Hk; simpl in Hk.
      + apply value_cmp_eq in E. destruct Hk as [Hk | Hk].
        * injection Hk as <- <-. destruct Hf as [<- | Hf]; [simpl; auto |].
          destruct (IH k0 fs0 f (or_introl eq_refl) Hf). simpl. auto.
        * destruct (IH k fs f (or_intror Hk) Hf). simpl. auto.
      + destruct Hk as [Hk | Hk].
        * injection Hk as <- <-. destruct Hf as [<- | []]. simpl. auto.
        * destruct (IH k fs f Hk Hf). simpl. auto.
      + destruct Hk as [Hk | Hk].
        * injection Hk as <- <-. destruct Hf as [<- | []]. simpl. auto.
        * destruct (IH k fs f Hk Hf). simpl. auto. }
  assert (Hall : forall d f, In f d -> exists fs, In (key f, fs) (key_runs key d) /\ In f fs).
  { induction d as [|g d IH]; intros f Hf; [contradiction |]. cbn [key_runs].
    destruct (key_runs key d) as [|[k0 fs0] rs] eqn:R; rewrite ?R in IH.
    - destruct Hf as [-> | Hf]; [exists [f]; simpl; auto |]. destruct (IH f Hf) as [fs [[] _]].
    - destruct (value_cmp (key g) k0) eqn:E.
      + apply value_cmp_eq in E. destruct Hf as [-> | Hf].
        * exists (f :: fs0). rewrite E. simpl. auto.
        * destruct (IH f Hf) as [fs [[H | H] Hf']].
          -- injection H as Hk <-. exists (g :: fs0). rewrite <- Hk. simpl. auto.
          -- exists fs. simpl. auto.
      + destruct Hf as [-> | Hf]; [exists [f]; simpl; auto |].
        destruct (IH f Hf) as [fs [H Hf']]. exists fs. simpl. auto.
      + destruct Hf as [-> | Hf]; [exists [f]; simpl; auto |].
        destruct (IH f Hf) as [fs [H Hf']]. exists fs. simpl. auto. }
  intros d k f. split.
  - intros [fs [Hk Hf]]. destruct (Hkeys d k fs f Hk Hf). auto.
  - intros [Hf <-]. apply Hall. exact Hf.
Qed.

Lemma keys_sorted_ok : forall l, keys_sorted l = true -> StronglySorted klt l.
Proof.
  induction l as [|[k fs] l IH]; intros H; [constructor |].
  destruct l as [|[k' fs'] l']; [repeat constructor |].
  cbn [keys_sorted] in H. destruct (value_cmp k k') eqn:E; try discriminate.
  specialize (IH H). constructor; [exact IH |].
  apply Forall_forall. intros [k2 fs2] Hin. destruct Hin as [Hin | Hin].
  - injection Hin as <- <-. exact E.
  - inversion IH as [|x y S F]; subst. rewrite Forall_forall in F.
    apply (value_cmp_trans _ k'); [exact E | apply (F _ Hin)].
Qed.

Lemma build_kindex_spec : forall key d k f,
  In f (kix_find k (build_kindex key d)) <-> In f d /\ key f = k.
Proof.
  intros key d k f. rewrite <- key_runs_spec. unfold build_kindex.
  destruct (keys_sorted (key_runs key d)) eqn:Hs; [| apply runs_find_spec].
  pose proof (ixt_mk_inorder (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as Hin.
  destruct (ixt_mk (length (key_runs key d)) (length (key_runs key d)) (key_runs key d)) as [t rest].
  simpl in Hin. simpl. rewrite in_app_iff, runs_find_spec.
  assert (St : StronglySorted klt (inorder t)).
  { apply keys_sorted_ok in Hs. rewrite <- Hin in Hs. apply ss_app in Hs. tauto. }
  rewrite (ixt_find_spec t k f St). rewrite <- Hin. split.
  - intros [[fs [H Hf]] | [fs [H Hf]]]; exists fs; rewrite in_app_iff; auto.
  - intros [fs [H Hf]]. rewrite in_app_iff in H. destruct H; [left | right]; exists fs; auto.
Qed.


(** An index of facts [fs]: by first key it finds the facts with that key,
    and so does each of its indexes by columns ([cols_key]). *)
Definition kix_ok (fs : list fact) (ix : kindex) : Prop :=
  (forall k f, In f (kix_find k ix) <-> In f fs /\ first_key f = k) /\
  (forall cs t, kix_cols cs ix = Some t -> forall k f, In f (kix_find k t) <-> In f fs /\ cols_key cs f = k).

(** Every index in the map is right about its relation's facts. *)
Definition rm_wf (m : rmap) : Prop :=
  forall k fs ki, RMap.find k m = Some (fs, Some ki) -> kix_ok fs ki.

Lemma kix_ok_build : forall fs, kix_ok fs (build_kindex first_key fs).
Proof.
  intros fs. split; [intros k f; apply build_kindex_spec |].
  intros cs t H. unfold build_kindex in H. destruct (keys_sorted _); [destruct (ixt_mk _ _ _) |]; discriminate.
Qed.

Lemma build_cols_spec : forall cs fs k f, In f (kix_find k (build_cols cs fs)) <-> In f fs /\ cols_key cs f = k.
Proof. intros cs fs k f. unfold build_cols. apply build_kindex_spec. Qed.

Lemma cols_assoc_in : forall cs l t, cols_assoc cs l = Some t -> In (cs, t) l.
Proof.
  intros cs l. induction l as [|[cs' t'] l IH]; intros t H; cbn in H; [discriminate |].
  destruct (list_eq_dec Nat.eq_dec cs cs') as [<- | _]; [injection H as <-; left; reflexivity | right; apply IH, H].
Qed.

Lemma kix_ok_add_cols : forall fs ix cs t, kix_ok fs ix ->
  (forall k f, In f (kix_find k t) <-> In f fs /\ cols_key cs f = k) -> kix_ok fs (add_cols cs t ix).
Proof.
  intros fs ix cs t [Hb Hc] Ht. unfold add_cols. destruct ix as [tt rest | l | b more].
  - split; [exact Hb |]. intros cs' t' H. cbn in H.
    destruct (list_eq_dec Nat.eq_dec cs' cs) as [-> | _]; [injection H as <-; exact Ht | discriminate].
  - split; [exact Hb |]. intros cs' t' H. cbn in H.
    destruct (list_eq_dec Nat.eq_dec cs' cs) as [-> | _]; [injection H as <-; exact Ht | discriminate].
  - split; [exact Hb |]. intros cs' t' H. cbn [kix_cols cols_assoc] in H.
    destruct (list_eq_dec Nat.eq_dec cs' cs) as [-> | _]; [injection H as <-; exact Ht |].
    apply (Hc cs' t'). exact H.
Qed.

Lemma kix_ok_cols_entry : forall fs ix cs, kix_ok fs ix -> kix_ok fs (cols_entry cs fs ix).
Proof.
  intros fs ix cs H. unfold cols_entry. destruct (cols_pay fs ix).
  - apply kix_ok_add_cols; [exact H | apply build_cols_spec].
  - destruct H as [Hb _]. split; [intros k f; cbn [kix_find]; apply Hb | intros cs' t' E; discriminate E].
Qed.

(** What an index answers correctly: first-key lookups for [rels], relation
    slices for [srels]. *)
Definition ix_ok2 (rels srels : list rel) (ix : index) (d : db) : Prop :=
  (forall r v f, mem r rels = true ->
    (In f (ix_find (VPair (VStr r) v) ix) <-> In f d /\ first_key f = VPair (VStr r) v)) /\
  (forall r f, mem r srels = true -> (In f (rel_find r ix) <-> In f d /\ fst f = r)) /\
  rm_wf (ix_map ix).

Definition ix_ok (rels : list rel) (ix : index) (d : db) : Prop := ix_ok2 rels (ix_srels ix) ix d.

Lemma ix_ok2_sub : forall rels srels rels' srels' ix d, ix_ok2 rels srels ix d ->
  (forall x, mem x rels' = true -> mem x rels = true) ->
  (forall x, mem x srels' = true -> mem x srels = true) -> ix_ok2 rels' srels' ix d.
Proof.
  intros rels srels rels' srels' ix d [H1 [H2 H3]] Hr Hs. split; [| split; [| exact H3]].
  - intros r v f Hm. apply H1, Hr, Hm.
  - intros r f Hm. apply H2, Hs, Hm.
Qed.

(** An index stays right for any database with the same facts of its
    relations. *)
Lemma ix_ok2_same : forall rels srels ix d1 d2,
  (forall x vs, mem x rels = true \/ mem x srels = true -> (In (x, vs) d1 <-> In (x, vs) d2)) ->
  ix_ok2 rels srels ix d1 -> ix_ok2 rels srels ix d2.
Proof.
  intros rels srels ix d1 d2 H [H1 [H2 H3]]. split; [| split; [| exact H3]].
  - intros r v f Hm. rewrite (H1 r v f Hm). destruct f as [fr fvs].
    split; intros [Hf Hk]; split; auto; unfold first_key in Hk; simpl in Hk;
      injection Hk as Hk _; subst fr; apply (H r fvs); auto.
  - intros r f Hm. rewrite (H2 r f Hm). destruct f as [fr fvs].
    split; intros [Hf Hk]; split; auto; simpl in Hk; subst fr; apply (H r fvs); auto.
Qed.

Lemma filter_rel_go_eq : forall p q d last b, b = p last ->
  filter_rel_go p q last b d = filter (fun f => p (fst f) && q f) d.
Proof.
  intros p q. induction d as [|f d IH]; intros last b Hb; [reflexivity |].
  cbn [filter_rel_go filter].
  assert (Hb' : (if String.eqb (fst f) last then b else p (fst f)) = p (fst f)).
  { destruct (String.eqb (fst f) last) eqn:E; [apply String.eqb_eq in E; congruence | reflexivity]. }
  rewrite Hb'. destruct (p (fst f) && q f); rewrite (IH (fst f) (p (fst f)) eq_refl); reflexivity.
Qed.

Lemma filter_rel_eq : forall p q d, filter_rel p q d = filter (fun f => p (fst f) && q f) d.
Proof. intros p q [|f d]; [reflexivity |]. apply filter_rel_go_eq. reflexivity. Qed.

Lemma filter_rel_eq1 : forall p d, filter_rel p (fun _ => true) d = filter (fun f => p (fst f)) d.
Proof.
  intros p d. rewrite filter_rel_eq. apply filter_ext. intros f. apply andb_true_r.
Qed.

(** *** Relation maps *)



Definition rm_ok (m : rmap) (d : db) : Prop :=
  rm_wf m /\ forall r f, In f (rm_get m (VStr r)) <-> In f d /\ fst f = r.

Lemma rm_get_put : forall m kr k f,
  In f (rm_get (rm_put m kr) k) <-> (fst kr = k /\ In f (snd kr)) \/ In f (rm_get m k).
Proof.
  intros m [k0 fs] k f. unfold rm_put. cbn [fst snd]. unfold rm_get at 1. rewrite RMapF.add_o.
  destruct (RMap.E.eq_dec k0 k) as [He | Hne].
  - unfold RMap.E.eq, RelKeyOTF.eq in He. subst k0. cbn [fst].
    destruct (rm_get m k) as [|g gs]; [simpl; tauto |]. rewrite in_app_iff. tauto.
  - unfold rm_get. split; [auto |]. intros [[He _] | H]; [| exact H].
    exfalso. apply Hne. exact He.
Qed.

Lemma rm_wf_none : forall m k fs, rm_wf m -> rm_wf (RMap.add k (fs, None) m).
Proof.
  intros m k fs H k' fs' ki. rewrite RMapF.add_o.
  destruct (RMap.E.eq_dec k k'); [intros E; discriminate E | apply H].
Qed.

Lemma rm_wf_put : forall m kr, rm_wf m -> rm_wf (rm_put m kr).
Proof. intros m kr H. unfold rm_put. apply rm_wf_none. exact H. Qed.

Lemma rm_fold : forall L m, rm_wf m ->
  rm_wf (fold_left rm_put L m) /\
  forall k f, In f (rm_get (fold_left rm_put L m) k) <->
              (exists fs, In (k, fs) L /\ In f fs) \/ In f (rm_get m k).
Proof.
  induction L as [|kr L IH]; intros m Hm; cbn [fold_left].
  - split; [exact Hm |]. intros k f. split; [auto | intros [[fs [[] _]] | H]; exact H].
  - destruct (IH (rm_put m kr) (rm_wf_put m kr Hm)) as [W I]. split; [exact W |].
    intros k f. rewrite I, rm_get_put. destruct kr as [k0 fs0]. cbn [fst snd]. split.
    + intros [[fs [H1 H2]] | [[<- H] | H]].
      * left. exists fs. simpl. auto.
      * left. exists fs0. simpl. auto.
      * right. exact H.
    + intros [[fs [[H1 | H1] H2]] | H].
      * injection H1 as <- <-. right. left. auto.
      * left. exists fs. auto.
      * right. right. exact H.
Qed.

Lemma rm_wf_empty : rm_wf (RMap.empty rentry).
Proof. intros k fs ki. rewrite RMapF.empty_o. discriminate. Qed.

Lemma rm_get_empty : forall k f, ~ In f (rm_get (RMap.empty rentry) k).
Proof. intros k f. unfold rm_get. rewrite RMapF.empty_o. simpl. tauto. Qed.

Lemma build_rmap_ok : forall d, rm_ok (build_rmap d) d.
Proof.
  intros d. unfold build_rmap.
  destruct (rm_fold (key_runs rel_key d) (RMap.empty rentry) rm_wf_empty) as [W I].
  split; [exact W |]. intros r f. rewrite I, key_runs_spec. unfold rel_key. split.
  - intros [[Hf Hk] | H]; [injection Hk as Hk; auto | apply rm_get_empty in H; contradiction].
  - intros [Hf Hk]. left. rewrite Hk. auto.
Qed.

Lemma rm_index1_ok : forall m d r, rm_ok m d -> rm_ok (rm_index1 m r) d.
Proof.
  intros m d r [W H]. unfold rm_index1.
  destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:He; [split; auto | | split; auto].
  split.
  - intros k fs' ki'. rewrite RMapF.add_o. destruct (RMap.E.eq_dec (VStr r) k).
    + intros E. injection E as <- <-. apply kix_ok_build.
    + apply W.
  - intros r' f. rewrite <- H. unfold rm_get. rewrite RMapF.add_o.
    destruct (RMap.E.eq_dec (VStr r) (VStr r')) as [E|E]; [| reflexivity].
    unfold RMap.E.eq, RelKeyOTF.eq in E. rewrite <- E, He. reflexivity.
Qed.

Lemma rm_index_ok : forall rels m d, rm_ok m d -> rm_ok (rm_index rels m) d.
Proof.
  intros rels. unfold rm_index. induction rels as [|r rels IH]; intros m d H; cbn [fold_left];
    [exact H | apply IH; apply rm_index1_ok; exact H].
Qed.

(** *** Indexes by columns keep a map's facts, and are right about them *)

Lemma rm_get_index_cols1 : forall m rc k, rm_get (rm_index_cols1 m rc) k = rm_get m k.
Proof.
  intros m [r cs] k. unfold rm_index_cols1.
  destruct (RMap.find (VStr r) m) as [[fs [ix|]]|] eqn:He;
    [destruct ix; [| | reflexivity] | | reflexivity];
    unfold rm_get; rewrite RMapF.add_o; destruct (RMap.E.eq_dec (VStr r) k) as [E|E]; try reflexivity;
    unfold RMap.E.eq, ValueOTF.eq in E; rewrite <- E, He; reflexivity.
Qed.

Lemma rm_get_index_cols : forall rcs m k, rm_get (rm_index_cols rcs m) k = rm_get m k.
Proof.
  intros rcs. unfold rm_index_cols. induction rcs as [|rc rcs IH]; intros m k; cbn [fold_left]; [reflexivity |].
  rewrite IH. apply rm_get_index_cols1.
Qed.

Lemma rm_wf_index_cols1 : forall m rc, rm_wf m -> rm_wf (rm_index_cols1 m rc).
Proof.
  intros m [r cs] W. unfold rm_index_cols1.
  destruct (RMap.find (VStr r) m) as [[fs [ix|]]|] eqn:He.
  - assert (Hx : kix_ok fs ix) by exact (W _ _ _ He).
    destruct ix as [t rest | l | b more]; [| | exact W];
      (intros k fs' ki'; rewrite RMapF.add_o; destruct (RMap.E.eq_dec (VStr r) k);
       [intros E; injection E as <- <-; apply kix_ok_cols_entry, Hx | apply W]).
  - intros k fs' ki'. rewrite RMapF.add_o. destruct (RMap.E.eq_dec (VStr r) k).
    + intros E. injection E as <- <-. apply kix_ok_cols_entry, kix_ok_build.
    + apply W.
  - exact W.
Qed.

Lemma rm_wf_index_cols : forall rcs m, rm_wf m -> rm_wf (rm_index_cols rcs m).
Proof.
  intros rcs. unfold rm_index_cols. induction rcs as [|rc rcs IH]; intros m W; cbn [fold_left]; [exact W |].
  apply IH, rm_wf_index_cols1, W.
Qed.

Lemma rm_index_cols_ok : forall rcs m d, rm_ok m d -> rm_ok (rm_index_cols rcs m) d.
Proof.
  intros rcs m d [W H]. split; [apply rm_wf_index_cols, W |].
  intros r f. rewrite rm_get_index_cols. apply H.
Qed.

Lemma rm_cols_spec : forall m r cs vs f, rm_wf m ->
  (In f (rm_cols m r cs vs) <-> In f (rm_get m (VStr r)) /\ cols_key cs f = VPair (VStr r) (list_to_value vs)).
Proof.
  intros m r cs vs f W. unfold rm_cols, rm_get.
  assert (Hs : forall fs, In f (filter (fun g => value_eqb (cols_key cs g) (VPair (VStr r) (list_to_value vs))) fs) <->
                          In f fs /\ cols_key cs f = VPair (VStr r) (list_to_value vs)).
  { intros fs. rewrite filter_In. split; intros [Hf Hk]; split; try exact Hf.
    - apply value_eqb_eq, Hk.
    - rewrite Hk. unfold value_eqb. destruct (value_eq_dec _ _); congruence. }
  destruct (RMap.find (VStr r) m) as [[fs [ix|]]|] eqn:He.
  - destruct (kix_cols cs ix) as [t|] eqn:Ht; [| apply Hs].
    apply (proj2 (W _ _ _ He) cs t Ht).
  - apply Hs.
  - simpl. tauto.
Qed.

Lemma rm_first_spec : forall m r v f, rm_wf m ->
  (In f (rm_first m (VPair (VStr r) v)) <-> In f (rm_get m (VStr r)) /\ first_key f = VPair (VStr r) v).
Proof.
  intros m r v f W. unfold rm_first, rm_get. destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:He.
  - apply (proj1 (W _ _ _ He)).
  - cbn [fst]. rewrite filter_In. split.
    + intros [Hf Hk]. split; [exact Hf | apply value_eqb_eq; exact Hk].
    + intros [Hf Hk]. split; [exact Hf |]. rewrite Hk. unfold value_eqb.
      destruct (value_eq_dec (VPair (VStr r) v) (VPair (VStr r) v)); congruence.
  - simpl. tauto.
Qed.

(** A relation map of the whole database is a right index for any relations. *)
Lemma rm_ix_ok : forall rels srels srels0 m d, rm_ok m d -> ix_ok2 rels srels (mk_index m srels0) d.
Proof.
  intros rels srels srels0 m d [W H]. split; [| split; [| exact W]].
  - intros r v f _. unfold ix_find. cbn [ix_map]. rewrite (rm_first_spec m r v f W), H.
    split; [intros [[Hf _] Hk]; auto |].
    intros [Hf Hk]. split; [| exact Hk]. split; [exact Hf |].
    destruct f as [fr fvs]. unfold first_key in Hk. simpl in Hk. injection Hk as Hr _. exact Hr.
  - intros r f _. unfold rel_find. cbn [ix_map]. apply H.
Qed.

Lemma build_index_ok : forall rels srels d,
  (forall x, mem x rels = true -> mem x srels = true) ->
  ix_ok2 rels srels (build_index rels srels d) d.
Proof.
  intros rels srels d Hsub. unfold build_index.
  destruct (rm_index_ok rels _ _ (build_rmap_ok (filter_rel (fun x => mem x srels) (fun _ => true) d)))
    as [W H0]. split; [| split; [| exact W]].
  - intros r v f Hm. unfold ix_find. cbn [ix_map].
    rewrite (rm_first_spec _ r v f W), H0, filter_rel_eq1, filter_In. split.
    + intros [[[Hf _] _] Hk]. auto.
    + intros [Hf Hk]. split; [| exact Hk]. destruct f as [fr fvs]. unfold first_key in Hk. simpl in Hk.
      injection Hk as Hr _. subst fr. simpl. repeat split; auto.
  - intros r f Hm. unfold rel_find. cbn [ix_map]. rewrite H0, filter_rel_eq1, filter_In. split.
    + intros [[Hf _] Hr]. auto.
    + intros [Hf Hr]. subst r. repeat split; auto.
Qed.

Lemma match_first : forall E p0 ps vs E1 v,
  match_pats E (p0 :: ps) vs = Some E1 -> bound_val E p0 = Some v ->
  exists vs', vs = v :: vs'.
Proof.
  intros E p0 ps vs E1 v Hm Hb. destruct vs as [|w vs]; simpl in Hm; try discriminate.
  destruct p0 as [x| |c]; simpl in Hb; try discriminate.
  - rewrite Hb in Hm. destruct (value_eqb v w) eqn:E2; try discriminate.
    apply value_eqb_eq in E2. subst. eauto.
  - inversion Hb; subst. destruct (value_eqb v w) eqn:E2; try discriminate.
    apply value_eqb_eq in E2. subst. eauto.
Qed.

(** A lookup by the first two columns finds facts the first-key lookup
    finds, and every one of those with the second value. *)
Lemma first2_sub : forall m r v o f, rm_wf m ->
  In f (first2 m r v o) -> In f (rm_first m (VPair (VStr r) v)).
Proof.
  intros m r v o f W H. unfold first2, first2_e in H. unfold rm_first.
  destruct (RMap.find (VStr r) m) as [[fs [ix|]]|] eqn:He; [| exact H | exact H].
  destruct o as [v1|]; [| exact H].
  destruct (kix_cols [0; 1] ix) as [t|] eqn:Ht; [| exact H].
  pose proof (W _ _ _ He) as [Hb Hc]. apply (Hc _ _ Ht) in H as [Hf Hk]. apply Hb. split; [exact Hf |].
  unfold cols_key in Hk. destruct f as [fr fvs]. cbn in Hk. injection Hk as Hr Hv. subst fr.
  unfold first_key. cbn. rewrite <- Hv. destruct fvs; reflexivity.
Qed.

Lemma first2_complete : forall m r v o f, rm_wf m ->
  In f (rm_first m (VPair (VStr r) v)) -> (forall v1, o = Some v1 -> nth 1 (snd f) VUnit = v1) ->
  In f (first2 m r v o).
Proof.
  intros m r v o f W H Ho. unfold first2, first2_e. unfold rm_first in H.
  destruct (RMap.find (VStr r) m) as [[fs [ix|]]|] eqn:He; [| exact H | exact H].
  destruct o as [v1|]; [| exact H].
  destruct (kix_cols [0; 1] ix) as [t|] eqn:Ht; [| exact H].
  pose proof (W _ _ _ He) as [Hb Hc]. apply Hb in H as [Hf Hk]. apply (Hc _ _ Ht). split; [exact Hf |].
  specialize (Ho v1 eq_refl). unfold first_key in Hk. unfold cols_key. destruct f as [fr fvs]. cbn in *.
  injection Hk as Hr Hv. subst fr. rewrite <- Ho. destruct fvs as [|w ws]; cbn in Hv |- *; subst; reflexivity.
Qed.

(** A pattern list matching values has, at a bound second position, its value. *)
Lemma match_second : forall E p0 p1 ps vs E1 v1, match_pats E (p0 :: p1 :: ps) vs = Some E1 ->
  (exists v0, bound_val E p0 = Some v0) -> bound_val E p1 = Some v1 -> nth 1 vs VUnit = v1.
Proof.
  intros E p0 p1 ps vs E1 v1 Hm [v0 H0] H1.
  destruct vs as [|w0 [|w1 ws]]; [destruct p0; discriminate | destruct p0, p1; cbn in Hm;
    repeat (destruct (lookup _ _)); repeat (destruct (value_eqb _ _)); discriminate |].
  cbn. assert (Hm' : match_pats E (p1 :: ps) (w1 :: ws) = Some E1).
  { destruct p0 as [x | | c]; cbn in Hm, H0; try discriminate.
    - rewrite H0 in Hm. destruct (value_eqb v0 w0); [exact Hm | discriminate].
    - destruct (value_eqb c w0); [exact Hm | discriminate]. }
  destruct (match_first _ _ _ _ _ _ Hm' H1) as [vs' Hvs]. injection Hvs as -> _. reflexivity.
Qed.

Lemma cands_sound : forall rels srels ix d E r ps f, ix_ok2 rels srels ix d ->
  In f (cands rels srels ix d E r ps) -> In f d.
Proof.
  intros rels srels ix d E r ps f [H1 [H2 W]]. unfold cands.
  destruct (mem r rels) eqn:Hm; [destruct ps as [|p0 ps']; [| destruct (bound_val E p0) as [v|]] |].
  all: try (intros Hf; apply (first2_sub _ _ _ _ _ W) in Hf; apply (H1 r v f Hm) in Hf; tauto).
  all: destruct (mem r srels) eqn:Hs; [intros Hf; apply (H2 r f Hs) in Hf; tauto | auto].
Qed.

Lemma cands_complete : forall rels srels ix d E r ps f E1, ix_ok2 rels srels ix d ->
  In f d -> fst f = r -> match_pats E ps (snd f) = Some E1 -> In f (cands rels srels ix d E r ps).
Proof.
  intros rels srels ix d E r ps f E1 [H1 [H2 W]] Hf Hr Hmp. unfold cands.
  assert (Hsl : (if mem r srels then rel_find r ix else d) = (if mem r srels then rel_find r ix else d))
    by reflexivity.
  destruct (mem r rels) eqn:Hm; [destruct ps as [|p0 ps']; [| destruct (bound_val E p0) as [v|] eqn:Hb] |].
  2: { apply (first2_complete _ _ _ _ _ W).
       - apply (H1 r v f Hm). split; auto.
         destruct (match_first _ _ _ _ _ _ Hmp Hb) as [vs' Hvs].
         destruct f as [fr fvs]. unfold first_key. simpl in *. subst. reflexivity.
       - intros v1 Hv1. unfold second_val in Hv1. destruct ps' as [|p1 ps'']; [discriminate |].
         exact (match_second E p0 p1 ps'' (snd f) E1 v1 Hmp (ex_intro _ v Hb) Hv1). }
  all: destruct (mem r srels) eqn:Hs; [apply (H2 r f Hs); auto | exact Hf].
Qed.

Lemma cands_exists : forall rels srels ix d E r ps, ix_ok2 rels srels ix d ->
  existsb (matches E r ps) (cands rels srels ix d E r ps) = existsb (matches E r ps) d.
Proof.
  intros rels srels ix d E r ps Hix.
  apply eq_true_iff_eq. rewrite !existsb_exists. split; intros [f [Hf Hm]]; exists f; split; auto.
  - eapply cands_sound; eauto.
  - unfold matches in Hm. apply andb_true_iff in Hm as [Hr Hm]. apply String.eqb_eq in Hr.
    destruct (match_pats E ps (snd f)) as [E1|] eqn:Hmp; [| discriminate].
    eapply cands_complete; eauto.
Qed.

Lemma eval_body_ix_iff : forall rels srels ix d, ix_ok2 rels srels ix d ->
  forall ls E E', In E' (eval_body_ix rels srels ix d ls E) <-> In E' (eval_body d ls E).
Proof.
  intros rels srels ix d Hix. induction ls as [|l ls IH]; intros E E'; simpl; [tauto |].
  destruct l as [r ps | r ps | x e | e | x e].
  - rewrite !in_flat_map. split.
    + intros [f [Hf Hin]]. exists f. split; [eapply cands_sound; eauto |].
      destruct (String.eqb (fst f) r); [| contradiction].
      destruct (match_pats E ps (snd f)) as [E1|]; [| contradiction]. apply IH. auto.
    + intros [f [Hf Hin]]. exists f.
      destruct (String.eqb (fst f) r) eqn:Hr; [| contradiction].
      destruct (match_pats E ps (snd f)) as [E1|] eqn:Hmp; [| contradiction].
      split; [| apply IH; auto].
      apply String.eqb_eq in Hr. eapply cands_complete; eauto.
  - rewrite (cands_exists rels srels ix d E r ps Hix).
    destruct (existsb (matches E r ps) d); [tauto | apply IH].
  - destruct (eval E e); [apply IH | tauto].
  - destruct (eval E e) as [[]|]; try tauto. destruct b; [apply IH | tauto].
  - destruct (eval E e) as [l|]; [| tauto]. rewrite !in_flat_map.
    split; intros [w [Hw Hin]]; exists w; split; auto; apply IH; exact Hin.
Qed.

(** A tick's outputs are its facts of output relations. *)
Lemma outputs_eq : forall D d, outputs D d = filter (has_role D Output) d.
Proof.
  intros D d. unfold outputs. rewrite filter_rel_eq1. apply filter_ext. intros [r vs]. reflexivity.
Qed.

Lemma ix_rels_body : forall ls bound x, In x (ix_rels bound ls) -> In x (body_rels ls).
Proof.
  induction ls as [|l ls IH]; intros bound x H; [exact H |].
  destruct l as [r ps | r ps | y e | e | y e]; cbn [ix_rels body_rels] in *.
  - apply in_app_or in H as [H | H]; [destruct (first_bound bound ps); simpl in H; [destruct H as [<- | []]; left; auto | contradiction] |].
    right. eapply IH; eauto.
  - apply in_app_or in H as [H | H]; [destruct (first_bound bound ps); simpl in H; [destruct H as [<- | []]; left; auto | contradiction] |].
    right. eapply IH; eauto.
  - eapply IH; eauto.
  - eapply IH; eauto.
  - eapply IH; eauto.
Qed.

Lemma mem_In : forall x l, mem x l = true <-> In x l.
Proof.
  unfold mem. intros x l. rewrite existsb_exists. split.
  - intros [y [Hy Heq]]. apply String.eqb_eq in Heq. subst. auto.
  - intros H. exists x. rewrite String.eqb_refl. auto.
Qed.

(** Indexed evaluation finds exactly the solutions of a full scan. *)
Lemma sols_iff : forall d r E, In E (sols d r) <-> In E (eval_body d (body r) []).
Proof.
  intros d r E. unfold sols. destruct (body_rels (body r)) as [|r0 rs0] eqn:Hx; [tauto |].
  cbv zeta. apply eval_body_ix_iff. apply build_index_ok.
  intros x Hm. apply mem_In in Hm. apply mem_In. rewrite <- Hx. eapply ix_rels_body. exact Hm.
Qed.

(** No silent drops: every solution of a checked plain rule's body produces a
    fact. *)
Theorem head_total : forall D r d E,
  check_rule D r = true -> ragg r = None -> db_ok D d ->
  In E (eval_body d (body r) []) ->
  exists vs, eval_exprs E (head_args r) = Some vs.
Proof.
  unfold check_rule, check_head. intros D r d E Hc Hagg Hd Hin. rewrite Hagg in Hc.
  destruct (find_decl D (head r)) as [dcl|]; try discriminate.
  destruct (check_body D [] (body r)) as [G|] eqn:Hb; try discriminate.
  apply andb_true_iff in Hc as [_ Hc].
  pose proof (eval_body_ok _ _ _ _ _ _ _ Hb env_ok_nil Hd Hin) as HE.
  destruct (eval_exprs_ok _ _ _ _ Hc HE) as [vs [Hvs _]]. eauto.
Qed.

Lemma agg_cols_eval : forall es G E t ts,
  check_agg_cols G es t ts = true -> env_ok G E -> exists k, eval_exprs E es = Some k.
Proof.
  induction es as [|e es IH]; intros G E t ts Hc HE; [exists []; reflexivity |].
  destruct ts as [|t' ts]; simpl in Hc; [discriminate |].
  destruct (typeof G e) as [te|] eqn:Ht; try discriminate.
  apply andb_true_iff in Hc as [_ Hc].
  destruct (eval_sound e G E te Ht HE) as [v [Hv _]].
  destruct (IH G E t ts Hc HE) as [k Hk]. exists (v :: k). simpl. rewrite Hv, Hk. reflexivity.
Qed.

(** The same for an aggregate rule: every solution of its body gives a
    group key and a value to aggregate, so it is counted in [agg_pairs]. *)
Theorem head_total_agg : forall D r d E e,
  check_rule D r = true -> ragg r = Some e -> db_ok D d ->
  In E (eval_body d (body r) []) ->
  exists k v, eval_exprs E (head_args r) = Some k /\ eval E e = Some v.
Proof.
  unfold check_rule, check_head. intros D r d E e Hc Hagg Hd Hin. rewrite Hagg in Hc.
  destruct (find_decl D (head r)) as [dcl|]; try discriminate.
  destruct (check_body D [] (body r)) as [G|] eqn:Hb; try discriminate.
  apply andb_true_iff in Hc as [_ Hc].
  pose proof (eval_body_ok _ _ _ _ _ _ _ Hb env_ok_nil Hd Hin) as HE.
  destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
  destruct (eval_sound e G E t Ht HE) as [v [Hv _]].
  destruct (agg_cols_eval _ _ _ _ _ Hc HE) as [k Hk]. eauto.
Qed.

(** ** Aggregation plumbing *)

Lemma vals_eqb_iff : forall a b, vals_eqb a b = true <-> a = b.
Proof. unfold vals_eqb. intros a b. destruct (list_eq_dec value_eq_dec a b); split; congruence. Qed.

Lemma in_agg_pairs : forall d r e k v,
  In (k, v) (agg_pairs d r e) <->
  exists E, In E (eval_body d (body r) []) /\
            eval_exprs E (head_args r) = Some k /\ eval E e = Some v.
Proof.
  unfold agg_pairs. intros d r e k v. rewrite in_flat_map. split.
  - intros [E [Hin H]]. apply sols_iff in Hin.
    destruct (eval_exprs E (head_args r)) as [k'|] eqn:Hk; [|contradiction].
    destruct (eval E e) as [v'|] eqn:Hv; [|contradiction].
    destruct H as [H | []]. inversion H; subst. eauto.
  - intros [E [Hin [Hk Hv]]]. exists E. rewrite Hk, Hv. simpl.
    split; [apply sols_iff; auto | auto].
Qed.

Lemma in_group : forall ps k v, In v (group ps k) <-> In (k, v) ps.
Proof.
  unfold group. intros ps k v. rewrite canon_in, in_flat_map. split.
  - intros [[k' v'] [Hin H]]. simpl in H.
    destruct (vals_eqb k' k) eqn:E; [|contradiction].
    apply vals_eqb_iff in E. destruct H as [<- | []]. subst. auto.
  - intros Hin. exists (k, v). simpl. split; auto.
    rewrite (proj2 (vals_eqb_iff k k) eq_refl). simpl. auto.
Qed.

Lemma canon_ext : forall l1 l2, (forall v, In v l1 <-> In v l2) -> canon l1 = canon l2.
Proof.
  intros l1 l2 H. apply sorted_unique; try apply canon_sorted.
  intros v. rewrite !canon_in. auto.
Qed.

(** ** Runs of a key-sorted list are exactly the groups *)

Definition key_le (a b : list value * value) : Prop := KeyOrder.leb a b = true.
Definition run_lt (a b : list value * list value) : Prop :=
  value_cmp (list_to_value (fst a)) (list_to_value (fst b)) = Lt.

Lemma key_le_trans : forall a b c, key_le a b -> key_le b c -> key_le a c.
Proof.
  unfold key_le. intros a b c H1 H2. rewrite !KeyOrder.leb_spec in *. rewrite !vals_cmp_enc in *.
  destruct (value_cmp (list_to_value (fst a)) (list_to_value (fst b))) eqn:E1; try discriminate;
  destruct (value_cmp (list_to_value (fst b)) (list_to_value (fst c))) eqn:E2; try discriminate.
  - apply value_cmp_eq in E1, E2. rewrite E1, E2, value_cmp_refl. auto.
  - apply value_cmp_eq in E1. rewrite E1, E2. auto.
  - apply value_cmp_eq in E2. rewrite <- E2, E1. auto.
  - rewrite (value_cmp_trans _ _ _ E1 E2). auto.
Qed.

(** ** The merge sort of key pairs *)

Lemma kmerge_cons : forall a b l1 l2,
  kmerge (a :: l1) (b :: l2) = if KeyOrder.leb a b then a :: kmerge l1 (b :: l2) else b :: kmerge (a :: l1) l2.
Proof. reflexivity. Qed.

Lemma kmerge_nil_l : forall l2, kmerge [] l2 = l2.
Proof. intros [|b l2]; reflexivity. Qed.

Lemma kmerge_nil_r : forall l1, kmerge l1 [] = l1.
Proof. intros [|a l1]; reflexivity. Qed.

Lemma kmerge_perm : forall l1 l2, Permutation (kmerge l1 l2) (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH1]; intros l2; [rewrite kmerge_nil_l; reflexivity |].
  induction l2 as [|b l2 IH2]; [rewrite kmerge_nil_r, app_nil_r; reflexivity |].
  rewrite kmerge_cons. destruct (KeyOrder.leb a b).
  - cbn [app]. apply perm_skip, IH1.
  - eapply perm_trans; [apply perm_skip, IH2 |]. apply Permutation_middle.
Qed.

Lemma kmerge_hd : forall x l1 l2, HdRel key_le x l1 -> HdRel key_le x l2 -> HdRel key_le x (kmerge l1 l2).
Proof.
  intros x l1 l2 H1 H2. destruct l1 as [|a l1]; [rewrite kmerge_nil_l; exact H2 |].
  destruct l2 as [|b l2]; [rewrite kmerge_nil_r; exact H1 |]. rewrite kmerge_cons.
  destruct (KeyOrder.leb a b); constructor; [inversion H1 | inversion H2]; assumption.
Qed.

Lemma kmerge_sorted : forall l1 l2, Sorted key_le l1 -> Sorted key_le l2 -> Sorted key_le (kmerge l1 l2).
Proof.
  induction l1 as [|a l1 IH1]; intros l2 S1 S2; [rewrite kmerge_nil_l; exact S2 |].
  induction l2 as [|b l2 IH2]; [rewrite kmerge_nil_r; exact S1 |]. rewrite kmerge_cons.
  destruct (KeyOrder.leb a b) eqn:E.
  - inversion S1 as [|a' l1' S1' H1]; subst. constructor.
    + apply IH1; assumption.
    + apply kmerge_hd; [exact H1 | constructor; exact E].
  - inversion S2 as [|b' l2' S2' H2]; subst. constructor.
    + apply IH2, S2'.
    + apply kmerge_hd; [| exact H2]. constructor.
      destruct (KeyOrder.leb_total a b) as [C | C]; [congruence | exact C].
Qed.

Lemma kpairs_perm : forall ls, Permutation (concat (kpairs ls)) (concat ls).
Proof.
  fix IH 1. intros [|a [|b rest]]; [reflexivity | reflexivity |].
  cbn [kpairs concat]. rewrite app_assoc. apply Permutation_app; [apply kmerge_perm | apply IH].
Qed.

Lemma kpairs_ok : forall ls, Forall (Sorted key_le) ls -> Forall (Sorted key_le) (kpairs ls).
Proof.
  fix IH 1. intros [|a [|b rest]] H; [exact H | exact H |].
  inversion H as [|a' l1 S1 H' Ha]; subst. inversion H' as [|b' l2 S2 H'' Hb]; subst.
  cbn [kpairs]. constructor; [apply kmerge_sorted; assumption | apply IH, H''].
Qed.

Lemma kpairs_len : forall ls, length (kpairs ls) <= length ls.
Proof.
  fix IH 1. intros [|a [|b rest]]; [reflexivity | reflexivity |].
  cbn [kpairs length]. pose proof (IH rest). lia.
Qed.

Lemma kall_perm : forall fuel ls, Permutation (kall fuel ls) (concat ls).
Proof.
  induction fuel as [|f IH]; intros ls; destruct ls as [|a [|b ls']]; cbn [kall]; try reflexivity;
    try (cbn [concat]; rewrite app_nil_r; reflexivity).
  eapply perm_trans; [apply IH | apply kpairs_perm].
Qed.

Lemma kall_sorted : forall fuel ls, length ls <= S fuel -> Forall (Sorted key_le) ls -> Sorted key_le (kall fuel ls).
Proof.
  induction fuel as [|f IH]; intros ls Hl Hok; destruct ls as [|a [|b ls']]; cbn [kall];
    try constructor; try (apply (Forall_inv Hok)); try (cbn [length] in Hl; lia).
  apply IH; [| apply kpairs_ok, Hok].
  cbn [kpairs length] in *. pose proof (kpairs_len ls'). lia.
Qed.

Lemma ksort_perm : forall l, Permutation (ksort l) l.
Proof.
  intros l. unfold ksort. eapply perm_trans; [apply kall_perm |].
  clear. induction l as [|x l IH]; [reflexivity |]. cbn. apply perm_skip, IH.
Qed.

Lemma ksort_sorted : forall l, Sorted key_le (ksort l).
Proof.
  intros l. unfold ksort. apply kall_sorted; [rewrite length_map; lia |].
  apply Forall_forall. intros p Hp. apply in_map_iff in Hp as [x [<- _]]. repeat constructor.
Qed.

Lemma runs_spec : forall l, StronglySorted key_le l ->
  (forall k vs, In (k, vs) (runs l) -> vs <> [] /\ forall v, In v vs <-> In (k, v) l) /\
  (forall k v, In (k, v) l -> exists vs, In (k, vs) (runs l)) /\
  StronglySorted run_lt (runs l) /\
  (forall k v l', l = (k, v) :: l' -> exists vs rest, runs l = (k, vs) :: rest).
Proof.
  induction l as [|[k v] l IH]; intros S.
  - simpl. repeat split; try (intros; contradiction); try constructor.
    intros k v l' H. discriminate.
  - inversion S as [|x y S' F]; subst. rewrite Forall_forall in F.
    destruct (IH S') as [P1 [P2 [P3 P4]]].
    (* every later key is at least [k] *)
    assert (Hge : forall kk ww, In (kk, ww) l ->
              value_cmp (list_to_value k) (list_to_value kk) <> Gt).
    { intros kk ww Hin H. pose proof (F _ Hin) as Hle. unfold key_le in Hle. rewrite KeyOrder.leb_spec in Hle.
      rewrite vals_cmp_enc in Hle. simpl in Hle. rewrite H in Hle. discriminate. }
    simpl. destruct (runs l) as [|[k' vs] rest] eqn:Er.
    + (* l is empty *)
      destruct l as [|[k1 v1] l1].
      2: { destruct (P4 k1 v1 l1 eq_refl) as [vs [rest Hr]]. discriminate. }
      split; [| split; [| split]].
      * intros k2 vs2 [H | []]. inversion H; subst. split; [discriminate |].
        intros w. simpl. split; [intros [<- | []]; auto | intros [H1 | []]; inversion H1; auto].
      * intros k2 v2 [H | []]. inversion H; subst. exists [v2]. simpl. auto.
      * repeat constructor.
      * intros k2 v2 l2 H. inversion H; subst. eauto.
    + (* the first run of [l] has the smallest key of [l] *)
      assert (Hhead : exists v1 l1, l = (k', v1) :: l1).
      { destruct l as [|[k1 v1] l1]; [discriminate |].
        destruct (P4 k1 v1 l1 eq_refl) as [vs1 [rest1 Hr]].
        inversion Hr; subst. exists v1, l1. reflexivity. }
      destruct Hhead as [v1 [l1 Hl]].
      inversion P3 as [|r0 rs0 P3' Frest]; subst r0 rs0. rewrite Forall_forall in Frest.
      assert (Hrest_gt : forall k2 vs2, In (k2, vs2) rest ->
                value_cmp (list_to_value k') (list_to_value k2) = Lt)
        by (intros k2 vs2 H; apply (Frest (k2, vs2) H)).
      destruct (vals_eqb k k') eqn:Ekk.
      * apply vals_eqb_iff in Ekk. subst k'.
        split; [| split; [| split]].
        -- intros k2 vs2 [H | H].
           ++ inversion H; subst k2 vs2. split; [discriminate |]. intros w. split.
              ** intros [<- | Hw]; [left; reflexivity | right].
                 apply (proj2 (P1 k vs (or_introl eq_refl))). exact Hw.
              ** intros [Hw | Hw]; [inversion Hw; left; reflexivity | right].
                 destruct (P2 _ _ Hw) as [vs3 Hin3].
                 destruct Hin3 as [Hin3 | Hin3].
                 --- inversion Hin3; subst. apply (proj2 (P1 k vs3 (or_introl eq_refl))). exact Hw.
                 --- exfalso. pose proof (Hrest_gt _ _ Hin3). rewrite value_cmp_refl in H0. discriminate.
           ++ destruct (P1 k2 vs2 (or_intror H)) as [Hne Hvs]. split; auto. intros w.
              rewrite Hvs. split; [intros Hw; right; exact Hw |].
              intros [Hw | Hw]; auto. inversion Hw; subst.
              pose proof (Hrest_gt _ _ H). rewrite value_cmp_refl in H0. discriminate.
        -- intros k2 v2 [H | H].
           ++ inversion H; subst. exists (v2 :: vs). left. reflexivity.
           ++ destruct (P2 _ _ H) as [vs3 Hin3].
              destruct Hin3 as [Hin3 | Hin3].
              ** inversion Hin3; subst. exists (v :: vs3). left. reflexivity.
              ** exists vs3. right. exact Hin3.
        -- constructor; auto. apply Forall_forall. intros [k2 vs2] H. apply (Frest (k2, vs2) H).
        -- intros k2 v2 l2 H. inversion H; subst. eauto.
      * assert (Hne : k <> k') by (intros Heq; subst; rewrite (proj2 (vals_eqb_iff k' k') eq_refl) in Ekk; discriminate).
        assert (Hlt : value_cmp (list_to_value k) (list_to_value k') = Lt).
        { rewrite Hl in Hge. specialize (Hge k' v1 (or_introl eq_refl)).
          destruct (value_cmp (list_to_value k) (list_to_value k')) eqn:E; auto; try contradiction.
          apply value_cmp_eq, list_to_value_inj in E. contradiction. }
        assert (Hnot : forall ww, ~ In (k, ww) l).
        { intros ww Hin. destruct (P2 _ _ Hin) as [vs3 Hin3].
          destruct Hin3 as [Hin3 | Hin3].
          - inversion Hin3; subst. contradiction.
          - pose proof (Hrest_gt _ _ Hin3). pose proof (value_cmp_trans _ _ _ Hlt H).
            rewrite value_cmp_refl in H0. discriminate. }
        split; [| split; [| split]].
        -- intros k2 vs2 [H | H].
           ++ inversion H; subst. split; [discriminate |]. intros w. simpl. split.
              ** intros [<- | []]. left. reflexivity.
              ** intros [Hw | Hw]; [inversion Hw; auto | exfalso; apply (Hnot w Hw)].
           ++ destruct (P1 k2 vs2 H) as [Hne2 Hvs]. split; auto. intros w.
              rewrite Hvs. split; [intros Hw; right; exact Hw |].
              intros [Hw | Hw]; auto. inversion Hw; subst k2 w.
              exfalso. destruct H as [H | H].
              --- inversion H; subst. contradiction.
              --- pose proof (Hrest_gt _ _ H). pose proof (value_cmp_trans _ _ _ Hlt H0).
                  rewrite value_cmp_refl in H1. discriminate.
        -- intros k2 v2 [H | H].
           ++ inversion H; subst. exists [v2]. left. reflexivity.
           ++ destruct (P2 _ _ H) as [vs3 Hin3]. exists vs3. right. exact Hin3.
        -- constructor; [exact P3 |].
           apply Forall_forall. intros [k2 vs2] [H | H].
           ++ inversion H; subst. exact Hlt.
           ++ unfold run_lt. simpl. eapply value_cmp_trans; [exact Hlt | apply (Hrest_gt _ _ H)].
        -- intros k2 v2 l2 H. inversion H; subst. eauto.
Qed.

Lemma in_apply_agg_ps : forall h ps0 f,
  In f (apply_agg_ps h ps0) <->
  exists k, In k (map fst ps0) /\ f = (h, k ++ [list_to_value (group ps0 k)]).
Proof.
  unfold apply_agg_ps. intros h ps0 f.
  set (ps := ps0).
  assert (Hgrp : forall k w, In w (group ps k) <-> In (k, w) ps).
  { intros k w. unfold group. rewrite canon_in, in_flat_map. split.
    - intros [[k' w'] [Hin' Hw]]. simpl in Hw.
      destruct (vals_eqb k' k) eqn:E; [| contradiction].
      apply vals_eqb_iff in E. destruct Hw as [<- | []]. subst. auto.
    - intros Hw. exists (k, w). simpl. split; auto.
      rewrite (proj2 (vals_eqb_iff k k) eq_refl). simpl. auto. }
  destruct ps as [|[k0 v0] ps'] eqn:Eps.
  { simpl. split; [intros [] | intros [k [[] _]]]. }
  rewrite <- Eps.
  destruct (forallb (fun kv => vals_eqb (fst kv) k0) ps) eqn:Hone.
  { (* one group *)
    assert (Hk : forall k v, In (k, v) ps -> k = k0).
    { intros k v Hin. rewrite forallb_forall in Hone. apply vals_eqb_iff, (Hone (k, v) Hin). }
    assert (Hcan : canon (map snd ps) = group ps k0).
    { unfold group. apply canon_ext. intros w. rewrite in_map_iff, in_flat_map. split.
      - intros [[k w'] [Hw Hin]]. simpl in Hw. subst w'. exists (k0, w). simpl.
        rewrite (proj2 (vals_eqb_iff k0 k0) eq_refl). simpl.
        split; [replace k0 with k by (apply (Hk _ _ Hin)); exact Hin | left; reflexivity].
      - intros [[k' w'] [Hin Hw]]. simpl in Hw.
        destruct (vals_eqb k' k0); [| contradiction]. destruct Hw as [<- | []].
        exists (k', w'). auto. }
    simpl. split.
    - intros [<- | []]. exists k0. split.
      + rewrite Eps. simpl. auto.
      + rewrite Hcan. reflexivity.
    - intros [k [Hin ->]]. left. apply in_map_iff in Hin as [[k' v] [Hk' Hin]]. simpl in Hk'.
      subst k'. rewrite (Hk _ _ Hin), Hcan. reflexivity. }
  (* several groups: sort by key, then cut into runs *)
  assert (Hperm : forall kv, In kv ps <-> In kv (ksort ps)).
  { intros kv. split; apply Permutation_in; [symmetry |]; apply ksort_perm. }
  assert (Hsorted : StronglySorted key_le (ksort ps)).
  { apply Sorted_StronglySorted; [intros a b c; apply key_le_trans | apply ksort_sorted]. }
  assert (Hfm : forall k w, In w (flat_map (fun kv => if vals_eqb (fst kv) k then [snd kv] else []) ps)
                            <-> In (k, w) ps).
  { intros k w. rewrite in_flat_map. split.
    - intros [[k' w'] [Hin' Hw]]. simpl in Hw.
      destruct (vals_eqb k' k) eqn:E; [| contradiction].
      apply vals_eqb_iff in E. destruct Hw as [<- | []]. subst. auto.
    - intros Hw. exists (k, w). simpl. split; auto.
      rewrite (proj2 (vals_eqb_iff k k) eq_refl). simpl. auto. }
  destruct (runs_spec _ Hsorted) as [Hrun [Hcover _]].
  rewrite in_map_iff. split.
  - intros [[k vs] [<- Hin]]. simpl.
    destruct (Hrun k vs Hin) as [Hne Hvs].
    destruct vs as [|v vs']; [contradiction |].
    assert (Hkv : In (k, v) ps) by (apply Hperm, Hvs; simpl; auto).
    exists k. split.
    + apply in_map_iff. exists (k, v). auto.
    + do 3 f_equal. f_equal. apply canon_ext. intros w. rewrite Hfm, Hvs, Hperm. tauto.
  - intros [k [Hk ->]]. apply in_map_iff in Hk as [[k' v] [Hk' Hin]]. simpl in Hk'. subst k'.
    destruct (Hcover k v (proj1 (Hperm _) Hin)) as [vs Hvs_in].
    destruct (Hrun k vs Hvs_in) as [_ Hvs].
    exists (k, vs). split; [| exact Hvs_in].
    simpl. do 3 f_equal. f_equal. apply canon_ext. intros w. rewrite Hfm, Hvs, Hperm. tauto.
Qed.

Lemma in_apply_agg : forall d r e f,
  In f (apply_agg d r e) <->
  exists k, In k (map fst (agg_pairs d r e)) /\
            f = (head r, k ++ [list_to_value (group (agg_pairs d r e) k)]).
Proof. intros d r e f. apply in_apply_agg_ps. Qed.

Lemma apply_rule_head : forall d r f, In f (apply_rule d r) -> fst f = head r.
Proof.
  unfold apply_rule. intros d r f H. destruct (ragg r) as [e|].
  - apply in_apply_agg in H as [k [_ ->]]. reflexivity.
  - unfold apply_plain in H. apply in_flat_map in H as [E [_ H]].
    destruct (eval_exprs E (head_args r)); [|contradiction].
    destruct H as [<- | []]. reflexivity.
Qed.

Lemma check_agg_cols_ok : forall es G E t ts k lv,
  check_agg_cols G es t ts = true -> env_ok G E ->
  eval_exprs E es = Some k -> check_value lv (TList t) = true ->
  check_values (k ++ [lv]) ts = true.
Proof.
  induction es as [|e es IH]; intros G E t ts k lv Hc HE Hk Hlv;
    destruct ts as [|t' ts]; simpl in *; try discriminate.
  - inversion Hk; subst. destruct ts; try discriminate.
    apply ty_eqb_eq in Hc. subst. simpl. rewrite Hlv. auto.
  - destruct (typeof G e) as [te|] eqn:Ht; try discriminate.
    apply andb_true_iff in Hc as [Heq Hc]. apply ty_eqb_eq in Heq. subst te.
    destruct (eval E e) as [v|] eqn:Hv; try discriminate.
    destruct (eval_exprs E es) as [k'|] eqn:Hk'; try discriminate.
    inversion Hk; subst. simpl.
    destruct (eval_sound e G E t' Ht HE) as [v' [Hv' Hvt]].
    rewrite Hv in Hv'. inversion Hv'; subst. rewrite Hvt. simpl. eauto.
Qed.

Theorem apply_rule_ok : forall D r d,
  check_rule D r = true -> db_ok D d -> db_ok D (apply_rule d r).
Proof.
  unfold check_rule, check_head. intros D r d Hc Hd f Hf.
  destruct (find_decl D (head r)) as [dcl|] eqn:Hdcl; try discriminate.
  destruct (check_body D [] (body r)) as [G|] eqn:Hb; try discriminate.
  apply andb_true_iff in Hc as [_ Hc].
  exists (rcols dcl).
  rewrite (apply_rule_head _ _ _ Hf). unfold cols. rewrite Hdcl. split; auto.
  unfold apply_rule in Hf. destruct (ragg r) as [e|].
  - destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
    apply in_apply_agg in Hf as [k [Hk ->]]. simpl.
    apply in_map_iff in Hk as [[k' v] [Hk' Hkv]]. simpl in Hk'. subst k'.
    apply in_agg_pairs in Hkv as [E [Hin [HkE _]]].
    pose proof (eval_body_ok _ _ _ _ _ _ _ Hb env_ok_nil Hd Hin) as HE.
    eapply check_agg_cols_ok; eauto.
    apply list_to_value_typed. intros w Hw.
    apply in_group in Hw. apply in_agg_pairs in Hw as [E' [Hin' [_ Hw]]].
    pose proof (eval_body_ok _ _ _ _ _ _ _ Hb env_ok_nil Hd Hin') as HE'.
    destruct (eval_sound e G E' t Ht HE') as [w' [Hw' Hwt]].
    rewrite Hw in Hw'. inversion Hw'; subst. auto.
  - unfold apply_plain in Hf. apply in_flat_map in Hf as [E [Hin Hf]].
    apply sols_iff in Hin.
    pose proof (eval_body_ok _ _ _ _ _ _ _ Hb env_ok_nil Hd Hin) as HE.
    destruct (eval_exprs_ok _ _ _ _ Hc HE) as [vs [Hvs Hok]].
    rewrite Hvs in Hf. destruct Hf as [<- | []]. auto.
Qed.

(** ** Database plumbing *)

(** ** Sorted databases *)

Lemma merge_nil_l : forall b, merge [] b = (b, false).
Proof. reflexivity. Qed.

Lemma merge_cons_nil : forall x a, merge (x :: a) [] = (x :: a, true).
Proof. reflexivity. Qed.

Lemma fresh_incl : forall a b f, In f (fresh a b) -> In f a.
Proof.
  induction a as [|x a IHa]; intros b f; [simpl; tauto |].
  induction b as [|y b IHb]; [simpl; tauto |].
  change (fresh (x :: a) (y :: b)) with
    (match fact_cmp x y with
     | Lt => x :: fresh a (y :: b) | Eq => fresh a b | Gt => fresh (x :: a) b end).
  destruct (fact_cmp x y); intros H.
  - right. eapply IHa. exact H.
  - destruct H as [H | H]; [left; exact H | right; eapply IHa; exact H].
  - apply IHb. exact H.
Qed.

(** Every fact of [a] missing from [b] is kept (no sortedness needed). *)
Lemma fresh_complete : forall a b f, In f a -> ~ In f b -> In f (fresh a b).
Proof.
  induction a as [|x a IHa]; intros b f; [simpl; tauto |].
  induction b as [|y b IHb]; [simpl; tauto |].
  change (fresh (x :: a) (y :: b)) with
    (match fact_cmp x y with
     | Lt => x :: fresh a (y :: b) | Eq => fresh a b | Gt => fresh (x :: a) b end).
  intros Hf Hn. destruct (fact_cmp x y) eqn:E.
  - apply fact_cmp_eq in E. subst y. destruct Hf as [Hf | Hf].
    + exfalso. apply Hn. left. exact Hf.
    + apply IHa; auto. intros H. apply Hn. right. exact H.
  - destruct Hf as [Hf | Hf]; [left; exact Hf | right; apply IHa; auto].
  - apply IHb; auto. intros H. apply Hn. right. exact H.
Qed.

Lemma merge_cons_cons : forall x a y b,
  merge (x :: a) (y :: b) =
  match fact_cmp x y with
  | Lt => let (m, _) := merge a (y :: b) in (x :: m, true)
  | Eq => let (m, ch) := merge a b in (x :: m, ch)
  | Gt => let (m, ch) := merge (x :: a) b in (y :: m, ch)
  end.
Proof. reflexivity. Qed.

(** What [merge] keeps, when it reports "nothing new", and how it grows. *)
Lemma merge_spec : forall a b,
  (forall z, In z (fst (merge a b)) <-> In z a \/ In z b) /\
  (snd (merge a b) = false -> forall z, In z a -> In z b) /\
  length b <= length (fst (merge a b)) /\
  (snd (merge a b) = true -> length b < length (fst (merge a b))).
Proof.
  induction a as [|x a IHa]; intros b.
  - rewrite merge_nil_l. simpl. repeat split; auto; intros; try tauto; discriminate.
  - induction b as [|y b IHb].
    + rewrite merge_cons_nil. simpl. repeat split; auto; try tauto; try lia.
    + rewrite merge_cons_cons. destruct (fact_cmp x y) eqn:E.
      * apply fact_cmp_eq in E. subst y.
        destruct (merge a b) as [m ch] eqn:Em.
        destruct (IHa b) as [Hin [Hun [Hl Hlt]]]. rewrite Em in Hin, Hun, Hl, Hlt. simpl in *.
        repeat split.
        -- intros [<- | Hz]; [auto |]. apply Hin in Hz. tauto.
        -- intros [[<- | Hz] | [<- | Hz]]; auto; right; apply Hin; auto.
        -- intros Hch z [<- | Hz]; auto.
        -- lia.
        -- intros Hch. specialize (Hlt Hch). lia.
      * destruct (merge a (y :: b)) as [m ch] eqn:Em.
        destruct (IHa (y :: b)) as [Hin [_ [Hl _]]]. rewrite Em in Hin, Hl. simpl in *.
        repeat split.
        -- intros [<- | Hz]; [auto |]. apply Hin in Hz. simpl in Hz. tauto.
        -- intros [[<- | Hz] | Hz]; auto; right; apply Hin; auto.
        -- intros Hch; discriminate.
        -- lia.
        -- intros _. lia.
      * destruct (merge (x :: a) b) as [m ch] eqn:Em.
        destruct IHb as [Hin [Hun [Hl Hlt]]]. simpl in *.
        repeat split.
        -- intros [<- | Hz]; [auto |]. apply Hin in Hz. tauto.
        -- intros [[<- | Hz] | [<- | Hz]]; auto; right; apply Hin; auto.
        -- intros Hch z Hz. right. apply Hun; auto.
        -- lia.
        -- intros Hch. specialize (Hlt Hch). lia.
Qed.

Lemma ssorted_forall : forall z l, StronglySorted flt l -> Forall (flt z) l -> Forall (flt z) l.
Proof. auto. Qed.

Lemma merge_sorted : forall a b,
  StronglySorted flt a -> StronglySorted flt b -> StronglySorted flt (fst (merge a b)).
Proof.
  induction a as [|x a IHa]; intros b Sa Sb.
  - rewrite merge_nil_l. auto.
  - induction b as [|y b IHb].
    + rewrite merge_cons_nil. auto.
    + inversion Sa as [|x' a' Sa' Fa]; inversion Sb as [|y' b' Sb' Fb]; subst.
      rewrite Forall_forall in Fa, Fb.
      rewrite merge_cons_cons. destruct (fact_cmp x y) eqn:E.
      * apply fact_cmp_eq in E. subst y.
        destruct (merge a b) as [m ch] eqn:Em.
        destruct (merge_spec a b) as [Hin _]. rewrite Em in Hin. simpl in *.
        pose proof (IHa b Sa' Sb') as Sm. rewrite Em in Sm. simpl in Sm.
        constructor; auto. apply Forall_forall. intros z Hz.
        apply Hin in Hz as [Hz | Hz]; auto.
      * destruct (merge a (y :: b)) as [m ch] eqn:Em.
        destruct (merge_spec a (y :: b)) as [Hin _]. rewrite Em in Hin. simpl in *.
        pose proof (IHa (y :: b) Sa' Sb) as Sm. rewrite Em in Sm. simpl in Sm.
        constructor; auto. apply Forall_forall. intros z Hz.
        apply Hin in Hz as [Hz | [<- | Hz]]; auto.
        eapply flt_trans; eauto.
      * assert (Sm : StronglySorted flt (fst (merge (x :: a) b))) by (apply IHb; auto).
        destruct (merge (x :: a) b) as [m ch] eqn:Em.
        destruct (merge_spec (x :: a) b) as [Hin _]. rewrite Em in Hin. simpl in *.
        assert (Hyx : flt y x) by (unfold flt; rewrite fact_cmp_antisym, E; reflexivity).
        constructor; auto. apply Forall_forall. intros z Hz.
        apply Hin in Hz as [[<- | Hz] | Hz]; auto.
        eapply flt_trans; eauto.
Qed.

Lemma sorted_b_sorted : forall l, sorted_b l = true -> StronglySorted flt l.
Proof.
  intros l H. apply Sorted_StronglySorted; [intros x y z; apply flt_trans |].
  induction l as [|x l IH]; [constructor |].
  destruct l as [|y l]; [repeat constructor |].
  simpl in H. destruct (fact_cmp x y) eqn:E; try discriminate.
  constructor; auto.
Qed.

Lemma fold_factset_spec : forall l s f,
  FactSet.In f (fold_left (fun s g => FactSet.add g s) l s) <-> FactSet.In f s \/ In f l.
Proof.
  induction l as [|h t IH]; intros s f; simpl.
  - tauto.
  - rewrite IH, FactSet.add_spec. unfold FactOT.eq. intuition (subst; auto).
Qed.

Lemma norm_spec : forall fs,
  (forall f, In f (norm fs) <-> In f fs) /\ StronglySorted flt (norm fs).
Proof.
  intros fs. unfold norm. destruct (sorted_b fs) eqn:Hs.
  - split; [tauto | apply sorted_b_sorted; auto].
  - split.
    + intros f. rewrite (dedup_in fact fact_cmp fact_cmp_eq). split; apply Permutation_in;
        [symmetry; apply FactSort.Permuted_sort | apply FactSort.Permuted_sort].
    + apply (dedup_sorted fact fact_cmp fact_cmp_eq fact_cmp_antisym).
      apply Sorted_StronglySorted;
        [intros a b c; apply (cle_trans fact fact_cmp fact_cmp_eq fact_cmp_antisym (fun a b c => flt_trans a b c)) |].
      apply Sorted_LocallySorted_iff. apply FactSort.LocallySorted_sort.
Qed.

Lemma sorted_nodup : forall l, StronglySorted flt l -> NoDup l.
Proof.
  induction l as [|x l IH]; intros S; constructor; inversion S as [|x' l' S' F]; subst; auto.
  intros Hx. rewrite Forall_forall in F. apply (flt_irrefl x). auto.
Qed.

Lemma in_add_facts : forall x fs d, In x (add_facts fs d) -> In x fs \/ In x d.
Proof.
  intros x fs d H. unfold add_facts in H.
  apply (proj1 (merge_spec (norm fs) d)) in H as [H | H]; auto.
  left. apply (proj1 (norm_spec fs)). auto.
Qed.

Lemma add_facts_keep : forall g fs d, In g d -> In g (add_facts fs d).
Proof. intros g fs d H. apply (proj1 (merge_spec (norm fs) d)). auto. Qed.

Lemma add_facts_in : forall g fs d, In g fs -> In g (add_facts fs d).
Proof.
  intros g fs d H. apply (proj1 (merge_spec (norm fs) d)). left.
  apply (proj1 (norm_spec fs)). auto.
Qed.

Lemma add_facts_sorted : forall fs d, StronglySorted flt d -> StronglySorted flt (add_facts fs d).
Proof. intros fs d Hd. apply merge_sorted; auto. apply (proj2 (norm_spec fs)). Qed.

Lemma apply_rule_of : forall d r, apply_rule d r = rule_of (sols d r) r.
Proof. reflexivity. Qed.

(** ** Copy rules compute exactly what evaluation computes *)

Lemma pvars_map : forall ps xs, pvars ps = Some xs -> ps = map PVar xs.
Proof.
  induction ps as [|p ps IH]; intros xs H; simpl in H.
  - inversion H; auto.
  - destruct p as [x| |c]; try discriminate.
    destruct (pvars ps) as [ys|] eqn:E; try discriminate. inversion H; subst.
    simpl. f_equal. auto.
Qed.

Lemma evars_map : forall es xs, evars es = Some xs -> es = map EVar xs.
Proof.
  induction es as [|e es IH]; intros xs H; simpl in H.
  - inversion H; auto.
  - destruct e; try discriminate.
    destruct (evars es) as [ys|] eqn:E; try discriminate. inversion H; subst.
    simpl. f_equal. auto.
Qed.

Lemma match_pats_length : forall ps vs E E', match_pats E ps vs = Some E' -> length ps = length vs.
Proof.
  induction ps as [|p ps IH]; intros vs E E' H; destruct vs as [|v vs]; simpl in H;
    try discriminate; auto.
  destruct p as [x| |c].
  - destruct (lookup E x); [destruct (value_eqb v0 v); try discriminate |]; simpl; f_equal; eauto.
  - simpl. f_equal. eauto.
  - destruct (value_eqb c v); try discriminate. simpl. f_equal. eauto.
Qed.

(** Matching only adds bindings. *)
Lemma match_pats_ext : forall ps vs E E', match_pats E ps vs = Some E' ->
  forall y w, lookup E y = Some w -> lookup E' y = Some w.
Proof.
  induction ps as [|p ps IH]; intros vs E E' H y w Hy; destruct vs as [|v vs]; simpl in H;
    try discriminate.
  - inversion H; subst. auto.
  - destruct p as [x| |c].
    + destruct (lookup E x) as [v'|] eqn:Ex.
      * destruct (value_eqb v' v); try discriminate. eapply IH; eauto.
      * eapply IH; [exact H |]. simpl. destruct (String.eqb y x) eqn:Eyx; auto.
        apply String.eqb_eq in Eyx. subst. congruence.
    + eapply IH; eauto.
    + destruct (value_eqb c v); try discriminate. eapply IH; eauto.
Qed.

Lemma match_vars_eval : forall xs vs E E',
  match_pats E (map PVar xs) vs = Some E' -> eval_exprs E' (map EVar xs) = Some vs.
Proof.
  induction xs as [|x xs IH]; intros vs E E' H; destruct vs as [|v vs]; simpl in H;
    try discriminate.
  - reflexivity.
  - assert (Hx : lookup E' x = Some v).
    { destruct (lookup E x) as [v'|] eqn:Ex.
      - destruct (value_eqb v' v) eqn:Ev; try discriminate.
        apply value_eqb_eq in Ev. subst. eapply match_pats_ext; eauto.
      - eapply match_pats_ext; [exact H |]. simpl. rewrite String.eqb_refl. auto. }
    simpl. rewrite Hx.
    destruct (lookup E x) as [v'|].
    + destruct (value_eqb v' v); try discriminate. rewrite (IH _ _ _ H). reflexivity.
    + rewrite (IH _ _ _ H). reflexivity.
Qed.

Lemma match_vars_exists : forall xs vs E,
  distinct xs = true -> (forall x, In x xs -> lookup E x = None) -> length vs = length xs ->
  exists E', match_pats E (map PVar xs) vs = Some E'.
Proof.
  induction xs as [|x xs IH]; intros vs E Hd Hfree Hlen; destruct vs as [|v vs];
    simpl in *; try discriminate; eauto.
  apply andb_true_iff in Hd as [Hnx Hd]. apply negb_true_iff in Hnx.
  rewrite (Hfree x (or_introl eq_refl)).
  apply IH; auto.
  intros y Hy. simpl. destruct (String.eqb y x) eqn:Eyx.
  - apply String.eqb_eq in Eyx. subst y.
    assert (existsb (String.eqb x) xs = true)
      by (apply existsb_exists; exists x; rewrite String.eqb_refl; auto).
    congruence.
  - apply Hfree. auto.
Qed.

Lemma rule_out_iff : forall src r f, In f (rule_out src r) <-> In f (apply_rule src r).
Proof.
  intros src r f. unfold rule_out, copy_of.
  destruct (ragg r) as [e|] eqn:Hagg; [tauto |].
  destruct (body r) as [|[R ps| | | |] [|l ls]] eqn:Hb; try tauto.
  destruct (pvars ps) as [xs|] eqn:Hps; [| tauto].
  destruct (evars (head_args r)) as [ys|] eqn:Hes; [| tauto].
  destruct (String.eqb (head r) R) eqn:Hh; [| tauto].
  destruct (distinct xs) eqn:Hd; [| tauto].
  destruct (list_eq_dec string_dec xs ys) as [<- |]; [| tauto]. simpl.
  apply String.eqb_eq in Hh. apply pvars_map in Hps. apply evars_map in Hes. subst ps.
  rewrite apply_rule_of. unfold rule_of. rewrite Hagg. unfold plain_of, copy_out.
  rewrite filter_rel_eq, filter_In, in_flat_map. split.
  - intros [Hf Hm]. apply andb_true_iff in Hm as [Hr Hn].
    apply String.eqb_eq in Hr. apply Nat.eqb_eq in Hn. destruct f as [fr fvs]. simpl in *. subst fr.
    destruct (match_vars_exists xs fvs [] Hd (fun _ _ => eq_refl) Hn) as [E HE].
    exists E. split.
    + apply sols_iff. rewrite Hb. simpl. apply in_flat_map. exists (R, fvs).
      simpl. rewrite String.eqb_refl, HE. simpl. auto.
    + rewrite Hes, (match_vars_eval _ _ _ _ HE), Hh. simpl. auto.
  - intros [E [HE Hf]]. apply sols_iff in HE. rewrite Hb in HE. simpl in HE.
    apply in_flat_map in HE as [[fr fvs] [Hin HE]]. simpl in HE.
    destruct (String.eqb fr R) eqn:Hr; [| contradiction]. apply String.eqb_eq in Hr. subst fr.
    destruct (match_pats [] (map PVar xs) fvs) as [E1|] eqn:Hm; [| contradiction].
    destruct HE as [<- | []].
    rewrite Hes, (match_vars_eval _ _ _ _ Hm) in Hf. destruct Hf as [<- | []].
    rewrite Hh. split; auto. simpl. rewrite String.eqb_refl. simpl.
    apply Nat.eqb_eq. rewrite <- (match_pats_length _ _ _ _ Hm). apply length_map.
Qed.

(** What [apply_all] adds, when it reports "nothing new", and how it grows. *)
Lemma apply_all_gen : forall src rs acc ch,
  let res := fold_left (fun (st : db * bool) r =>
               let (l, ch) := st in
               let (l', ch') := merge (norm (rule_out src r)) l in (l', orb ch ch'))
             rs (acc, ch) in
  (forall x, In x (fst res) <-> In x acc \/ In x (flat_map (apply_rule src) rs)) /\
  (snd res = false -> ch = false /\ forall x, In x (flat_map (apply_rule src) rs) -> In x acc) /\
  (StronglySorted flt acc -> StronglySorted flt (fst res)) /\
  length acc <= length (fst res) /\
  (snd res = true -> ch = true \/ length acc < length (fst res)).
Proof.
  intros src rs. induction rs as [|r rs IH]; intros acc ch; simpl.
  - split; [| split; [| split; [| split]]].
    + intros x. simpl. tauto.
    + simpl. intros Hc. split; auto. intros x [].
    + simpl. auto.
    + simpl. lia.
    + simpl. intros Hc. left. auto.
  - destruct (merge (norm (rule_out src r)) acc) as [l' ch'] eqn:Em.
    destruct (merge_spec (norm (rule_out src r)) acc) as [Hin [Hun [Hl Hlt]]].
    rewrite Em in Hin, Hun, Hl, Hlt. simpl in Hin, Hun, Hl, Hlt.
    assert (Hn : forall f, In f (norm (rule_out src r)) <-> In f (apply_rule src r)).
    { intros f. rewrite (proj1 (norm_spec (rule_out src r))). apply rule_out_iff. }
    destruct (IH l' (ch || ch')) as [Iin [Iun [Isort [Il Ilt]]]].
    split; [| split; [| split; [| split]]].
    -- intros x. split.
      + intros Hx. apply Iin in Hx as [Hx | Hx].
        * apply Hin in Hx as [Hx | Hx]; auto. right. apply in_or_app. left. apply Hn. auto.
        * right. apply in_or_app. auto.
      + intros [Hx | Hx]; apply Iin.
        * left. apply Hin. auto.
        * apply in_app_or in Hx as [Hx | Hx]; [left; apply Hin; left; apply Hn; auto | auto].
    -- intros Hres. destruct (Iun Hres) as [Hc Hsub].
      apply orb_false_iff in Hc as [Hc Hc']. split; auto.
      intros x Hx. apply in_app_or in Hx as [Hx | Hx].
      + apply Hun; auto. apply Hn. auto.
      + pose proof (Hsub x Hx) as H. apply Hin in H as [H | H]; auto.
    -- intros Sacc. apply Isort. pose proof (merge_sorted (norm (rule_out src r)) acc) as Hs.
      rewrite Em in Hs. apply Hs; auto. apply (proj2 (norm_spec _)).
    -- lia.
    -- intros Hres. destruct (Ilt Hres) as [Hc | Hc].
      + apply orb_true_iff in Hc as [Hc | Hc]; auto. right. specialize (Hlt Hc). lia.
      + right. lia.
Qed.

Lemma apply_all_spec : forall src rs acc,
  (forall x, In x (fst (apply_all src rs acc)) <-> In x acc \/ In x (flat_map (apply_rule src) rs)) /\
  (snd (apply_all src rs acc) = false -> forall x, In x (flat_map (apply_rule src) rs) -> In x acc) /\
  (StronglySorted flt acc -> StronglySorted flt (fst (apply_all src rs acc))) /\
  length acc <= length (fst (apply_all src rs acc)) /\
  (snd (apply_all src rs acc) = true -> length acc < length (fst (apply_all src rs acc))).
Proof.
  intros src rs acc. unfold apply_all.
  destruct (apply_all_gen src rs acc false) as [H1 [H2 [H3 [H4 H5]]]].
  split; [exact H1 |]. split; [| split; [exact H3 | split; [exact H4 |]]].
  - intros Hres. apply (proj2 (H2 Hres)).
  - intros Hres. destruct (H5 Hres) as [Hc | Hc]; [discriminate | exact Hc].
Qed.

Lemma db_ok_add_facts : forall D fs d, db_ok D fs -> db_ok D d -> db_ok D (add_facts fs d).
Proof. intros D fs d Hfs Hd f Hf. apply in_add_facts in Hf as [H | H]; auto. Qed.

Lemma db_ok_nil : forall D, db_ok D [].
Proof. intros D f []. Qed.

Lemma db_ok_rules : forall D rs d,
  (forall r, In r rs -> check_rule D r = true) -> db_ok D d ->
  db_ok D (flat_map (apply_rule d) rs).
Proof.
  intros D rs d Hrs Hd f Hf. apply in_flat_map in Hf as [r [Hr Hf]].
  eapply apply_rule_ok; eauto.
Qed.

Lemma db_ok_apply_all : forall D rs src acc,
  (forall r, In r rs -> check_rule D r = true) -> db_ok D src -> db_ok D acc ->
  db_ok D (fst (apply_all src rs acc)).
Proof.
  intros D rs src acc Hrs Hsrc Hacc f Hf.
  apply (proj1 (apply_all_spec src rs acc)) in Hf as [Hf | Hf]; auto.
  apply (db_ok_rules D rs src); auto.
Qed.

Lemma saturate_ref_ok : forall fuel D rs d d',
  (forall r, In r rs -> check_rule D r = true) -> db_ok D d ->
  saturate_ref fuel rs d = Some d' -> db_ok D d'.
Proof.
  induction fuel as [|n IH]; simpl; intros D rs d d' Hrs Hd Hs; try discriminate.
  pose proof (db_ok_apply_all D rs d d Hrs Hd Hd) as Hok.
  destruct (apply_all d rs d) as [d1 ch]. simpl in Hok.
  destruct (negb (reads_own rs)).
  - inversion Hs; subst. auto.
  - destruct ch.
    + eapply IH; [exact Hrs | exact Hok | exact Hs].
    + inversion Hs; subst; auto.
Qed.

(** ** The per-stratum-index saturation computes [saturate_ref] *)

Lemma mem_iff : forall x l, mem x l = true <-> In x l.
Proof.
  unfold mem. intros x l. rewrite existsb_exists. split.
  - intros [y [Hy Heq]]. apply String.eqb_eq in Heq. subst. auto.
  - intros H. exists x. rewrite String.eqb_refl. auto.
Qed.

Lemma fsorted_unique : forall l1 l2,
  StronglySorted flt l1 -> StronglySorted flt l2 ->
  (forall x, In x l1 <-> In x l2) -> l1 = l2.
Proof.
  induction l1 as [|h1 t1 IH]; intros l2 S1 S2 Hiff; destruct l2 as [|h2 t2]; auto.
  - exfalso. apply (Hiff h2). simpl. auto.
  - exfalso. apply (Hiff h1). simpl. auto.
  - inversion S1 as [|x1 y1 St1 F1]; inversion S2 as [|x2 y2 St2 F2]; subst.
    rewrite Forall_forall in F1, F2.
    assert (Hh : h1 = h2).
    { destruct (proj1 (Hiff h1) (or_introl eq_refl)) as [H | H]; auto.
      destruct (proj2 (Hiff h2) (or_introl eq_refl)) as [H' | H']; auto.
      pose proof (F2 _ H) as L1. pose proof (F1 _ H') as L2.
      exfalso. apply (flt_irrefl h1). eapply flt_trans; eauto. }
    subst h2. f_equal. apply IH; auto.
    intros x. split; intros Hx.
    + destruct (proj1 (Hiff x) (or_intror Hx)) as [H | H]; auto.
      subst. exfalso. apply (flt_irrefl x). auto.
    + destruct (proj2 (Hiff x) (or_intror Hx)) as [H | H]; auto.
      subst. exfalso. apply (flt_irrefl x). auto.
Qed.

Lemma norm_ext : forall l1 l2, (forall f, In f l1 <-> In f l2) -> norm l1 = norm l2.
Proof.
  intros l1 l2 H. apply fsorted_unique; try apply (proj2 (norm_spec _)).
  intros f. rewrite (proj1 (norm_spec l1)), (proj1 (norm_spec l2)). auto.
Qed.

(** Merging facts that are all present already changes nothing. *)
Lemma merge_incl : forall a b,
  StronglySorted flt a -> StronglySorted flt b -> incl a b -> merge a b = (b, false).
Proof.
  induction a as [|x a IHa]; intros b Sa Sb Hinc.
  - reflexivity.
  - induction b as [|y b IHb].
    + exfalso. apply (Hinc x). simpl. auto.
    + inversion Sa as [|x' a' Sa' Fa]; inversion Sb as [|y' b' Sb' Fb]; subst.
      rewrite Forall_forall in Fa, Fb.
      rewrite merge_cons_cons. destruct (fact_cmp x y) eqn:E.
      * apply fact_cmp_eq in E. subst y.
        rewrite (IHa b Sa' Sb'); [reflexivity |].
        intros z Hz. destruct (Hinc z (or_intror Hz)) as [Hzx | Hzb]; auto.
        exfalso. rewrite <- Hzx in Hz. apply (flt_irrefl x). apply Fa. exact Hz.
      * exfalso. destruct (Hinc x (or_introl eq_refl)) as [Hyx | Hxb].
        -- subst. rewrite fact_cmp_refl in E. discriminate.
        -- apply (flt_irrefl x). eapply flt_trans; [exact E | auto].
      * assert (Hyx : flt y x) by (unfold flt; rewrite fact_cmp_antisym, E; reflexivity).
        rewrite IHb; auto.
        intros z Hz. destruct (Hinc z Hz) as [Hzy | Hzb]; auto.
        exfalso. rewrite <- Hzy in Hz. destruct Hz as [Hxy | Hya].
        -- rewrite Hxy in Hyx. apply (flt_irrefl y). exact Hyx.
        -- apply (flt_irrefl y). eapply flt_trans; [exact Hyx | apply Fa; exact Hya].
Qed.

Lemma rule_of_ext : forall sl1 sl2 r, (forall E, In E sl1 <-> In E sl2) ->
  forall f, In f (rule_of sl1 r) <-> In f (rule_of sl2 r).
Proof.
  intros sl1 sl2 r Hs f. unfold rule_of. destruct (ragg r) as [e|].
  - assert (Hp : forall kv, In kv (pairs_of sl1 r e) <-> In kv (pairs_of sl2 r e)).
    { intros kv. unfold pairs_of. rewrite !in_flat_map.
      split; intros [E [HE H]]; exists E; split; auto; apply Hs; auto. }
    assert (Hg : forall k, group (pairs_of sl1 r e) k = group (pairs_of sl2 r e) k).
    { intros k. unfold group. apply canon_ext. intros w. rewrite !in_flat_map.
      split; intros [kv [Hin Hw]]; exists kv; split; auto; apply Hp; auto. }
    rewrite !in_apply_agg_ps. split; intros [k [Hk ->]]; exists k; split.
    + apply in_map_iff in Hk as [kv [Hkv Hin]]. apply in_map_iff. exists kv. split; auto.
      apply Hp; auto.
    + rewrite Hg. reflexivity.
    + apply in_map_iff in Hk as [kv [Hkv Hin]]. apply in_map_iff. exists kv. split; auto.
      apply Hp; auto.
    + rewrite Hg. reflexivity.
  - unfold plain_of. rewrite !in_flat_map.
    split; intros [E [HE H]]; exists E; split; auto; apply Hs; auto.
Qed.

(** Body solutions only depend on the relations the body mentions. *)
Lemma eval_body_ext : forall d1 d2 ls E E',
  (forall x ps vs, In (LPos x ps) ls \/ In (LNeg x ps) ls -> (In (x, vs) d1 <-> In (x, vs) d2)) ->
  In E' (eval_body d1 ls E) <-> In E' (eval_body d2 ls E).
Proof.
  intros d1 d2. induction ls as [|l ls IH]; intros E E' Hd; simpl; [tauto |].
  assert (Hd' : forall x ps vs, In (LPos x ps) ls \/ In (LNeg x ps) ls ->
                                (In (x, vs) d1 <-> In (x, vs) d2)).
  { intros x ps vs [H | H]; apply (Hd x ps vs); simpl; auto. }
  destruct l as [r ps | r ps | x e | e | x e].
  - assert (Hr : forall vs, In (r, vs) d1 <-> In (r, vs) d2).
    { intros vs. apply (Hd r ps vs). left. simpl. auto. }
    rewrite !in_flat_map. split; intros [[fr fvs] [Hf Hin]]; exists (fr, fvs); cbn [fst snd] in *;
      destruct (String.eqb fr r) eqn:Hfr; try contradiction;
      apply String.eqb_eq in Hfr; subst fr;
      destruct (match_pats E ps fvs) as [E1|] eqn:Hm; try contradiction;
      (split; [apply Hr; exact Hf | apply IH; auto]).

  - assert (Hr : forall vs, In (r, vs) d1 <-> In (r, vs) d2).
    { intros vs. apply (Hd r ps vs). right. simpl. auto. }
    assert (He : existsb (matches E r ps) d1 = existsb (matches E r ps) d2).
    { destruct (existsb (matches E r ps) d1) eqn:E1; destruct (existsb (matches E r ps) d2) eqn:E2;
        auto; exfalso.
      - apply existsb_exists in E1 as [[fr fvs] [Hf Hm]].
        unfold matches in Hm. simpl in Hm. apply andb_true_iff in Hm as [Hfr Hm].
        apply String.eqb_eq in Hfr. subst fr.
        assert (existsb (matches E r ps) d2 = true).
        { apply existsb_exists. exists (r, fvs). split; [apply Hr; auto |].
          unfold matches. simpl. rewrite String.eqb_refl. auto. }
        congruence.
      - apply existsb_exists in E2 as [[fr fvs] [Hf Hm]].
        unfold matches in Hm. simpl in Hm. apply andb_true_iff in Hm as [Hfr Hm].
        apply String.eqb_eq in Hfr. subst fr.
        assert (existsb (matches E r ps) d1 = true).
        { apply existsb_exists. exists (r, fvs). split; [apply Hr; auto |].
          unfold matches. simpl. rewrite String.eqb_refl. auto. }
        congruence. }
    rewrite He. destruct (existsb (matches E r ps) d2); [tauto | apply IH; auto].
  - destruct (eval E e); [apply IH; auto | tauto].
  - destruct (eval E e) as [[]|]; try tauto. destruct b; [apply IH; auto | tauto].
  - destruct (eval E e) as [l|]; [| tauto]. rewrite !in_flat_map.
    split; intros [w [Hw Hin]]; exists w; split; auto; apply IH; auto.
Qed.

Lemma sols_c_iff : forall rels ix d r E, ix_ok rels ix d ->
  (In E (sols_c rels ix d r) <-> In E (eval_body d (body r) [])).
Proof.
  intros rels ix d r E Hix. unfold sols_c.
  assert (Hix' : forall l1 l2, l1 = filter (fun x => mem x rels) (ix_rels [] (body r)) ->
             l2 = filter (fun x => mem x (ix_srels ix)) (body_rels (body r)) ->
             In E (eval_body_ix l1 l2 ix d (body r) []) <-> In E (eval_body d (body r) [])).
  { intros l1 l2 H1 H2. apply eval_body_ix_iff. apply (ix_ok2_sub rels (ix_srels ix)); [exact Hix | |].
    - intros x Hm. apply mem_iff in Hm. rewrite H1 in Hm. apply filter_In in Hm as [_ Hm]. exact Hm.
    - intros x Hm. apply mem_iff in Hm. rewrite H2 in Hm. apply filter_In in Hm as [_ Hm]. exact Hm. }
  destruct (filter (fun x => mem x rels) (ix_rels [] (body r))) as [|x xs] eqn:Hf;
    destruct (filter (fun x => mem x (ix_srels ix)) (body_rels (body r))) as [|y ys] eqn:Hg;
    try tauto; apply Hix'; reflexivity.
Qed.

(** One round only adds facts of the stratum's own relations. *)
Lemma frozen_same : forall rs d x vs, frozen_rel rs x = true ->
  (In (x, vs) (fst (apply_all d rs d)) <-> In (x, vs) d).
Proof.
  intros rs d x vs Hx. rewrite (proj1 (apply_all_spec d rs d)). split; [| auto].
  intros [H | H]; auto. exfalso. apply in_flat_map in H as [r [Hr Hf]].
  apply apply_rule_head in Hf. simpl in Hf. unfold frozen_rel in Hx.
  apply negb_true_iff in Hx. assert (mem x (heads rs) = true).
  { apply mem_iff. rewrite Hf. apply in_map. auto. }
  congruence.
Qed.

Lemma fast_out_iff : forall rels ix src r f, ix_ok rels ix src ->
  (In f (fast_out rels ix src r) <-> In f (rule_out src r)).
Proof.
  intros rels ix src r f Hix. unfold fast_out, rule_out.
  destruct (copy_of r) as [[x n]|].
  { unfold copy_out_ix. destruct (mem x (ix_srels ix)) eqn:Hm; [| tauto].
    unfold copy_out. rewrite filter_In, filter_rel_eq, filter_In, ((proj1 (proj2 Hix)) x f Hm).
    rewrite andb_true_iff, String.eqb_eq. tauto. }
  rewrite apply_rule_of. apply rule_of_ext. intros E.
  rewrite (sols_c_iff rels ix src r E Hix). symmetry. apply sols_iff.
Qed.

(** Merging two lists that agree up to facts already present gives the same result. *)
Lemma merge_union_eq : forall X Y acc,
  StronglySorted flt acc ->
  (forall f, In f X \/ In f acc <-> In f Y \/ In f acc) ->
  merge (norm X) acc = merge (norm Y) acc.
Proof.
  intros X Y acc Sacc H.
  destruct (merge_spec (norm X) acc) as [HinX [HunX _]].
  destruct (merge_spec (norm Y) acc) as [HinY [HunY _]].
  pose proof (merge_sorted (norm X) acc (proj2 (norm_spec X)) Sacc) as SX.
  pose proof (merge_sorted (norm Y) acc (proj2 (norm_spec Y)) Sacc) as SY.
  assert (Hx : forall f, In f (norm X) <-> In f X) by apply norm_spec.
  assert (Hy : forall f, In f (norm Y) <-> In f Y) by apply norm_spec.
  assert (Hfst : fst (merge (norm X) acc) = fst (merge (norm Y) acc)).
  { apply fsorted_unique; auto. intros f. rewrite HinX, HinY, Hx, Hy. apply H. }
  assert (Hincl : incl X acc <-> incl Y acc).
  { split; intros Hi f Hf.
    - destruct (proj2 (H f) (or_introl Hf)); auto.
    - destruct (proj1 (H f) (or_introl Hf)); auto. }
  destruct (merge (norm X) acc) as [lx cx] eqn:Ex.
  destruct (merge (norm Y) acc) as [ly cy] eqn:Ey. simpl in *. subst ly. f_equal.
  destruct cx, cy; auto.
  - exfalso.
    assert (Hi : incl Y acc) by (intros f Hf; apply (HunY eq_refl), Hy, Hf).
    apply Hincl in Hi.
    rewrite (merge_incl (norm X) acc (proj2 (norm_spec X)) Sacc) in Ex.
    + discriminate.
    + intros f Hf. apply Hi, Hx, Hf.
  - exfalso.
    assert (Hi : incl X acc) by (intros f Hf; apply (HunX eq_refl), Hx, Hf).
    apply Hincl in Hi.
    rewrite (merge_incl (norm Y) acc (proj2 (norm_spec Y)) Sacc) in Ey.
    + discriminate.
    + intros f Hf. apply Hi, Hy, Hf.
Qed.

(** A round whose contributions are exactly the rules' outputs computes what
    [apply_all] computes (no sortedness needed). *)
Lemma fold_same : forall (c : rule -> option db) src rs acc ch nd,
  (forall r, In r rs -> exists x, c r = Some x /\ forall f, In f x <-> In f (rule_out src r)) ->
  let res := fold_left (sn_step c) rs (acc, ch, nd) in
  (fst (fst res), snd (fst res)) =
    fold_left (fun (st : db * bool) r =>
      let (l, ch) := st in
      let (l', ch') := merge (norm (rule_out src r)) l in (l', orb ch ch')) rs (acc, ch) /\
  (forall f, In f (fst (fst res)) -> In f acc \/ In f (snd res)) /\
  (forall f, In f (snd res) -> In f (fst (fst res)) \/ In f nd) /\
  incl nd (snd res) /\ incl acc (fst (fst res)) /\
  (forall r, In r rs -> incl (rule_out src r) (fst (fst res))) /\
  (forall f, In f (snd res) -> In f nd \/ exists r, In r rs /\ In f (rule_out src r)).
Proof.
  intros c src rs. induction rs as [|r rs IH]; intros acc ch nd Hc; simpl.
  - split; [reflexivity |]. split; [intros f Hf; left; exact Hf |].
    split; [intros f Hf; right; exact Hf |]. split; [intros f Hf; exact Hf |].
    split; [intros f Hf; exact Hf |]. split; [intros r [] |]. intros f Hf; left; exact Hf.
  - destruct (Hc r (or_introl eq_refl)) as [x [Ecr Hx]].
    assert (Hc' : forall r', In r' rs -> exists x, c r' = Some x /\
                    forall f, In f x <-> In f (rule_out src r'))
      by (intros r' Hr'; apply Hc; simpl; auto).
    assert (Hn : norm x = norm (rule_out src r)) by (apply norm_ext; exact Hx).
    rewrite <- Hn.
    destruct (merge (norm x) acc) as [l' ch'] eqn:Em.
    assert (Hstep : sn_step c (acc, ch, nd) r = (l', ch || ch', fresh (norm x) acc ++ nd))
      by (unfold sn_step; rewrite Ecr, Em; reflexivity).
    rewrite Hstep.
    destruct (merge_spec (norm x) acc) as [Hin _]. rewrite Em in Hin. simpl in Hin.
    destruct (IH l' (ch || ch') (fresh (norm x) acc ++ nd) Hc') as [I1 [I2 [I3 [I4 [I5 [I6 I7]]]]]].
    cbn zeta in *.
    split; [exact I1 |]. split; [| split; [| split; [| split; [| split]]]].
    + intros f Hf. destruct (I2 f Hf) as [H | H]; auto.
      apply Hin in H as [H | H]; auto.
      destruct (in_dec fact_eq_dec f acc) as [Ha | Ha]; [left; exact Ha |].
      right. apply I4. apply in_or_app. left. apply fresh_complete; auto.
    + intros f Hf. destruct (I3 f Hf) as [H | H]; auto.
      apply in_app_or in H as [H | H]; auto. apply fresh_incl in H. left. apply I5. apply Hin. auto.
    + intros f Hf. apply I4. apply in_or_app. auto.
    + intros f Hf. apply I5. apply Hin. auto.
    + intros r' [<- | Hr']; auto.
      intros f Hf. apply I5, Hin. left. apply (proj1 (norm_spec x)), Hx, Hf.
    + intros f Hf. destruct (I7 f Hf) as [H | [r' [Hr' H]]]; [| right; exists r'; simpl; auto].
      apply in_app_or in H as [H | H]; auto.
      right. exists r. split; [simpl; auto |]. apply Hx, (proj1 (norm_spec x)), (fresh_incl _ _ _ H).
Qed.

(** A round built from contributions that agree with the rules' outputs up to
    facts already in the starting database [acc0]. *)
Lemma fold_contrib : forall (c : rule -> option db) src rs acc0 acc ch nd,
  StronglySorted flt acc -> incl acc0 acc ->
  (forall r, In r rs ->
     match c r with
     | None => incl (rule_out src r) acc0
     | Some x => (forall f, In f x -> In f (rule_out src r)) /\
                 (forall f, In f (rule_out src r) -> In f x \/ In f acc0)
     end) ->
  let res := fold_left (sn_step c) rs (acc, ch, nd) in
  (fst (fst res), snd (fst res)) =
    fold_left (fun (st : db * bool) r =>
      let (l, ch) := st in
      let (l', ch') := merge (norm (rule_out src r)) l in (l', orb ch ch')) rs (acc, ch) /\
  (forall f, In f (fst (fst res)) -> In f acc \/ In f (snd res)) /\
  (forall f, In f (snd res) -> In f (fst (fst res)) \/ In f nd) /\
  incl nd (snd res) /\ incl acc (fst (fst res)) /\
  (forall r, In r rs -> incl (rule_out src r) (fst (fst res))) /\
  (forall f, In f (snd res) -> In f nd \/ exists r, In r rs /\ In f (rule_out src r)) /\
  StronglySorted flt (fst (fst res)).
Proof.
  intros c src rs. induction rs as [|r rs IH]; intros acc0 acc ch nd Sacc Hacc Hc; simpl.
  - split; [reflexivity |]. split; [intros f Hf; left; exact Hf |].
    split; [intros f Hf; right; exact Hf |]. split; [intros f Hf; exact Hf |].
    split; [intros f Hf; exact Hf |]. split; [intros r [] |].
    split; [intros f Hf; left; exact Hf | exact Sacc].
  - assert (Hr : match c r with
                 | None => incl (rule_out src r) acc0
                 | Some x => (forall f, In f x -> In f (rule_out src r)) /\
                             (forall f, In f (rule_out src r) -> In f x \/ In f acc0)
                 end) by (apply Hc; simpl; auto).
    assert (Hc' : forall r', In r' rs ->
                  match c r' with
                  | None => incl (rule_out src r') acc0
                  | Some x => (forall f, In f x -> In f (rule_out src r')) /\
                              (forall f, In f (rule_out src r') -> In f x \/ In f acc0)
                  end) by (intros r' Hr'; apply Hc; simpl; auto).
    destruct (c r) as [x|] eqn:Ecr.
    + destruct Hr as [Hxs Hxc].
      assert (Heq : merge (norm x) acc = merge (norm (rule_out src r)) acc).
      { apply merge_union_eq; auto. intros f. split.
        - intros [Hf | Hf]; [left; apply Hxs; exact Hf | right; exact Hf].
        - intros [Hf | Hf]; [| right; exact Hf].
          destruct (Hxc f Hf) as [H | H]; [left; exact H | right; apply Hacc; exact H]. }
      rewrite <- Heq.
      destruct (merge (norm x) acc) as [l' ch'] eqn:Em.
      assert (Hstep : sn_step c (acc, ch, nd) r = (l', ch || ch', fresh (norm x) acc ++ nd))
        by (unfold sn_step; rewrite Ecr, Em; reflexivity).
      rewrite Hstep.
      destruct (merge_spec (norm x) acc) as [Hin _]. rewrite Em in Hin. simpl in Hin.
      pose proof (merge_sorted (norm x) acc (proj2 (norm_spec x)) Sacc) as Sl.
      rewrite Em in Sl. simpl in Sl.
      destruct (IH acc0 l' (ch || ch') (fresh (norm x) acc ++ nd) Sl) as [I1 [I2 [I3 [I4 [I5 [I6 [I7 I8]]]]]]].
      { intros f Hf. apply Hin. right. apply Hacc. exact Hf. }
      { exact Hc'. }
      cbn zeta in *.
      split; [exact I1 |]. split; [| split; [| split; [| split; [| split; [| split]]]]].
      * intros f Hf. destruct (I2 f Hf) as [H | H]; auto.
        apply Hin in H as [H | H]; auto.
      destruct (in_dec fact_eq_dec f acc) as [Ha | Ha]; [left; exact Ha |].
      right. apply I4. apply in_or_app. left. apply fresh_complete; auto.
      * intros f Hf. destruct (I3 f Hf) as [H | H]; auto.
        apply in_app_or in H as [H | H]; auto. apply fresh_incl in H. left. apply I5. apply Hin. auto.
      * intros f Hf. apply I4. apply in_or_app. auto.
      * intros f Hf. apply I5. apply Hin. auto.
      * intros r' [<- | Hr']; auto.
        intros f Hf. destruct (Hxc f Hf) as [H | H]; apply I5, Hin.
        -- left. apply (proj1 (norm_spec x)). exact H.
        -- right. apply Hacc. exact H.
      * intros f Hf. destruct (I7 f Hf) as [H | [r' [Hr' H]]]; [| right; exists r'; simpl; auto].
        apply in_app_or in H as [H | H]; auto.
        right. exists r. split; [simpl; auto |]. apply Hxs, (proj1 (norm_spec x)), (fresh_incl _ _ _ H).
      * exact I8.
    + assert (Hm : merge (norm (rule_out src r)) acc = (acc, false)).
      { apply merge_incl; [apply (proj2 (norm_spec _)) | exact Sacc |].
        intros f Hf. apply Hacc, Hr, (proj1 (norm_spec _)), Hf. }
      rewrite Hm, orb_false_r.
      assert (Hstep : sn_step c (acc, ch, nd) r = (acc, ch, nd))
        by (unfold sn_step; rewrite Ecr; reflexivity).
      rewrite Hstep.
      destruct (IH acc0 acc ch nd Sacc Hacc Hc') as [I1 [I2 [I3 [I4 [I5 [I6 [I7 I8]]]]]]].
      cbn zeta in *.
      split; [exact I1 |]. split; [exact I2 |]. split; [exact I3 |]. split; [exact I4 |].
      split; [exact I5 |]. split; [| split; [| exact I8]].
      * intros r' [<- | Hr']; auto. intros f Hf. apply I5, Hacc, Hr, Hf.
      * intros f Hf. destruct (I7 f Hf) as [H | [r' [Hr' H]]]; auto.
        right. exists r'. simpl. auto.
Qed.

Lemma count_own_zero : forall own ls, count_own own ls = 0 ->
  forall x ps, In (LPos x ps) ls -> own x = false.
Proof.
  induction ls as [|l ls IH]; intros H x ps Hin; [contradiction |].
  destruct Hin as [Hl | Hin].
  - subst l. simpl in H. destruct (own x); [discriminate | auto].
  - destruct l; simpl in H; try (apply (IH H x ps Hin)).
    destruct (own r); [discriminate | apply (IH H x ps Hin)].
Qed.

Lemma existsb_matches_ext : forall E r ps d1 d2,
  (forall vs, In (r, vs) d1 <-> In (r, vs) d2) ->
  existsb (matches E r ps) d1 = existsb (matches E r ps) d2.
Proof.
  intros E r ps d1 d2 Hx.
  destruct (existsb (matches E r ps) d1) eqn:E1; destruct (existsb (matches E r ps) d2) eqn:E2;
    auto; exfalso.
  - apply existsb_exists in E1 as [[fr fvs] [Hf Hm]].
    unfold matches in Hm. simpl in Hm. apply andb_true_iff in Hm as [Hfr Hm].
    apply String.eqb_eq in Hfr. subst fr.
    assert (existsb (matches E r ps) d2 = true).
    { apply existsb_exists. exists (r, fvs). split; [apply Hx; auto |].
      unfold matches. simpl. rewrite String.eqb_refl. auto. }
    congruence.
  - apply existsb_exists in E2 as [[fr fvs] [Hf Hm]].
    unfold matches in Hm. simpl in Hm. apply andb_true_iff in Hm as [Hfr Hm].
    apply String.eqb_eq in Hfr. subst fr.
    assert (existsb (matches E r ps) d1 = true).
    { apply existsb_exists. exists (r, fvs). split; [apply Hx; auto |].
      unfold matches. simpl. rewrite String.eqb_refl. auto. }
    congruence.
Qed.

Lemma eval_body_mono : forall d1 d2 ls E E',
  (forall x ps vs, In (LPos x ps) ls -> In (x, vs) d1 -> In (x, vs) d2) ->
  (forall x ps vs, In (LNeg x ps) ls -> (In (x, vs) d1 <-> In (x, vs) d2)) ->
  In E' (eval_body d1 ls E) -> In E' (eval_body d2 ls E).
Proof.
  intros d1 d2. induction ls as [|l ls IH]; intros E E' Hp Hn; simpl; [tauto |].
  assert (Hp' : forall x ps vs, In (LPos x ps) ls -> In (x, vs) d1 -> In (x, vs) d2)
    by (intros; eapply Hp; simpl; eauto).
  assert (Hn' : forall x ps vs, In (LNeg x ps) ls -> (In (x, vs) d1 <-> In (x, vs) d2))
    by (intros; eapply Hn; simpl; eauto).
  destruct l as [r ps | r ps | x e | e | x e].
  - rewrite !in_flat_map. intros [[fr fvs] [Hf Hin]]. cbn [fst snd] in Hin.
    destruct (String.eqb fr r) eqn:Hfr; [| contradiction]. apply String.eqb_eq in Hfr. subst fr.
    exists (r, fvs). cbn [fst snd]. rewrite String.eqb_refl.
    split; [apply (Hp r ps fvs); simpl; auto |].
    destruct (match_pats E ps fvs); [apply (IH _ _ Hp' Hn'); auto | contradiction].
  - rewrite (existsb_matches_ext E r ps d1 d2 (fun vs => Hn r ps vs (or_introl eq_refl))).
    destruct (existsb (matches E r ps) d2); [tauto | apply IH; auto].
  - destruct (eval E e); [apply IH; auto | tauto].
  - destruct (eval E e) as [[]|]; try tauto. destruct b; [apply IH; auto | tauto].
  - destruct (eval E e) as [l|]; [| tauto]. rewrite !in_flat_map.
    intros [w [Hw Hin]]. exists w. split; [exact Hw | apply (IH _ _ Hp' Hn'); exact Hin].
Qed.

(** A solution whose single own-relation fact is not in [dl] lives in [dp]. *)
Lemma eval_body_split : forall (own : rel -> bool) d dl dp ls E E',
  (forall x vs, own x = false -> (In (x, vs) d <-> In (x, vs) dl) /\ (In (x, vs) d <-> In (x, vs) dp)) ->
  (forall x vs, own x = true -> In (x, vs) d -> In (x, vs) dl \/ In (x, vs) dp) ->
  (forall x ps, In (LNeg x ps) ls -> own x = false) ->
  count_own own ls <= 1 ->
  In E' (eval_body d ls E) -> In E' (eval_body dl ls E) \/ In E' (eval_body dp ls E).
Proof.
  intros own d dl dp. induction ls as [|l ls IH]; intros E E' Hother Hown Hneg Hcnt Hin.
  - left. exact Hin.
  - assert (Hneg' : forall x ps, In (LNeg x ps) ls -> own x = false)
      by (intros x ps H; apply (Hneg x ps); simpl; auto).
    assert (Hrest : forall E1, count_own own ls = 0 -> In E' (eval_body d ls E1) ->
              In E' (eval_body dl ls E1) /\ In E' (eval_body dp ls E1)).
    { intros E1 H0 H. pose proof (count_own_zero own ls H0) as Hz.
      assert (Hag : forall dx, (forall x vs, own x = false -> (In (x, vs) d <-> In (x, vs) dx)) ->
                In E' (eval_body dx ls E1)).
      { intros dx Hdx. apply (proj1 (eval_body_ext d dx ls E1 E' (fun x ps vs Hl =>
          match Hl with
          | or_introl Hp => Hdx x vs (Hz x ps Hp)
          | or_intror Hn => Hdx x vs (Hneg' x ps Hn)
          end))). exact H. }
      split; apply Hag; intros x vs Hx; apply (Hother x vs Hx). }
    simpl in Hin |- *.
    destruct l as [r ps | r ps | x e | e | x e].
    + simpl in Hcnt. rewrite in_flat_map in Hin. destruct Hin as [[fr fvs] [Hf Hin]].
      cbn [fst snd] in Hin.
      destruct (String.eqb fr r) eqn:Hfr; [| contradiction]. apply String.eqb_eq in Hfr. subst fr.
      destruct (match_pats E ps fvs) as [E1|] eqn:Hm; [| contradiction].
      rewrite !in_flat_map.
      destruct (own r) eqn:Hr.
      * assert (H0 : count_own own ls = 0) by lia.
        destruct (Hrest E1 H0 Hin) as [Hl Hp].
        destruct (Hown r fvs Hr Hf) as [Hd | Hd]; [left | right];
          exists (r, fvs); cbn [fst snd]; rewrite String.eqb_refl, Hm; auto.
      * destruct (Hother r fvs Hr) as [Hl Hp].
        assert (Hcnt' : count_own own ls <= 1) by lia.
        destruct (IH E1 E' Hother Hown Hneg' Hcnt' Hin) as [H | H]; [left | right];
          exists (r, fvs); cbn [fst snd]; rewrite String.eqb_refl, Hm; split; auto;
          [apply Hl | apply Hp]; exact Hf.
    + assert (Hr : own r = false) by (apply (Hneg r ps); simpl; auto).
      rewrite <- (existsb_matches_ext E r ps d dl (fun vs => proj1 (Hother r vs Hr))),
              <- (existsb_matches_ext E r ps d dp (fun vs => proj2 (Hother r vs Hr))).
      destruct (existsb (matches E r ps) d); [contradiction |].
      apply IH; auto.
    + destruct (eval E e); [apply IH; auto | contradiction].
    + destruct (eval E e) as [[]|]; try contradiction. destruct b; [apply IH; auto | contradiction].
    + destruct (eval E e) as [l|]; [| contradiction]. rewrite in_flat_map in Hin. destruct Hin as [w [Hw Hin]].
      simpl in Hcnt. rewrite !in_flat_map.
      destruct (IH _ E' Hother Hown Hneg' Hcnt Hin) as [H | H]; [left | right]; exists w; auto.
Qed.

Lemma linear_parts : forall rs r, linear rs r = true ->
  ragg r = None /\ count_own (fun x => mem x (heads rs)) (body r) <= 1 /\
  (forall x ps, In (LNeg x ps) (body r) -> mem x (heads rs) = false).
Proof.
  unfold linear. intros rs r H. destruct (ragg r); try discriminate.
  apply andb_true_iff in H as [Hc Hn]. apply Nat.eqb_eq in Hc. apply negb_true_iff in Hn.
  split; auto. split; [lia |].
  intros x ps Hl. destruct (mem x (heads rs)) eqn:Hm; auto.
  assert (own_neg (fun x => mem x (heads rs)) (body r) = true).
  { apply existsb_exists. exists (LNeg x ps). auto. }
  congruence.
Qed.

Lemma plain_rule_iff : forall d r f, ragg r = None ->
  (In f (apply_rule d r) <->
   exists E, In E (eval_body d (body r) []) /\
     In f (match eval_exprs E (head_args r) with Some vs => [(head r, vs)] | None => [] end)).
Proof.
  intros d r f Hagg. rewrite apply_rule_of. unfold rule_of. rewrite Hagg. unfold plain_of.
  rewrite in_flat_map. split; intros [E [HE Hf]]; exists E; split; auto; apply sols_iff; auto.
Qed.

(** The semi-naive invariant for rounds after the first. *)
Definition sn_inv (rs : list rule) (dl d : db) : Prop :=
  exists dp,
    (forall f, In f d -> In f dl \/ In f dp) /\
    incl dl d /\
    (forall f, In f dl -> frozen_rel rs (fst f) = false) /\
    (forall r, In r rs -> incl (apply_rule dp r) d) /\
    (forall x vs, frozen_rel rs x = true -> (In (x, vs) dp <-> In (x, vs) d)).

Lemma frozen_heads : forall rs src r f, In r rs -> In f (rule_out src r) ->
  frozen_rel rs (fst f) = false.
Proof.
  intros rs src r f Hr Hf. apply rule_out_iff in Hf. apply apply_rule_head in Hf.
  unfold frozen_rel. rewrite Hf. apply negb_false_iff. apply mem_iff. apply in_map. exact Hr.
Qed.

Lemma sat_loop_eq : forall rs rels ix frz fuel delta d,
  (forall x, In x rels -> frozen_rel rs x = true) ->
  (forall x, In x (ix_srels ix) -> frozen_rel rs x = true) ->
  ix_ok rels ix d ->
  (reads_own rs = true -> forall f, In f frz <-> In f d /\ frozen_rel rs (fst f) = true) ->
  (reads_own rs = true -> StronglySorted flt d) ->
  (forall dl, delta = Some dl -> reads_own rs = true /\ StronglySorted flt d /\ sn_inv rs dl d /\
     forall r, In r rs -> body_frozen rs r = true -> incl (apply_rule d r) d) ->
  sat_loop fuel rels ix rs frz delta d = saturate_ref fuel rs d.
Proof.
  intros rs rels ix frz fuel. induction fuel as [|n IH]; intros delta d Hfr Hfs Hix Hfrz Hro Hinv;
    [reflexivity |].
  cbn [sat_loop saturate_ref]. unfold apply_all_sn.
  (* the round's outputs, whichever kind of round it is *)
  assert (Hround :
    let res := fold_left (sn_step (contrib rels ix rs frz delta d)) rs (d, false, []) in
    (fst (fst res), snd (fst res)) = apply_all d rs d /\
    (forall f, In f (fst (fst res)) -> In f d \/ In f (snd res)) /\
    (forall f, In f (snd res) -> In f (fst (fst res))) /\
    (forall r, In r rs -> incl (rule_out d r) (fst (fst res))) /\
    (forall f, In f (snd res) -> exists r, In r rs /\ In f (rule_out d r))).
  { destruct delta as [dl|].
    - destruct (Hinv dl eq_refl) as [Hro1 [Sd [[dp [Hsplit [Hdl [Hdlo [Hdp Hdpf]]]]] Hfro]]].
      specialize (Hfrz Hro1).
      assert (Hc : forall r, In r rs ->
         match contrib rels ix rs frz (Some dl) d r with
         | None => incl (rule_out d r) d
         | Some x => (forall f, In f x -> In f (rule_out d r)) /\
                     (forall f, In f (rule_out d r) -> In f x \/ In f d)
         end).
      { intros r Hr. unfold contrib.
        destruct (body_frozen rs r) eqn:Hb.
        - intros f Hf. apply (Hfro r Hr Hb). apply rule_out_iff. exact Hf.
        - destruct (linear rs r) eqn:Hlin.
          + destruct (linear_parts rs r Hlin) as [Hagg [Hcnt Hneg]].
            set (dx := dl ++ frz).
            assert (Hixx : ix_ok rels ix dx).
            { apply (ix_ok2_same rels (ix_srels ix) ix d dx); [| exact Hix].
              intros x vs Hm. unfold dx. rewrite in_app_iff, Hfrz. simpl.
              assert (Hx : frozen_rel rs x = true)
                by (destruct Hm as [Hm | Hm]; apply mem_iff in Hm; auto).
              split; [intros H; right; auto |]. intros [H | [H _]]; auto. }
            assert (Hother : forall x vs, mem x (heads rs) = false ->
                      (In (x, vs) d <-> In (x, vs) dx) /\ (In (x, vs) d <-> In (x, vs) dp)).
            { intros x vs Hx.
              assert (Hfx : frozen_rel rs x = true) by (unfold frozen_rel; rewrite Hx; auto).
              split.
              - unfold dx. rewrite in_app_iff, Hfrz. simpl. split; [intros H; right; auto |].
                intros [H | [H _]]; auto.
              - rewrite (Hdpf x vs Hfx). tauto. }
            assert (Hown : forall x vs, mem x (heads rs) = true -> In (x, vs) d ->
                      In (x, vs) dx \/ In (x, vs) dp).
            { intros x vs _ H. destruct (Hsplit _ H) as [H1 | H1];
                [left; unfold dx; apply in_or_app; auto | right; auto]. }
            split.
            * intros f Hf. rewrite (fast_out_iff rels ix dx r f Hixx), rule_out_iff in Hf.
              apply (proj2 (rule_out_iff d r f)).
              rewrite (plain_rule_iff dx r f Hagg) in Hf. rewrite (plain_rule_iff d r f Hagg).
              destruct Hf as [E [HE Hf]]. exists E. split; auto.
              eapply eval_body_mono; [| | exact HE].
              -- intros x ps vs _ H. destruct (mem x (heads rs)) eqn:Hx.
                 ++ unfold dx in H. apply in_app_or in H as [H | H]; [apply Hdl; auto |].
                    apply Hfrz in H as [H _]. auto.
                 ++ apply (proj1 (Hother x vs Hx)). auto.
              -- intros x ps vs Hl. symmetry. apply (proj1 (Hother x vs (Hneg x ps Hl))).
            * intros f Hf. apply rule_out_iff in Hf.
              rewrite (plain_rule_iff _ _ _ Hagg) in Hf. destruct Hf as [E [HE Hf]].
              destruct (eval_body_split (fun x => mem x (heads rs)) d dx dp (body r) [] E
                          Hother Hown Hneg Hcnt HE) as [H | H].
              -- left. rewrite (fast_out_iff rels ix dx r f Hixx), rule_out_iff.
                 rewrite (plain_rule_iff _ _ _ Hagg). eauto.
              -- right. apply (Hdp r Hr). rewrite (plain_rule_iff _ _ _ Hagg). eauto.
          + split; intros f Hf; [apply (fast_out_iff rels ix d r f Hix); exact Hf |].
            left. apply (fast_out_iff rels ix d r f Hix). exact Hf. }
      destruct (fold_contrib (contrib rels ix rs frz (Some dl) d) d rs d d false [] Sd
                  (fun f H => H) Hc) as [C1 [C2 [C3 [_ [_ [C6 [C7 _]]]]]]].
      cbn zeta in *. unfold apply_all. repeat split; auto.
      + intros f Hf. destruct (C3 f Hf) as [H | []]; auto.
      + intros f Hf. destruct (C7 f Hf) as [[] | H]; auto.
    - assert (Hc : forall r, In r rs -> exists x, contrib rels ix rs frz None d r = Some x /\
                     forall f, In f x <-> In f (rule_out d r)).
      { intros r Hr. eexists. split; [reflexivity |]. intros f. apply fast_out_iff. exact Hix. }
      destruct (fold_same (contrib rels ix rs frz None d) d rs d false [] Hc)
        as [C1 [C2 [C3 [_ [_ [C6 C7]]]]]].
      cbn zeta in *. unfold apply_all. repeat split; auto.
      + intros f Hf. destruct (C3 f Hf) as [H | []]; auto.
      + intros f Hf. destruct (C7 f Hf) as [[] | H]; auto. }
  cbn zeta in Hround.
  destruct (fold_left (sn_step (contrib rels ix rs frz delta d)) rs (d, false, [])) as [[l ch] nd].
  simpl in Hround. destruct Hround as [R1 [R2 [R3 [R4 R5]]]].
  rewrite <- R1.
  destruct (reads_own rs) eqn:Hro'; simpl; [| reflexivity].
  destruct ch; [| reflexivity].
  (* the next round, from [l] with delta [nd] *)
  assert (Hsd : StronglySorted flt d) by auto.
  pose proof (frozen_same rs d) as Hsame.
  destruct (apply_all_spec d rs d) as [Hall [_ [Hsort _]]].
  rewrite <- R1 in Hall, Hsort, Hsame. simpl in Hall, Hsort, Hsame.
  apply IH; auto.
  - apply (ix_ok2_same rels (ix_srels ix) ix d l); [| exact Hix].
    intros x vs Hm. symmetry. apply Hsame.
    destruct Hm as [Hm | Hm]; apply mem_iff in Hm; auto.
  - intros _ f. rewrite (Hfrz eq_refl). destruct f as [fr fvs]. simpl. split; intros [Hf Hk]; split; auto.
    + apply Hall. auto.
    + apply (Hsame fr fvs Hk). exact Hf.
  - intros dl Hdl. injection Hdl as <-. split; [reflexivity |]. split; [auto |]. split.
    + exists d. repeat split.
      * intros f Hf. destruct (R2 f Hf); auto.
      * intros f Hf. apply R3. exact Hf.
      * intros f Hf. destruct (R5 f Hf) as [r [Hr H]]. eapply frozen_heads; eauto.
      * intros r Hr f Hf. apply (R4 r Hr). apply rule_out_iff. exact Hf.
      * intros Hf. apply (Hsame x vs H); auto.
      * intros Hf. apply (Hsame x vs H); auto.
    + intros r Hr Hb f Hf.
      assert (Hd : In f (apply_rule d r)).
      { rewrite apply_rule_of in *. apply (rule_of_ext (sols l r) (sols d r) r); auto.
        intros E. rewrite !sols_iff. apply eval_body_ext. intros x ps vs Hl.
        apply Hsame. unfold body_frozen in Hb. rewrite forallb_forall in Hb.
        destruct Hl as [Hl | Hl]; apply (Hb _ Hl). }
      apply (R4 r Hr). apply rule_out_iff. exact Hd.
Qed.

(** *** Rounds over a split database *)

Lemma fresh_sound : forall a b f, StronglySorted flt a -> StronglySorted flt b ->
  In f (fresh a b) -> ~ In f b.
Proof.
  induction a as [|x a IHa]; intros b f Sa Sb Hf; [contradiction |].
  inversion Sa as [|x' a' Sa' Fa]; subst. rewrite Forall_forall in Fa.
  induction b as [|y b IHb]; [intros [] |].
  inversion Sb as [|y' b' Sb' Fb]; subst. rewrite Forall_forall in Fb.
  change (fresh (x :: a) (y :: b)) with
    (match fact_cmp x y with
     | Lt => x :: fresh a (y :: b) | Eq => fresh a b | Gt => fresh (x :: a) b end) in Hf.
  destruct (fact_cmp x y) eqn:E.
  - apply fact_cmp_eq in E. subst y.
    pose proof (fresh_incl _ _ _ Hf) as Ha.
    intros [Hfx | Hfb]; [subst f; specialize (Fa x Ha); unfold flt in Fa; rewrite fact_cmp_refl in Fa; discriminate |].
    exact (IHa b f Sa' Sb' Hf Hfb).
  - destruct Hf as [<- | Hf].
    + intros [Hxy | Hxb].
      * subst y. rewrite fact_cmp_refl in E. discriminate.
      * specialize (Fb x Hxb). unfold flt in Fb. rewrite fact_cmp_antisym, E in Fb. simpl in Fb. discriminate.
    + exact (IHa (y :: b) f Sa' Sb Hf).
  - assert (Hfx : x = f \/ In f a) by (apply (fresh_incl _ _ _ Hf)).
    intros [Hfy | Hfb]; [| exact (IHb Sb' Hf Hfb)].
    subst y. destruct Hfx as [-> | Hfa]; [rewrite fact_cmp_refl in E; discriminate |].
    specialize (Fa f Hfa). unfold flt in Fa. rewrite Fa in E. discriminate.
Qed.

Lemma fresh_iff : forall a b f, StronglySorted flt a -> StronglySorted flt b ->
  (In f (fresh a b) <-> In f a /\ ~ In f b).
Proof.
  intros a b f Sa Sb. split.
  - intros H. split; [eapply fresh_incl; eauto | exact (fresh_sound a b f Sa Sb H)].
  - intros [Ha Hb]. apply fresh_complete; auto.
Qed.

Lemma not_all_in : forall (a b : db), ~ (forall x, In x a -> In x b) -> exists x, In x a /\ ~ In x b.
Proof.
  induction a as [|y a IH]; intros b H.
  - exfalso. apply H. intros x [].
  - destruct (in_dec fact_eq_dec y b) as [Hy | Hy].
    + destruct (IH b) as [x [Hx Hn]].
      * intros Hall. apply H. intros x [<- | Hx]; auto.
      * exists x. split; [right |]; auto.
    + exists y. split; [left |]; auto.
Qed.

Lemma merge_flag : forall a b, StronglySorted flt a -> StronglySorted flt b ->
  (snd (merge a b) = true <-> exists x, In x a /\ ~ In x b).
Proof.
  intros a b Sa Sb. destruct (merge_spec a b) as [Hin [Hun [_ Hlen]]]. split.
  - intros Hch. apply not_all_in. intros Hall.
    assert (Heq : fst (merge a b) = b).
    { apply fsorted_unique; [apply merge_sorted; auto | exact Sb |].
      intros x. rewrite Hin. split; [| auto]. intros [H | H]; auto. }
    specialize (Hlen Hch). rewrite Heq in Hlen. lia.
  - intros [x [Hx Hn]]. destruct (snd (merge a b)) eqn:E; [reflexivity |].
    exfalso. apply Hn. apply (Hun eq_refl). exact Hx.
Qed.

Section Split.
  Variable rs : list rule.
  Let frozen (f : fact) := frozen_rel rs (fst f).

  Lemma merge_split : forall out l2 frz,
    StronglySorted flt out -> StronglySorted flt l2 -> StronglySorted flt frz ->
    (forall f, In f out -> frozen f = false) -> (forall f, In f frz -> frozen f = true) ->
    fst (merge out (fst (merge l2 frz))) = fst (merge (fst (merge out l2)) frz) /\
    snd (merge out (fst (merge l2 frz))) = snd (merge out l2).
  Proof.
    intros out l2 frz So S2 Sf Ho Hf.
    pose proof (merge_sorted l2 frz S2 Sf) as SL.
    pose proof (merge_sorted out l2 So S2) as SO.
    destruct (merge_spec l2 frz) as [IL _]. destruct (merge_spec out l2) as [IO _].
    split.
    - apply fsorted_unique; [apply merge_sorted; auto | apply merge_sorted; auto |].
      intros x. destruct (merge_spec out (fst (merge l2 frz))) as [I1 _].
      destruct (merge_spec (fst (merge out l2)) frz) as [I2 _].
      rewrite I1, I2, IL, IO. tauto.
    - apply eq_true_iff_eq. rewrite (merge_flag _ _ So SL), (merge_flag _ _ So S2).
      split; intros [x [Hx Hn]]; exists x; split; auto; intros H; apply Hn.
      + apply IL. auto.
      + apply IL in H as [H | H]; auto. specialize (Ho x Hx). specialize (Hf x H). congruence.
  Qed.

  Lemma ix_ok_frozen : forall rels ix frz s,
    (forall x, In x rels -> frozen_rel rs x = true) ->
    (forall x, In x (ix_srels ix) -> frozen_rel rs x = true) -> ix_ok rels ix frz ->
    (forall f, frozen f = true -> (In f s <-> In f frz)) -> ix_ok rels ix s.
  Proof.
    intros rels ix frz s Hr Hsr Hix Hs. apply (ix_ok2_same rels (ix_srels ix) ix frz s); [| exact Hix].
    intros x vs Hm. symmetry. apply Hs. unfold frozen. simpl.
    destruct Hm as [Hm | Hm]; apply mem_iff in Hm; auto.
  Qed.

  Lemma apply_rule_ext : forall s1 s2 r, (forall f, In f s1 <-> In f s2) ->
    forall f, In f (apply_rule s1 r) <-> In f (apply_rule s2 r).
  Proof.
    intros s1 s2 r H. rewrite !apply_rule_of. apply rule_of_ext. intros E. rewrite !sols_iff.
    apply eval_body_ext. intros x ps vs _. apply H.
  Qed.

  (** Contributions over membership-equal sources agree. *)
  Lemma fast_out_same : forall rels ix s1 s2 r, ix_ok rels ix s1 -> ix_ok rels ix s2 ->
    (forall f, In f s1 <-> In f s2) ->
    forall f, In f (fast_out rels ix s1 r) <-> In f (fast_out rels ix s2 r).
  Proof.
    intros rels ix s1 s2 r H1 H2 H f. rewrite (fast_out_iff _ _ _ _ _ H1), (fast_out_iff _ _ _ _ _ H2),
      !rule_out_iff. apply apply_rule_ext. exact H.
  Qed.

  Definition delta_rel (d1 d2 : option db) : Prop :=
    match d1, d2 with
    | None, None => True
    | Some a, Some b => (forall f, In f a <-> In f b) /\ (forall f, In f b -> frozen f = false)
    | _, _ => False
    end.

  (** One round's fold, over the whole database and over its own part. *)
  Lemma fold_split : forall (c1 c2 : rule -> option db) (frz : db) (rl : list rule) (l2 : db) (ch : bool) (nd1 nd2 : list fact),
    StronglySorted flt frz -> (forall f, In f frz -> frozen f = true) ->
    StronglySorted flt l2 -> (forall f, In f l2 -> frozen f = false) ->
    (forall f, In f nd1 <-> In f nd2) -> (forall f, In f nd2 -> frozen f = false) ->
    (forall r, In r rl ->
       (c1 r = None /\ c2 r = None) \/
       exists x1 x2, c1 r = Some x1 /\ c2 r = Some x2 /\ (forall f, In f x1 <-> In f x2) /\
                     (forall f, In f x2 -> frozen f = false)) ->
    let r1 := fold_left (sn_step c1) rl (fst (merge l2 frz), ch, nd1) in
    let r2 := fold_left (sn_step c2) rl (l2, ch, nd2) in
    fst (fst r1) = fst (merge (fst (fst r2)) frz) /\ snd (fst r1) = snd (fst r2) /\
    (forall f, In f (snd r1) <-> In f (snd r2)) /\ (forall f, In f (snd r2) -> frozen f = false) /\
    StronglySorted flt (fst (fst r2)) /\ (forall f, In f (fst (fst r2)) -> frozen f = false).
  Proof.
    intros c1 c2 frz rl. induction rl as [|r rl IH]; intros l2 ch nd1 nd2 Sf Hf S2 H2 Hnd Hnd2 Hc;
      cbv zeta; cbn [fold_left]; [cbn [fst snd]; repeat split; auto; apply Hnd |].
    destruct (Hc r (or_introl eq_refl)) as [[E1 E2] | [x1 [x2 [E1 [E2 [Hx Hx2]]]]]].
    - assert (S1 : sn_step c1 (fst (merge l2 frz), ch, nd1) r = (fst (merge l2 frz), ch, nd1))
        by (unfold sn_step; rewrite E1; reflexivity).
      assert (S2' : sn_step c2 (l2, ch, nd2) r = (l2, ch, nd2)) by (unfold sn_step; rewrite E2; reflexivity).
      rewrite S1, S2'. apply IH; auto. intros r' Hr'. apply Hc. right. exact Hr'.
    - set (out := norm x2).
      assert (Hn : norm x1 = out) by (apply norm_ext; exact Hx).
      destruct (norm_spec x2) as [Hout So]. fold out in Hout, So.
      assert (Ho : forall f, In f out -> frozen f = false) by (intros f H; apply Hx2, Hout, H).
      pose proof (merge_sorted l2 frz S2 Sf) as SL.
      destruct (merge_split out l2 frz So S2 Sf Ho Hf) as [M1 M2].
      assert (S1 : sn_step c1 (fst (merge l2 frz), ch, nd1) r =
                   (fst (merge (fst (merge out l2)) frz), ch || snd (merge out l2),
                    fresh out (fst (merge l2 frz)) ++ nd1)).
      { unfold sn_step. rewrite E1, Hn. rewrite <- M1, <- M2.
        destruct (merge out (fst (merge l2 frz))). reflexivity. }
      assert (S2' : sn_step c2 (l2, ch, nd2) r = (fst (merge out l2), ch || snd (merge out l2), fresh out l2 ++ nd2)).
      { unfold sn_step. rewrite E2. fold out. destruct (merge out l2). reflexivity. }
      rewrite S1, S2'.
      destruct (merge_spec out l2) as [IO _].
      apply IH; auto.
      + apply merge_sorted; auto.
      + intros f H. apply IO in H as [H | H]; auto.
      + intros f. rewrite !in_app_iff, (fresh_iff _ _ _ So SL), (fresh_iff _ _ _ So S2), Hnd.
        destruct (merge_spec l2 frz) as [IL _]. rewrite IL.
        split; intros [[Hfo Hfn] | H]; auto; left; split; auto.
        intros [H | H]; [apply Hfn; exact H |]. specialize (Ho f Hfo). specialize (Hf f H). congruence.
      + intros f H. apply in_app_or in H as [H | H]; auto. apply Ho. eapply fresh_incl. exact H.
      + intros r' Hr'. apply Hc. right. exact Hr'.
  Qed.
End Split.

Lemma sat_split_eq : forall rs rels ix (frz : db) fuel delta1 delta2 (own : db),
  reads_own rs = true ->
  (forall x, In x rels -> frozen_rel rs x = true) ->
  (forall x, In x (ix_srels ix) -> frozen_rel rs x = true) -> ix_ok rels ix frz ->
  StronglySorted flt frz -> (forall f, In f frz -> frozen_rel rs (fst f) = true) ->
  StronglySorted flt own -> (forall f, In f own -> frozen_rel rs (fst f) = false) ->
  delta_rel rs delta1 delta2 ->
  sat_loop fuel rels ix rs frz delta1 (fst (merge own frz)) = sat_split fuel rels ix rs frz delta2 own.
Proof.
  intros rs rels ix frz fuel. induction fuel as [|n IH]; intros delta1 delta2 own Hro Hr Hsr Hix Sf Hf So Ho Hd;
    [reflexivity |]. unfold delta_rel in Hd.
  cbn [sat_loop sat_split]. unfold apply_all_sn.
  set (D := fst (merge own frz)).
  destruct (merge_spec own frz) as [ID _]. fold D in ID.
  assert (HfD : forall f, frozen_rel rs (fst f) = true -> (In f D <-> In f frz)).
  { intros f Hz. rewrite ID. split; [intros [H | H]; auto | auto].
    specialize (Ho f H). congruence. }
  assert (HixD : ix_ok rels ix D) by exact (ix_ok_frozen rs rels ix frz D Hr Hsr Hix HfD).
  assert (HixO : ix_ok rels ix (own ++ frz)).
  { apply (ix_ok_frozen rs rels ix frz (own ++ frz) Hr Hsr Hix). intros f Hz. rewrite in_app_iff.
    split; [intros [H | H]; auto | auto].
    specialize (Ho f H). congruence. }
  assert (HDO : forall f, In f D <-> In f (own ++ frz)) by (intros f; rewrite ID, in_app_iff; tauto).
  assert (Hc : forall r, In r rs ->
     (contrib rels ix rs frz delta1 D r = None /\ contrib rels ix rs frz delta2 (own ++ frz) r = None) \/
     exists x1 x2, contrib rels ix rs frz delta1 D r = Some x1 /\
                   contrib rels ix rs frz delta2 (own ++ frz) r = Some x2 /\
                   (forall f, In f x1 <-> In f x2) /\ (forall f, In f x2 -> frozen_rel rs (fst f) = false)).
  { intros r Hrr. unfold contrib.
    destruct delta1 as [a|], delta2 as [b|]; try contradiction.
    - destruct Hd as [Hab Hb]. destruct (body_frozen rs r); [left; auto |]. right.
      destruct (linear rs r).
      + assert (Ha' : ix_ok rels ix (a ++ frz)).
        { apply (ix_ok_frozen rs rels ix frz (a ++ frz) Hr Hsr Hix). intros f Hz. rewrite in_app_iff.
          split; [intros [H | H]; auto | auto].
          apply Hab, Hb in H. congruence. }
        assert (Hb' : ix_ok rels ix (b ++ frz)).
        { apply (ix_ok_frozen rs rels ix frz (b ++ frz) Hr Hsr Hix). intros f Hz. rewrite in_app_iff.
          split; [intros [H | H]; auto | auto].
          apply Hb in H. congruence. }
        eexists. eexists. split; [reflexivity |]. split; [reflexivity |]. split.
        * apply fast_out_same; auto. intros f. rewrite !in_app_iff, Hab. tauto.
        * intros f H. apply (fast_out_iff _ _ _ _ _ Hb') in H. eapply frozen_heads; eauto.
      + eexists. eexists. split; [reflexivity |]. split; [reflexivity |]. split.
        * apply fast_out_same; auto.
        * intros f H. apply (fast_out_iff _ _ _ _ _ HixO) in H. eapply frozen_heads; eauto.
    - right. eexists. eexists. split; [reflexivity |]. split; [reflexivity |]. split.
      + apply fast_out_same; auto.
      + intros f H. apply (fast_out_iff _ _ _ _ _ HixO) in H. eapply frozen_heads; eauto. }
  destruct (fold_split rs (contrib rels ix rs frz delta1 D) (contrib rels ix rs frz delta2 (own ++ frz))
              frz rs own false [] [] Sf Hf So Ho (fun f => iff_refl _) (fun f H => match H with end) Hc)
    as [F1 [F2 [F3 [F4 [F5 F6]]]]].
  cbn zeta in *. fold D in F1, F2, F3. revert F1 F2 F3 F4 F5 F6.
  destruct (fold_left (sn_step (contrib rels ix rs frz delta1 D)) rs (D, false, [])) as [[l1 ch1] nd1].
  destruct (fold_left (sn_step (contrib rels ix rs frz delta2 (own ++ frz))) rs (own, false, [])) as [[l2 ch2] nd2].
  simpl. intros F1 F2 F3 F4 F5 F6. subst ch1 l1. rewrite Hro. simpl.
  destruct ch2; [| reflexivity].
  apply IH; auto; unfold delta_rel; split; auto.
Qed.

Lemma sorted_filter : forall (p : fact -> bool) (l : db), StronglySorted flt l -> StronglySorted flt (filter p l).
Proof.
  intros p l S. induction S as [|a l S IH F]; simpl; [constructor |].
  destruct (p a); [| exact IH]. constructor; [exact IH |].
  rewrite Forall_forall in *. intros x Hx. apply filter_In in Hx as [Hx _]. auto.
Qed.

Theorem saturate_eq : forall fuel rs d, saturate fuel rs d = saturate_ref fuel rs d.
Proof.
  intros fuel rs d. unfold saturate. rewrite !filter_rel_eq1.
  set (rels := stratum_ix_rels rs).
  set (srels := stratum_rd_rels rs).
  assert (Hfr : forall x, In x rels -> frozen_rel rs x = true).
  { intros x Hx. unfold rels, stratum_ix_rels in Hx. apply filter_In in Hx. tauto. }
  assert (Hfs : forall x, In x (ix_srels (build_index rels srels d)) -> frozen_rel rs x = true).
  { intros x Hx. unfold srels, stratum_rd_rels in Hx. apply filter_In in Hx. tauto. }
  assert (Hix : ix_ok rels (build_index rels srels d) d).
  { apply build_index_ok. intros x Hx. apply mem_iff in Hx. apply mem_iff.
    unfold rels, stratum_ix_rels in Hx. unfold srels, stratum_rd_rels.
    apply filter_In in Hx as [Hx Hz]. apply filter_In. split; [| exact Hz].
    apply in_flat_map in Hx as [r [Hr Hx]]. apply in_flat_map. exists r. split; auto.
    eapply ix_rels_body. exact Hx. }
  assert (Hfrz : forall f, In f (filter (fun f => frozen_rel rs (fst f)) d) <->
                          In f d /\ frozen_rel rs (fst f) = true) by (intros f; apply filter_In).
  destruct (reads_own rs) eqn:Hro.
  - destruct (sorted_b d) eqn:Hs; [| reflexivity].
    apply sorted_b_sorted in Hs. cbv beta.
    set (ix0 := build_index rels srels d) in *.
    set (frz := filter (fun f => frozen_rel rs (fst f)) d) in *.
    set (own := filter (fun f => negb (frozen_rel rs (fst f))) d).
    assert (Sfrz : StronglySorted flt frz) by (apply sorted_filter; exact Hs).
    assert (Sown : StronglySorted flt own) by (apply sorted_filter; exact Hs).
    assert (Hd : fst (merge own frz) = d).
    { apply fsorted_unique; [apply merge_sorted; auto | exact Hs |].
      intros f. destruct (merge_spec own frz) as [I _]. rewrite I. unfold own, frz. rewrite !filter_In.
      destruct (frozen_rel rs (fst f)); simpl; tauto. }
    transitivity (sat_loop fuel rels ix0 rs frz None d).
    + rewrite <- Hd. symmetry. apply sat_split_eq; auto.
      * apply (ix_ok_frozen rs rels ix0 d frz Hfr Hfs Hix). intros f Hz. unfold frz. rewrite filter_In. tauto.
      * intros f H. unfold frz in H. apply filter_In in H. tauto.
      * intros f H. unfold own in H. apply filter_In in H as [_ H]. apply negb_true_iff. exact H.
      * exact I.
    + apply sat_loop_eq; auto; try (intros dl H; discriminate).
  - apply sat_loop_eq; auto.
    + intros H. congruence.
    + intros H. congruence.
    + intros dl H. discriminate.
Qed.

(** ** Strata over a relation map compute [run_strata] *)

Lemma rm_get_merge : forall m kr k f,
  In f (rm_get (rm_merge m kr) k) <-> (fst kr = k /\ In f (snd kr)) \/ In f (rm_get m k).
Proof.
  intros m [k0 fs] k f. unfold rm_merge. cbn [fst snd]. unfold rm_get at 1. rewrite RMapF.add_o.
  destruct (RMap.E.eq_dec k0 k) as [He | Hne].
  - unfold RMap.E.eq, RelKeyOTF.eq in He. subst k0. cbn [fst].
    rewrite (proj1 (merge_spec fs (rm_get m k))). tauto.
  - unfold rm_get. split; [auto |]. intros [[He _] | H]; [| exact H].
    exfalso. apply Hne. exact He.
Qed.

Lemma rm_fold_merge : forall L m, rm_wf m ->
  rm_wf (fold_left rm_merge L m) /\
  forall k f, In f (rm_get (fold_left rm_merge L m) k) <->
              (exists fs, In (k, fs) L /\ In f fs) \/ In f (rm_get m k).
Proof.
  induction L as [|kr L IH]; intros m Hm; cbn [fold_left].
  - split; [exact Hm |]. intros k f. split; [auto | intros [[fs [[] _]] | H]; exact H].
  - assert (Wm : rm_wf (rm_merge m kr)) by (unfold rm_merge; apply rm_wf_none; exact Hm).
    destruct (IH (rm_merge m kr) Wm) as [W I]. split; [exact W |].
    intros k f. rewrite I, rm_get_merge. destruct kr as [k0 fs0]. cbn [fst snd]. split.
    + intros [[fs [H1 H2]] | [[<- H] | H]].
      * left. exists fs. simpl. auto.
      * left. exists fs0. simpl. auto.
      * right. exact H.
    + intros [[fs [[H1 | H1] H2]] | H].
      * injection H1 as <- <-. right. left. auto.
      * left. exists fs. auto.
      * right. right. exact H.
Qed.

Lemma rm_add_ok : forall m d nd d', rm_ok m d -> (forall f, In f d' <-> In f d \/ In f nd) ->
  rm_ok (rm_add nd m) d'.
Proof.
  intros m d nd d' [W H] Hd. unfold rm_add.
  destruct (rm_fold_merge (key_runs rel_key (norm nd)) m W) as [W' I]. split; [exact W' |].
  intros r f. rewrite I, key_runs_spec, H, Hd, (proj1 (norm_spec nd)). unfold rel_key. split.
  - intros [[Hf Hk] | [Hf Hr]]; [injection Hk as Hk; auto | auto].
  - intros [[Hf | Hf] Hr]; [right; auto | left; rewrite Hr; auto].
Qed.

(** When every relation a body reads is in [srels], its evaluation does not
    look at the database passed for the other relations. *)
Lemma cands_cov : forall rels srels ix d1 d2 E r ps, mem r srels = true ->
  cands rels srels ix d1 E r ps = cands rels srels ix d2 E r ps.
Proof. intros rels srels ix d1 d2 E r ps H. unfold cands. rewrite H. reflexivity. Qed.

Lemma eval_body_ix_cov : forall rels srels ix d1 d2 ls E,
  (forall x, In x (body_rels ls) -> mem x srels = true) ->
  eval_body_ix rels srels ix d1 ls E = eval_body_ix rels srels ix d2 ls E.
Proof.
  intros rels srels ix d1 d2. induction ls as [|l ls IH]; intros E H; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [eval_body_ix body_rels] in *.
  - rewrite (cands_cov rels srels ix d1 d2 E r ps (H r (or_introl eq_refl))).
    apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
    destruct (match_pats E ps (snd f)) as [E1|]; [| reflexivity].
    apply IH. intros x Hx. apply H. right. exact Hx.
  - rewrite (cands_cov rels srels ix d1 d2 E r ps (H r (or_introl eq_refl))).
    destruct (existsb (matches E r ps) (cands rels srels ix d2 E r ps)); [reflexivity |].
    apply IH. intros x Hx. apply H. right. exact Hx.
  - destruct (eval E e); [apply IH; exact H | reflexivity].
  - destruct (eval E e) as [[]|]; try reflexivity. destruct b; [apply IH; exact H | reflexivity].
  - destruct (eval E e); [apply flat_map_ext; intros w; apply IH; exact H | reflexivity].
Qed.

(** A rule's output through a relation map of the database is its output. *)
Lemma flat_out_iff : forall m d r f, rm_ok m d -> (In f (flat_out m r) <-> In f (rule_out d r)).
Proof.
  intros m d r f Hm. unfold flat_out, rule_out. destruct (copy_of r) as [[x n]|].
  - unfold copy_out. destruct Hm as [W H]. rewrite filter_In, filter_rel_eq, filter_In, H.
    rewrite andb_true_iff, String.eqb_eq. tauto.
  - rewrite apply_rule_of. apply rule_of_ext. intros E.
    rewrite (eval_body_ix_cov _ _ _ [] d) by (intros x Hx; apply mem_iff; exact Hx).
    rewrite (eval_body_ix_iff (ix_rels [] (body r)) (body_rels (body r)) (mk_index m []) d
               (rm_ix_ok _ _ _ m d Hm)).
    symmetry. apply sols_iff.
Qed.

Lemma saturate_ref_sorted : forall fuel rs d d', StronglySorted flt d ->
  saturate_ref fuel rs d = Some d' -> StronglySorted flt d'.
Proof.
  induction fuel as [|n IH]; intros rs d d' Sd H; cbn [saturate_ref] in H; [discriminate |].
  pose proof (proj1 (proj2 (proj2 (apply_all_spec d rs d))) Sd) as S.
  destruct (apply_all d rs d) as [d1 ch]. cbn [fst] in S.
  destruct (negb (reads_own rs)); [injection H as <-; exact S |].
  destruct ch; [eapply IH; eauto | injection H as <-; exact Sd].
Qed.

(** Saturation keeps every fact and adds only facts of the stratum's own relations. *)
Lemma saturate_ref_grow : forall fuel rs d d', saturate_ref fuel rs d = Some d' ->
  (forall f, In f d -> In f d') /\
  (forall x vs, frozen_rel rs x = true -> In (x, vs) d' -> In (x, vs) d).
Proof.
  induction fuel as [|n IH]; intros rs d d' H; cbn [saturate_ref] in H; [discriminate |].
  pose proof (frozen_same rs d) as Fz.
  pose proof (proj1 (apply_all_spec d rs d)) as A.
  destruct (apply_all d rs d) as [d1 ch]. cbn [fst] in Fz, A.
  assert (G1 : forall f, In f d -> In f d1) by (intros f Hf; apply A; auto).
  destruct (negb (reads_own rs)).
  - injection H as <-. split; [exact G1 |]. intros x vs Hx Hin. apply (Fz x vs Hx). exact Hin.
  - destruct ch.
    + destruct (IH rs d1 d' H) as [G2 F2]. split; [auto |].
      intros x vs Hx Hin. apply (Fz x vs Hx). apply F2; auto.
    + injection H as <-. split; auto.
Qed.

(** The database the kept-aside facts stand for. *)
Lemma pend_db : forall d0 pend d, StronglySorted flt d0 -> StronglySorted flt d ->
  (forall f, In f d <-> In f d0 \/ In f pend) -> fst (merge (norm pend) d0) = d.
Proof.
  intros d0 pend d S0 Sd Hd. apply fsorted_unique; [apply merge_sorted; [apply (proj2 (norm_spec _)) | exact S0] | exact Sd |].
  intros f. rewrite (proj1 (merge_spec _ _)), (proj1 (norm_spec _)), Hd. tauto.
Qed.

Theorem run_strata_p_spec : forall fuel ss d0 pend m d,
  StronglySorted flt d0 -> StronglySorted flt d -> (forall f, In f d <-> In f d0 \/ In f pend) ->
  rm_ok m d ->
  match run_strata_p fuel ss d0 pend m with
  | Some (d', m') => run_strata fuel ss d = Some d' /\ rm_ok m' d'
  | None => run_strata fuel ss d = None
  end.
Proof.
  intros fuel ss. induction ss as [|s ss IH]; intros d0 pend m d S0 Sd Hd Hm; cbn [run_strata_p run_strata].
  - rewrite (pend_db d0 pend d S0 Sd Hd). auto.
  - rewrite (pend_db d0 pend d S0 Sd Hd).
    destruct (reads_own s) eqn:Hro.
    + destruct (saturate fuel s d) as [d'|] eqn:Hs; [| reflexivity].
      assert (Sd' : StronglySorted flt d') by (rewrite saturate_eq in Hs; eapply saturate_ref_sorted; eauto).
      apply IH; auto.
      * intros f. simpl. tauto.
      * apply (rm_add_ok m d _ d' Hm). intros f. rewrite filter_rel_eq1, filter_In.
        rewrite saturate_eq in Hs. destruct (saturate_ref_grow fuel s d d' Hs) as [G F].
        destruct f as [x vs]. cbn [fst]. split.
        -- intros H. destruct (mem x (heads s)) eqn:Hx; [right; auto |].
           left. apply F; [unfold frozen_rel; rewrite Hx; reflexivity | exact H].
        -- intros [H | [H _]]; [apply G; exact H | exact H].
    + rewrite saturate_eq. destruct fuel as [|n]; [reflexivity |]. cbn [saturate_ref].
      destruct (apply_all_spec d s d) as [A [_ [B _]]].
      destruct (apply_all d s d) as [d' ch] eqn:Ha. cbn [fst] in A, B. rewrite Hro. cbn [negb].
      set (m1 := rm_index (rules_ix_rels s) m).
      assert (Hm1 : rm_ok m1 d) by (apply rm_index_ok; exact Hm).
      set (out := flat_map (flat_out m1) s).
      assert (Hout : forall f, In f out <-> In f (flat_map (apply_rule d) s)).
      { intros f. unfold out. rewrite !in_flat_map. split; intros [r [Hr Hf]]; exists r; split; auto.
        - apply rule_out_iff. apply (flat_out_iff m1 d r f Hm1). exact Hf.
        - apply (flat_out_iff m1 d r f Hm1). apply rule_out_iff. exact Hf. }
      assert (Hd' : forall f, In f d' <-> In f d \/ In f out) by (intros f; rewrite A, Hout; tauto).
      apply IH; [exact S0 | apply B; exact Sd | |].
      * intros f. rewrite Hd', in_app_iff, Hd. tauto.
      * apply (rm_add_ok m1 d out d' Hm1). exact Hd'.
Qed.

Theorem strata_m_spec : forall fuel ss d0,
  match strata_m fuel ss d0 with
  | Some (d, m) => run_strata fuel ss d0 = Some d /\ rm_ok m d
  | None => run_strata fuel ss d0 = None
  end.
Proof.
  intros fuel ss d0. unfold strata_m. destruct (sorted_b d0) eqn:Hs.
  - apply sorted_b_sorted in Hs. apply run_strata_p_spec; auto.
    + intros f. simpl. tauto.
    + apply build_rmap_ok.
  - destruct (run_strata fuel ss d0) as [d|]; [| reflexivity]. split; [reflexivity | apply build_rmap_ok].
Qed.

(** ** The next state through one relation map is [apply_all]'s *)

Lemma fold_merge_ext : forall (g1 g2 : rule -> db) L st, (forall r, norm (g1 r) = norm (g2 r)) ->
  fold_left (fun (st : db * bool) r =>
    let (l, ch) := st in let (l', ch') := merge (norm (g1 r)) l in (l', orb ch ch')) L st =
  fold_left (fun (st : db * bool) r =>
    let (l, ch) := st in let (l', ch') := merge (norm (g2 r)) l in (l', orb ch ch')) L st.
Proof.
  intros g1 g2 L. induction L as [|r L IH]; intros st H; [reflexivity |].
  cbn [fold_left]. destruct st as [l ch]. rewrite (H r). apply IH. exact H.
Qed.

Theorem next_state_m_eq : forall rs d m, rm_ok m d -> next_state_m rs m = fst (apply_all d rs []).
Proof.
  intros rs d m Hm. unfold next_state_m. cbv zeta.
  assert (Hm1 : rm_ok (rm_index (rules_ix_rels rs) m) d) by (apply rm_index_ok; exact Hm).
  rewrite (fold_merge_ext (flat_out (rm_index (rules_ix_rels rs) m)) (rule_out d))
    by (intros r; apply norm_ext; intros f; apply flat_out_iff; exact Hm1).
  change (fst (apply_all d (RuleSort.sort rs) []) = fst (apply_all d rs [])).
  destruct (apply_all_spec d (RuleSort.sort rs) []) as [A1 [_ [B1 _]]].
  destruct (apply_all_spec d rs []) as [A2 [_ [B2 _]]].
  apply fsorted_unique; [apply B1; constructor | apply B2; constructor |].
  intros f. rewrite A1, A2, !in_flat_map.
  pose proof (RuleSort.Permuted_sort rs) as P.
  split; intros [H | [r [Hr Hf]]]; auto; right; exists r; split; auto.
  - apply (Permutation_in r (Permutation_sym P) Hr).
  - apply (Permutation_in r P Hr).
Qed.

(** [tick] computes the reference reaction: strata by [run_strata], the next
    state by [apply_all]. Proofs about ticks start from this. *)
Theorem tick_eq : forall fuel p state inputs, tick fuel p state inputs =
  match run_strata fuel (strata p) (add_facts inputs state) with
  | Some d =>
      let outs := outputs (decls p) d in
      let state' := fst (apply_all d (next_rules p) []) in
      Some (state', outs)
  | None => None
  end.
Proof.
  intros fuel p state inputs. unfold tick.
  pose proof (strata_m_spec fuel (strata p) (add_facts inputs state)) as H.
  destruct (strata_m fuel (strata p) (add_facts inputs state)) as [[d m]|].
  - destruct H as [H1 H2]. rewrite H1. rewrite (next_state_m_eq _ _ _ H2). reflexivity.
  - rewrite H. reflexivity.
Qed.

Lemma saturate_ok : forall fuel D rs d d',
  (forall r, In r rs -> check_rule D r = true) -> db_ok D d ->
  saturate fuel rs d = Some d' -> db_ok D d'.
Proof. intros. rewrite saturate_eq in *. eapply saturate_ref_ok; eauto. Qed.

Lemma run_strata_ok : forall fuel D ss d d',
  (forall r, In r (concat ss) -> check_rule D r = true) -> db_ok D d ->
  run_strata fuel ss d = Some d' -> db_ok D d'.
Proof.
  induction ss as [|s ss IH]; simpl; intros d d' Hrs Hd Hr.
  - inversion Hr; subst; auto.
  - destruct (saturate fuel s d) as [d1|] eqn:Hs; try discriminate.
    apply (IH d1 d'); [| | exact Hr].
    + intros r Hin. apply Hrs. apply in_or_app. auto.
    + apply (saturate_ok fuel D s d d1); [| exact Hd | exact Hs].
      intros r Hin. apply Hrs. apply in_or_app. auto.
Qed.

(** Facts produced by [@next] rules belong to [state] relations. *)
Lemma next_rules_state : forall D rs d f,
  (forall r, In r rs -> check_rule D r = true /\ rwhen r = Next) ->
  In f (flat_map (apply_rule d) rs) -> has_role D State f = true.
Proof.
  intros D rs d f Hrs Hf.
  apply in_flat_map in Hf as [r [Hr Hf]].
  destruct (Hrs r Hr) as [Hc Hw].
  unfold has_role. rewrite (apply_rule_head _ _ _ Hf).
  unfold check_rule in Hc.
  destruct (find_decl D (head r)) as [dcl|]; try discriminate.
  destruct (check_body D [] (body r)); try discriminate.
  apply andb_true_iff in Hc as [Hro _]. rewrite Hw in Hro.
  destruct (rrole dcl); try discriminate. reflexivity.
Qed.

(** ** Main theorem *)

Theorem tick_sound : forall fuel p st inp st' out,
  wf_prog p = true ->
  db_ok (decls p) st -> db_ok (decls p) inp ->
  tick fuel p st inp = Some (st', out) ->
  db_ok (decls p) st' /\ db_ok (decls p) out /\
  (forall f, In f st' -> has_role (decls p) State f = true) /\
  (forall f, In f out -> has_role (decls p) Output f = true).
Proof.
  unfold wf_prog. intros fuel p st inp st' out Hwf Hst Hinp Ht. rewrite tick_eq in Ht.
  repeat rewrite andb_true_iff in Hwf.
  destruct Hwf as [[[[Hnow _] Hnext] Hnextw] _].
  rewrite forallb_forall in Hnow, Hnext, Hnextw.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|] eqn:Hr;
    try discriminate.
  inversion Ht; subst st' out; clear Ht. rewrite outputs_eq.
  assert (Hd : db_ok (decls p) d).
  { apply (run_strata_ok fuel _ (strata p) (add_facts inp st) d Hnow); [| exact Hr].
    apply db_ok_add_facts; auto. }
  assert (Hnr : forall r, In r (next_rules p) ->
                  check_rule (decls p) r = true /\ rwhen r = Next).
  { intros r Hin. split; auto. specialize (Hnextw r Hin).
    destruct (rwhen r); congruence. }
  repeat split.
  - apply db_ok_apply_all; auto using db_ok_nil.
  - intros f Hf. apply filter_In in Hf as [Hf _]. auto.
  - intros f Hf. apply (proj1 (apply_all_spec d (next_rules p) [])) in Hf as [[] | Hf].
    eapply next_rules_state; eauto.
  - intros f Hf. apply filter_In in Hf as [_ Hf]. auto.
Qed.
