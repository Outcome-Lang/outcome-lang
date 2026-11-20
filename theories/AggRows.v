(** * The rows a served aggregate stratum leaves, without listing them

    [AggTick] serves a collect stratum and the fold stratum after it from a
    group store. What it puts in the map must be exactly what evaluating
    the stratum would ([IdMap.irun]): the relation's sorted facts. Those
    are left unlisted here: the entry's rows are a deferred [Rows] whose
    list is built only when something reads it ([iput]), and the question
    the run asks of every re-evaluated stratum, whether its head's facts
    changed, is answered from the stores alone: the rows in the map were
    listed from an earlier store, the two stores differ only at the group
    keys a tick's delta touched since ([a_same_ok], [h_same_ok]), so only
    those groups are compared. A one-row change then costs a few map
    operations whatever the size of the groups or their number. *)

From Stdlib Require Import List String Bool Arith Lia ZArith Permutation Sorting.Sorted SetoidList.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan IvmTick IdMap PLocal SecondaryIndex SparseIndex SecondaryPatch AggMaint.
Import ListNotations.
Open Scope list_scope.

(** ** Adding the facts of one relation *)

Lemma merge_nil_r : forall a, fst (merge a []) = a.
Proof. intros [|x a]; rewrite merge_eq; reflexivity. Qed.

(** What [iadd] does with facts all of relation [r]: one run, merged into
    [r]'s entry. *)
Definition iput (T : itab) (M : imap) (r : rel) (fs : db) : itab * imap :=
  iset T M r (Rows (fst (merge (norm fs) (ientry_facts (ifind T M r)))), None).

Lemma norm_nil_iff : forall fs, norm fs = [] <-> fs = [].
Proof.
  intros fs. split; intros H.
  - destruct fs as [|f fs]; [reflexivity |]. exfalso.
    assert (Hin : In f (norm (f :: fs))) by (apply (proj1 (norm_spec _)); left; reflexivity).
    rewrite H in Hin. destruct Hin.
  - subst. reflexivity.
Qed.

Lemma iadd_one : forall fs r T M, fs <> [] -> (forall f, In f fs -> fst f = r) -> iadd fs (T, M) = iput T M r fs.
Proof.
  intros fs r T M Hn H. unfold iadd, iput.
  assert (Hne : norm fs <> []) by (intros E; apply Hn, norm_nil_iff, E).
  assert (Hr : forall g, In g (norm fs) -> fst g = r) by (intros g Hg; rewrite (proj1 (norm_spec fs)) in Hg; exact (H g Hg)).
  destruct (norm fs) as [|f l] eqn:E; [congruence |].
  transitivity (fold_left imerge [(VStr r, f :: l)] (T, M)); [f_equal; apply key_runs_one, Hr | reflexivity].
Qed.

Lemma iadd_nil : forall st, iadd [] st = st.
Proof. intros st. reflexivity. Qed.

(** ** Entries a step leaves alone *)

Lemma key_runs_ne : forall key d k l, In (k, l) (key_runs key d) -> l <> [].
Proof.
  intros key d. induction d as [|f d IH]; intros k l H; [rewrite key_runs_nil in H; destruct H |].
  rewrite key_runs_cons in H. destruct (key_runs key d) as [|[k0 fs0] rs] eqn:R.
  - destruct H as [E | []]. injection E as _ <-. discriminate.
  - destruct (value_cmp (key f) k0).
    + destruct H as [E | H]; [injection E as _ <-; discriminate |]. exact (IH k l (or_intror H)).
    + destruct H as [E | H]; [injection E as _ <-; discriminate |]. exact (IH k l H).
    + destruct H as [E | H]; [injection E as _ <-; discriminate |]. exact (IH k l H).
Qed.

Lemma rm_add_other : forall fs m r, (forall f, In f fs -> fst f <> r) ->
  RMap.find (VStr r) (rm_add fs m) = RMap.find (VStr r) m.
Proof.
  intros fs m r H. unfold rm_add.
  assert (Hk : forall k l, In (k, l) (key_runs rel_key (norm fs)) -> k <> VStr r).
  { intros k l Hin Ek. destruct l as [|f l]; [exact (key_runs_ne _ _ _ _ Hin eq_refl) |].
    assert (Hf : In f (norm fs) /\ rel_key f = k) by (apply key_runs_spec; exists (f :: l); split; [exact Hin | left; reflexivity]).
    destruct Hf as [Hf Ek']. rewrite (proj1 (norm_spec fs)) in Hf. apply (H f Hf).
    rewrite Ek in Ek'. unfold rel_key in Ek'. injection Ek' as Ek'. exact Ek'. }
  revert m Hk. generalize (key_runs rel_key (norm fs)) as l.
  induction l as [|[k l0] rs IH]; intros m Hk; [reflexivity |].
  cbn [fold_left]. rewrite IH; [| intros k' l' Hin; apply (Hk k' l'); right; exact Hin].
  unfold rm_merge. cbn [fst snd]. rewrite RMapF.add_neq_o; [reflexivity |].
  intros E. apply (Hk k l0 (or_introl eq_refl)). exact E.
Qed.

Lemma rm_get_add_other : forall fs m r, (forall f, In f fs -> fst f <> r) ->
  rm_get (rm_add fs m) (VStr r) = rm_get m (VStr r).
Proof. intros fs m r H. unfold rm_get. rewrite (rm_add_other fs m r H). reflexivity. Qed.

(** A stratum changes only its heads' facts. *)
Lemma stratum_m_other : forall fuel s m m1 x, keyed m ->
  stratum_m fuel (splan_of s) m = Some m1 -> ~ In x (heads s) ->
  rm_get m1 (VStr x) = rm_get m (VStr x).
Proof.
  intros fuel s m m1 x K Hs Hx. unfold stratum_m in Hs. cbn [sp_own sp_rules sp_all sp_heads splan_of] in Hs.
  destruct (reads_own s).
  - destruct (saturate _ _ _) as [ds|]; [| discriminate]. injection Hs as <-.
    apply rm_get_add_other. intros f Hf E. apply filter_rel_in in Hf as [_ Hm]. subst x.
    apply Hx, mem_iff, Hm.
  - destruct fuel; [discriminate |]. injection Hs as <-.
    rewrite rm_get_add_other, rm_get_sp_index; [reflexivity |].
    intros f Hf E. apply in_flat_map in Hf as [r [Hr Hf]].
    apply flat_out_head in Hf; [| apply keyed_sp_index, K]. subst x. apply Hx. rewrite Hf. apply in_map, Hr.
Qed.

(** ** Comparing two stores at the groups that may differ *)

Definition gsame (o1 o2 : option grp) : bool :=
  match o1, o2 with
  | None, None => true
  | Some g1, Some g2 => Nat.eqb (g_n g1) (g_n g2) && ValueSet.equal (g_set g1) (g_set g2)
  | _, _ => false
  end.

Lemma vs_equal_elements : forall s1 s2, ValueSet.equal s1 s2 = true <-> ValueSet.elements s1 = ValueSet.elements s2.
Proof.
  intros s1 s2. rewrite ValueSet.equal_spec. split.
  - intros E. apply sorted_unique; [apply vs_elements_sorted | apply vs_elements_sorted |].
    intros x. rewrite !vs_elements_in. apply E.
  - intros E x. rewrite <- !vs_elements_in, E. reflexivity.
Qed.

Definition gelems (o : option grp) : option (list value) := option_map (fun g => ValueSet.elements (g_set g)) o.

Lemma gsame_iff : forall p o1 o2, (forall g, o1 = Some g -> g_wf p g) -> (forall g, o2 = Some g -> g_wf p g) ->
  gsame o1 o2 = true <-> gelems o1 = gelems o2.
Proof.
  intros p [g1|] [g2|] H1 H2; cbn [gsame gelems option_map]; try (split; [discriminate | intros E; discriminate]); [| tauto].
  destruct (H1 g1 eq_refl) as [_ [N1 _]]. destruct (H2 g2 eq_refl) as [_ [N2 _]].
  rewrite andb_true_iff, Nat.eqb_eq, vs_equal_elements. split.
  - intros [_ E]. rewrite E. reflexivity.
  - intros E. injection E as E. split; [rewrite N1, N2, E; reflexivity | exact E].
Qed.

Definition a_same (g G : gmap) (keys : list value) : bool :=
  forallb (fun kv => gsame (VMap.find kv g) (VMap.find kv G)) keys.

Lemma facts_eqb_iff : forall a b, facts_eqb a b = true <-> a = b.
Proof. intros a b. split; [apply facts_eqb_eq | intros <-; apply facts_eqb_refl_local]. Qed.

Lemma norm_eq_iff : forall l1 l2, norm l1 = norm l2 <-> (forall f, In f l1 <-> In f l2).
Proof.
  intros l1 l2. split.
  - intros E f. rewrite <- (proj1 (norm_spec l1)), <- (proj1 (norm_spec l2)), E. reflexivity.
  - apply norm_ext.
Qed.

Lemma in_render_a : forall A G f, In f (render_a A G) <->
  exists kv g, VMap.find kv G = Some g /\ f = (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g))]).
Proof.
  intros A G f. unfold render_a. rewrite in_map_iff. split.
  - intros [[kv g] [Ef Hin]]. apply vmap_in_elements in Hin. exists kv, g. split; [exact Hin | symmetry; exact Ef].
  - intros [kv [g [F Ef]]]. exists (kv, g). split; [symmetry; exact Ef | apply vmap_in_elements, F].
Qed.

Lemma list_to_value_inj : forall a b, list_to_value a = list_to_value b -> a = b.
Proof. intros a b E. rewrite <- (elems_list_to_value a), <- (elems_list_to_value b), E. reflexivity. Qed.

(** Two well-formed stores agreeing outside [keys] list the same collect
    facts exactly when they agree at [keys]. *)
Lemma a_same_ok : forall A p g G keys, gmap_wf p g -> gmap_wf p G ->
  (forall kv, ~ In kv keys -> VMap.find kv g = VMap.find kv G) ->
  a_same g G keys = facts_eqb (norm (render_a A g)) (norm (render_a A G)).
Proof.
  intros A p g G keys Wg WG Hu. apply Bool.eq_iff_eq_true. rewrite facts_eqb_iff, norm_eq_iff.
  unfold a_same. rewrite forallb_forall.
  assert (Hg : forall kv g0, VMap.find kv g = Some g0 -> g_wf p g0) by (intros kv g0 F; exact (proj1 (Wg kv g0 F))).
  assert (HG : forall kv g0, VMap.find kv G = Some g0 -> g_wf p g0) by (intros kv g0 F; exact (proj1 (WG kv g0 F))).
  assert (Same : forall kv, gsame (VMap.find kv g) (VMap.find kv G) = true <-> gelems (VMap.find kv g) = gelems (VMap.find kv G)).
  { intros kv. apply (gsame_iff p); intros g0 F; [exact (Hg kv g0 F) | exact (HG kv g0 F)]. }
  (* agreement of the element lists at every key *)
  assert (Every : (forall kv, In kv keys -> gsame (VMap.find kv g) (VMap.find kv G) = true) <->
                  (forall kv, gelems (VMap.find kv g) = gelems (VMap.find kv G))).
  { split.
    - intros H kv. destruct (in_dec value_eq_dec kv keys) as [Hk | Hk]; [apply Same, H, Hk | rewrite (Hu kv Hk); reflexivity].
    - intros H kv _. apply Same, H. }
  rewrite Every.
  (* one store's fact is the other's *)
  assert (Tr : forall g1 g2, gmap_wf p g1 -> gmap_wf p g2 ->
     (forall f, In f (render_a A g1) -> In f (render_a A g2)) ->
     forall kv x, VMap.find kv g1 = Some x -> exists y, VMap.find kv g2 = Some y /\ ValueSet.elements (g_set x) = ValueSet.elements (g_set y)).
  { intros g1 g2 W1 W2 H kv x F.
    destruct (proj1 (in_render_a A g2 _) (H _ (proj2 (in_render_a A g1 _) (ex_intro _ kv (ex_intro _ x (conj F eq_refl))))))
      as [kv' [y [F' Ef]]].
    injection Ef as Ef. apply app_inj_tail in Ef as [Ek El].
    destruct (W1 kv x F) as [_ [_ Ekv]]. destruct (W2 kv' y F') as [_ [_ Ekv']].
    assert (kv = kv') by (rewrite Ekv, Ekv', Ek; reflexivity). subst kv'.
    exists y. split; [exact F' | apply list_to_value_inj, El]. }
  split.
  - intros H f. rewrite !in_render_a. split.
    + intros [kv [x [F ->]]]. pose proof (H kv) as E. rewrite F in E. cbn [gelems option_map] in E.
      destruct (VMap.find kv G) as [y|] eqn:F'; [| discriminate]. injection E as E.
      exists kv, y. split; [exact F' | rewrite E; reflexivity].
    + intros [kv [y [F ->]]]. pose proof (H kv) as E. rewrite F in E. cbn [gelems option_map] in E.
      destruct (VMap.find kv g) as [x|] eqn:F'; [| discriminate]. injection E as E.
      exists kv, x. split; [exact F' | rewrite E; reflexivity].
  - intros H kv. unfold gelems.
    destruct (VMap.find kv g) as [x|] eqn:F; destruct (VMap.find kv G) as [y|] eqn:F'; cbn [option_map]; try reflexivity.
    + destruct (Tr g G Wg WG (fun f => proj1 (H f)) kv x F) as [y' [F2 E]]. rewrite F' in F2. injection F2 as <-.
      rewrite E. reflexivity.
    + destruct (Tr g G Wg WG (fun f => proj1 (H f)) kv x F) as [y' [F2 _]]. rewrite F' in F2. discriminate.
    + destruct (Tr G g WG Wg (fun f => proj2 (H f)) kv y F') as [x' [F2 _]]. rewrite F in F2. discriminate.
Qed.

(** *** The fold relation *)

Definition fres (fk : fkind) (o : option grp) : option Z := match o with Some g => fold_res fk g | None => None end.

Definition oz_eqb (a b : option Z) : bool :=
  match a, b with Some x, Some y => Z.eqb x y | None, None => true | _, _ => false end.

Lemma oz_eqb_iff : forall a b, oz_eqb a b = true <-> a = b.
Proof.
  intros [x|] [y|]; cbn; try (split; [discriminate | intros E; discriminate]); [| tauto].
  rewrite Z.eqb_eq. split; [intros ->; reflexivity | intros E; injection E as ->; reflexivity].
Qed.

Definition f_same (fk : fkind) (g G : gmap) (keys : list value) : bool :=
  forallb (fun kv => oz_eqb (fres fk (VMap.find kv g)) (fres fk (VMap.find kv G))) keys.

Lemma in_render_f : forall h fk G f, In f (render_f h fk G) <->
  exists kv g z, VMap.find kv G = Some g /\ fold_res fk g = Some z /\ f = (h, elems kv ++ [VInt z]).
Proof.
  intros h fk G f. unfold render_f. rewrite in_flat_map. split.
  - intros [[kv g] [Hin Hf]]. apply vmap_in_elements in Hin. cbn [fst snd] in Hf.
    destruct (fold_res fk g) as [z|] eqn:Ez; [| destruct Hf]. destruct Hf as [<- | []].
    exists kv, g, z. auto.
  - intros [kv [g [z [F [Ez ->]]]]]. exists (kv, g). split; [apply vmap_in_elements, F |]. cbn [fst snd].
    rewrite Ez. left. reflexivity.
Qed.

Lemma f_same_ok : forall h fk p g G keys, gmap_wf p g -> gmap_wf p G ->
  (forall kv, ~ In kv keys -> VMap.find kv g = VMap.find kv G) ->
  f_same fk g G keys = facts_eqb (norm (render_f h fk g)) (norm (render_f h fk G)).
Proof.
  intros h fk p g G keys Wg WG Hu. apply Bool.eq_iff_eq_true. rewrite facts_eqb_iff, norm_eq_iff.
  unfold f_same. rewrite forallb_forall.
  assert (Every : (forall kv, In kv keys -> oz_eqb (fres fk (VMap.find kv g)) (fres fk (VMap.find kv G)) = true) <->
                  (forall kv, fres fk (VMap.find kv g) = fres fk (VMap.find kv G))).
  { split.
    - intros H kv. destruct (in_dec value_eq_dec kv keys) as [Hk | Hk]; [apply oz_eqb_iff, H, Hk | rewrite (Hu kv Hk); reflexivity].
    - intros H kv _. apply oz_eqb_iff, H. }
  rewrite Every.
  assert (Tr : forall g1 g2, gmap_wf p g1 -> gmap_wf p g2 ->
     (forall f, In f (render_f h fk g1) -> In f (render_f h fk g2)) ->
     forall kv z, fres fk (VMap.find kv g1) = Some z -> fres fk (VMap.find kv g2) = Some z).
  { intros g1 g2 W1 W2 H kv z Ez. unfold fres in Ez. destruct (VMap.find kv g1) as [x|] eqn:F; [| discriminate].
    destruct (proj1 (in_render_f h fk g2 _) (H _ (proj2 (in_render_f h fk g1 _) (ex_intro _ kv (ex_intro _ x (ex_intro _ z (conj F (conj Ez eq_refl))))))))
      as [kv' [y [z' [F' [Ez' Ef]]]]].
    injection Ef as Ef. apply app_inj_tail in Ef as [Ek Ev]. injection Ev as <-.
    destruct (W1 kv x F) as [_ [_ Ekv]]. destruct (W2 kv' y F') as [_ [_ Ekv']].
    assert (kv = kv') by (rewrite Ekv, Ekv', Ek; reflexivity). subst kv'.
    unfold fres. rewrite F'. exact Ez'. }
  split.
  - intros H f. rewrite !in_render_f. split.
    + intros [kv [x [z [F [Ez ->]]]]]. pose proof (H kv) as E. unfold fres in E. rewrite F, Ez in E.
      destruct (VMap.find kv G) as [y|] eqn:F'; [| discriminate]. exists kv, y, z. auto.
    + intros [kv [y [z [F [Ez ->]]]]]. pose proof (H kv) as E. unfold fres in E. rewrite F, Ez in E.
      destruct (VMap.find kv g) as [x|] eqn:F'; [| discriminate]. exists kv, x, z. auto.
  - intros H kv. destruct (fres fk (VMap.find kv g)) as [z|] eqn:E1.
    + symmetry. exact (Tr g G Wg WG (fun f => proj1 (H f)) kv z E1).
    + destruct (fres fk (VMap.find kv G)) as [z|] eqn:E2; [| reflexivity].
      rewrite (Tr G g WG Wg (fun f => proj2 (H f)) kv z E2) in E1. discriminate.
Qed.

(** *** Whether a store gives no fold fact *)

Fixpoint rsome (fk : fkind) (t : VMap.Raw.tree grp) : bool :=
  match t with
  | VMap.Raw.Leaf _ => false
  | VMap.Raw.Node l _ g r _ => match fold_res fk g with Some _ => true | None => rsome fk l || rsome fk r end
  end.

Lemma rsome_raw : forall fk (t : VMap.Raw.tree grp), VMap.Raw.bst t ->
  rsome fk t = true <-> exists kv g, VMap.Raw.find kv t = Some g /\ fold_res fk g <> None.
Proof.
  intros fk t B. induction t as [| l IHl k g r IHr hh]; cbn [rsome].
  - split; [discriminate |]. intros [kv [g [F _]]]. cbn in F. discriminate.
  - inversion B as [| x0 e0 l0 r0 h0 Bl Br Ll Gr]; subst.
    split.
    + intros H. destruct (fold_res fk g) as [z|] eqn:Ez.
      * exists k, g. split; [| congruence].
        apply VMap.Raw.Proofs.find_1; [exact B |]. apply VMap.Raw.MapsRoot. reflexivity.
      * apply orb_true_iff in H as [H | H].
        -- destruct (proj1 (IHl Bl) H) as [kv [g0 [F N]]]. exists kv, g0. split; [| exact N].
           apply VMap.Raw.Proofs.find_1; [exact B |]. apply VMap.Raw.MapsLeft. apply VMap.Raw.Proofs.find_2, F.
        -- destruct (proj1 (IHr Br) H) as [kv [g0 [F N]]]. exists kv, g0. split; [| exact N].
           apply VMap.Raw.Proofs.find_1; [exact B |]. apply VMap.Raw.MapsRight. apply VMap.Raw.Proofs.find_2, F.
    + intros [kv [g0 [F N]]]. apply VMap.Raw.Proofs.find_2 in F.
      inversion F as [l1 r1 h1 y1 E | l1 r1 h1 y1 e1 Ml | l1 r1 h1 y1 e1 Mr]; subst.
      * match goal with N0 : fold_res fk ?x <> None |- _ => destruct (fold_res fk x); [reflexivity | congruence] end.
      * destruct (fold_res fk g); [reflexivity |]. apply orb_true_iff. left. apply (IHl Bl).
        exists kv, g0. split; [apply VMap.Raw.Proofs.find_1; [exact Bl | exact Ml] | exact N].
      * destruct (fold_res fk g); [reflexivity |]. apply orb_true_iff. right. apply (IHr Br).
        exists kv, g0. split; [apply VMap.Raw.Proofs.find_1; [exact Br | exact Mr] | exact N].
Qed.

Lemma rsome_iff : forall fk (G : gmap), rsome fk (VMap.this G) = true <-> exists kv g, VMap.find kv G = Some g /\ fold_res fk g <> None.
Proof. intros fk G. exact (rsome_raw fk (VMap.this G) (VMap.is_bst G)). Qed.

Lemma render_f_nil : forall h fk G, render_f h fk G = [] <-> rsome fk (VMap.this G) = false.
Proof.
  intros h fk G. split.
  - intros H. destruct (rsome fk (VMap.this G)) eqn:E; [| reflexivity].
    apply rsome_iff in E as [kv [g [F N]]]. destruct (fold_res fk g) as [z|] eqn:Ez; [| congruence].
    assert (In (h, elems kv ++ [VInt z]) (render_f h fk G)) by (apply in_render_f; exists kv, g, z; auto).
    rewrite H in H0. destruct H0.
  - intros H. destruct (render_f h fk G) as [|f l] eqn:E; [reflexivity |]. exfalso.
    assert (Hf : In f (render_f h fk G)) by (rewrite E; left; reflexivity).
    apply in_render_f in Hf as [kv [g [z [F [Ez _]]]]].
    assert (rsome fk (VMap.this G) = true) by (apply rsome_iff; exists kv, g; split; [exact F | congruence]). congruence.
Qed.

Lemma vmap_elements_nil : forall {e : Type} (m : VMap.t e), VMap.elements m = [] <-> VMap.is_empty m = true.
Proof.
  intros e m. rewrite <- VMapF.is_empty_iff. split.
  - intros H k x Hm. apply VMapF.elements_mapsto_iff in Hm. rewrite H in Hm. inversion Hm.
  - intros H. destruct (VMap.elements m) as [|[k x] l] eqn:E; [reflexivity |]. exfalso. apply (H k x).
    apply VMapF.elements_mapsto_iff. rewrite E. left. split; reflexivity.
Qed.

Lemma render_a_nil : forall A G, render_a A G = [] <-> VMap.is_empty G = true.
Proof.
  intros A G. rewrite <- vmap_elements_nil. unfold render_a. split; [| intros ->; reflexivity].
  destruct (VMap.elements G); [reflexivity | discriminate].
Qed.

(** ** The group keys a change touches *)

Definition pkeys (o : oracle) (sh : ashape) (L : db) : list value :=
  flat_map (fun f => match pair_at o sh f with Some (k, _) => [list_to_value k] | None => [] end) L.

Lemma gsteps_other : forall o sh proj add L G kv, ~ In kv (pkeys o sh L) ->
  VMap.find kv (fold_left (agstep o sh proj add) L G) = VMap.find kv G.
Proof.
  intros o sh proj add L. induction L as [|f L IH]; intros G kv H; [reflexivity |].
  cbn [fold_left]. unfold pkeys in H. cbn [flat_map] in H. rewrite in_app_iff in H.
  rewrite IH by (intros C; apply H; right; exact C).
  unfold agstep. destruct (pair_at o sh f) as [[k v]|]; [| reflexivity].
  assert (Hk : list_to_value k <> kv) by (intros E; apply H; left; left; exact E).
  destruct add.
  - unfold minc. rewrite VMapF.add_neq_o; [reflexivity | exact Hk].
  - unfold mdec. destruct (VMap.find (list_to_value k) G); [| reflexivity].
    destruct (ValueSet.is_empty _); [rewrite VMapF.remove_neq_o | rewrite VMapF.add_neq_o]; first [reflexivity | exact Hk].
Qed.

(** One pass that applies a change and lists the group keys it touches. *)
Definition agstep_k (o : oracle) (sh : ashape) (proj add : bool) (st : gmap * list value) (f : fact) : gmap * list value :=
  match pair_at o sh f with
  | Some (k, v) => (if add then minc proj (fst st) k v else mdec proj (fst st) k v, list_to_value k :: snd st)
  | None => st
  end.

Lemma gsteps_k : forall o sh proj add L G ks,
  fold_left (agstep_k o sh proj add) L (G, ks) = (fold_left (agstep o sh proj add) L G, rev (pkeys o sh L) ++ ks).
Proof.
  intros o sh proj add L. induction L as [|f L IH]; intros G ks; [reflexivity |].
  cbn [fold_left].
  assert (E1 : agstep_k o sh proj add (G, ks) f = (agstep o sh proj add G f, rev (pkeys o sh [f]) ++ ks)).
  { unfold agstep_k, agstep, pkeys. cbn [flat_map fst snd]. destruct (pair_at o sh f) as [[k v]|]; reflexivity. }
  rewrite E1, IH. f_equal. unfold pkeys at 3. cbn [flat_map]. fold (pkeys o sh L).
  replace (match pair_at o sh f with Some (k, _) => [list_to_value k] | None => [] end ++ pkeys o sh L)
    with (pkeys o sh [f] ++ pkeys o sh L) by (unfold pkeys; cbn [flat_map]; rewrite app_nil_r; reflexivity).
  rewrite rev_app_distr, app_assoc. reflexivity.
Qed.

Lemma patch_db_other : forall o1 o2 sh proj G adds dels L kv,
  ~ In kv (pkeys o1 sh (cands_old sh adds dels L) ++ pkeys o2 sh (cands_new sh adds dels L)) ->
  VMap.find kv (patch_db o1 o2 sh proj G adds dels L) = VMap.find kv G.
Proof.
  intros o1 o2 sh proj G adds dels L kv H. rewrite in_app_iff in H. unfold patch_db, gadd, gsub.
  rewrite gsteps_other, gsteps_other; [reflexivity | |]; intros C; apply H; [left | right]; exact C.
Qed.

(** ** Rows of a map, by id, after the steps of a tick *)

Lemma iget_add_neq : forall M i j e, i <> j -> iget (NMap.add i e M) j = iget M j.
Proof. intros M i j e H. unfold iget. rewrite NMapF.add_neq_o; [reflexivity | exact H]. Qed.

Lemma iget_add_eq : forall M i e, iget (NMap.add i e M) i = rows_force (fst e).
Proof. intros M i e. unfold iget. rewrite NMapF.add_eq_o; reflexivity. Qed.

Lemma iget_iindex1 : forall M i j, iget (iindex1 M i) j = iget M j.
Proof.
  intros M i j. unfold iindex1. destruct (NMap.find i M) as [[fs [ki|]]|] eqn:E; try reflexivity.
  destruct (Nat.eq_dec i j) as [<- | N]; [| apply iget_add_neq, N].
  rewrite iget_add_eq. unfold iget. rewrite E. reflexivity.
Qed.

Lemma iget_iindex : forall is M j, iget (iindex is M) j = iget M j.
Proof.
  intros is. unfold iindex. induction is as [|i is IH]; intros M j; [reflexivity |].
  cbn [fold_left]. rewrite IH. apply iget_iindex1.
Qed.

Lemma iget_iindex_cols : forall ics M j, iget (iindex_cols ics M) j = iget M j.
Proof.
  intros ics. unfold iindex_cols. induction ics as [|[i cs] ics IH]; intros M j; [reflexivity |].
  cbn [fold_left]. rewrite IH. unfold iindex_cols1.
  destruct (NMap.find i M) as [[fs [ki|]]|] eqn:E; try reflexivity.
  destruct (Nat.eq_dec i j) as [<- | N]; [| apply iget_add_neq, N].
  rewrite iget_add_eq. unfold iget. rewrite E. reflexivity.
Qed.

Lemma iget_iclear : forall is M j, iget (iclear is M) j = if existsb (Nat.eqb j) is then [] else iget M j.
Proof.
  intros is. unfold iclear. induction is as [|i is IH] using rev_ind; intros M j; [reflexivity |].
  rewrite fold_left_app. cbn [fold_left]. unfold iset_id. rewrite existsb_app. cbn [existsb].
  destruct (Nat.eq_dec i j) as [<- | N].
  - rewrite iget_add_eq, Nat.eqb_refl, orb_true_r. reflexivity.
  - rewrite iget_add_neq by exact N. rewrite IH.
    replace (Nat.eqb j i) with false by (symmetry; apply Nat.eqb_neq; congruence). rewrite orb_false_r. reflexivity.
Qed.

(** Setting relation [r]'s entry leaves another relation's id alone. *)
Lemma iset_other : forall T M r e x j, tab_ok T -> tid T x = Some j -> x <> r ->
  NMap.find j (snd (iset T M r e)) = NMap.find j M /\ tab_ok (fst (iset T M r e)) /\ tid (fst (iset T M r e)) x = Some j.
Proof.
  intros T M r e x j Ht Hj Hx. unfold iset.
  destruct (tget_spec T r Ht) as [Ht' [Hext [Hr Ho]]].
  destruct (tget T r) as [T' k] eqn:Eg. cbn [fst snd] in *.
  split; [| split; [exact Ht' | exact (Hext x j Hj)]].
  rewrite NMapF.add_neq_o; [reflexivity |]. intros E. subst k. apply Hx.
  destruct Ht' as [Hinj _]. exact (Hinj x r j (Hext x j Hj) Hr).
Qed.

Lemma iclear_n_other : forall rs T M x j, tab_ok T -> tid T x = Some j -> ~ In x rs ->
  NMap.find j (snd (iclear_n T rs M)) = NMap.find j M.
Proof.
  intros rs. unfold iclear_n. induction rs as [|r rs IH]; intros T M x j Ht Hj Hx; [reflexivity |].
  cbn [fold_left fst snd].
  destruct (iset_other T M r (Rows [], None) x j Ht Hj (fun E => Hx (or_introl (eq_sym E)))) as [F [Ht' Hj']].
  destruct (iset T M r (Rows [], None)) as [T1 M1] eqn:E. cbn [fst snd] in *.
  rewrite (IH T1 M1 x j Ht' Hj' (fun C => Hx (or_intror C))). exact F.
Qed.

Lemma next_one_i_other : forall M T A ad rm ch icn x j, tab_ok T -> tid T x = Some j ->
  np_rel (cn_np (icn_cn icn)) <> x -> icn_id icn <> Some j ->
  let r := next_one_i M (T, A, ad, rm, ch) icn in
  NMap.find j (snd (fst (fst (fst r)))) = NMap.find j A /\ tab_ok (fst (fst (fst (fst r)))) /\
  tid (fst (fst (fst (fst r)))) x = Some j.
Proof.
  intros M T A ad rm ch icn x j Ht Hj Hx Hi. unfold next_one_i. cbv zeta.
  destruct (rel_delta_i T M icn) as [a r].
  destruct (nonempty a || nonempty r); [| cbn; auto].
  destruct (icn_id icn) as [i|] eqn:Ei.
  - cbn [fst snd]. unfold iset_id. rewrite NMapF.add_neq_o; [auto |]. intros E. subst i. apply Hi. reflexivity.
  - match goal with |- context [iset T A ?y ?e] =>
      pose proof (iset_other T A y e x j Ht Hj (fun E => Hx (eq_sym E))) as [F [Ht' Hj']];
      destruct (iset T A y e) as [T1 A1] end.
    cbn [fst snd] in *. auto.
Qed.

Lemma next_step_qi_other : forall q T M icns A x j, tab_ok T -> tid T x = Some j ->
  (forall icn, In icn icns -> np_rel (cn_np (icn_cn icn)) <> x /\ icn_id icn <> Some j) ->
  let r := next_step_qi q T M icns A in
  NMap.find j (snd (fst (fst (fst r)))) = NMap.find j A /\ tab_ok (fst (fst (fst (fst r)))) /\
  tid (fst (fst (fst (fst r)))) x = Some j.
Proof.
  intros q T M icns A x j Ht Hj H. unfold next_step_qi.
  assert (G : forall icns T A ad rm ch, tab_ok T -> tid T x = Some j ->
    (forall icn, In icn icns -> np_rel (cn_np (icn_cn icn)) <> x /\ icn_id icn <> Some j) ->
    let r := fold_left (fun st icn => if q icn then st else next_one_i M st icn) icns (T, A, ad, rm, ch) in
    NMap.find j (snd (fst (fst (fst r)))) = NMap.find j A /\ tab_ok (fst (fst (fst (fst r)))) /\
    tid (fst (fst (fst (fst r)))) x = Some j).
  { clear icns T A Ht Hj H. induction icns as [|icn icns IH]; intros T A ad rm ch Ht Hj H; [cbn; auto |].
    cbn [fold_left]. destruct (H icn (or_introl eq_refl)) as [Hx Hi].
    assert (H' : forall c, In c icns -> np_rel (cn_np (icn_cn c)) <> x /\ icn_id c <> Some j) by (intros c Hc; apply H; right; exact Hc).
    destruct (q icn); [apply IH; assumption |].
    pose proof (next_one_i_other M T A ad rm ch icn x j Ht Hj Hx Hi) as N. cbv zeta in N. revert N.
    destruct (next_one_i M (T, A, ad, rm, ch) icn) as [[[[T1 A1] ad1] rm1] ch1]. cbn [fst snd]. intros [F [Ht1 Hj1]].
    destruct (IH T1 A1 ad1 rm1 ch1 Ht1 Hj1 H') as [F2 R]. split; [rewrite F2; exact F | exact R]. }
  apply G; assumption.
Qed.

Lemma tid_inj_ne : forall T x r j k, tab_ok T -> tid T x = Some j -> tid T r = Some k -> x <> r -> k <> j.
Proof. intros T x r j k [Hinj _] Hj Hk Hx E. subst k. apply Hx. exact (Hinj x r j Hj Hk). Qed.

Lemma repair_maps_other : forall eager rs oldT oldM adds dels T M x j, tab_ok T -> tid T x = Some j -> ~ In x rs ->
  NMap.find j (repair_maps eager rs oldT oldM adds dels T M) = NMap.find j M.
Proof.
  intros eager rs. induction rs as [|r rs IH]; intros oldT oldM adds dels T M x j Ht Hj Hx; [reflexivity |].
  cbn [repair_maps]. rewrite (IH oldT oldM adds dels T _ x j Ht Hj (fun C => Hx (or_intror C))).
  unfold repair_one. destruct (tid T r) as [i|] eqn:Ei; [| reflexivity].
  destruct (NMap.find i M); [| reflexivity]. destruct (needs_index_repair _ _ _ _); [| reflexivity].
  rewrite NMapF.add_neq_o; [reflexivity |]. exact (tid_inj_ne T x r j i Ht Hj Ei (fun E => Hx (or_introl (eq_sym E)))).
Qed.

Lemma spatch_entry_other : forall nh oldT oldM T adds dels x j, tab_ok T -> tid T x = Some j -> ~ In x nh ->
  forall es M acc, NMap.find j (fst (fold_left (spatch_entry nh oldT oldM T adds dels) es (M, acc))) = NMap.find j M.
Proof.
  intros nh oldT oldM T adds dels x j Ht Hj Hx.
  induction es as [|e es IH]; intros M0 acc; [reflexivity |]. cbn [fold_left].
  unfold spatch_entry at 2.
  destruct (rel_rows (se_relation e) adds); destruct (rel_rows (se_relation e) dels);
    try (rewrite IH; reflexivity);
    (destruct (small_delta 64 _ _); [| rewrite IH; reflexivity]);
    (destruct (se_table e) as [t|]; [| destruct (se_wait e); rewrite IH; reflexivity]);
    (destruct (mem (se_relation e) nh) eqn:Em; cbn [andb]; [| rewrite IH; reflexivity]);
    (destruct (secondary_same _ _); [| rewrite IH; reflexivity]);
    (destruct (table_patch t (se_size e) _ _) as [[t' size']|]; [| rewrite IH; reflexivity]);
    (destruct (tid T (se_relation e)) as [i|] eqn:Ei; [| rewrite IH; reflexivity]);
    rewrite IH; unfold iset_rows; (destruct (NMap.find i M0); [| reflexivity]);
    (rewrite NMapF.add_neq_o; [reflexivity |]);
    (apply (tid_inj_ne T x (se_relation e) j i Ht Hj Ei); intros E; apply Hx; rewrite E; apply mem_iff, Em).
Qed.

Lemma spatch_other : forall nh budget oldT oldM T adds dels M cache x j, tab_ok T -> tid T x = Some j -> ~ In x nh ->
  NMap.find j (fst (spatch nh budget oldT oldM T adds dels M cache)) = NMap.find j M.
Proof.
  intros nh budget oldT oldM T adds dels M cache x j Ht Hj Hx. unfold spatch.
  pose proof (spatch_entry_other nh oldT oldM T adds dels x j Ht Hj Hx cache M []) as G.
  destruct adds, dels, cache; try reflexivity;
    (destruct (fold_left _ _ _) as [M' acc]; cbn [fst] in G |- *; exact G).
Qed.
