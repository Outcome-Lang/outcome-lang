(** * A fold relation's first-key index, patched where its groups changed

    A stratum that reads a fold relation by its first column has the
    relation's first-key index built from its rows ([IdMap.iindex1]:
    [build_kindex first_key]), which lists them all. When the relation has
    one group column, each group gives one fact and each first key one run:
    the index is a tree with one node per group, and its shape depends only
    on how many groups give a fact. A change that keeps the same groups
    giving facts changes only the nodes of the groups it touched, so the new
    index is the old one with those nodes' facts replaced ([kpatch_ok]):
    exactly [build_kindex] of the new rows, built without listing them. *)

From Stdlib Require Import List String Bool Arith Lia ZArith Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety AggMaint AggRows.
Import ListNotations.
Open Scope list_scope.

(** ** Trees with their runs replaced *)

Fixpoint ixt_vmap (F : value -> list fact -> list fact) (t : ixt) : ixt :=
  match t with
  | IxLeaf => IxLeaf
  | IxNode l k fs r => IxNode (ixt_vmap F l) k (F k fs) (ixt_vmap F r)
  end.

Definition rvmap (F : value -> list fact -> list fact) (l : list (value * list fact)) : list (value * list fact) :=
  map (fun kf => (fst kf, F (fst kf) (snd kf))) l.

Lemma inorder_vmap : forall F t, inorder (ixt_vmap F t) = rvmap F (inorder t).
Proof.
  intros F t. induction t as [|l IHl k fs r IHr]; [reflexivity |]. cbn [ixt_vmap inorder].
  rewrite IHl, IHr. unfold rvmap. rewrite map_app. reflexivity.
Qed.

Lemma ixt_mk_vmap : forall F fuel n l,
  ixt_mk fuel n (rvmap F l) = (ixt_vmap F (fst (ixt_mk fuel n l)), rvmap F (snd (ixt_mk fuel n l))).
Proof.
  intros F fuel. induction fuel as [|fuel IH]; intros n l; [reflexivity |].
  destruct n as [|n']; [reflexivity |]. cbn [ixt_mk].
  rewrite IH. destruct (ixt_mk fuel (Nat.div2 (S n')) l) as [lt rest]. cbn [fst snd].
  destruct rest as [|[k fs] rest']; [reflexivity |]. cbn [rvmap map fst snd]. fold (rvmap F rest').
  rewrite IH. destruct (ixt_mk fuel (S n' - 1 - Nat.div2 (S n')) rest') as [rt rest'']. reflexivity.
Qed.

Definition kvmap (F : value -> list fact -> list fact) (ix : kindex) : kindex :=
  match ix with
  | IxTree t rest => IxTree (ixt_vmap F t) (rvmap F rest)
  | IxRuns l => IxRuns (rvmap F l)
  | IxCols b more => IxCols b more
  end.

Lemma keys_sorted_rvmap : forall F l, keys_sorted (rvmap F l) = keys_sorted l.
Proof.
  intros F l. induction l as [|[k fs] l IH]; [reflexivity |].
  destruct l as [|[k' fs'] l']; [reflexivity |].
  change (keys_sorted (rvmap F ((k, fs) :: (k', fs') :: l'))) with
    (match value_cmp k k' with Lt => keys_sorted (rvmap F ((k', fs') :: l')) | _ => false end).
  change (keys_sorted ((k, fs) :: (k', fs') :: l')) with
    (match value_cmp k k' with Lt => keys_sorted ((k', fs') :: l') | _ => false end).
  rewrite IH. reflexivity.
Qed.

Lemma build_kindex_vmap : forall key d d' F, key_runs key d' = rvmap F (key_runs key d) ->
  build_kindex key d' = kvmap F (build_kindex key d).
Proof.
  intros key d d' F H. rewrite !build_kindex_eq, H, keys_sorted_rvmap.
  destruct (keys_sorted (key_runs key d)); [| reflexivity].
  assert (L : List.length (rvmap F (key_runs key d)) = List.length (key_runs key d)) by (unfold rvmap; apply length_map).
  rewrite L, ixt_mk_vmap. destruct (ixt_mk _ _ (key_runs key d)) as [t rest]. reflexivity.
Qed.

(** A list with one fact per key is its runs one by one. *)
Lemma key_runs_single : forall key d, NoDup d -> (forall f g, In f d -> In g d -> key f = key g -> f = g) ->
  key_runs key d = map (fun f => (key f, [f])) d.
Proof.
  intros key d. induction d as [|f d IH]; intros Nd Hu; [reflexivity |].
  inversion Nd as [|f0 d0 Nf Nd']; subst.
  rewrite key_runs_cons, IH; [| exact Nd' | intros x y Hx Hy E; apply Hu; [right | right |]; assumption].
  destruct d as [|g d']; [reflexivity |]. cbn [map].
  destruct (value_cmp (key f) (key g)) eqn:E; [| reflexivity | reflexivity].
  apply value_cmp_eq in E. exfalso. apply Nf. rewrite (Hu f g (or_introl eq_refl) (or_intror (or_introl eq_refl)) E).
  left. reflexivity.
Qed.

(** ** Setting one run of a tree *)

Fixpoint ixt_set (k : value) (fs : list fact) (t : ixt) : ixt :=
  match t with
  | IxLeaf => IxLeaf
  | IxNode l k' fs' r =>
      match value_cmp k k' with
      | Lt => IxNode (ixt_set k fs l) k' fs' r
      | Eq => IxNode l k' fs r
      | Gt => IxNode l k' fs' (ixt_set k fs r)
      end
  end.

Definition kset (k : value) (fs : list fact) (ix : kindex) : kindex :=
  match ix with
  | IxTree t rest => IxTree (ixt_set k fs t) (rvmap (fun k' fs' => if value_eqb k' k then fs else fs') rest)
  | _ => ix
  end.

Lemma ixt_vmap_id : forall F t, (forall k fs, In (k, fs) (inorder t) -> F k fs = fs) -> ixt_vmap F t = t.
Proof.
  intros F t. induction t as [|l IHl k fs r IHr]; intros H; [reflexivity |]. cbn [ixt_vmap].
  cbn [inorder] in H. rewrite IHl, IHr, (H k fs); [reflexivity | | |].
  - apply in_or_app. right. left. reflexivity.
  - intros k0 fs0 Hin. apply H, in_or_app. right. right. exact Hin.
  - intros k0 fs0 Hin. apply H, in_or_app. left. exact Hin.
Qed.

Lemma value_eqb_iff_local : forall a b, value_eqb a b = true <-> a = b.
Proof. intros a b. unfold value_eqb. destruct (value_eq_dec a b); split; congruence. Qed.

Lemma ixt_set_eq : forall k fs t, StronglySorted klt (inorder t) ->
  ixt_set k fs t = ixt_vmap (fun k' fs' => if value_eqb k' k then fs else fs') t.
Proof.
  intros k fs t. induction t as [|l IHl k' fs' r IHr]; intros S; [reflexivity |].
  cbn [inorder] in S. destruct (ss_app klt _ _ S) as [Sl [Sr0 Hlr]].
  inversion Sr0 as [|x' y' Sr F]; subst. rewrite Forall_forall in F.
  cbn [ixt_set ixt_vmap].
  assert (Nl : forall c, value_cmp c k' <> Lt -> forall k0 fs0, In (k0, fs0) (inorder l) -> k0 <> c).
  { intros c Hc k0 fs0 Hin E. subst k0. apply Hc. exact (Hlr _ (k', fs') Hin (or_introl eq_refl)). }
  assert (Nr : forall c, value_cmp k' c <> Lt -> forall k0 fs0, In (k0, fs0) (inorder r) -> k0 <> c).
  { intros c Hc k0 fs0 Hin E. subst k0. apply Hc. exact (F _ Hin). }
  assert (Id : forall t0 c, (forall k0 fs0, In (k0, fs0) (inorder t0) -> k0 <> c) ->
            ixt_vmap (fun k1 fs1 => if value_eqb k1 c then fs else fs1) t0 = t0).
  { intros t0 c H0. apply ixt_vmap_id. intros k0 fs0 Hin. destruct (value_eqb k0 c) eqn:E; [| reflexivity].
    apply value_eqb_iff_local in E. exfalso. exact (H0 k0 fs0 Hin E). }
  destruct (value_cmp k k') eqn:E.
  - apply value_cmp_eq in E. subst k'. rewrite (proj2 (value_eqb_iff_local k k) eq_refl).
    rewrite (Id l k), (Id r k); [reflexivity | |].
    + apply Nr. rewrite value_cmp_refl. discriminate.
    + apply Nl. rewrite value_cmp_refl. discriminate.
  - rewrite IHl by exact Sl. replace (value_eqb k' k) with false
      by (symmetry; apply Bool.not_true_iff_false; intros C; apply value_eqb_iff_local in C; subst; rewrite value_cmp_refl in E; discriminate).
    rewrite (Id r k); [reflexivity |]. apply Nr. rewrite value_cmp_antisym, E. discriminate.
  - rewrite IHr by exact Sr. replace (value_eqb k' k) with false
      by (symmetry; apply Bool.not_true_iff_false; intros C; apply value_eqb_iff_local in C; subst; rewrite value_cmp_refl in E; discriminate).
    rewrite (Id l k); [reflexivity |]. apply Nl. rewrite E. discriminate.
Qed.

Lemma rvmap_keys : forall F l, map fst (rvmap F l) = map fst l.
Proof. intros F l. unfold rvmap. rewrite map_map. reflexivity. Qed.

Lemma klt_sorted_keys : forall l1 l2, map fst l1 = map fst l2 -> StronglySorted klt l1 -> StronglySorted klt l2.
Proof.
  induction l1 as [|[k fs] l1 IH]; intros [|[k2 fs2] l2] E S; try discriminate; [constructor |].
  cbn [map fst] in E. injection E as -> E. inversion S as [|x y S1 F1]; subst. constructor; [exact (IH l2 E S1) |].
  rewrite Forall_forall in F1 |- *. intros [k3 fs3] Hin. unfold klt. cbn [fst].
  assert (Hk : In k3 (map fst l1)) by (rewrite E; apply (in_map fst) in Hin; exact Hin).
  apply in_map_iff in Hk as [[k4 fs4] [Ek Hin4]]. cbn [fst] in Ek. subst k4. exact (F1 _ Hin4).
Qed.

(** Setting a run of a sorted index replaces it in place. *)
Lemma kset_vmap : forall k fs F t rest, StronglySorted klt (inorder t ++ rest) ->
  kset k fs (kvmap F (IxTree t rest)) = kvmap (fun k' fs' => if value_eqb k' k then fs else F k' fs') (IxTree t rest).
Proof.
  intros k fs F t rest S. cbn [kvmap kset]. f_equal.
  - rewrite ixt_set_eq.
    + assert (G : forall t0, ixt_vmap (fun k' fs' => if value_eqb k' k then fs else fs') (ixt_vmap F t0) =
                             ixt_vmap (fun k' fs' => if value_eqb k' k then fs else F k' fs') t0).
      { induction t0 as [|l IHl k0 fs0 r IHr]; [reflexivity |]. cbn [ixt_vmap]. rewrite IHl, IHr. reflexivity. }
      apply G.
    + rewrite inorder_vmap. apply (klt_sorted_keys (inorder t)); [symmetry; apply rvmap_keys |].
      apply ss_app in S. tauto.
  - unfold rvmap. rewrite map_map. reflexivity.
Qed.

(** ** The patch of a fold relation's index *)

Section Patch.
Variable h : rel.
Variable fk : fkind.

(** The fact a group gives, at its key. *)
Definition gfact (c : value) (z : Z) : fact := (h, [c; VInt z]).

Definition kstep (G : gmap) (ix : kindex) (kv : value) : kindex :=
  match elems kv with
  | [c] => match fres fk (VMap.find kv G) with Some z => kset (VPair (VStr h) c) [gfact c z] ix | None => ix end
  | _ => ix
  end.

Definition kpatch (G : gmap) (keys : list value) (ix : kindex) : kindex := fold_left (kstep G) keys ix.

(** Whether each touched group gives a fact in both stores or in neither. *)
Definition pres_same (g G : gmap) (keys : list value) : bool :=
  forallb (fun kv => match fres fk (VMap.find kv g), fres fk (VMap.find kv G) with
                     | Some _, Some _ | None, None => true
                     | _, _ => false
                     end) keys.

(** What the patch makes of a run. *)
Definition kchg (G : gmap) (keys : list value) (k : value) (fs : list fact) : list fact :=
  fold_left (fun acc kv => match elems kv with
                           | [c] => match fres fk (VMap.find kv G) with
                                    | Some z => if value_eqb k (VPair (VStr h) c) then [gfact c z] else acc
                                    | None => acc
                                    end
                           | _ => acc
                           end) keys fs.


Lemma kvmap_ext : forall F1 F2 ix, (forall k fs, F1 k fs = F2 k fs) -> kvmap F1 ix = kvmap F2 ix.
Proof.
  intros F1 F2 ix H. assert (T : forall t, ixt_vmap F1 t = ixt_vmap F2 t).
  { induction t as [|l IHl k fs r IHr]; [reflexivity |]. cbn [ixt_vmap]. rewrite IHl, IHr, H. reflexivity. }
  assert (R : forall l, rvmap F1 l = rvmap F2 l).
  { intros l. unfold rvmap. apply map_ext. intros [k fs]. cbn [fst snd]. rewrite H. reflexivity. }
  destruct ix; cbn [kvmap]; rewrite ?T, ?R; reflexivity.
Qed.

Lemma kvmap_ext_in : forall F1 F2 t rest, (forall k fs, In (k, fs) (inorder t ++ rest) -> F1 k fs = F2 k fs) ->
  kvmap F1 (IxTree t rest) = kvmap F2 (IxTree t rest).
Proof.
  intros F1 F2 t rest H. cbn [kvmap]. f_equal.
  - assert (T : forall t0, (forall k fs, In (k, fs) (inorder t0) -> F1 k fs = F2 k fs) -> ixt_vmap F1 t0 = ixt_vmap F2 t0).
    { induction t0 as [|l IHl k fs r IHr]; intros H0; [reflexivity |]. cbn [ixt_vmap inorder] in *.
      rewrite IHl, IHr, H0; [reflexivity | apply in_or_app; right; left; reflexivity | |];
        intros k0 fs0 Hin; apply H0, in_or_app; [right; right | left]; exact Hin. }
    apply T. intros k fs Hin. apply H, in_or_app. left. exact Hin.
  - unfold rvmap. apply map_ext_in. intros [k fs] Hin. cbn [fst snd]. rewrite H; [reflexivity |].
    apply in_or_app. right. exact Hin.
Qed.

Lemma kvmap_id_tree : forall t rest, kvmap (fun _ fs => fs) (IxTree t rest) = IxTree t rest.
Proof.
  intros t rest. cbn [kvmap]. f_equal.
  - apply ixt_vmap_id. intros; reflexivity.
  - unfold rvmap. rewrite <- (map_id rest) at 2. apply map_ext. intros [k fs]. reflexivity.
Qed.

Lemma kpatch_vmap : forall G keys F t rest, StronglySorted klt (inorder t ++ rest) ->
  kpatch G keys (kvmap F (IxTree t rest)) = kvmap (fun k fs => kchg G keys k (F k fs)) (IxTree t rest).
Proof.
  intros G keys. unfold kpatch. induction keys as [|kv keys IH]; intros F t rest S; [reflexivity |].
  cbn [fold_left]. unfold kstep at 2.
  assert (Step : forall k fs, kchg G (kv :: keys) k fs = kchg G keys k
             (match elems kv with
              | [c] => match fres fk (VMap.find kv G) with
                       | Some z => if value_eqb k (VPair (VStr h) c) then [gfact c z] else fs
                       | None => fs end
              | _ => fs end)) by (intros; reflexivity).
  destruct (elems kv) as [|c [|c2 l]] eqn:Ek.
  - rewrite IH by exact S. apply kvmap_ext. intros k fs. rewrite Step. reflexivity.
  - destruct (fres fk (VMap.find kv G)) as [z|] eqn:Ez.
    + rewrite (kset_vmap _ _ F t rest S), IH by exact S. apply kvmap_ext. intros k fs. rewrite Step. reflexivity.
    + rewrite IH by exact S. apply kvmap_ext. intros k fs. rewrite Step. reflexivity.
  - rewrite IH by exact S. apply kvmap_ext. intros k fs. rewrite Step. reflexivity.
Qed.

(** *** The facts of a store with one group column *)

Definition one_col (G : gmap) : Prop := forall kv x, VMap.find kv G = Some x -> List.length (elems kv) = 1.

Lemma one_col_key : forall p G kv x, gmap_wf p G -> one_col G -> VMap.find kv G = Some x ->
  exists c, kv = VCons c VNil /\ elems kv = [c].
Proof.
  intros p G kv x W O F. pose proof (O kv x F) as L. destruct (W kv x F) as [_ [_ Ekv]].
  destruct (elems kv) as [|c [|c2 l]] eqn:Ek; cbn in L; try discriminate.
  exists c. split; [rewrite Ekv; reflexivity | reflexivity].
Qed.

Lemma in_render_f1 : forall p G f, gmap_wf p G -> one_col G ->
  In f (render_f h fk G) <-> exists c z, fres fk (VMap.find (VCons c VNil) G) = Some z /\ f = gfact c z.
Proof.
  intros p G f W O. rewrite in_render_f. split.
  - intros [kv [x [z [F [Ez ->]]]]]. destruct (one_col_key p G kv x W O F) as [c [-> Ek]].
    exists c, z. split; [unfold fres; rewrite F; exact Ez | rewrite Ek; reflexivity].
  - intros [c [z [Ez ->]]]. unfold fres in Ez. destruct (VMap.find (VCons c VNil) G) as [x|] eqn:F; [| discriminate].
    exists (VCons c VNil), x, z. auto.
Qed.

Lemma gfact_key : forall c z, first_key (gfact c z) = VPair (VStr h) c.
Proof. reflexivity. Qed.

Lemma gfact_flt : forall c1 z1 c2 z2, value_cmp c1 c2 = Lt -> flt (gfact c1 z1) (gfact c2 z2).
Proof.
  intros c1 z1 c2 z2 H. unfold flt, fact_cmp, fact_cmp_def, gfact. cbn [fst snd]. rewrite str_cmp_refl.
  cbn [vals_cmp]. rewrite H. reflexivity.
Qed.

Lemma gfact_flt_inv : forall c1 z1 c2 z2, flt (gfact c1 z1) (gfact c2 z2) -> c1 <> c2 -> value_cmp c1 c2 = Lt.
Proof.
  intros c1 z1 c2 z2 H N. unfold flt, fact_cmp, fact_cmp_def, gfact in H. cbn [fst snd] in H. rewrite str_cmp_refl in H.
  cbn [vals_cmp] in H. destruct (value_cmp c1 c2) eqn:E; [apply value_cmp_eq in E; contradiction | reflexivity | discriminate].
Qed.

Lemma sorted_map_mono : forall {A B : Type} (R : A -> A -> Prop) (R' : B -> B -> Prop) (f : A -> B) l,
  StronglySorted R l -> (forall x y, In x l -> In y l -> R x y -> R' (f x) (f y)) -> StronglySorted R' (map f l).
Proof.
  intros A B R R' f l. induction l as [|a l IH]; intros S H; [constructor |].
  inversion S as [|a0 l0 S1 F1]; subst. cbn [map]. constructor.
  - apply IH; [exact S1 | intros x y Hx Hy; apply H; right; assumption].
  - rewrite Forall_forall in F1 |- *. intros y Hy. apply in_map_iff in Hy as [x [<- Hx]].
    apply H; [left; reflexivity | right; exact Hx | exact (F1 x Hx)].
Qed.

Lemma keys_sorted_single : forall (key : fact -> value) d, StronglySorted flt d ->
  (forall x y, In x d -> In y d -> flt x y -> value_cmp (key x) (key y) = Lt) ->
  keys_sorted (map (fun f => (key f, [f])) d) = true.
Proof.
  intros key d. induction d as [|f l IH]; intros S H; [reflexivity |].
  inversion S as [|f0 l0 S1 F1]; subst. destruct l as [|f2 l']; [reflexivity |].
  change (keys_sorted (map (fun f => (key f, [f])) (f :: f2 :: l'))) with
    (match value_cmp (key f) (key f2) with Lt => keys_sorted (map (fun f => (key f, [f])) (f2 :: l')) | _ => false end).
  rewrite Forall_forall in F1. rewrite (H f f2 (or_introl eq_refl) (or_intror (or_introl eq_refl)) (F1 f2 (or_introl eq_refl))).
  apply IH; [exact S1 |]. intros x y Hx Hy. apply H; right; assumption.
Qed.

(** The new rows are the old ones with each fact's fold value read again. *)
Definition phi (G : gmap) (f : fact) : fact :=
  match snd f with
  | [c; _] => match fres fk (VMap.find (VCons c VNil) G) with Some z => gfact c z | None => f end
  | _ => f
  end.

Lemma phi_gfact : forall G c z, phi G (gfact c z) =
  match fres fk (VMap.find (VCons c VNil) G) with Some z' => gfact c z' | None => gfact c z end.
Proof. reflexivity. Qed.

(** What the patch makes of a group's run: only the group's own key sets
    it, to the group's fact. *)
Lemma kchg_only : forall p G c kv c' z', gmap_wf p G -> elems kv = [c'] -> fres fk (VMap.find kv G) = Some z' ->
  value_eqb (VPair (VStr h) c) (VPair (VStr h) c') = true -> kv = VCons c VNil /\ c' = c.
Proof.
  intros p G c kv c' z' W Ek Ez Eq. apply value_eqb_iff_local in Eq. injection Eq as <-. split; [| reflexivity].
  unfold fres in Ez. destruct (VMap.find kv G) as [x|] eqn:F; [| discriminate].
  destruct (W kv x F) as [_ [_ Ekv]]. rewrite Ekv, Ek. reflexivity.
Qed.

Definition kchg_step (G : gmap) (k : value) (acc : list fact) (kv : value) : list fact :=
  match elems kv with
  | [c] => match fres fk (VMap.find kv G) with
           | Some z => if value_eqb k (VPair (VStr h) c) then [gfact c z] else acc
           | None => acc
           end
  | _ => acc
  end.

Lemma kchg_fold : forall G keys k fs, kchg G keys k fs = fold_left (kchg_step G k) keys fs.
Proof. reflexivity. Qed.

Lemma kchg_absent : forall p G c ks acc, gmap_wf p G -> ~ In (VCons c VNil) ks ->
  fold_left (kchg_step G (VPair (VStr h) c)) ks acc = acc.
Proof.
  intros p G c ks. induction ks as [|kv ks IH]; intros acc W Hn; [reflexivity |].
  cbn [fold_left]. rewrite (IH _ W (fun C => Hn (or_intror C))). unfold kchg_step.
  destruct (elems kv) as [|c' [|c2 l]] eqn:Ek; [reflexivity | | reflexivity].
  destruct (fres fk (VMap.find kv G)) as [z'|] eqn:Ez; [| reflexivity].
  destruct (value_eqb (VPair (VStr h) c) (VPair (VStr h) c')) eqn:Eq; [| reflexivity].
  exfalso. destruct (kchg_only p G c kv c' z' W Ek Ez Eq) as [-> _]. apply Hn. left. reflexivity.
Qed.

Lemma kchg_present : forall p G c z ks acc, gmap_wf p G -> fres fk (VMap.find (VCons c VNil) G) = Some z ->
  fold_left (kchg_step G (VPair (VStr h) c)) ks acc =
  if in_dec value_eq_dec (VCons c VNil) ks then [gfact c z] else acc.
Proof.
  intros p G c z ks. induction ks as [|kv ks IH]; intros acc W Hz; [reflexivity |].
  cbn [fold_left]. rewrite (IH _ W Hz).
  destruct (value_eq_dec kv (VCons c VNil)) as [-> | Nk].
  - unfold kchg_step. cbn [elems]. rewrite Hz, (proj2 (value_eqb_iff_local _ _) eq_refl).
    destruct (in_dec value_eq_dec (VCons c VNil) ks); destruct (in_dec value_eq_dec (VCons c VNil) (VCons c VNil :: ks)) as [_ | C];
      try reflexivity; exfalso; apply C; left; reflexivity.
  - assert (Same : kchg_step G (VPair (VStr h) c) acc kv = acc).
    { unfold kchg_step. destruct (elems kv) as [|c' [|c2 l]] eqn:Ek; [reflexivity | | reflexivity].
      destruct (fres fk (VMap.find kv G)) as [z'|] eqn:Ez; [| reflexivity].
      destruct (value_eqb (VPair (VStr h) c) (VPair (VStr h) c')) eqn:Eq; [| reflexivity].
      exfalso. destruct (kchg_only p G c kv c' z' W Ek Ez Eq) as [-> _]. apply Nk. reflexivity. }
    rewrite Same.
    destruct (in_dec value_eq_dec (VCons c VNil) ks) as [I1 | I1];
      destruct (in_dec value_eq_dec (VCons c VNil) (kv :: ks)) as [I2 | I2]; try reflexivity.
    + exfalso. apply I2. right. exact I1.
    + exfalso. destruct I2 as [E | I2]; [apply Nk; exact E | exact (I1 I2)].
Qed.

Theorem kpatch_ok : forall p g G keys, gmap_wf p g -> gmap_wf p G -> one_col g -> one_col G ->
  (forall kv, ~ In kv keys -> VMap.find kv g = VMap.find kv G) ->
  pres_same g G keys = true ->
  kpatch G keys (build_kindex first_key (norm (render_f h fk g))) = build_kindex first_key (norm (render_f h fk G)).
Proof.
  intros p g G keys Wg WG Og OG Hu Hp.
  set (L := norm (render_f h fk g)). set (L' := norm (render_f h fk G)).
  assert (InL : forall f, In f L <-> exists c z, fres fk (VMap.find (VCons c VNil) g) = Some z /\ f = gfact c z)
    by (intros f; unfold L; rewrite (proj1 (norm_spec _)); apply (in_render_f1 p); assumption).
  assert (InL' : forall f, In f L' <-> exists c z, fres fk (VMap.find (VCons c VNil) G) = Some z /\ f = gfact c z)
    by (intros f; unfold L'; rewrite (proj1 (norm_spec _)); apply (in_render_f1 p); assumption).
  assert (SL : StronglySorted flt L) by apply norm_spec.
  assert (SL' : StronglySorted flt L') by apply norm_spec.
  (* presence agrees at every group *)
  assert (Pres : forall c, (exists z, fres fk (VMap.find (VCons c VNil) g) = Some z) <->
                           (exists z, fres fk (VMap.find (VCons c VNil) G) = Some z)).
  { intros c. destruct (in_dec value_eq_dec (VCons c VNil) keys) as [Hk | Hk].
    - unfold pres_same in Hp. rewrite forallb_forall in Hp. specialize (Hp _ Hk).
      destruct (fres fk (VMap.find (VCons c VNil) g)) as [y1|], (fres fk (VMap.find (VCons c VNil) G)) as [y2|]; try discriminate;
        split; intros [z0 E0]; try discriminate; eexists; reflexivity.
    - rewrite (Hu _ Hk). reflexivity. }
  (* one fact per first key *)
  assert (UL : forall f1 f2, In f1 L -> In f2 L -> first_key f1 = first_key f2 -> f1 = f2).
  { intros f1 f2 H1 H2 E. apply InL in H1 as [c1 [z1 [E1 ->]]]. apply InL in H2 as [c2 [z2 [E2 ->]]].
    rewrite !gfact_key in E. injection E as <-. rewrite E1 in E2. injection E2 as <-. reflexivity. }
  assert (UL' : forall f1 f2, In f1 L' -> In f2 L' -> first_key f1 = first_key f2 -> f1 = f2).
  { intros f1 f2 H1 H2 E. apply InL' in H1 as [c1 [z1 [E1 ->]]]. apply InL' in H2 as [c2 [z2 [E2 ->]]].
    rewrite !gfact_key in E. injection E as <-. rewrite E1 in E2. injection E2 as <-. reflexivity. }
  (* in a sorted list of them, first keys increase *)
  assert (Inc : forall x y, In x L -> In y L -> flt x y -> value_cmp (first_key x) (first_key y) = Lt).
  { intros x y Hx Hy Hxy. pose proof Hx as Hx'. pose proof Hy as Hy'.
    apply InL in Hx' as [c1 [z1 [E1 Ex]]]. apply InL in Hy' as [c2 [z2 [E2 Ey]]].
    assert (N : c1 <> c2).
    { intros <-. apply (flt_irrefl x). rewrite (UL x y Hx Hy) at 2; [exact Hxy |]. rewrite Ex, Ey, !gfact_key. reflexivity. }
    subst x y. rewrite !gfact_key. cbn [value_cmp]. rewrite str_cmp_refl. exact (gfact_flt_inv c1 z1 c2 z2 Hxy N). }
  (* the new rows, from the old *)
  assert (EL' : L' = map (phi G) L).
  { apply fsorted_unique; [exact SL' | |].
    - apply (sorted_map_mono flt flt (phi G) L SL). intros x y Hx Hy Hxy.
      pose proof Hx as Hx'. pose proof Hy as Hy'.
      apply InL in Hx' as [c1 [z1 [E1 Ex]]]. apply InL in Hy' as [c2 [z2 [E2 Ey]]].
      pose proof (Inc x y Hx Hy Hxy) as Lt12. subst x y. rewrite !gfact_key in Lt12. cbn [value_cmp] in Lt12.
      rewrite str_cmp_refl in Lt12.
      destruct (proj1 (Pres c1) (ex_intro _ z1 E1)) as [w1 W1]. destruct (proj1 (Pres c2) (ex_intro _ z2 E2)) as [w2 W2].
      rewrite !phi_gfact, W1, W2. apply gfact_flt, Lt12.
    - intros f. rewrite InL', in_map_iff. split.
      + intros [c [z [Ez ->]]]. destruct (proj2 (Pres c) (ex_intro _ z Ez)) as [z0 E0].
        exists (gfact c z0). split; [rewrite phi_gfact, Ez; reflexivity | apply InL; exists c, z0; auto].
      + intros [x [<- Hx]]. apply InL in Hx as [c [z [Ez ->]]]. rewrite phi_gfact.
        destruct (proj1 (Pres c) (ex_intro _ z Ez)) as [z' E']. rewrite E'. exists c, z'. auto. }
  (* both rows are their runs one by one *)
  assert (RL : key_runs first_key L = map (fun f => (first_key f, [f])) L) by (apply key_runs_single; [apply ss_nodup, SL | exact UL]).
  assert (RL' : key_runs first_key L' = rvmap (fun _ fs => map (phi G) fs) (key_runs first_key L)).
  { rewrite (key_runs_single first_key L' (ss_nodup _ SL') UL'), RL, EL'. unfold rvmap. rewrite !map_map.
    apply map_ext_in. intros f Hf. cbn [fst snd map]. f_equal.
    apply InL in Hf as [c [z [Ez ->]]]. rewrite phi_gfact. destruct (fres fk (VMap.find (VCons c VNil) G)); reflexivity. }
  rewrite (build_kindex_vmap first_key L L' _ RL').
  (* the old index is a tree of the runs, in key order *)
  assert (KS : keys_sorted (key_runs first_key L) = true) by (rewrite RL; apply keys_sorted_single; assumption).
  pose proof (ixt_mk_inorder (List.length (key_runs first_key L)) (List.length (key_runs first_key L)) (key_runs first_key L)) as Hin.
  rewrite build_kindex_eq, KS.
  destruct (ixt_mk (List.length (key_runs first_key L)) (List.length (key_runs first_key L)) (key_runs first_key L)) as [t rest].
  cbn [fst snd] in Hin.
  assert (St : StronglySorted klt (inorder t ++ rest)) by (rewrite Hin; apply keys_sorted_ok, KS).
  rewrite <- (kvmap_id_tree t rest) at 1. rewrite (kpatch_vmap G keys _ t rest St).
  apply kvmap_ext_in. intros k fs Hkf. rewrite Hin, RL in Hkf. apply in_map_iff in Hkf as [f [Ef Hf]].
  injection Ef as <- <-. apply InL in Hf as [c [z [Ez ->]]]. rewrite gfact_key, kchg_fold. cbn [map]. rewrite phi_gfact.
  destruct (in_dec value_eq_dec (VCons c VNil) keys) as [Hk | Hk].
  - destruct (proj1 (Pres c) (ex_intro _ z Ez)) as [z' E']. rewrite E', (kchg_present p G c z' keys _ WG E').
    destruct (in_dec value_eq_dec (VCons c VNil) keys); [reflexivity | contradiction].
  - rewrite (kchg_absent p G c keys _ WG Hk). rewrite <- (Hu _ Hk), Ez. reflexivity.
Qed.

End Patch.
