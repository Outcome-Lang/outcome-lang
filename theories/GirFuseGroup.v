(** * Fusion, rewrites 3-4 part (ii): a rule's grouping at its group point

    GirGen computes a grouping rule's rows ([cg_rule], [ragg r = Some e])
    as [rows_of_groups nk (group_code (PSortPairs [XWith [XNil] pc]))]:
    the rule's code [pc] emits (key, value) pairs, which are sorted, folded
    into groups (key, values) and made rows (key fields ++ [values]).

    When the emissions of [pc] come in groups, each group from one point
    [S] of [pc] (the group point: every emission below [S] has a key read
    from locals that [S] already sees) and the pairs come out sorted
    already, all of that is the same as [pc] itself with [S] replaced by
    "the values [S] emits, as a list [V]; if [V] is not empty, the row
    (key ++ [V]) in front of the accumulator". Sortedness is not assumed
    but checked as the rows are built: each value against the next one in
    its group ([PCmp]), each group's key against the next group's ([PRowCmp]
    against the accumulator's head row), and the key is checked decodable
    ([PRowEq]) when no group follows; where a check fails the fused code
    bails ([XBail]). So the rewrite is a refinement, like the rest of the
    pass ([grw_ok]), and needs no fact about the program's tables.

    - [vsub k kc e]: the code of a group, with the accumulator at local [k]
      and the group's key at the locals [kc] (traced through [XLet],
      [XWith] and [XRange] the way [GirFuse.bsub] traces the accumulator):
      each emission [XCons (XTup [XTup (map XVar kc); v]) (XVar k)] becomes
      "[v] in front of the accumulator, below its head" ([vsub_ok]).
    - [ekey]: where the key of a candidate group point comes from
      (untrusted: [vsub] checks it).
    - [gsub]: the code above the group points ([GirFuse.bsub]'s shapes),
      with an invariant on the accumulator of rows ([inv]: the rows of the
      grouping of a sorted list of pairs) ([gsub_ok]).
    - [grw]/[grw_ok]: the rewrite; [gz] the pass, [fuse_all] after
      [GirFuse.fuse_prog], [fuse_all_ok] and its two corollaries. *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFuse.
From OC Require GirProof.
Import ListNotations.

(** ** Matching GirGen's fixed group code *)

Fixpoint lbeq (f : ge -> ge -> bool) (es fs : list ge) : bool :=
  match es, fs with
  | [], [] => true
  | e :: es', g :: fs' => f e g && lbeq f es' fs'
  | _, _ => false
  end.

(** Equality on the expressions the group code is made of. *)
Fixpoint peq (a b : ge) {struct a} : bool :=
  match a, b with
  | XVar i, XVar j => Nat.eqb i j
  | XNil, XNil => true
  | XTup es, XTup fs => lbeq peq es fs
  | XProj n i x, XProj m j y => Nat.eqb n m && Nat.eqb i j && peq x y
  | XCons h t, XCons h' t' => peq h h' && peq t t'
  | XIf c x y, XIf c' x' y' => peq c c' && peq x x' && peq y y'
  | XMatchL l n c, XMatchL l' n' c' => peq l l' && peq n n' && peq c c'
  | XPrim PRowEq es, XPrim PRowEq fs => lbeq peq es fs
  | _, _ => false
  end.

Lemma lbeq_ok : forall es, Forall (fun a => forall b, peq a b = true -> a = b) es ->
  forall fs, lbeq peq es fs = true -> es = fs.
Proof.
  induction 1 as [|e es He F IH]; intros [|g fs] H; cbn [lbeq] in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [H1 H2]. rewrite (He g H1), (IH fs H2). reflexivity.
Qed.

Lemma peq_ok : forall a b, peq a b = true -> a = b.
Proof.
  induction a as [ i | i | c | a1 b1 IHa IHb | es b1 IHes IHb | c a1 b1 IHc IHa IHb | es IHes | n i a1 IHa | a1 IHa | a1 IHa
                 | a1 l r IHa IHl IHr | | h t IHh IHt | l i b1 IHl IHi IHb | lo hi i b1 IHlo IHhi IHi IHb
                 | n s c b1 IHn IHs IHc IHb | a1 b1 IHa IHb | l n c IHl IHn IHc | p es IHes | ] using fge_ind;
    intros [] H; cbn [peq] in H; try discriminate;
    try (destruct p; try discriminate; destruct p0; try discriminate);
    repeat rewrite andb_true_iff in H;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
    | IH : forall b, peq ?x b = true -> ?x = b, H : peq ?x ?y = true |- _ => apply IH in H; subst
    | IH : Forall _ ?es, H : lbeq peq ?es ?fs = true |- _ => apply (lbeq_ok es IH) in H; subst
    end; reflexivity.
Qed.

Definition gbody : ge :=
  XMatchL (XVar 1)
    (XCons (XTup [XProj 2 0 (XVar 0); XCons (XProj 2 1 (XVar 0)) XNil]) XNil)
    (XIf (XPrim PRowEq [XProj 2 0 (XVar 0); XProj 2 0 (XVar 2)])
         (XCons (XTup [XProj 2 0 (XVar 0); XCons (XProj 2 1 (XVar 2)) (XProj 2 1 (XVar 0))]) (XVar 1))
         (XCons (XTup [XProj 2 0 (XVar 2); XCons (XProj 2 1 (XVar 2)) XNil]) (XCons (XVar 0) (XVar 1)))).

Definition mbody (nk : nat) : ge :=
  XCons (XTup (map (fun i => XProj nk i (XProj 2 0 (XVar 0))) (seq 0 nk) ++ [XProj 2 1 (XVar 0)])) (XVar 1).

Lemma gbody_ok : forall x, group_code x = XFoldR x XNil gbody.
Proof. reflexivity. Qed.

Lemma mbody_ok : forall nk x, rows_of_groups nk x = XFoldR x XNil (mbody nk).
Proof. reflexivity. Qed.

(** ** Evaluation lemmas *)

Lemma geval_var : forall G rho i, geval G rho (XVar i) = nth_error rho i.
Proof. reflexivity. Qed.

Lemma geval_cons : forall G rho h t, geval G rho (XCons h t) =
  match geval G rho h, geval G rho t with Some x, Some (GL l) => Some (GL (x :: l)) | _, _ => None end.
Proof. reflexivity. Qed.

Lemma geval_proj : forall G rho n i a, geval G rho (XProj n i a) =
  match geval G rho a with Some (GT l) => if Nat.eqb (length l) n then nth_error l i else None | _ => None end.
Proof. reflexivity. Qed.

Lemma geval_if : forall G rho c a b, geval G rho (XIf c a b) =
  match geval G rho c with Some (GB true) => geval G rho a | Some (GB false) => geval G rho b | _ => None end.
Proof. reflexivity. Qed.

Lemma geval_let : forall G rho a b, geval G rho (XLet a b) =
  match geval G rho a with Some v => geval G (v :: rho) b | None => None end.
Proof. reflexivity. Qed.

Lemma geval_bail : forall G rho, geval G rho XBail = None.
Proof. reflexivity. Qed.

Lemma geval_const : forall G rho c, geval G rho (XConst c) = Some c.
Proof. reflexivity. Qed.

Lemma geval_nil : forall G rho, geval G rho XNil = Some (GL []).
Proof. reflexivity. Qed.

Lemma uses_vars :forall k kS, existsb (uses k) (map XVar kS) = existsb (fun i => Nat.eqb i k) kS.
Proof. intros k kS. induction kS as [|i kS IH]; [reflexivity |]. cbn [map existsb uses]. rewrite IH. reflexivity. Qed.

Lemma gevals_vars_sh : forall G (pre rho : list gv) kc,
  gevals G (pre ++ rho) (map XVar (map (fun i => length pre + i) kc)) = gevals G rho (map XVar kc).
Proof.
  intros G pre rho kc. induction kc as [|i kc IH]; [reflexivity |]. cbn [map gevals]. rewrite IH.
  rewrite !geval_var. rewrite nth_error_app2 by lia. replace (length pre + i - length pre) with i by lia. reflexivity.
Qed.

Lemma gevals_vars_S : forall G x rho kc, gevals G (x :: rho) (map XVar (map S kc)) = gevals G rho (map XVar kc).
Proof. intros. exact (gevals_vars_sh G [x] rho kc). Qed.

Lemma gevals_vars_SS : forall G x y rho kc,
  gevals G (x :: y :: rho) (map XVar (map (fun i => S (S i)) kc)) = gevals G rho (map XVar kc).
Proof. intros. exact (gevals_vars_sh G [x; y] rho kc). Qed.

Lemma gevals_vars_3 : forall G x y z rho kc,
  gevals G (x :: y :: z :: rho) (map (fun i => XVar (3 + i)) kc) = gevals G rho (map XVar kc).
Proof. intros. rewrite <- (gevals_vars_sh G [x; y; z] rho kc), map_map. reflexivity. Qed.

Lemma gevals_vars_5 : forall G x1 x2 x3 x4 x5 rho kc,
  gevals G (x1 :: x2 :: x3 :: x4 :: x5 :: rho) (map (fun i => XVar (5 + i)) kc) = gevals G rho (map XVar kc).
Proof. intros. rewrite <- (gevals_vars_sh G [x1; x2; x3; x4; x5] rho kc), map_map. reflexivity. Qed.

Lemma skipn_nth' : forall (R : list gv) s g, nth_error R s = Some g -> skipn s R = g :: skipn (S s) R.
Proof.
  induction R as [|r R IH]; intros [|s] g H; cbn in H; try discriminate.
  - injection H as ->. reflexivity.
  - exact (IH s g H).
Qed.

Lemma gevals_projs : forall G rho x R n m s, geval G rho x = Some (GT R) -> length R = n -> s + m <= n ->
  gevals G rho (map (fun j => XProj n j x) (seq s m)) = Some (firstn m (skipn s R)).
Proof.
  intros G rho x R n m. induction m as [|m IH]; intros s Hx L Hs; [reflexivity |].
  cbn [seq map gevals]. rewrite (IH (S s) Hx L) by lia. rewrite geval_proj, Hx, L, Nat.eqb_refl.
  destruct (nth_error R s) as [g|] eqn:Ns.
  - rewrite (skipn_nth' R s g Ns). reflexivity.
  - apply nth_error_None in Ns. lia.
Qed.

Lemma firstn_len_app : forall (A B : list gv), firstn (length A) (A ++ B) = A.
Proof. induction A as [|x A IH]; intros B; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma eq_m1 : forall z, prim_sem (PBin OEq) [z; GI (-1)] = Some (GB true) -> z = GI (-1).
Proof.
  intros z H. cbn [prim_sem] in H. destruct (dec z) as [x|] eqn:Dz; [| discriminate].
  cbn in H. destruct (value_eqb x (VInt (-1))) eqn:E; [| discriminate].
  apply GirProof.value_eqb_true in E. subst x. exact (dec_int z (-1) Dz).
Qed.

Lemma pcmp_lt : forall x y, prim_sem PCmp [x; y] = Some (GI (-1)) -> gcmp x y = Lt.
Proof.
  intros x y H. cbn [prim_sem] in H. unfold gcmp.
  destruct (dec x) as [u|]; [| discriminate]. destruct (dec y) as [w|]; [| discriminate].
  injection H as H. destruct (value_cmp u w); cbn in H; congruence.
Qed.

Lemma rowcmp_lt : forall ts K K', prim_sem (PRowCmp ts) [GT K; GT K'] = Some (GI (-1)) ->
  exists u w, decs K = Some u /\ decs K' = Some w /\ vals_cmp u w = Lt.
Proof.
  intros ts K K' H. cbn [prim_sem] in H.
  destruct (decs K) as [u|]; [| discriminate]. destruct (decs K') as [w|]; [| discriminate].
  injection H as H. exists u, w. split; [reflexivity | split; [reflexivity |]].
  destruct (vals_cmp u w); cbn in H; congruence.
Qed.

Lemma roweq_true : forall K, prim_sem PRowEq [GT K; GT K] = Some (GB true) -> exists u, decs K = Some u.
Proof.
  intros K H. cbn [prim_sem] in H. destruct (decs K) as [u|]; [| discriminate]. exists u. reflexivity.
Qed.

(** ** The grouping, on values *)

Definition pk (K : list gv) (v : gv) : gv := GT [GT K; v].

Definition rowg (g : gv) : gv := match g with GT [GT K; vs] => GT (K ++ [vs]) | _ => GU end.

Definition kok (nk : nat) (p : gv) : Prop := exists K v u, p = GT [GT K; v] /\ length K = nk /\ decs K = Some u.
Definition gok (nk : nat) (g : gv) : Prop := exists K vs u, g = GT [GT K; GL vs] /\ length K = nk /\ decs K = Some u.

Lemma gfold_ok : forall nk P, Forall (kok nk) P ->
  Forall (gok nk) (GirProof.gfold P) /\
  (forall K v P', P = GT [GT K; v] :: P' ->
     exists K' vs rest, GirProof.gfold P = GT [GT K'; GL vs] :: rest /\ decs K' = decs K).
Proof.
  intros nk P. induction 1 as [|p P Hp F IH]; [split; [constructor | intros; discriminate] |].
  destruct Hp as [K [v [u [-> [Lk Dk]]]]]. destruct IH as [IHg _].
  unfold GirProof.gfold. cbn [fold_right]. fold (GirProof.gfold P).
  destruct (GirProof.gfold P) as [|g rest] eqn:Eg.
  - cbn [GirProof.gstep]. split.
    + constructor; [exists K, [v], u; auto | constructor].
    + intros K0 v0 P' Heq. injection Heq as <- <- <-. exists K, [v], []. auto.
  - inversion IHg as [|? ? Hg Hrest]; subst. destruct Hg as [K' [vs [u' [-> [Lk' Dk']]]]].
    cbn [GirProof.gstep GirProof.row_eqb]. rewrite Dk', Dk.
    destruct (vals_eqb u' u) eqn:Ev.
    + split.
      * constructor; [exists K', (v :: vs), u'; auto | exact Hrest].
      * intros K0 v0 P' Heq. injection Heq as <- <- <-. exists K', (v :: vs), rest. split; [reflexivity |].
        apply GirProof.vals_eqb_true in Ev. subst. rewrite Dk', Dk. reflexivity.
    + split.
      * constructor; [exists K, [v], u; auto | constructor; [exists K', vs, u'; auto | exact Hrest]].
      * intros K0 v0 P' Heq. injection Heq as <- <- <-. exists K, [v], (GT [GT K'; GL vs] :: rest). auto.
Qed.

Lemma gfold_nil : forall nk P, Forall (kok nk) P -> GirProof.gfold P = [] -> P = [].
Proof.
  intros nk P F E. destruct P as [|p P]; [reflexivity |]. inversion F as [|? ? Hp _]; subst.
  destruct Hp as [K [v [u [-> _]]]]. destruct (proj2 (gfold_ok nk _ F) K v P eq_refl) as [K' [vs [rest [Eg _]]]].
  rewrite E in Eg. discriminate.
Qed.

Lemma gfold_run : forall K u V W rest, decs K = Some u ->
  fold_right GirProof.gstep (GT [GT K; GL W] :: rest) (map (pk K) V) = GT [GT K; GL (V ++ W)] :: rest.
Proof.
  intros K u V W rest Dk. induction V as [|x V IH]; [reflexivity |].
  cbn [map fold_right]. rewrite IH. unfold pk. cbn [GirProof.gstep GirProof.row_eqb]. rewrite Dk.
  rewrite (proj2 (GirProof.vals_eqb_true u u) eq_refl). reflexivity.
Qed.

Lemma gfold_grp : forall K u V P, decs K = Some u -> V <> [] ->
  (GirProof.gfold P = [] \/ exists K' vs rest u', GirProof.gfold P = GT [GT K'; GL vs] :: rest /\
     decs K' = Some u' /\ vals_eqb u' u = false) ->
  GirProof.gfold (map (pk K) V ++ P) = GT [GT K; GL V] :: GirProof.gfold P.
Proof.
  intros K u V P Dk NV Hh. destruct (exists_last NV) as [V' [x ->]].
  unfold GirProof.gfold at 1. rewrite map_app, !fold_right_app. fold (GirProof.gfold P).
  assert (E1 : fold_right GirProof.gstep (GirProof.gfold P) (map (pk K) [x]) = GT [GT K; GL [x]] :: GirProof.gfold P).
  { cbn [map fold_right]. unfold pk. destruct Hh as [-> | [K' [vs [rest [u' [-> [Dk' Ev]]]]]]]; [reflexivity |].
    cbn [GirProof.gstep GirProof.row_eqb]. rewrite Dk', Dk, Ev. reflexivity. }
  rewrite E1, (gfold_run K u V' [x] _ Dk). reflexivity.
Qed.

Lemma gsorted_cons2 : forall cmp x y r, gsorted cmp (x :: y :: r) = match cmp x y with Lt => gsorted cmp (y :: r) | _ => false end.
Proof. reflexivity. Qed.

Lemma gsorted_tail : forall cmp x r, gsorted cmp (x :: r) = true -> gsorted cmp r = true.
Proof. intros cmp x [|y r] H; [reflexivity |]. rewrite gsorted_cons2 in H. destruct (cmp x y); congruence. Qed.

Lemma pair_cmp_pk : forall K u x y, decs K = Some u -> pair_cmp (pk K x) (pk K y) = gcmp x y.
Proof. intros K u x y Dk. unfold pair_cmp, pk. cbn [row_cmp]. rewrite Dk, GirProof.vals_cmp_refl. reflexivity. Qed.

Lemma sorted_grp : forall K u V P, decs K = Some u -> gsorted gcmp V = true -> gsorted pair_cmp P = true ->
  (forall p P', P = p :: P' -> forall x, pair_cmp (pk K x) p = Lt) ->
  gsorted pair_cmp (map (pk K) V ++ P) = true.
Proof.
  intros K u V P Dk SV SP J. induction V as [|x V IH]; [exact SP |].
  cbn [map app]. destruct V as [|y V].
  - cbn [map app]. destruct P as [|p P']; [reflexivity |]. rewrite gsorted_cons2, (J p P' eq_refl x). exact SP.
  - cbn [map app]. rewrite gsorted_cons2, (pair_cmp_pk K u x y Dk).
    rewrite gsorted_cons2 in SV. destruct (gcmp x y) eqn:Exy; try discriminate. exact (IH SV).
Qed.

(** Equal keys: values of a group in front of the head group of the same
    key join it (the head group keeps its key). *)
Lemma gfold_run2 : forall K K' u V W rest, decs K = Some u -> decs K' = Some u ->
  fold_right GirProof.gstep (GT [GT K'; GL W] :: rest) (map (pk K) V) = GT [GT K'; GL (V ++ W)] :: rest.
Proof.
  intros K K' u V W rest Dk Dk'. induction V as [|x V IH]; [reflexivity |].
  cbn [map fold_right]. rewrite IH. unfold pk. cbn [GirProof.gstep GirProof.row_eqb]. rewrite Dk', Dk.
  rewrite (proj2 (GirProof.vals_eqb_true u u) eq_refl). reflexivity.
Qed.

Lemma gfold_app : forall A B, GirProof.gfold (A ++ B) = fold_right GirProof.gstep (GirProof.gfold B) A.
Proof. intros A B. unfold GirProof.gfold. apply fold_right_app. Qed.

Lemma pair_cmp_pk2 : forall K K' u x y, decs K = Some u -> decs K' = Some u -> pair_cmp (pk K x) (pk K' y) = gcmp x y.
Proof. intros K K' u x y Dk Dk'. unfold pair_cmp, pk. cbn [row_cmp]. rewrite Dk, Dk', GirProof.vals_cmp_refl. reflexivity. Qed.

(** The head group of sorted pairs starts with the first pair's value, its
    key decodes like the first pair's, and its values are sorted. *)
Lemma gfold_hd : forall nk P, Forall (kok nk) P -> gsorted pair_cmp P = true ->
  forall K v P', P = GT [GT K; v] :: P' ->
  exists K' vs rest, GirProof.gfold P = GT [GT K'; GL (v :: vs)] :: rest /\ decs K' = decs K /\ gsorted gcmp (v :: vs) = true.
Proof.
  intros nk P F. induction F as [|p P Hp F IH]; intros HS K v P' E; [discriminate |].
  injection E as E1 E2. subst p P.
  destruct Hp as [K0 [v0 [u [E0 [Lk Dk]]]]]. injection E0 as E3 E4. subst K0 v0.
  change (GirProof.gfold (GT [GT K; v] :: P')) with (GirProof.gstep (GT [GT K; v]) (GirProof.gfold P')).
  destruct P' as [|q Q].
  - exists K, [], []. split; [reflexivity | split; reflexivity].
  - pose proof (gsorted_tail _ _ _ HS) as S'. pose proof (Forall_inv F) as Hq.
    destruct Hq as [K2 [v2 [u2 [E2 [Lk2 Dk2]]]]]. subst q.
    destruct (IH S' K2 v2 Q eq_refl) as [K2' [vs2 [rest [Eg [D2 Sv2]]]]]. rewrite Eg.
    cbn [GirProof.gstep GirProof.row_eqb]. rewrite D2, Dk2, Dk.
    destruct (vals_eqb u2 u) eqn:Ev.
    + apply GirProof.vals_eqb_true in Ev. subst u2.
      exists K2', (v2 :: vs2), rest. split; [reflexivity | split; [congruence |]].
      pose proof (pair_cmp_pk2 K K2 u v v2 Dk Dk2) as Hc. unfold pk in Hc.
      rewrite gsorted_cons2, Hc in HS. rewrite gsorted_cons2.
      destruct (gcmp v v2); try discriminate. exact Sv2.
    + exists K, [], (GT [GT K2'; GL (v2 :: vs2)] :: rest). split; [reflexivity | split; [congruence | reflexivity]].
Qed.

Lemma sorted_run : forall K Kp u V vp ws P', decs K = Some u -> decs Kp = Some u ->
  gsorted gcmp (V ++ vp :: ws) = true -> gsorted pair_cmp (pk Kp vp :: P') = true ->
  gsorted pair_cmp (map (pk K) V ++ pk Kp vp :: P') = true.
Proof.
  intros K Kp u V vp ws P' Dk Dp SV SP. induction V as [|x V IH]; [exact SP |].
  destruct V as [|y V].
  - cbn [map app] in SV |- *. rewrite gsorted_cons2, (pair_cmp_pk2 K Kp u x vp Dk Dp).
    rewrite gsorted_cons2 in SV. destruct (gcmp x vp); try discriminate. exact SP.
  - cbn [map app] in SV, IH |- *. rewrite gsorted_cons2, (pair_cmp_pk2 K K u x y Dk Dk).
    rewrite gsorted_cons2 in SV. destruct (gcmp x y); try discriminate. exact (IH SV).
Qed.

Lemma eq_z : forall z n, prim_sem (PBin OEq) [z; GI n] = Some (GB true) -> z = GI n.
Proof.
  intros z n H. cbn [prim_sem] in H. destruct (dec z) as [x|] eqn:Dz; [| discriminate].
  cbn in H. destruct (value_eqb x (VInt n)) eqn:E; [| discriminate].
  apply GirProof.value_eqb_true in E. subst x. exact (dec_int z n Dz).
Qed.

Lemma pcmp_zero : forall x y, prim_sem PCmp [x; y] = Some (GI 0) -> exists a, decs [x] = Some [a] /\ decs [y] = Some [a].
Proof.
  intros x y H. cbn [prim_sem] in H.
  destruct (dec x) as [a|] eqn:Dx; [| discriminate]. destruct (dec y) as [b|] eqn:Dy; [| discriminate].
  injection H as H. destruct (value_cmp a b) eqn:C; cbn in H; try discriminate.
  apply value_cmp_eq in C. subst b. exists a. unfold decs. cbn. rewrite Dx, Dy. split; reflexivity.
Qed.

(** The rows of the grouping of the pairs [P], and [P] sorted with good keys. *)
Definition inv (nk : nat) (a : gv) (P : list gv) : Prop :=
  a = GL (map rowg (GirProof.gfold P)) /\ gsorted pair_cmp P = true /\ Forall (kok nk) P.

(** ** The code of one group *)

Fixpoint vars_eq (ks : list ge) (kc : list nat) : bool :=
  match ks, kc with
  | [], [] => true
  | XVar j :: ks', i :: kc' => Nat.eqb j i && vars_eq ks' kc'
  | _, _ => false
  end.

Lemma vars_eq_ok : forall ks kc, vars_eq ks kc = true -> ks = map XVar kc.
Proof.
  induction ks as [|e ks IH]; intros [|i kc] H; cbn [vars_eq] in H; try discriminate; [reflexivity | |].
  - destruct e; discriminate.
  - destruct e; try discriminate. apply andb_true_iff in H as [H1 H2]. apply Nat.eqb_eq in H1. subst.
    rewrite (IH kc H2). reflexivity.
Qed.

Fixpoint fpos (i : nat) (es : list ge) : option nat :=
  match es with
  | [] => None
  | XVar j :: r => if Nat.eqb j i then Some 0 else option_map S (fpos i r)
  | _ :: r => option_map S (fpos i r)
  end.

Lemma fpos_ok : forall i es j, fpos i es = Some j -> nth_error es j = Some (XVar i).
Proof.
  intros i. induction es as [|e r IH]; intros j H; cbn [fpos] in H; [discriminate |].
  assert (Hr : option_map S (fpos i r) = Some j -> nth_error (e :: r) j = Some (XVar i)).
  { destruct (fpos i r) as [j'|] eqn:F; cbn; intros Hj; [| discriminate]. injection Hj as <-. first [exact (IH j' F) | exact (IH j' eq_refl)]. }
  destruct e; try exact (Hr H). destruct (Nat.eqb i0 i) eqn:E; [| exact (Hr H)].
  injection H as <-. apply Nat.eqb_eq in E. subst. reflexivity.
Qed.

Fixpoint vpos (es : list ge) (kc : list nat) : option (list nat) :=
  match kc with
  | [] => Some []
  | i :: r => match fpos i es, vpos es r with Some j, Some js => Some (j :: js) | _, _ => None end
  end.

Lemma gevals_nth : forall G rho es vs j x, gevals G rho es = Some vs -> nth_error es j = Some x ->
  nth_error vs j = geval G rho x.
Proof.
  intros G rho. induction es as [|e es IH]; intros vs j x H N; [destruct j; discriminate |].
  cbn [gevals] in H. destruct (geval G rho e) as [v|] eqn:Ee; [| discriminate].
  destruct (gevals G rho es) as [ws|] eqn:Ews; [| discriminate]. injection H as <-.
  destruct j as [|j]; cbn in N |- *.
  - injection N as <-. symmetry. exact Ee.
  - exact (IH ws j x eq_refl N).
Qed.

Lemma vpos_ok : forall G rho es vs kc kc', vpos es kc = Some kc' -> gevals G rho es = Some vs ->
  gevals G vs (map XVar kc') = gevals G rho (map XVar kc).
Proof.
  intros G rho es vs kc. induction kc as [|i kc IH]; intros kc' P H; cbn [vpos] in P.
  - injection P as <-. reflexivity.
  - destruct (fpos i es) as [j|] eqn:F; [| discriminate]. destruct (vpos es kc) as [js|] eqn:V; [| discriminate].
    injection P as <-. cbn [map gevals]. rewrite (IH js eq_refl H), !geval_var.
    rewrite (gevals_nth G rho es vs j (XVar i) H (fpos_ok i es j F)). reflexivity.
Qed.

(** An emission's value, in front of the accumulator (local [k]) and
    below its head, or a bail. *)
Definition vstep (k : nat) (v : ge) : ge :=
  XLet v (XIf (XMatchL (XVar (S k)) (XConst (GB true))
                 (XPrim (PBin OEq) [XPrim PCmp [XVar 2; XVar 0]; XConst (GI (-1))]))
              (XCons (XVar 0) (XVar (S k))) XBail).

(** An emission of a pair: its key's fields, its value, the accumulator. *)
Definition emit (e : ge) : option (list ge * ge * nat) :=
  match e with
  | XCons (XTup [XTup ks; v]) (XVar i) => Some (ks, v, i)
  | _ => None
  end.

Lemma emit_ok : forall e ks v i, emit e = Some (ks, v, i) -> e = XCons (XTup [XTup ks; v]) (XVar i).
Proof.
  intros e. unfold emit.
  repeat (match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end);
    intros; try discriminate; congruence.
Qed.

Fixpoint vsub (k : nat) (kc : list nat) (e : ge) {struct e} : option ge :=
  match e with
  | XVar i => if Nat.eqb i k then Some (XVar k) else None
  | XCons h t =>
      match emit (XCons h t) with
      | Some (ks, v, i) => if Nat.eqb i k && negb (uses k v) && vars_eq ks kc then Some (vstep k v) else None
      | None => None
      end
  | XIf a b d =>
      if uses k a then None else
      match vsub k kc b, vsub k kc d with Some b', Some d' => Some (XIf a b' d') | _, _ => None end
  | XLet a b => if uses k a then None else match vsub (S k) (map S kc) b with Some b' => Some (XLet a b') | None => None end
  | XWith es b =>
      match wpos k es, vpos es kc with
      | Some j, Some kc' => match vsub j kc' b with Some b' => Some (XWith es b') | None => None end
      | _, _ => None
      end
  | XRange lo hi (XVar i) b =>
      if Nat.eqb i k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b) then
        match vsub 1 (map (fun i => S (S i)) kc) b with Some b' => Some (XRange lo hi (XVar k) b') | None => None end
      else None
  | _ => None
  end.

Theorem vsub_ok : forall e k kc e', vsub k kc e = Some e' ->
  forall G pre post KK la r, length pre = k ->
  (forall b, gevals G (pre ++ b :: post) (map XVar kc) = KK) ->
  gsorted gcmp la = true ->
  geval G (pre ++ GL la :: post) e' = Some r ->
  exists V, r = GL (V ++ la) /\ gsorted gcmp (V ++ la) = true /\
    forall K, (V = [] \/ KK = Some K) -> forall l, geval G (pre ++ GL l :: post) e = Some (GL (map (pk K) V ++ l)).
Proof.
  intros e.
  induction e as [ i | i | cc | a0 b IHa IHb | es b IHes IHb | cd a0 b IHc IHa IHb | es IHes | n i a0 IHa | a0 IHa | a0 IHa
                 | a0 l0 r0 IHa IHl IHr | | h t IHh IHt | l0 i0 b IHl IHi IHb | lo hi i0 b IHlo IHhi IHi IHb
                 | n s cw b IHn IHs IHc IHb | a0 b IHa IHb | l0 n cm IHl IHn IHc | p es IHes | ] using fge_ind;
    intros k kc e' B G pre post KK la r L HK Sla H; cbn [vsub] in B; try discriminate.
  - (* the accumulator *)
    destruct (Nat.eqb i k) eqn:Ei; [| discriminate]. apply Nat.eqb_eq in Ei. subst i. injection B as <-.
    rewrite geval_var, <- L, nth_mid in H. injection H as <-. exists []. split; [reflexivity | split; [exact Sla |]].
    intros K _ l. rewrite geval_var, <- L, nth_mid. reflexivity.
  - (* XLet *)
    destruct (uses k a0) eqn:Ua; [discriminate |]. destruct (vsub (S k) (map S kc) b) as [b'|] eqn:Eb; [| discriminate].
    injection B as <-. rewrite <- L in Ua.
    destruct (geval G (pre ++ GL la :: post) a0) as [va|] eqn:Ea; [| rewrite (let_none _ _ _ _ Ea) in H; discriminate].
    rewrite (let_some _ _ _ _ _ Ea) in H.
    assert (HK' : forall bb, gevals G ((va :: pre) ++ bb :: post) (map XVar (map S kc)) = KK)
      by (intros bb; cbn [app]; rewrite gevals_vars_S; apply HK).
    destruct (IHb (S k) (map S kc) b' Eb G (va :: pre) post KK la r (f_equal S L) HK' Sla H) as [V [HV [SV HE]]].
    exists V. split; [exact HV | split; [exact SV |]]. intros K HKK l.
    rewrite (let_some G _ a0 b va); [exact (HE K HKK l) |]. rewrite (geval_upd G a0 pre post (GL l) (GL la) Ua). exact Ea.
  - (* XWith *)
    destruct (wpos k es) as [j|] eqn:W; [| discriminate]. destruct (vpos es kc) as [kc'|] eqn:Vp; [| discriminate].
    destruct (vsub j kc' b) as [b'|] eqn:Eb; [| discriminate].
    injection B as <-. rewrite geval_with in H.
    destruct (gevals G (pre ++ GL la :: post) es) as [vs|] eqn:Es; [| discriminate].
    destruct (wpos_evals G k es j pre post (GL la) vs W L Es) as [pre' [post' [Lp Hb]]].
    rewrite (Hb (GL la)) in Es. injection Es as <-.
    assert (HK' : forall bb, gevals G (pre' ++ bb :: post') (map XVar kc') = KK)
      by (intros bb; rewrite (vpos_ok G (pre ++ bb :: post) es _ kc kc' Vp (Hb bb)); apply HK).
    destruct (IHb j kc' b' Eb G pre' post' KK la r Lp HK' Sla H) as [V [HV [SV HE]]].
    exists V. split; [exact HV | split; [exact SV |]]. intros K HKK l. rewrite geval_with, (Hb (GL l)). exact (HE K HKK l).
  - (* XIf *)
    destruct (uses k cd) eqn:Uc; [discriminate |]. destruct (vsub k kc a0) as [a'|] eqn:Ea; [| discriminate].
    destruct (vsub k kc b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-. rewrite <- L in Uc.
    rewrite geval_if in H. destruct (geval G (pre ++ GL la :: post) cd) as [vc|] eqn:Ec; [| discriminate].
    assert (Ec' : forall l, geval G (pre ++ GL l :: post) cd = Some vc)
      by (intros l; rewrite (geval_upd G cd pre post (GL l) (GL la) Uc); exact Ec).
    destruct vc as [| [] | | | | | | | | |]; try discriminate.
    + destruct (IHa k kc a' Ea G pre post KK la r L HK Sla H) as [V [HV [SV HE]]].
      exists V. split; [exact HV | split; [exact SV |]]. intros K HKK l. rewrite geval_if, Ec'. exact (HE K HKK l).
    + destruct (IHb k kc b' Eb G pre post KK la r L HK Sla H) as [V [HV [SV HE]]].
      exists V. split; [exact HV | split; [exact SV |]]. intros K HKK l. rewrite geval_if, Ec'. exact (HE K HKK l).
  - (* an emission *)
    destruct (emit (XCons h t)) as [[[ks v] i]|] eqn:Em; [| discriminate].
    apply emit_ok in Em. injection Em as -> ->.
    destruct (Nat.eqb i k && negb (uses k v) && vars_eq ks kc) eqn:C; [| discriminate].
    injection B as <-. repeat rewrite andb_true_iff in C. destruct C as [[C1 C2] C3].
    apply Nat.eqb_eq in C1. subst i. apply negb_true_iff in C2. rewrite <- L in C2. apply vars_eq_ok in C3. subst ks.
    unfold vstep in H. destruct (geval G (pre ++ GL la :: post) v) as [x|] eqn:Ex; [| rewrite (let_none _ _ _ _ Ex) in H; discriminate].
    rewrite (let_some _ _ _ _ _ Ex), geval_if, geval_matchl' in H.
    assert (Nk : nth_error (x :: pre ++ GL la :: post) (S k) = Some (GL la)) by (cbn [nth_error]; rewrite <- L; apply nth_mid).
    rewrite geval_var, Nk in H.
    assert (Hr : r = GL (x :: la) /\ gsorted gcmp (x :: la) = true).
    { destruct la as [|y t]; cbv beta iota in H.
      - rewrite geval_const in H. cbv beta iota in H. rewrite geval_cons, !geval_var, Nk in H. cbn [nth_error] in H.
        split; [congruence | reflexivity].
      - rewrite geval_prim in H. cbn [gevals] in H. rewrite geval_prim in H. cbn [gevals] in H.
        rewrite !geval_var, geval_const in H. cbn [nth_error] in H. cbv beta iota in H.
        destruct (prim_sem PCmp [x; y]) as [z|] eqn:Ez; cbv beta iota in H; [| discriminate].
        destruct (prim_sem (PBin OEq) [z; GI (-1)]) as [[| [] | | | | | | | | |]|] eqn:Eq; cbv beta iota in H; try discriminate.
        all: try (rewrite geval_bail in H; discriminate).
        apply eq_m1 in Eq. subst z. rewrite geval_cons, !geval_var, Nk in H. cbn [nth_error] in H.
        split; [congruence | rewrite gsorted_cons2, (pcmp_lt x y Ez); exact Sla]. }
    exists [x]. split; [exact (proj1 Hr) | split; [exact (proj2 Hr) |]].
    intros K [HKK | HKK] l; [discriminate |].
    rewrite geval_cons, geval_tup. cbn [gevals]. rewrite geval_tup, (HK (GL l)), HKK.
    rewrite (geval_upd G v pre post (GL l) (GL la) C2), Ex, geval_var, <- L, nth_mid. reflexivity.
  - (* a scan *)
    destruct i0 as [iv | | | | | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (Nat.eqb iv k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b)) eqn:C; [| discriminate].
    destruct (vsub 1 (map (fun i => S (S i)) kc) b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-.
    repeat rewrite andb_true_iff in C. destruct C as [[[C1 C2] C3] C4].
    apply Nat.eqb_eq in C1. subst iv. apply negb_true_iff in C2, C3, C4. rewrite <- L in C2, C3, C4.
    rewrite geval_range, geval_var, <- L, nth_mid in H.
    destruct (geval G (pre ++ GL la :: post) lo) as [[| | nl | | | | | | | |]|] eqn:Elo; try discriminate.
    destruct (geval G (pre ++ GL la :: post) hi) as [[| | nh | | | | | | | |]|] eqn:Ehi; try discriminate.
    assert (RG : forall m r0, range_go G (pre ++ GL la :: post) b' nh (GL la) m = Some r0 ->
      exists V, r0 = GL (V ++ la) /\ gsorted gcmp (V ++ la) = true /\
        forall K, (V = [] \/ KK = Some K) -> forall l, range_go G (pre ++ GL l :: post) b nh (GL l) m = Some (GL (map (pk K) V ++ l))).
    { induction m as [|m IHm]; intros r0 Hm.
      - cbn in Hm. injection Hm as <-. exists []. split; [reflexivity | split; [exact Sla |]]. intros K _ l. reflexivity.
      - cbn [range_go] in Hm |- *.
        destruct (range_go G (pre ++ GL la :: post) b' nh (GL la) m) as [x|] eqn:Ex; [| discriminate].
        destruct (IHm x eq_refl) as [V1 [HV1 [SV1 HE1]]]. subst x.
        assert (HK' : forall bb, gevals G ([GI (nh - Z.of_nat (S m))] ++ bb :: pre ++ GL la :: post)
                                   (map XVar (map (fun i => S (S i)) kc)) = KK)
          by (intros bb; cbn [app]; rewrite gevals_vars_SS; apply HK).
        destruct (IHb 1 _ b' Eb G [GI (nh - Z.of_nat (S m))] (pre ++ GL la :: post) KK (V1 ++ la) r0 eq_refl HK' SV1 Hm)
          as [V2 [HV2 [SV2 HE2]]].
        exists (V2 ++ V1). split; [rewrite <- app_assoc; exact HV2 | split; [rewrite <- app_assoc; exact SV2 |]].
        intros K HKK l.
        assert (H1 : V1 = [] \/ KK = Some K) by (destruct HKK as [HKK | HKK]; [left; apply app_eq_nil in HKK; tauto | right; exact HKK]).
        assert (H2 : V2 = [] \/ KK = Some K) by (destruct HKK as [HKK | HKK]; [left; apply app_eq_nil in HKK; tauto | right; exact HKK]).
        rewrite (HE1 K H1 l), map_app, <- app_assoc.
        pose proof (geval_upd G b (GI (nh - Z.of_nat (S m)) :: GL (map (pk K) V1 ++ l) :: pre) post (GL l) (GL la) C4) as U.
        cbn [app] in U. rewrite U. exact (HE2 K H2 (map (pk K) V1 ++ l)). }
    destruct (RG _ _ H) as [V [HV [SV HE]]]. exists V. split; [exact HV | split; [exact SV |]].
    intros K HKK l. rewrite geval_range, geval_var.
    rewrite (geval_upd G lo pre post (GL l) (GL la) C2), Elo, (geval_upd G hi pre post (GL l) (GL la) C3), Ehi, <- L, nth_mid.
    exact (HE K HKK l).
Qed.

(** ** Group points *)

Fixpoint xvars (es : list ge) : option (list nat) :=
  match es with
  | [] => Some []
  | XVar i :: r => option_map (cons i) (xvars r)
  | _ => None
  end.

(** Where the first emission's key comes from, seen from [e]'s
    environment (a guess; [vsub] checks it). *)
Fixpoint ekey (k : nat) (e : ge) {struct e} : option (list nat) :=
  match e with
  | XCons (XTup [XTup ks; _]) (XVar _) => xvars ks
  | XIf _ b d => match ekey k b with Some x => Some x | None => ekey k d end
  | XLet _ b =>
      match ekey (S k) b with
      | Some l => if existsb (Nat.eqb 0) l then None else Some (map pred l)
      | None => None
      end
  | XWith es b =>
      match wpos k es with
      | Some j => match ekey j b with Some l => xvars (map (fun i => nth i es XBail) l) | None => None end
      | None => None
      end
  | XRange _ _ _ b =>
      match ekey 1 b with
      | Some l => if existsb (fun i => Nat.ltb i 2) l then None else Some (map (fun i => i - 2) l)
      | None => None
      end
  | _ => None
  end.

Definition kt (d : nat) (kS : list nat) : ge := XTup (map (fun i => XVar (d + i)) kS).

(** The group's code [ev] with its accumulator (local [k]) read from the
    new local 0 and the rest of the environment [d] deeper. *)
Definition rk (d k : nat) (ev : ge) : ge := ren (fun i => if Nat.eqb i k then 0 else d + i) ev.

Lemma rk_ok : forall G ev k d W rho0 pre post, length pre = k ->
  (forall i, i <> k -> nth_error rho0 (d + i) = nth_error (pre ++ W :: post) i) ->
  geval G (W :: rho0) (rk (S d) k ev) = geval G (pre ++ W :: post) ev.
Proof.
  intros G ev k d W rho0 pre post L Hs. unfold rk. apply geval_ren. intros i _. cbv beta.
  destruct (Nat.eqb i k) eqn:Ei.
  - apply Nat.eqb_eq in Ei. subst i. cbn [nth_error]. rewrite <- L, nth_mid. reflexivity.
  - apply Nat.eqb_neq in Ei. exact (Hs i Ei).
Qed.

(** The group point's code, for a key of one field at local [g]. With no
    row yet: the values [V] (the group's code from [[]]), then, if [V] is
    not empty, the row [g, V], after checking that the key decodes. With a
    head row: the key is compared with the head row's ([PCmp] of the
    fields: the head row's type is the least one in the compiler's first
    round of a loop, and a primitive on it is unreachable code, so the
    field is compared, not a tuple of it). Equal keys (consecutive group
    points of one group): the group's code runs from the head row's values
    [W], giving [V ++ W], and the head row becomes (its key, [V ++ W]).
    The key below the head row's: [V] from [[]] and, if not empty, the row
    [g, V] in front. Otherwise the code bails. *)
Definition gpt (k g : nat) (ev : ge) : ge :=
  XMatchL (XVar k)
    (XLet (XLet XNil (rk 1 k ev))
       (XMatchL (XVar 0) (XVar (S k))
          (XIf (XPrim PRowEq [kt 3 [g]; kt 3 [g]])
               (XCons (XTup [XVar (3 + g); XVar 2]) (XVar (3 + k)))
               XBail)))
    (XLet (XPrim PCmp [XVar (2 + g); XProj 2 0 (XVar 0)])
       (XIf (XPrim (PBin OEq) [XVar 0; XConst (GI 0)])
          (XLet (XLet (XProj 2 1 (XVar 1)) (rk 4 k ev))
             (XCons (XTup [XProj 2 0 (XVar 2); XVar 0]) (XVar 3)))
          (XIf (XPrim (PBin OEq) [XVar 0; XConst (GI (-1))])
             (XLet (XLet XNil (rk 4 k ev))
                (XMatchL (XVar 0) (XVar (4 + k))
                   (XCons (XTup [XVar (6 + g); XVar 2]) (XVar (6 + k)))))
             XBail))).

(** Where a group point is worth making (untrusted, for speed only: the
    checks in [gpt] decide correctness). [tg] tags the locals: 1 the index
    of a scan (increasing), 2 a table's row read at such an index, 3 the
    row's first field. Rows of a table are sorted, so the first field of
    the rows of a scan never decreases, and consecutive group points with
    that key do not fail [gpt]'s key check; with any other key (another
    column of the table, whose values repeat out of order) they would, and
    the fused code would bail where the original code does not. *)
Definition tag (tg : list nat) (a : ge) : nat :=
  match a with
  | XVar j => nth j tg 0
  | XPrim PGet [_; XVar j] =>
      match nth j tg 0 with 1 => 2 | 7 => 6 | _ => 0 end
  | XProj 2 1 (XVar j) => if Nat.eqb (nth j tg 0) 2 then 4 else 0
  | XProj _ 0 (XVar j) =>
      match nth j tg 0 with 2 => 3 | 6 => 5 | _ => 0 end
  | _ => 0
  end.

(** The values must come in order too ([vstep]'s check): accepted when
    each emitted value (or its first field) is the second field of the
    outermost scan's two-field row (tag 4: rows sorted, so within a key the
    values increase) or the first field of an inner scan's row (tag 5:
    increasing within one round of the outer scan). Tags 7 and 6: an inner
    scan's index and row. Untrusted, like [tag]: a value computed from the
    row (arithmetic, a string) may come in any order, and the fused code
    would bail. *)
Definition lead_ok (tg : list nat) (v : ge) : bool :=
  match v with
  | XVar j | XTup (XVar j :: _) => let t := nth j tg 0 in Nat.eqb t 4 || Nat.eqb t 5
  | _ => false
  end.

Fixpoint vgood (tg : list nat) (e : ge) {struct e} : bool :=
  match e with
  | XCons (XTup [XTup _; v]) (XVar _) => lead_ok tg v
  | XIf _ b d => vgood tg b && vgood tg d
  | XLet a b => vgood (tag tg a :: tg) b
  | XWith es b => vgood (map (tag tg) es) b
  | XRange _ _ _ b => vgood (7 :: 0 :: tg) b
  | _ => true
  end.

Definition gp (nk : nat) (ts : list ty) (tg : list nat) (k : nat) (e : ge) : option ge :=
  match ekey k e with
  | Some [g] =>
      if Nat.eqb nk 1 && negb (Nat.eqb g k) && (Nat.eqb (nth g tg 0) 3 && vgood tg e) then
        match vsub k [g] e with Some ev => Some (gpt k g ev) | None => None end
      else None
  | _ => None
  end.

Lemma pcmp_key : forall x y, prim_sem PCmp [x; y] = Some (GI (-1)) ->
  exists u w, decs [x] = Some u /\ decs [y] = Some w /\ vals_cmp u w = Lt.
Proof.
  intros x y H. cbn [prim_sem] in H.
  destruct (dec x) as [a|] eqn:Dx; [| discriminate]. destruct (dec y) as [b|] eqn:Dy; [| discriminate].
  injection H as H. exists [a], [b]. unfold decs. cbn. rewrite Dx, Dy. split; [reflexivity | split; [reflexivity |]].
  cbn [vals_cmp]. destruct (value_cmp a b); cbn in H; congruence.
Qed.

Lemma gp_ok : forall nk ts tg k e e', gp nk ts tg k e = Some e' ->
  forall G pre post a P r, length pre = k -> inv nk a P -> geval G (pre ++ a :: post) e' = Some r ->
  exists E, (forall l, geval G (pre ++ GL l :: post) e = Some (GL (E ++ l))) /\ inv nk r (E ++ P).
Proof.
  intros nk ts tg k e e' B G pre post a P r L Ia H. unfold gp in B.
  destruct (ekey k e) as [kS|]; [| discriminate]. destruct kS as [|g [|? ?]]; try discriminate.
  destruct (Nat.eqb nk 1 && negb (Nat.eqb g k) && (Nat.eqb (nth g tg 0) 3 && vgood tg e)) eqn:C; [| discriminate].
  destruct (vsub k [g] e) as [ev|] eqn:Ev; [| discriminate]. injection B as <-. unfold gpt in H.
  apply andb_true_iff in C as [C _]. apply andb_true_iff in C as [C1 C2]. apply Nat.eqb_eq in C1. subst nk. apply negb_true_iff in C2.
  apply Nat.eqb_neq in C2.
  destruct Ia as [Ha [SP FP]]. subst a.
  remember (map rowg (GirProof.gfold P)) as RA eqn:ERA.
  assert (Nacc : forall b, nth_error (pre ++ b :: post) k = Some b) by (intros b; rewrite <- L; apply nth_mid).
  remember (nth_error (pre ++ GL RA :: post) g) as kg eqn:Ekg.
  assert (Nk : forall b, nth_error (pre ++ b :: post) g = kg) by (intros b; rewrite Ekg; apply nth_upd; lia).
  assert (HK : forall b, gevals G (pre ++ b :: post) (map XVar [g]) = option_map (fun x => [x]) kg).
  { intros b. cbn [map gevals]. rewrite geval_var, Nk. destruct kg; reflexivity. }
  rewrite geval_matchl', geval_var, Nacc in H.
  destruct RA as [|h t]; cbv beta iota in H.
  - (* no row yet *)
    assert (P0 : P = []) by (symmetry in ERA; apply map_eq_nil in ERA; exact (gfold_nil 1 P FP ERA)). subst P.
    rewrite geval_let, geval_let, geval_nil in H. cbv beta iota in H.
    rewrite (rk_ok G ev k 0 (GL []) (pre ++ GL [] :: post) pre post L) in H
      by (intros i Hi; cbn [Nat.add]; reflexivity).
    destruct (geval G (pre ++ GL [] :: post) ev) as [rv|] eqn:Erv; cbv beta iota in H; [| discriminate].
    destruct (vsub_ok e k [g] ev Ev G pre post _ [] rv L HK eq_refl Erv) as [V [HV [SV HE]]].
    rewrite app_nil_r in HV, SV. subst rv.
    rewrite geval_matchl', geval_var in H. cbn [nth_error] in H.
    destruct V as [|v0 vt]; cbv beta iota in H.
    + (* no values: no row *)
      rewrite geval_var in H. cbn [nth_error] in H. rewrite Nacc in H. injection H as <-.
      exists []. split; [intros l; exact (HE [] (or_introl eq_refl) l) |].
      cbn [app]. split; [reflexivity | split; [reflexivity | constructor]].
    + (* the last group: its key decodes *)
      assert (Gt3 : geval G (v0 :: GL vt :: GL (v0 :: vt) :: pre ++ GL [] :: post) (kt 3 [g]) = option_map (fun x => GT [x]) kg).
      { unfold kt. rewrite geval_tup. cbn [map gevals]. rewrite geval_var. cbn [nth_error Nat.add]. rewrite Nk.
        destruct kg; reflexivity. }
      destruct kg as [x|]; cbn [option_map] in Gt3.
      2:{ rewrite geval_if, geval_prim in H. cbn [gevals] in H. rewrite Gt3 in H. cbv beta iota in H. discriminate. }
      rewrite geval_if, (prim2_eval _ _ _ _ _ _ _ Gt3 Gt3) in H.
      destruct (prim_sem PRowEq [GT [x]; GT [x]]) as [[| [] | | | | | | | | |]|] eqn:Eq; cbv beta iota in H; try discriminate.
      all: try (rewrite geval_bail in H; discriminate).
      destruct (roweq_true [x] Eq) as [u Dk].
      rewrite geval_cons, geval_tup in H. cbn [gevals] in H. rewrite !geval_var in H.
      cbn [nth_error Nat.add] in H. rewrite Nk, Nacc in H. cbv beta iota in H. injection H as <-.
      exists (map (pk [x]) (v0 :: vt)). split; [intros l; exact (HE [x] (or_intror eq_refl) l) |].
      unfold inv. split; [| split].
      * rewrite (gfold_grp [x] u (v0 :: vt) [] Dk ltac:(discriminate) (or_introl eq_refl)). reflexivity.
      * exact (sorted_grp [x] u (v0 :: vt) [] Dk SV eq_refl ltac:(intros; discriminate)).
      * rewrite app_nil_r. apply Forall_forall. intros p Hp. apply in_map_iff in Hp as [y [<- _]]. exists [x], y, u. auto.
  - (* a head row: its group *)
    destruct P as [|p P']; [cbn in ERA; discriminate ERA |].
    pose proof (Forall_inv FP) as Hp. destruct Hp as [Kp [vp [up [Ep [Lp Dp]]]]]. subst p.
    destruct (gfold_hd 1 _ FP SP Kp vp P' eq_refl) as [K' [vs [rest [Eg [DK' Svs]]]]].
    destruct (gfold_ok 1 _ FP) as [FG _].
    rewrite Eg in ERA, FG. cbn [map] in ERA.
    injection ERA as Erh Ert. subst h t. pose proof (Forall_inv FG) as Hg.
    destruct Hg as [K1 [vs1 [u1 [Eg1 [LK1 DK1]]]]]. injection Eg1 as E1 E2. subst K1 vs1.
    destruct K' as [|k1 [|? ?]]; try discriminate LK1.
    cbn [rowg app] in H.
    assert (Ek : geval G (GT [k1; GL (vp :: vs)] :: GL (map rowg rest) :: pre ++ GL (GT [k1; GL (vp :: vs)] :: map rowg rest) :: post)
                   (XVar (2 + g)) = kg)
      by (rewrite geval_var; cbn [nth_error Nat.add]; apply Nk).
    assert (Eh0 : geval G (GT [k1; GL (vp :: vs)] :: GL (map rowg rest) :: pre ++ GL (GT [k1; GL (vp :: vs)] :: map rowg rest) :: post)
                   (XProj 2 0 (XVar 0)) = Some k1)
      by (rewrite geval_proj, geval_var; reflexivity).
    destruct kg as [x|].
    2:{ rewrite geval_let, geval_prim in H. cbn [gevals] in H. rewrite Ek in H. cbv beta iota in H. discriminate. }
    rewrite geval_let, (prim2_eval _ _ _ _ _ _ _ Ek Eh0) in H.
    destruct (prim_sem PCmp [x; k1]) as [c|] eqn:Ec; cbv beta iota in H; [| discriminate].
    rewrite geval_if, geval_prim in H. cbn [gevals] in H. rewrite geval_var, geval_const in H. cbn [nth_error] in H.
    cbv beta iota in H.
    destruct (prim_sem (PBin OEq) [c; GI 0]) as [[| [] | | | | | | | | |]|] eqn:Eq0; cbv beta iota in H; try discriminate.
    + (* equal keys: the group goes on in the head row *)
      apply eq_z in Eq0. subst c. destruct (pcmp_zero x k1 Ec) as [a0 [Dx Dk1]].
      rewrite geval_let, geval_let in H.
      rewrite (geval_proj G _ 2 1 (XVar 1)), geval_var in H. cbn [nth_error length Nat.eqb] in H. cbv beta iota in H.
      rewrite (rk_ok G ev k 3 (GL (vp :: vs)) _ pre post L) in H
        by (intros i Hi; cbn [nth_error Nat.add]; apply nth_upd; lia).
      destruct (geval G (pre ++ GL (vp :: vs) :: post) ev) as [rv|] eqn:Erv; cbv beta iota in H; [| discriminate].
      destruct (vsub_ok e k [g] ev Ev G pre post _ (vp :: vs) rv L HK Svs Erv) as [V [HV [SV HE]]]. subst rv.
      rewrite geval_cons, geval_tup in H. cbn [gevals] in H. rewrite geval_proj, !geval_var in H.
      cbn [nth_error length Nat.eqb] in H. cbv beta iota in H. injection H as <-.
      assert (DKp : decs Kp = Some [a0]) by (rewrite <- DK'; exact Dk1).
      exists (map (pk [x]) V). split; [intros l; exact (HE [x] (or_intror eq_refl) l) |].
      unfold inv. split; [| split].
      * rewrite gfold_app, Eg, (gfold_run2 [x] [k1] [a0] V (vp :: vs) rest Dx Dk1). reflexivity.
      * exact (sorted_run [x] Kp [a0] V vp vs P' Dx DKp SV SP).
      * apply Forall_app. split; [| exact FP].
        apply Forall_forall. intros p Hp. apply in_map_iff in Hp as [y [<- _]]. exists [x], y, [a0]. auto.
    + (* the key below the head row's: a new group in front *)
      rewrite geval_if, geval_prim in H. cbn [gevals] in H. rewrite geval_var, geval_const in H. cbn [nth_error] in H.
      cbv beta iota in H.
      destruct (prim_sem (PBin OEq) [c; GI (-1)]) as [[| [] | | | | | | | | |]|] eqn:Eq1; cbv beta iota in H; try discriminate.
      all: try (rewrite geval_bail in H; discriminate).
      apply eq_m1 in Eq1. subst c. destruct (pcmp_key x k1 Ec) as [u [w [Dk [Dw Cuw]]]].
      rewrite geval_let, geval_let, geval_nil in H. cbv beta iota in H.
      rewrite (rk_ok G ev k 3 (GL []) _ pre post L) in H
        by (intros i Hi; cbn [nth_error Nat.add]; apply nth_upd; lia).
      destruct (geval G (pre ++ GL [] :: post) ev) as [rv|] eqn:Erv; cbv beta iota in H; [| discriminate].
      destruct (vsub_ok e k [g] ev Ev G pre post _ [] rv L HK eq_refl Erv) as [V [HV [SV HE]]].
      rewrite app_nil_r in HV, SV. subst rv.
      rewrite geval_matchl', geval_var in H. cbn [nth_error] in H.
      destruct V as [|v0 vt]; cbv beta iota in H.
      * (* no values: no row *)
        rewrite geval_var in H. cbn [nth_error Nat.add] in H. rewrite Nacc in H. injection H as <-.
        exists []. split; [intros l; exact (HE [] (or_introl eq_refl) l) |].
        cbn [app]. unfold inv. split; [rewrite Eg; reflexivity | split; assumption].
      * rewrite geval_cons, geval_tup in H. cbn [gevals] in H. rewrite !geval_var in H.
        cbn [nth_error Nat.add] in H. rewrite Nk, Nacc in H. cbv beta iota in H. injection H as <-.
        exists (map (pk [x]) (v0 :: vt)). split; [intros l; exact (HE [x] (or_intror eq_refl) l) |].
        assert (Ew : vals_eqb w u = false).
        { destruct (vals_eqb w u) eqn:E; [| reflexivity]. apply GirProof.vals_eqb_true in E. subst.
          rewrite GirProof.vals_cmp_refl in Cuw. discriminate. }
        unfold inv. split; [| split].
        -- rewrite (gfold_grp [x] u (v0 :: vt) _ Dk ltac:(discriminate)).
           ++ rewrite Eg. reflexivity.
           ++ right. exists [k1], (vp :: vs), rest, w. auto.
        -- apply (sorted_grp [x] u (v0 :: vt) _ Dk SV SP). intros p P0 Hp y. injection Hp as <- <-.
           unfold pair_cmp, pk. cbn [row_cmp]. rewrite Dk, <- DK', Dw, Cuw. reflexivity.
        -- apply Forall_app. split; [| exact FP].
           apply Forall_forall. intros p Hp. apply in_map_iff in Hp as [y [<- _]]. exists [x], y, u. auto.
Qed.

(** ** Above the group points *)

(** [top]: no scan entered yet. Only the outermost scan's index is tagged
    1: the first field of an inner scan's rows starts over at each round
    of the outer scan. *)
Fixpoint gsub (nk : nat) (ts : list ty) (tg : list nat) (top : bool) (k : nat) (e : ge) {struct e} : option ge :=
  match gp nk ts tg k e with
  | Some e' => Some e'
  | None =>
      match e with
      | XVar i => if Nat.eqb i k then Some (XVar k) else None
      | XIf a b d =>
          if uses k a then None else
          match gsub nk ts tg top k b, gsub nk ts tg top k d with Some b', Some d' => Some (XIf a b' d') | _, _ => None end
      | XLet a b => if uses k a then None else match gsub nk ts (tag tg a :: tg) top (S k) b with Some b' => Some (XLet a b') | None => None end
      | XWith es b =>
          match wpos k es with
          | Some j => match gsub nk ts (map (tag tg) es) top j b with Some b' => Some (XWith es b') | None => None end
          | None => None
          end
      | XRange lo hi (XVar i) b =>
          if Nat.eqb i k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b) then
            match gsub nk ts ((if top then 1 else 7) :: 0 :: tg) false 1 b with Some b' => Some (XRange lo hi (XVar k) b') | None => None end
          else None
      | _ => None
      end
  end.

Ltac gp_case nk ts k :=
  match goal with
  | B : context [gp nk ts ?tg k ?x] |- _ =>
      let Eg := fresh "Eg" in
      destruct (gp nk ts tg k x) as [g|] eqn:Eg; [injection B as <-; eapply gp_ok; eassumption |]
  end.

Theorem gsub_ok : forall nk ts e tg top k e', gsub nk ts tg top k e = Some e' ->
  forall G pre post a P r, length pre = k -> inv nk a P -> geval G (pre ++ a :: post) e' = Some r ->
  exists E, (forall l, geval G (pre ++ GL l :: post) e = Some (GL (E ++ l))) /\ inv nk r (E ++ P).
Proof.
  intros nk ts e.
  induction e as [ i | i | cc | a0 b IHa IHb | es b IHes IHb | cd a0 b IHc IHa IHb | es IHes | n i a0 IHa | a0 IHa | a0 IHa
                 | a0 l0 r0 IHa IHl IHr | | h t IHh IHt | l0 i0 b IHl IHi IHb | lo hi i0 b IHlo IHhi IHi IHb
                 | n s cw b IHn IHs IHc IHb | a0 b IHa IHb | l0 n cm IHl IHn IHc | p es IHes | ] using fge_ind;
    intros tg top k e' B G pre post acc P r L Ia H; cbn [gsub] in B; gp_case nk ts k; try discriminate.
  - (* the accumulator *)
    destruct (Nat.eqb i k) eqn:Ei; [| discriminate]. apply Nat.eqb_eq in Ei. subst i. injection B as <-.
    rewrite geval_var, <- L, nth_mid in H. injection H as <-. exists []. split; [| exact Ia].
    intros l. rewrite geval_var, <- L, nth_mid. reflexivity.
  - (* XLet *)
    destruct (uses k a0) eqn:Ua; [discriminate |]. destruct (gsub nk ts (tag tg a0 :: tg) top (S k) b) as [b'|] eqn:Eb; [| discriminate].
    injection B as <-. rewrite <- L in Ua.
    destruct (geval G (pre ++ acc :: post) a0) as [va|] eqn:Ea; [| rewrite (let_none _ _ _ _ Ea) in H; discriminate].
    rewrite (let_some _ _ _ _ _ Ea) in H.
    destruct (IHb _ _ (S k) b' Eb G (va :: pre) post acc P r (f_equal S L) Ia H) as [E [HE HF]].
    exists E. split; [| exact HF]. intros l.
    rewrite (let_some G _ a0 b va); [exact (HE l) |]. rewrite (geval_upd G a0 pre post (GL l) acc Ua). exact Ea.
  - (* XWith *)
    destruct (wpos k es) as [j|] eqn:W; [| discriminate]. destruct (gsub nk ts (map (tag tg) es) top j b) as [b'|] eqn:Eb; [| discriminate].
    injection B as <-. rewrite geval_with in H.
    destruct (gevals G (pre ++ acc :: post) es) as [vs|] eqn:Es; [| discriminate].
    destruct (wpos_evals G k es j pre post acc vs W L Es) as [pre' [post' [Lp Hb]]].
    rewrite (Hb acc) in Es. injection Es as <-.
    destruct (IHb _ _ j b' Eb G pre' post' acc P r Lp Ia H) as [E [HE HF]]. exists E. split; [| exact HF].
    intros l. rewrite geval_with, (Hb (GL l)). exact (HE l).
  - (* XIf *)
    destruct (uses k cd) eqn:Uc; [discriminate |]. destruct (gsub nk ts tg top k a0) as [a'|] eqn:Ea; [| discriminate].
    destruct (gsub nk ts tg top k b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-. rewrite <- L in Uc.
    rewrite geval_if in H. destruct (geval G (pre ++ acc :: post) cd) as [vc|] eqn:Ec; [| discriminate].
    assert (Ec' : forall l, geval G (pre ++ GL l :: post) cd = Some vc)
      by (intros l; rewrite (geval_upd G cd pre post (GL l) acc Uc); exact Ec).
    destruct vc as [| [] | | | | | | | | |]; try discriminate.
    + destruct (IHa tg top k a' Ea G pre post acc P r L Ia H) as [E [HE HF]]. exists E. split; [| exact HF].
      intros l. rewrite geval_if, Ec'. exact (HE l).
    + destruct (IHb tg top k b' Eb G pre post acc P r L Ia H) as [E [HE HF]]. exists E. split; [| exact HF].
      intros l. rewrite geval_if, Ec'. exact (HE l).
  - (* a scan *)
    destruct i0 as [iv | | | | | | | | | | | | | | | | | | | ]; try discriminate.
    destruct (Nat.eqb iv k && negb (uses k lo) && negb (uses k hi) && negb (uses (S (S k)) b)) eqn:C; [| discriminate].
    destruct (gsub nk ts ((if top then 1 else 7) :: 0 :: tg) false 1 b) as [b'|] eqn:Eb; [| discriminate]. injection B as <-.
    repeat rewrite andb_true_iff in C. destruct C as [[[C1 C2] C3] C4].
    apply Nat.eqb_eq in C1. subst iv. apply negb_true_iff in C2, C3, C4. rewrite <- L in C2, C3, C4.
    rewrite geval_range, geval_var, <- L, nth_mid in H.
    destruct (geval G (pre ++ acc :: post) lo) as [[| | nl | | | | | | | |]|] eqn:Elo; try discriminate.
    destruct (geval G (pre ++ acc :: post) hi) as [[| | nh | | | | | | | |]|] eqn:Ehi; try discriminate.
    assert (RG : forall m r0, range_go G (pre ++ acc :: post) b' nh acc m = Some r0 ->
      exists E, (forall l, range_go G (pre ++ GL l :: post) b nh (GL l) m = Some (GL (E ++ l))) /\ inv nk r0 (E ++ P)).
    { induction m as [|m IHm]; intros r0 Hm.
      - cbn in Hm. injection Hm as <-. exists []. split; [intros l; reflexivity | exact Ia].
      - cbn [range_go] in Hm |- *.
        destruct (range_go G (pre ++ acc :: post) b' nh acc m) as [x|] eqn:Ex; [| discriminate].
        destruct (IHm x eq_refl) as [E1 [HE1 HF1]].
        destruct (IHb _ _ 1 b' Eb G [GI (nh - Z.of_nat (S m))] (pre ++ acc :: post) x (E1 ++ P) r0 eq_refl HF1 Hm) as [E2 [HE2 HF2]].
        exists (E2 ++ E1). split.
        + intros l. rewrite (HE1 l). rewrite <- app_assoc.
          pose proof (geval_upd G b (GI (nh - Z.of_nat (S m)) :: GL (E1 ++ l) :: pre) post (GL l) acc C4) as U.
          cbn [app] in U. rewrite U. exact (HE2 (E1 ++ l)).
        + rewrite <- app_assoc. exact HF2. }
    destruct (RG _ _ H) as [E [HE HF]]. exists E. split; [| exact HF].
    intros l. rewrite geval_range, geval_var.
    rewrite (geval_upd G lo pre post (GL l) acc C2), Elo, (geval_upd G hi pre post (GL l) acc C3), Ehi, <- L, nth_mid.
    exact (HE l).
Qed.

(** ** The rewrite *)

Lemma gc_ok : forall G rho nk E, Forall (kok nk) E ->
  foldr_go G rho gbody (GL []) E = Some (GL (GirProof.gfold E)).
Proof.
  intros G rho nk E F. induction F as [|p E Hp F IH]; [reflexivity |].
  cbn [foldr_go]. rewrite IH. destruct Hp as [K [v [u [-> [Lk Dk]]]]].
  unfold GirProof.gfold. cbn [fold_right]. fold (GirProof.gfold E).
  destruct (gfold_ok nk E F) as [FG _].
  destruct (GirProof.gfold E) as [|g rest] eqn:Eg; [reflexivity |].
  inversion FG as [|? ? Hg _]; subst. destruct Hg as [K' [vs [u' [-> [Lk' Dk']]]]].
  unfold gbody. rewrite geval_matchl', geval_var. cbn [nth_error].
  rewrite geval_if, geval_prim. cbn [gevals geval length Nat.eqb nth_error].
  cbn [GirProof.gstep GirProof.row_eqb prim_sem]. rewrite Dk', Dk.
  destruct (vals_eqb u' u); reflexivity.
Qed.

Lemma mb_ok : forall G rho nk gs, Forall (gok nk) gs ->
  foldr_go G rho (mbody nk) (GL []) gs = Some (GL (map rowg gs)).
Proof.
  intros G rho nk gs F. induction F as [|g gs Hg F IH]; [reflexivity |].
  cbn [foldr_go]. rewrite IH. destruct Hg as [K [vs [u [-> [Lk _]]]]].
  unfold mbody. rewrite geval_cons, geval_tup, gevals_app'.
  rewrite (gevals_projs G _ (XProj 2 0 (XVar 0)) K nk nk 0) by (first [reflexivity | lia]).
  cbn [gevals geval length Nat.eqb nth_error skipn]. rewrite <- Lk, firstn_all. reflexivity.
Qed.

Definition gparts (e : ge) : option (list ty * ty * ge * ge * ge) :=
  match e with
  | XFoldR (XFoldR (XPrim (PSortPairs ts t) [XWith [XNil] pc]) XNil gb) XNil mb => Some (ts, t, pc, gb, mb)
  | _ => None
  end.

Lemma gparts_ok : forall e ts t pc gb mb, gparts e = Some (ts, t, pc, gb, mb) ->
  e = XFoldR (XFoldR (XPrim (PSortPairs ts t) [XWith [XNil] pc]) XNil gb) XNil mb.
Proof.
  intros e. unfold gparts.
  repeat (match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end);
    intros; try discriminate; congruence.
Qed.

Definition grw (e : ge) : option ge :=
  match gparts e with
  | Some (ts, t, pc, gb, mb) =>
      if peq gb gbody && peq mb (mbody (length ts)) then
        match gsub (length ts) ts [] true 0 pc with Some pc' => Some (XWith [XNil] pc') | None => None end
      else None
  | None => None
  end.

Theorem grw_ok : forall e e', grw e = Some e' -> forall G rho v, geval G rho e' = Some v -> geval G rho e = Some v.
Proof.
  intros e e' B G rho v H. unfold grw in B.
  destruct (gparts e) as [[[[[ts t] pc] gb] mb]|] eqn:Ep; [| discriminate]. apply gparts_ok in Ep. subst e.
  destruct (peq gb gbody && peq mb (mbody (length ts))) eqn:C; [| discriminate].
  apply andb_true_iff in C as [C1 C2]. apply peq_ok in C1, C2. subst gb mb.
  destruct (gsub (length ts) ts [] true 0 pc) as [pc'|] eqn:Eg; [| discriminate]. injection B as <-.
  rewrite geval_with in H. cbn [gevals geval] in H.
  assert (I0 : inv (length ts) (GL []) []) by (split; [reflexivity | split; [reflexivity | constructor]]).
  destruct (gsub_ok (length ts) ts pc [] true 0 pc' Eg G [] [] (GL []) [] v eq_refl I0 H) as [E [HE [Hv [SE FE]]]].
  rewrite app_nil_r in Hv, SE, FE. specialize (HE []). rewrite app_nil_r in HE. cbn [app] in HE.
  rewrite !geval_foldr. rewrite (prim1_eval _ _ _ _ (GL E)).
  2:{ rewrite geval_with. cbn [gevals geval]. exact HE. }
  replace (prim_sem (PSortPairs ts t) [GL E]) with (Some (GL E))
    by (cbn [prim_sem]; unfold sort_dedup; rewrite SE; reflexivity).
  rewrite geval_nil. cbv beta iota.
  rewrite (gc_ok G rho (length ts) E FE). cbv beta iota.
  rewrite (mb_ok G rho (length ts) _ (proj1 (gfold_ok _ E FE))). rewrite Hv. reflexivity.
Qed.

Print Assumptions grw_ok.

(** ** The pass: [grw] at every fold, bottom-up, after [GirFuse.fuse_prog] *)

Fixpoint gz (e : ge) : ge :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => e
  | XLet a b => XLet (gz a) (gz b)
  | XWith es b => XWith (map gz es) (gz b)
  | XIf c a b => XIf (gz c) (gz a) (gz b)
  | XTup es => XTup (map gz es)
  | XProj n i a => XProj n i (gz a)
  | XInl a => XInl (gz a)
  | XInr a => XInr (gz a)
  | XCase a l r => XCase (gz a) (gz l) (gz r)
  | XCons h t => XCons (gz h) (gz t)
  | XFoldR l i b =>
      let e1 := XFoldR (gz l) (gz i) (gz b) in
      match grw e1 with Some e' => e' | None => e1 end
  | XRange lo hi i b => XRange (gz lo) (gz hi) (gz i) (gz b)
  | XWhile n s c b => XWhile (gz n) (gz s) (gz c) (gz b)
  | XGLet a b => XGLet (gz a) (gz b)
  | XMatchL l n c => XMatchL (gz l) (gz n) (gz c)
  | XPrim p es => XPrim p (map gz es)
  end.

Lemma gevals_refine_g : forall es, Forall (fun e => refines (gz e) e) es ->
  forall G rho vs, gevals G rho (map gz es) = Some vs -> gevals G rho es = Some vs.
Proof.
  induction es as [|e es IH]; intros F G rho vs H; [exact H |].
  inversion F as [|? ? He Hes]; subst. cbn [map gevals] in H |- *.
  destruct (geval G rho (gz e)) as [v|] eqn:E; [| discriminate].
  destruct (gevals G rho (map gz es)) as [r|] eqn:R; [| discriminate].
  rewrite (He _ _ _ E), (IH Hes _ _ _ R). exact H.
Qed.

Theorem gz_ok : forall e, refines (gz e) e.
Proof.
  induction e as [ i | i | c | a b IHa IHb | es b IHes IHb | c a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s c b IHn IHs IHc IHb | a b IHa IHb | l n c IHl IHn IHc | p es IHes | ] using fge_ind;
    intros G rho v H; cbn [gz] in H; try exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (gz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact (IHb _ _ _ H).
  - rewrite geval_with in H |- *. destruct (gevals G rho (map gz es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_refine_g es IHes _ _ _ Es). exact (IHb _ _ _ H).
  - cbn [geval] in H |- *. destruct (geval G rho (gz c)) as [vc|] eqn:Ec; [| discriminate].
    rewrite (IHc _ _ _ Ec). destruct vc as [| [] | | | | | | | | |]; try discriminate.
    + exact (IHa _ _ _ H).
    + exact (IHb _ _ _ H).
  - rewrite geval_tup in H |- *. destruct (gevals G rho (map gz es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_refine_g es IHes _ _ _ Es). exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (gz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (gz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (gz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact H.
  - cbn [geval] in H |- *. destruct (geval G rho (gz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). destruct va; try discriminate.
    + exact (IHl _ _ _ H).
    + exact (IHr _ _ _ H).
  - cbn [geval] in H |- *. destruct (geval G rho (gz h)) as [vh|] eqn:Eh; [| discriminate].
    destruct (geval G rho (gz t)) as [vt|] eqn:Et; [| discriminate].
    rewrite (IHh _ _ _ Eh), (IHt _ _ _ Et). exact H.
  - assert (FR : refines (XFoldR (gz l) (gz i) (gz b)) (XFoldR l i b)).
    { intros G' rho' w Hw. rewrite geval_foldr in Hw |- *.
      destruct (geval G' rho' (gz l)) as [vl|] eqn:El; [| discriminate].
      destruct (geval G' rho' (gz i)) as [vi|] eqn:Ei; [| destruct vl; discriminate].
      rewrite (IHl _ _ _ El), (IHi _ _ _ Ei). destruct vl as [| | | | | | | xs | | |]; try discriminate.
      assert (FG : forall ys w, foldr_go G' rho' (gz b) vi ys = Some w -> foldr_go G' rho' b vi ys = Some w).
      { induction ys as [|x ys IHx]; intros w' Hf; [exact Hf |]. cbn [foldr_go] in Hf |- *.
        destruct (foldr_go G' rho' (gz b) vi ys) as [acc|] eqn:Ea; [| discriminate].
        rewrite (IHx acc eq_refl). exact (IHb _ _ _ Hf). }
      exact (FG xs w Hw). }
    destruct (grw (XFoldR (gz l) (gz i) (gz b))) as [e'|] eqn:Eg.
    + exact (FR _ _ _ (grw_ok _ _ Eg _ _ _ H)).
    + exact (FR _ _ _ H).
  - rewrite geval_range in H |- *. destruct (geval G rho (gz lo)) as [vlo|] eqn:Elo; [| discriminate].
    destruct (geval G rho (gz hi)) as [vhi|] eqn:Ehi; [| destruct vlo; discriminate].
    destruct (geval G rho (gz i)) as [vi|] eqn:Ei; [| destruct vlo; try discriminate; destruct vhi; discriminate].
    rewrite (IHlo _ _ _ Elo), (IHhi _ _ _ Ehi), (IHi _ _ _ Ei).
    destruct vlo as [| | nlo | | | | | | | |]; try discriminate. destruct vhi as [| | nhi | | | | | | | |]; try discriminate.
    assert (RG : forall k w, range_go G rho (gz b) nhi vi k = Some w -> range_go G rho b nhi vi k = Some w).
    { induction k as [|k IHk]; intros w Hf; [exact Hf |]. cbn [range_go] in Hf |- *.
      destruct (range_go G rho (gz b) nhi vi k) as [acc|] eqn:Ea; [| discriminate].
      rewrite (IHk acc eq_refl). exact (IHb _ _ _ Hf). }
    exact (RG _ v H).
  - rewrite geval_while' in H |- *. destruct (geval G rho (gz n)) as [vn|] eqn:En; [| discriminate].
    destruct (geval G rho (gz s)) as [vs|] eqn:Es; [| destruct vn; discriminate].
    rewrite (IHn _ _ _ En), (IHs _ _ _ Es). destruct vn as [| | k | | | | | | | |]; try discriminate.
    assert (WG : forall m st w, while_go G rho (gz c) (gz b) m st = Some w -> while_go G rho c b m st = Some w).
    { induction m as [|m IHm]; intros st w Hf; [discriminate |]. cbn [while_go] in Hf |- *.
      destruct (geval G (st :: rho) (gz c)) as [vc|] eqn:Ec; [| discriminate].
      rewrite (IHc _ _ _ Ec). destruct vc as [| [] | | | | | | | | |]; try discriminate.
      - destruct (geval G (st :: rho) (gz b)) as [st'|] eqn:Eb; [| discriminate].
        rewrite (IHb _ _ _ Eb). exact (IHm _ _ Hf).
      - exact Hf. }
    exact (WG _ _ v H).
  - cbn [geval] in H |- *. destruct (geval G rho (gz a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (IHa _ _ _ Ea). exact (IHb _ _ _ H).
  - rewrite geval_matchl' in H |- *. destruct (geval G rho (gz l)) as [vl|] eqn:El; [| discriminate].
    rewrite (IHl _ _ _ El). destruct vl as [| | | | | | | [|x xs] | | |]; try discriminate.
    + exact (IHn _ _ _ H).
    + exact (IHc _ _ _ H).
  - rewrite geval_prim in H |- *.
    destruct (gevals G rho (map gz es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_refine_g es IHes _ _ _ Es). exact H.
Qed.

Definition gz_prog (p : gprog) : gprog := mk_gprog (map gz (gp_defs p)) (gz (gp_main p)).

Lemma run_defs_gz : forall ds G G', run_defs G (map gz ds) = Some G' -> run_defs G ds = Some G'.
Proof.
  induction ds as [|d ds IH]; intros G G' H; [exact H |].
  cbn [map run_defs] in H |- *. destruct (geval G [] (gz d)) as [v|] eqn:E; [| discriminate].
  rewrite (gz_ok d _ _ _ E). exact (IH _ _ H).
Qed.

Theorem gz_prog_ok : forall p inputs v, run_prog (gz_prog p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros p inputs v H. unfold run_prog, gz_prog in *. cbn [gp_defs gp_main] in H.
  destruct (run_defs inputs (map gz (gp_defs p))) as [G|] eqn:E; [| discriminate].
  rewrite (run_defs_gz _ _ _ E). exact (gz_ok _ _ _ _ H).
Qed.

(** The whole pass: [GirFuse]'s rewrites, then the group points. *)
Definition fuse_all (p : gprog) : gprog := gz_prog (fuse_prog p).

Theorem fuse_all_ok : forall p inputs v, run_prog (fuse_all p) inputs = Some v -> run_prog p inputs = Some v.
Proof. intros p inputs v H. apply fuse_prog_ok, gz_prog_ok, H. Qed.

Corollary fuse_all_exec_ok : forall p ins r, GirGen.ir_exec_ref (fuse_all p) ins = Some r -> GirGen.ir_exec_ref p ins = Some r.
Proof.
  intros p ins r H. unfold GirGen.ir_exec_ref in *.
  destruct (run_prog (fuse_all p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_all_ok _ _ _ E). exact H.
Qed.

Corollary fuse_all_step_ok : forall p ins tabs r, GirGen.ir_step_ref (fuse_all p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros p ins tabs r H. unfold GirGen.ir_step_ref in *.
  destruct (run_prog (fuse_all p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_all_ok _ _ _ E). exact H.
Qed.

Print Assumptions fuse_all_ok.
Print Assumptions fuse_all_exec_ok.
Print Assumptions fuse_all_step_ok.
