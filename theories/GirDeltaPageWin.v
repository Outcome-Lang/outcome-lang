(** * Kept ordered lists for pages: what one request row's window code returns *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Gir GirFacts GirGen GirProof GirCarried GirSkip GirDeltaSub GirDelta GirDeltaPage GirDeltaPageSem GirDeltaPageCode.
Import ListNotations.

(** ** Ranges that cons one row per index *)

Fixpoint zseq (a : Z) (n : nat) : list Z := match n with O => [] | S n' => a :: zseq (a + 1) n' end.

Lemma in_zseq : forall n a k, In k (zseq a n) <-> (a <= k < a + Z.of_nat n)%Z.
Proof.
  induction n as [|n IH]; intros a k; cbn [zseq In]; [lia |]. rewrite IH. lia.
Qed.

Lemma range_go_cons : forall G rho b h (f : Z -> gv) acc n,
  (forall k a, (h - Z.of_nat n <= k < h)%Z -> geval G (GI k :: GL a :: rho) b = Some (GL (f k :: a))) ->
  range_go G rho b h (GL acc) n = Some (GL (map f (zseq (h - Z.of_nat n) n) ++ acc)).
Proof.
  intros G rho b h f acc n. induction n as [|n IH]; intros Hb; [reflexivity |].
  cbn [range_go]. rewrite IH by (intros k a Hk; apply Hb; lia).
  rewrite (Hb (h - Z.of_nat (S n))%Z (map f (zseq (h - Z.of_nat n) n) ++ acc)) by lia.
  cbn [zseq map app]. do 3 f_equal. replace (h - Z.of_nat (S n) + 1)%Z with (h - Z.of_nat n)%Z by lia. reflexivity.
Qed.

(** ** A request row's columns as locals *)

Lemma gevals_cols : forall G rho l np k a, a + k = np -> length l = np ->
  gevals G (GT l :: rho) (map (fun j => XProj np j (XVar 0)) (seq a k)) = Some (firstn k (skipn a l)).
Proof.
  intros G rho l np k. induction k as [|k IH]; intros a Ha L; [reflexivity |].
  cbn [seq map gevals]. rewrite geval_proj. cbn [geval nth_error]. rewrite L, PeanoNat.Nat.eqb_refl.
  destruct (nth_error l a) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
  rewrite (IH (S a) ltac:(lia) L), (skipn_nth_cons l a x Ex). reflexivity.
Qed.
Lemma envr_cols : forall l ivs rho0 off, decs l = Some ivs ->
  envr (length l) (fun i => off + i) (rho0 ++ l) ivs -> True.
Proof. auto. Qed.

(** The locals a request row's code sees: [pre] (of length [off]) then its columns. *)
Lemma envr_row : forall pre l ivs, decs l = Some ivs -> envr (length l) (fun i => length pre + i) (pre ++ l) ivs.
Proof.
  intros pre l ivs H. split; [symmetry; apply decs_length, H |]. intros i Hi.
  rewrite nth_error_app2 by lia. replace (length pre + i - length pre) with i by lia.
  destruct (nth_error l i) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia]. exists g. split; [reflexivity |].
  revert i ivs H Hi Eg. induction l as [|x l IH]; intros i ivs H Hi Eg; [destruct i; discriminate |].
  unfold decs in H. cbn [map all_some] in H. destruct (dec x) as [v|] eqn:Ev; [| discriminate].
  destruct (all_some (map dec l)) as [vs|] eqn:Evs; [| discriminate]. injection H as <-.
  destruct i as [|i]; cbn in Eg |- *; [injection Eg as <-; exact Ev |]. apply (IH i vs Evs ltac:(cbn in Hi; lia) Eg).
Qed.

(** ** The window's rows *)

(** One head argument's native value: a request column, the position, or a
    kept row's field. *)
Definition hsrc_gv (l : list gv) (k : Z) (g : gv) (h : hsrc) : gv :=
  match h with
  | HIn j => nth j l GU
  | HRank => GI k
  | HLeaf i => match g with GT gl => nth i gl GU | _ => GU end
  end.

Lemma dec_int : forall g z, dec g = Some (VInt z) -> g = GI z.
Proof. intros g z H. exact (dec_nat g _ H). Qed.

Lemma pbin_lt : forall a b w, prim_sem (PBin OLt) [a; b] = Some w ->
  exists x y, a = GI x /\ b = GI y /\ w = GB (x <? y)%Z.
Proof.
  intros a b w H. cbn [prim_sem] in H. destruct (dec a) as [va|] eqn:Ea; [| discriminate].
  destruct (dec b) as [vb|] eqn:Eb; [| discriminate].
  destruct va; destruct vb; cbn in H; try discriminate. injection H as <-.
  exists z, z0. rewrite (dec_int a z Ea), (dec_int b z0 Eb). auto.
Qed.

Lemma pbin_add : forall a b w, prim_sem (PBin OAdd) [a; b] = Some w ->
  exists x y, a = GI x /\ b = GI y /\ w = GI (x + y)%Z.
Proof.
  intros a b w H. cbn [prim_sem] in H. destruct (dec a) as [va|] eqn:Ea; [| discriminate].
  destruct (dec b) as [vb|] eqn:Eb; [| discriminate].
  destruct va; destruct vb; cbn in H; try discriminate. destruct (in_range (z + z0)); [| discriminate]. injection H as <-.
  exists z, z0. rewrite (dec_int a z Ea), (dec_int b z0 Eb). auto.
Qed.

Lemma pbin_sub : forall a b w, prim_sem (PBin OSub) [a; b] = Some w ->
  exists x y, a = GI x /\ b = GI y /\ w = GI (x - y)%Z.
Proof.
  intros a b w H. cbn [prim_sem] in H. destruct (dec a) as [va|] eqn:Ea; [| discriminate].
  destruct (dec b) as [vb|] eqn:Eb; [| discriminate].
  destruct va; destruct vb; cbn in H; try discriminate. destruct (in_range (z - z0)); [| discriminate]. injection H as <-.
  exists z, z0. rewrite (dec_int a z Ea), (dec_int b z0 Eb). auto.
Qed.

Lemma gevals2 : forall G rho a b, gevals G rho [a; b] =
  match geval G rho a, geval G rho b with Some x, Some y => Some [x; y] | _, _ => None end.
Proof. intros G rho a b. cbn [gevals]. destruct (geval G rho a), (geval G rho b); reflexivity. Qed.

Lemma gevals1 : forall G rho a, gevals G rho [a] = match geval G rho a with Some x => Some [x] | None => None end.
Proof. intros G rho a. cbn [gevals]. destruct (geval G rho a); reflexivity. Qed.

Lemma lt_int : forall x y, prim_sem (PBin OLt) [GI x; GI y] = Some (GB (x <? y)%Z).
Proof. reflexivity. Qed.

Lemma geval_gmax0 : forall G rho a w x, geval G rho a = Some (GI x) -> geval G rho (gmax0 a) = Some w -> w = GI (Z.max x 0).
Proof.
  intros G rho a w x Ha H. unfold gmax0 in H. rewrite geval_if, geval_prim, gevals2, Ha in H.
  change (geval G rho (XConst (GI 0))) with (Some (GI 0)) in H. cbv beta iota in H. rewrite lt_int in H.
  destruct (Z.ltb_spec x 0) as [L | L].
  - cbv beta iota in H. injection H as <-. f_equal. lia.
  - cbv beta iota in H. injection H as <-. f_equal. lia.
Qed.

Lemma geval_gmin : forall G rho a b w x y, geval G rho a = Some (GI x) -> geval G rho b = Some (GI y) ->
  geval G rho (gmin a b) = Some w -> w = GI (Z.min x y).
Proof.
  intros G rho a b w x y Ha Hb H. unfold gmin in H. rewrite geval_if, geval_prim, gevals2, Ha, Hb in H. cbv beta iota in H. rewrite lt_int in H.
  destruct (Z.ltb_spec y x) as [L | L].
  - cbv beta iota in H. injection H as <-. f_equal. lia.
  - cbv beta iota in H. injection H as <-. f_equal. lia.
Qed.

(** The kept list's prefix. *)
Lemma geval_gmin_inv : forall G rho a b w, geval G rho (gmin a b) = Some w ->
  exists x y, geval G rho a = Some (GI x) /\ geval G rho b = Some (GI y) /\ w = GI (Z.min x y).
Proof.
  intros G rho a b w H. unfold gmin in H. rewrite geval_if, geval_prim, gevals2 in H.
  destruct (geval G rho a) as [ga|] eqn:Ea; [| destruct (geval G rho b); discriminate].
  destruct (geval G rho b) as [gb|] eqn:Eb; [| discriminate]. cbv beta iota in H.
  destruct (prim_sem (PBin OLt) [gb; ga]) as [c|] eqn:Ec; [| discriminate].
  apply pbin_lt in Ec as [y [x [-> [-> ->]]]]. exists x, y. split; [reflexivity |]. split; [reflexivity |].
  destruct (Z.ltb_spec y x); cbv beta iota in H; injection H as <-; f_equal; lia.
Qed.

Lemma geval_len : forall G rho T L w, nth_error G T = Some (GA L) -> geval G rho (XPrim PLen [XGlob T]) = Some w ->
  w = GI (Z.of_nat (length L)) /\ in_range (Z.of_nat (length L)) = true.
Proof.
  intros G rho T L w HT H. rewrite geval_prim in H. cbn [gevals geval] in H. rewrite HT in H. cbn [prim_sem] in H.
  destruct (in_range (Z.of_nat (length L))) eqn:R; [| discriminate]. injection H as <-. auto.
Qed.

Lemma geval_add_inv : forall G rho a b w, geval G rho (XPrim (PBin OAdd) [a; b]) = Some w ->
  exists x y, geval G rho a = Some (GI x) /\ geval G rho b = Some (GI y) /\ w = GI (x + y)%Z.
Proof.
  intros G rho a b w H. rewrite geval_prim, gevals2 in H.
  destruct (geval G rho a) as [ga|]; [| discriminate]. destruct (geval G rho b) as [gb|]; [| discriminate].
  cbv beta iota in H. apply pbin_add in H as [x [y [-> [-> ->]]]]. eauto.
Qed.

(** The kept list's prefix. *)
Lemma kprefix_eval : forall G rho kg kts h w KB KP KM hv,
  nth_error G (kg_b kg) = Some (GA KB) -> nth_error G (kg_p kg) = Some (GA KP) -> nth_error G (kg_m kg) = Some (GA KM) ->
  geval G rho h = Some (GI hv) -> (0 <= hv)%Z ->
  geval G rho (kprefix kg kts h) = Some w ->
  w = GA (gmerge row_cmp (gminus row_cmp (firstn (Nat.min (length KB) (Z.to_nat hv + length KM)) KB) KM) KP).
Proof.
  intros G rho kg kts h w KB KP KM hv HB HP HM Hh Hv H. unfold kprefix in H.
  rewrite geval_prim, gevals1 in H.
  destruct (geval G rho (XPrim (PMergeRows kts) _)) as [vm|] eqn:Em; [| discriminate].
  destruct vm as [| | | | | | | lm | | |]; try discriminate. cbn in H. injection H as <-.
  apply merge_gl in Em as [la [lb [Ea [Eb Ev]]]]. injection Ev as ->.
  rewrite geval_prim in Eb. cbn [gevals geval] in Eb. rewrite HP in Eb. injection Eb as <-.
  apply minus_gl in Ea as [lx [ly [Ex [Ey Ev2]]]]. injection Ev2 as ->.
  rewrite geval_prim in Ey. cbn [gevals geval] in Ey. rewrite HM in Ey. injection Ey as <-.
  pose proof Ex as Ex0. unfold rlist in Ex0. rewrite geval_range in Ex0.
  destruct (geval G rho (gmin _ _)) as [gy|] eqn:Egy;
    [| change (geval G rho (XConst (GI 0))) with (Some (GI 0)) in Ex0; discriminate].
  destruct (geval_gmin_inv G rho _ _ gy Egy) as [x [y [Ex1 [Ey1 ->]]]].
  destruct (geval_len G rho _ KB _ HB Ex1) as [Ex2 _]. injection Ex2 as ->.
  destruct (geval_add_inv G rho _ _ _ Ey1) as [h1 [m1 [Eh1 [Em1 Ey2]]]]. injection Ey2 as ->.
  rewrite Hh in Eh1. injection Eh1 as <-.
  destruct (geval_len G rho _ KM _ HM Em1) as [Em2 _]. injection Em2 as ->.
  assert (Hle : (Z.min (Z.of_nat (length KB)) (hv + Z.of_nat (length KM)) <= Z.of_nat (length KB))%Z) by lia.
  clear Ex0.
  rewrite (rlist_eq G rho (kg_b kg) KB (XConst (GI 0)) _ 0 _ HB eq_refl Egy ltac:(lia) Hle) in Ex. injection Ex as <-.
  unfold slcz, slc. rewrite PeanoNat.Nat.sub_0_r, skipn_O. do 4 f_equal. lia.
Qed.

Lemma ktable_empty_eval : forall G rho t rows w,
  nth_error G t = Some (GA rows) -> geval G rho (ktable_empty t) = Some w ->
  w = GB (match rows with [] => true | _ => false end).
Proof.
  intros G rho t rows w T H. unfold ktable_empty in H.
  set (len := XPrim PLen [XGlob t]) in *.
  destruct (geval G rho len) as [v|] eqn:L.
  - destruct (geval_len G rho t rows v T L) as [-> _].
    rewrite (oeq_int G rho len (XConst (GI 0)) _ 0 L eq_refl) in H.
    destruct rows; injection H as <-; reflexivity.
  - rewrite geval_prim, gevals2, L in H. discriminate.
Qed.

Lemma kwindow_table_eval : forall G rho kg kts h w KB KP KM hv,
  nth_error G (kg_b kg) = Some (GA KB) -> nth_error G (kg_p kg) = Some (GA KP) ->
  nth_error G (kg_m kg) = Some (GA KM) -> oinv KB KP KM ->
  geval G rho h = Some (GI hv) -> (0 <= hv)%Z ->
  geval G rho (kwindow_table kg kts h) = Some w ->
  exists W, w = GA W /\ forall k, k < Z.to_nat hv -> nth_error W k = nth_error (oview KB KP KM) k.
Proof.
  intros G rho kg kts h w KB KP KM hv HB HP HM Inv Hh Hv H.
  unfold kwindow_table in H. rewrite !geval_if in H.
  destruct (geval G rho (ktable_empty (kg_p kg))) as [p|] eqn:P; [|discriminate].
  pose proof (ktable_empty_eval _ _ _ _ _ HP P) as ->.
  destruct KP as [|x xs].
  - cbn beta iota in H. destruct (geval G rho (ktable_empty (kg_m kg))) as [m|] eqn:M; [|discriminate].
    pose proof (ktable_empty_eval _ _ _ _ _ HM M) as ->. destruct KM as [|y ys].
    + cbn [geval] in H. rewrite HB in H. injection H as <-. exists KB. rewrite oview_nil. auto.
    + cbn beta iota in H. eexists. split; [eapply kprefix_eval; eassumption | apply prefix_oview, Inv].
  - cbn [gfalse geval] in H. eexists. split; [eapply kprefix_eval; eassumption | apply prefix_oview, Inv].
Qed.

Lemma gevals_cons : forall G rho e es, gevals G rho (e :: es) =
  match geval G rho e, gevals G rho es with Some v, Some vs => Some (v :: vs) | _, _ => None end.
Proof. reflexivity. Qed.

Lemma geval_gmax0_inv : forall G rho a w, geval G rho (gmax0 a) = Some w ->
  exists x, geval G rho a = Some (GI x) /\ w = GI (Z.max x 0).
Proof.
  intros G rho a w H. unfold gmax0 in H. rewrite geval_if, geval_prim, gevals2 in H.
  destruct (geval G rho a) as [ga|] eqn:Ea; [| discriminate].
  change (geval G rho (XConst (GI 0))) with (Some (GI 0)) in H. cbv beta iota in H.
  destruct (prim_sem (PBin OLt) [ga; GI 0]) as [c|] eqn:Ec; [| discriminate].
  apply pbin_lt in Ec as [x [y [-> [Ey ->]]]]. injection Ey as <-. exists x. split; [reflexivity |].
  destruct (Z.ltb_spec x 0); cbv beta iota in H; [change (geval G rho (XConst (GI 0))) with (Some (GI 0)) in H |];
    injection H as <-; f_equal; lia.
Qed.

(** The bounds a window's head arguments keep. *)
Definition hs_ok (np nl : nat) (hs : list hsrc) : Prop :=
  Forall (fun h => match h with HIn j => j < np | HLeaf i => i < nl | HRank => True end) hs.

Lemma hsrc_eval : forall G (l : list gv) pre k gl nl hs,
  length pre = 7 -> length gl = nl -> hs_ok (length l) nl hs ->
  gevals G (GT gl :: GI k :: pre ++ l) (map (hsrc_ge nl) hs) = Some (map (hsrc_gv l k (GT gl)) hs).
Proof.
  intros G l pre k gl nl hs Lp Lg H. induction hs as [|h hs IH]; [reflexivity |].
  pose proof (Forall_inv H) as Hh. pose proof (Forall_inv_tail H) as Hr. rewrite map_cons, gevals_cons, (IH Hr). cbn [map].
  destruct h as [j| |i]; cbn [hsrc_ge hsrc_gv].
  - change (geval G (GT gl :: GI k :: pre ++ l) (XVar (9 + j))) with (nth_error (pre ++ l) (7 + j)).
    rewrite nth_error_app2 by lia. replace (7 + j - length pre) with j by lia.
    rewrite (nth_error_nth' l GU) by exact Hh. reflexivity.
  - reflexivity.
  - rewrite geval_proj. cbn [geval nth_error]. rewrite Lg, PeanoNat.Nat.eqb_refl.
    rewrite (nth_error_nth' gl GU) by lia. reflexivity.
Qed.

(** One request row's window rows, onto the accumulator. *)
Lemma kwin_row_ok : forall G ps kg nF elo ehi l accl res KB KP KM ivs,
  cg_expr (ps_np ps) S (ps_lo ps) = Some elo -> cg_expr (ps_np ps) (fun i => S (S i)) (ps_hi ps) = Some ehi ->
  nth_error G (kg_b kg) = Some (GA KB) -> nth_error G (kg_p kg) = Some (GA KP) -> nth_error G (kg_m kg) = Some (GA KM) ->
  oinv KB KP KM -> Forall (fun g => exists gl, g = GT gl /\ length gl = length (ps_lv ps)) (oview KB KP KM) ->
  hs_ok (ps_np ps) (length (ps_lv ps)) (ps_hs ps) ->
  nth_error G nF = Some (GI (Z.of_nat (length (oview KB KP KM)))) ->
  decs l = Some ivs -> length l = ps_np ps ->
  geval G [GT l; GL accl] (kwin_row ps kg nF elo ehi) = Some res ->
  exists lv hv rl, teval ivs (ps_lo ps) = Some (VInt lv) /\ teval ivs (ps_hi ps) = Some (VInt hv) /\ res = GL rl /\
    forall x, In x rl <-> In x accl \/ exists k g, (lv <= Z.of_nat k < hv)%Z /\ nth_error (oview KB KP KM) k = Some g /\
                                          x = GT (map (hsrc_gv l (Z.of_nat k) g) (ps_hs ps)).
Proof.
  intros G ps kg nF elo ehi l accl res KB KP KM ivs Clo Chi HB HP HM Hinv HF Hhs HnF Hd Ll H.
  set (np := ps_np ps) in *. set (nl := length (ps_lv ps)) in *. set (F := oview KB KP KM) in *.
  unfold kwin_row in H. fold np nl in H. rewrite geval_with, gevals_cons in H.
  change (geval G [GT l; GL accl] (XVar 1)) with (Some (GL accl)) in H.
  rewrite (gevals_cols G [GL accl] l np np 0 ltac:(lia) Ll), skipn_O, <- Ll, firstn_all in H. cbv beta iota in H.
  rewrite geval_let in H. destruct (geval G (GL accl :: l) elo) as [glo|] eqn:Elo; [| discriminate].
  destruct (cg_expr_ok _ np S elo G (GL accl :: l) ivs glo Clo
              ltac:(rewrite <- Ll; exact (envr_row [GL accl] l ivs Hd)) Elo) as [vlo [Dlo Tlo]].
  rewrite geval_let in H. destruct (geval G (glo :: GL accl :: l) ehi) as [ghi|] eqn:Ehi; [| discriminate].
  destruct (cg_expr_ok _ np (fun i => S (S i)) ehi G (glo :: GL accl :: l) ivs ghi Chi
              ltac:(rewrite <- Ll; exact (envr_row [glo; GL accl] l ivs Hd)) Ehi) as [vhi [Dhi Thi]].
  rewrite geval_let in H. destruct (geval G (ghi :: glo :: GL accl :: l) (gmax0 (XVar 1))) as [glo'|] eqn:Elo'; [| discriminate].
  destruct (geval_gmax0_inv _ _ _ _ Elo') as [lv [Eglo ->]]. cbn [geval nth_error] in Eglo. injection Eglo as ->.
  rewrite geval_let in H.
  destruct (geval G (GI (Z.max lv 0) :: ghi :: GI lv :: GL accl :: l) (gmin (XVar 1) (XGlob nF))) as [ghi'|] eqn:Ehi'; [| discriminate].
  destruct (geval_gmin_inv _ _ _ _ _ Ehi') as [hv [nv [Eghi [Env ->]]]]. cbn [geval nth_error] in Eghi, Env.
  injection Eghi as ->. rewrite HnF in Env. injection Env as <-.
  cbn [dec] in Dlo, Dhi. injection Dlo as <-. injection Dhi as <-.
  exists lv, hv. set (lo' := Z.max lv 0) in *. set (hi' := Z.min hv (Z.of_nat (length F))) in *.
  set (rho5 := GI hi' :: GI lo' :: GI hv :: GI lv :: GL accl :: l) in *.
  rewrite geval_if, geval_prim, gevals2 in H.
  change (geval G rho5 (XVar 1)) with (Some (GI lo')) in H. change (geval G rho5 (XVar 0)) with (Some (GI hi')) in H.
  cbv beta iota in H. rewrite lt_int in H.
  destruct (Z.ltb_spec lo' hi') as [Lt | Ge].
  2: { cbv beta iota in H. change (geval G rho5 (XVar 4)) with (Some (GL accl)) in H. injection H as <-. exists accl.
       split; [exact Tlo |]. split; [exact Thi |]. split; [reflexivity |]. intros x. split; [intros Hx; left; exact Hx |].
       intros [Hx | [k [g [Hk [Hg _]]]]]; [exact Hx |]. exfalso. apply nth_error_Some_length' in Hg. lia. }
  cbv beta iota in H. rewrite geval_let in H.
  destruct (geval G rho5 (kwindow_table kg (ps_kts ps) (XVar 0))) as [w|] eqn:Ew; [| discriminate].
  destruct (kwindow_table_eval G rho5 kg (ps_kts ps) (XVar 0) w KB KP KM hi' HB HP HM Hinv eq_refl ltac:(lia) Ew) as [W [-> HW]].
  rewrite geval_range in H.
  change (geval G (GA W :: rho5) (XVar 2)) with (Some (GI lo')) in H.
  change (geval G (GA W :: rho5) (XVar 1)) with (Some (GI hi')) in H.
  change (geval G (GA W :: rho5) (XVar 5)) with (Some (GL accl)) in H. cbv beta iota in H.
  set (f := fun k : Z => GT (map (hsrc_gv l k (nth (Z.to_nat k) F GU)) (ps_hs ps))).
  rewrite (range_go_cons G (GA W :: rho5) _ hi' f accl (Z.to_nat (hi' - lo'))) in H.
  - injection H as <-. eexists. split; [exact Tlo |]. split; [exact Thi |]. split; [reflexivity |].
    intros x. rewrite in_app_iff, in_map_iff. replace (hi' - Z.of_nat (Z.to_nat (hi' - lo')))%Z with lo' by lia.
    split.
    + intros [[k [<- Hk]] | Hx]; [right | left; exact Hx]. apply in_zseq in Hk.
      exists (Z.to_nat k), (nth (Z.to_nat k) F GU). split; [lia |].
      split; [apply nth_error_nth'; lia |]. unfold f. rewrite Z2Nat.id by lia. reflexivity.
    + intros [Hx | [k [g [Hk [Hg ->]]]]]; [right; exact Hx | left].
      assert (Lk : k < length F) by (apply nth_error_Some_length' in Hg; exact Hg).
      exists (Z.of_nat k). split; [unfold f; rewrite Nat2Z.id, (List.nth_error_nth F k GU Hg); reflexivity |].
      apply in_zseq. lia.
  - intros k a Hk. rewrite geval_let, geval_prim, gevals2.
    change (geval G (GI k :: GL a :: GA W :: rho5) (XVar 2)) with (Some (GA W)).
    change (geval G (GI k :: GL a :: GA W :: rho5) (XVar 0)) with (Some (GI k)). cbv beta iota.
    assert (Lk : Z.to_nat k < length F) by lia.
    destruct (nth_error F (Z.to_nat k)) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    assert (EW : nth_error W (Z.to_nat k) = Some g) by (rewrite HW by lia; exact Eg).
    cbn [prim_sem]. rewrite (proj2 (Z.leb_le 0 k)) by lia. rewrite EW.
    destruct (forall_in _ _ _ HF (nth_error_In _ _ Eg)) as [gl [-> Lgl]].
    rewrite geval_cons, geval_tup.
    change (GT gl :: GI k :: GL a :: GA W :: rho5) with (GT gl :: GI k :: [GL a; GA W; GI hi'; GI lo'; GI hv; GI lv; GL accl] ++ l).
    rewrite (hsrc_eval G l [GL a; GA W; GI hi'; GI lo'; GI hv; GI lv; GL accl] k gl nl (ps_hs ps) eq_refl Lgl
               ltac:(rewrite Ll; exact Hhs)).
    change (geval G (GT gl :: GI k :: [GL a; GA W; GI hi'; GI lo'; GI hv; GI lv; GL accl] ++ l) (XVar 2)) with (Some (GL a)).
    unfold f. rewrite (List.nth_error_nth F (Z.to_nat k) GU Eg). reflexivity.
Qed.
