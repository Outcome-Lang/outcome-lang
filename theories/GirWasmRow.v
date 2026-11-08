(** * The row conversions [PRowEnc] and [PRowDec]: no code

    A fact's boxed arguments ([YRaw tys], [GL (map GRaw vs)]) are laid out
    as the native row they encode to, which is also the layout of the
    record [YT (map ty_gty tys)] of the encoded values: [cprim0] compiles
    both conversions to no code. This file proves that the two layouts
    agree:
    - [talign_eq], [msize_eq]: [talign t = galign (ty_gty t)],
      [msize_ty t = msize (ty_gty t)];
    - [rmem_ty_iff], [flds_ty_iff]: [rmem_ty t] is [rmem (ty_gty t)];
    - [rmem_ty_dec], [flds_ty_dec]: a native value laid out at an ol type
      decodes, and encodes back to itself ([row_enc] after [row_dec]);
    - [row_enc_psim], [row_dec_psim]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim.
Import ListNotations.

Local Open Scope Z_scope.

Lemma talign_eq : forall t, talign t = galign (ty_gty t).
Proof. destruct t; reflexivity. Qed.

Lemma up_galign0 : forall t, up (galign t) 0 = 0%N.
Proof. destruct t; reflexivity. Qed.

Lemma msize_eq : forall t, msize_ty t = msize (ty_gty t).
Proof.
  induction t; try reflexivity.
  cbn [msize_ty msize ty_gty fold_left]. rewrite up_galign0, N.add_0_l, <- talign_eq, <- IHt1, <- IHt2. reflexivity.
Qed.

Lemma cells_iff : forall (R R' : N -> gv -> Prop) m lim, (forall a v, R a v <-> R' a v) ->
  forall l p, cells R m lim p l <-> cells R' m lim p l.
Proof.
  intros R R' m lim H. induction l as [|x l IH]; intros p; cbn [cells]; [tauto |].
  rewrite H, IH. tauto.
Qed.

Lemma rmem_ty_iff : forall m lim t a v, rmem_ty m lim t a v <-> rmem m lim (ty_gty t) a v.
Proof.
  intros m lim t. induction t as [| | | |ta IHa tb IHb|ta IHa tb IHb|te IHe]; intros a v.
  1-4: destruct v; cbn [rmem_ty rmem ty_gty]; tauto.
  - destruct v as [| | | |l| | | | | |]; cbn [rmem_ty rmem ty_gty]; try tauto.
    destruct l as [|x [|y [|z r]]]; cbn [rmem_ty flds]; try tauto.
    rewrite up_galign0, N.add_0_r, N.add_0_l, <- talign_eq, <- msize_eq, IHa, IHb. tauto.
  - destruct v as [| | | | |x|x| | | |]; cbn [rmem_ty rmem ty_gty]; try tauto; unfold sumb.
    + rewrite IHa. tauto.
    + rewrite IHb. tauto.
  - destruct v as [| | | | | | |l| | |]; cbn [rmem_ty rmem ty_gty]; try tauto.
    rewrite (cells_iff _ _ m lim (IHe)). tauto.
Qed.

Lemma flds_ty_iff : forall m lim tys b off gs, flds_ty m lim tys b off gs <-> flds (rmem m lim) (map ty_gty tys) b off gs.
Proof.
  intros m lim. induction tys as [|t tys IH]; intros b off [|g gs]; cbn [flds_ty flds map]; try tauto.
  rewrite <- talign_eq, <- msize_eq, rmem_ty_iff, IH. tauto.
Qed.

Lemma dec_ty_cons : forall t x r,
  dec_ty (TList t) (GL (x :: r)) = match dec_ty t x, dec_ty (TList t) (GL r) with Some a, Some b => Some (VCons a b) | _, _ => None end.
Proof. reflexivity. Qed.

Lemma enc_ty_cons : forall t x r,
  enc_ty (TList t) (VCons x r) = match enc_ty t x, enc_ty (TList t) r with Some a, Some (GL l) => Some (GL (a :: l)) | _, _ => None end.
Proof. reflexivity. Qed.

Lemma rmem_ty_dec : forall m lim t a g, rmem_ty m lim t a g -> exists v, dec_ty t g = Some v /\ enc_ty t v = Some g.
Proof.
  intros m lim t. induction t as [| | | |ta IHa tb IHb|ta IHa tb IHb|te IHe]; intros a g H.
  - destruct g; cbn [rmem_ty] in H; try contradiction. exists VUnit. split; reflexivity.
  - destruct g; cbn [rmem_ty] in H; try contradiction. exists (VBool b). split; reflexivity.
  - destruct g; cbn [rmem_ty] in H; try contradiction. exists (VInt n). split; [reflexivity |].
    cbn [enc_ty]. rewrite (proj1 H). reflexivity.
  - destruct g; cbn [rmem_ty] in H; try contradiction. exists (VStr s). split; reflexivity.
  - destruct g as [| | | |l| | | | | |]; cbn [rmem_ty] in H; try contradiction.
    destruct l as [|x [|y [|z r]]]; cbn [rmem_ty] in H; try contradiction.
    destruct H as [Hx Hy]. destruct (IHa _ _ Hx) as [vx [Dx Ex]]. destruct (IHb _ _ Hy) as [vy [Dy Ey]].
    exists (VPair vx vy). cbn [dec_ty enc_ty]. rewrite Dx, Dy, Ex, Ey. split; reflexivity.
  - destruct g as [| | | | |x|x| | | |]; cbn [rmem_ty] in H; try contradiction; destruct H as [_ [_ H]].
    + destruct H as [_ Hx]. destruct (IHa _ _ Hx) as [vx [Dx Ex]].
      exists (VInl vx). cbn [dec_ty enc_ty]. rewrite Dx, Ex. split; reflexivity.
    + destruct H as [_ Hx]. destruct (IHb _ _ Hx) as [vx [Dx Ex]].
      exists (VInr vx). cbn [dec_ty enc_ty]. rewrite Dx, Ex. split; reflexivity.
  - destruct g as [| | | | | | |l| | |]; cbn [rmem_ty] in H; try contradiction. destruct H as [_ H].
    revert H. generalize (ldN m a). induction l as [|x r IH]; intros p H.
    + exists VNil. split; reflexivity.
    + destruct H as [_ [_ [Hx Hr]]]. destruct (IHe _ _ Hx) as [vx [Dx Ex]]. destruct (IH _ Hr) as [vr [Dr Er]].
      exists (VCons vx vr). rewrite dec_ty_cons, enc_ty_cons, Dx, Dr, Ex, Er. split; reflexivity.
Qed.

Lemma flds_ty_dec : forall m lim tys b off gs, flds_ty m lim tys b off gs ->
  exists vs, row_dec tys gs = Some vs /\ row_enc tys vs = Some gs.
Proof.
  intros m lim. induction tys as [|t tys IH]; intros b off [|g gs] H; cbn [flds_ty] in H; try contradiction.
  - exists []. split; reflexivity.
  - destruct H as [Hg Hr]. destruct (rmem_ty_dec _ _ _ _ _ Hg) as [v [D E]]. destruct (IH _ _ _ Hr) as [vs [Ds Es]].
    exists (v :: vs). cbn [row_dec row_enc]. rewrite D, Ds, E, Es. split; reflexivity.
Qed.

Lemma raws_map_raw : forall vs, raws (map GRaw vs) = Some vs.
Proof. induction vs as [|v vs IH]; [reflexivity |]. unfold raws in *. cbn [map all_some]. rewrite IH. reflexivity. Qed.

(** ** The no-op code *)

Ltac ybot_trap Hc := injection Hc as <- <- <-; split; [apply ext_refl |]; intros; apply wp_trap.

Lemma row_enc_psim : forall L tys ats c rt cp c', cprim0 L (PRowEnc tys) ats c = Some (rt, cp, c') ->
  psim L (PRowEnc tys) ats c rt cp c'.
Proof.
  intros L tys ats c rt cp c' Hc. unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB; [ybot_trap Hc |].
  destruct ats as [|t [|t2 r]]; [apply lib_call_psim; exact Hc | | destruct t; apply lib_call_psim; exact Hc].
  destruct t; try (apply lib_call_psim; exact Hc).
  destruct (tys_eqb tys tys0) eqn:E; [| discriminate]. apply tys_eqb_eq in E. subst tys0.
  injection Hc as <- <- <-. split; [apply ext_refl |].
  intros M F s st hp cE ws vs _ He Hmo Ht A Ha.
  destruct (rflats_one _ _ _ _ _ Ha) as [v [-> Rv]].
  destruct ws as [|[p|p] [|]]; destruct v; cbn [rflat] in Rv; try contradiction.
  destruct Rv as [Hp [gs [[vs0 [Er Ee]] Hf]]].
  apply wp_nil. split; [exact Ht |]. exists hp. split; [apply grown_refl, A |].
  exists (GT gs), [V32 p]. split; [cbn [prim_sem]; rewrite Er, Ee; reflexivity |]. split; [reflexivity |].
  cbn [rflat]. split; [exact Hp | apply flds_ty_iff, Hf].
Qed.

Lemma row_dec_psim : forall L tys ats c rt cp c', cprim0 L (PRowDec tys) ats c = Some (rt, cp, c') ->
  psim L (PRowDec tys) ats c rt cp c'.
Proof.
  intros L tys ats c rt cp c' Hc. unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB; [ybot_trap Hc |].
  destruct ats as [|t [|t2 r]]; [apply lib_call_psim; exact Hc | | destruct t; apply lib_call_psim; exact Hc].
  destruct t; try (apply lib_call_psim; exact Hc).
  destruct (gty_eqb (YT ts) (YT (map ty_gty tys))) eqn:E; [| discriminate]. apply gty_eqb_eq in E. injection E as ->.
  injection Hc as <- <- <-. split; [apply ext_refl |].
  intros M F s st hp cE ws vs _ He Hmo Ht A Ha.
  destruct (rflats_one _ _ _ _ _ Ha) as [v [-> Rv]].
  destruct ws as [|[p|p] [|]]; destruct v as [| | | |gs| | | | | |]; cbn [rflat] in Rv; try contradiction.
  destruct Rv as [Hp Hf]. apply flds_ty_iff in Hf.
  destruct (flds_ty_dec _ _ _ _ _ _ Hf) as [vs0 [Dv Ev]].
  apply wp_nil. split; [exact Ht |]. exists hp. split; [apply grown_refl, A |].
  exists (GL (map GRaw vs0)), [V32 p]. split; [cbn [prim_sem]; rewrite Dv; reflexivity |]. split; [reflexivity |].
  cbn [rflat]. split; [exact Hp |]. exists gs. split; [| exact Hf]. exists vs0. split; [apply raws_map_raw | exact Ev].
Qed.

Print Assumptions row_enc_psim.
Print Assumptions row_dec_psim.
