(** * The footprint companion of the primitives (item 8a, F2)

    [psimR L p ats c rt cp c']: the companion of [GirWasmSim.psim]: the
    code [cp] of primitive [p] on arguments of types [ats] on the stack,
    run from a state whose arguments are [fsR a b] with [b <= hp], gives a
    result that is [fsR a b] (at the top the arena then has, the words the stack
    fixes). Like [simR] it is stated apart from [psim] and used beside it
    ([wp_and]).

    Proved here:
    - [psimF_scalar]: from [psim], when the result is a scalar;
    - [lib_call_psimR]: a library call, from [GirWasmRLibFoot.lib_okR];
    - [row_enc_psimR], [row_dec_psimR]: the row conversions (no code;
      [rR_ty]: [rR] at [ty_gty t] is [rmem_ty] with [rtyO]). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmRow GirWasmFoot GirWasmRFoot GirWasmRFootCons GirWasmRLibFoot.
Import ListNotations.

Local Open Scope Z_scope.

Definition psimR (L : prim_lib) (p : prim) (ats : list gty) (c : cst) (rt : gty) (cp : list instr) (c' : cst) : Prop :=
  forall M F s st hp cE ws vs a b, lib_ok alloc L -> lib_okR alloc L -> ext c' cE -> mod_ok L M cE ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp -> (b <= hp)%N ->
    fsRs a b (mem_bytes (s_mem s)) hp ats ws vs ->
    wp M (exec F M) cp s (rev ws ++ st) (fun s' st' => forall hp' v res,
      arena (s_globals s') (s_mem s') hp' -> st' = rev res ++ st -> prim_sem p vs = Some v ->
      rflat (mem_bytes (s_mem s')) hp' rt res v -> fsR a b (mem_bytes (s_mem s')) hp' rt res v).

(** A scalar result: [psim] is enough. *)
Lemma psimF_scalar : forall L p ats c rt cp c', psim L p ats c rt cp c' -> is_scalar rt = true ->
  psimR L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' [_ W] Hs M F s st hp cE ws vs a b Hlib _ He Hmo Ht A _ Hf.
  eapply wp_mono; [| exact (W M F s st hp cE ws vs Hlib He Hmo Ht A (fsRs_rflats _ _ _ _ _ _ _ Hf))].
  intros s' st' _ hp' v res _ _ _ Hr. exact (fsR_scalar _ _ _ _ _ _ _ Hs Hr).
Qed.

(** A trap. *)
Lemma psimF_trap : forall L p ats c rt rest c', psimR L p ats c rt (IUnreachable :: rest) c'.
Proof. intros. intro. intros. apply wp_trap. Qed.

(** A call of a library instance: [inst_okR]'s [call_specR] (and
    [inst_ok]'s [call_spec] for the outcomes that are neither normal nor a
    trap). *)
Lemma lib_call_psimR : forall L p ats c rt cp c', lib_call L p ats c = Some (rt, cp, c') -> psimR L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' H. unfold lib_call in H.
  destruct (pl_inst L p ats) as [[rt0 f]|] eqn:Ei; [| discriminate]. injection H as <- <- <-.
  intros M F s st hp cE ws vs a b Hlib HlibR He Hmo Ht A Hb Hf.
  pose proof (mod_ok_inst L M c f cE Hmo He) as Ef.
  destruct (Hlib p ats rt0 f Ei) as [_ [_ Hk]].
  destruct (Hk M _ s st hp ws vs (mod_ok_prefix _ _ _ Hmo) Ef A (fsRs_rflats _ _ _ _ _ _ _ Hf)) as [Hc _].
  specialize (Hc F).
  pose proof (HlibR p ats rt0 f Ei M _ s st hp ws vs a b (mod_ok_prefix _ _ _ Hmo) Ef A Hb Hf F) as HcR.
  apply wp_cons. match goal with |- match ?o with _ => _ end => replace o with (step M (exec F M) (ICall (inst_base L + length (c_insts c))) s (rev ws ++ st)) by reflexivity end.
  destruct (step M (exec F M) (ICall (inst_base L + length (c_insts c))) s (rev ws ++ st)) as [s1 st1 | | | |];
    cbn [call_spec call_specR] in Hc, HcR; try exact I; try contradiction.
  apply wp_nil. intros hp' v res Gr Est Ev Hr.
  exact (HcR hp' res v Gr Est Ev Hr).
Qed.

(** ** The row conversions *)

Lemma cells_cellsO_iff : forall (R1 R2 O1 O2 : N -> gv -> Prop) a b m lim,
  (forall q x, R1 q x /\ O1 q x <-> R2 q x /\ O2 q x) ->
  forall l p, (cells R1 m lim p l /\ cellsO O1 a b m p l) <-> (cells R2 m lim p l /\ cellsO O2 a b m p l).
Proof.
  intros R1 R2 O1 O2 a b m lim H. induction l as [|x l IH]; intros p; cbn [cells cellsO]; [tauto |].
  pose proof (IH (ldN m p)) as I1. pose proof (H (p + payload)%N x) as I2. tauto.
Qed.

(** [rR] at an ol type's layout is [rmem_ty] with its reads outside. *)
Lemma rR_ty : forall t a b m lim q v, rR a b m lim (ty_gty t) q v <-> rmem_ty m lim t q v /\ rtyO a b m t q v.
Proof.
  induction t as [| | | |ta IHa tb IHb|ta IHa tb IHb|te IHe]; intros a b m lim q v.
  1-4: destruct v; cbn [rR rmem_ty rtyO ty_gty]; tauto.
  - destruct v as [| | | |l| | | | | |]; cbn [rR rmem_ty rtyO ty_gty]; try tauto.
    destruct l as [|x [|y [|z r]]]; cbn [rmem_ty rtyO flds]; try tauto.
    rewrite up_galign0, N.add_0_r, N.add_0_l, <- talign_eq, <- msize_eq, IHa, IHb. tauto.
  - destruct v as [| | | | |x|x| | | |]; cbn [rR rmem_ty rtyO ty_gty]; try tauto; unfold sumb.
    + rewrite IHa. tauto.
    + rewrite IHb. tauto.
  - destruct v as [| | | | | | |l| | |]; cbn [rR rmem_ty rtyO ty_gty]; try tauto.
    pose proof (cells_cellsO_iff (rR a b m lim (ty_gty te)) (rmem_ty m lim te) (fun _ _ => True) (rtyO a b m te)
                  a b m lim ltac:(intros q' x; rewrite IHe; tauto) l (ldN m q)) as I. tauto.
Qed.

Lemma rR_flds_ty : forall a b m lim tys base off gs,
  flds (rR a b m lim) (map ty_gty tys) base off gs <-> flds_ty m lim tys base off gs /\ fldstyO a b m tys base off gs.
Proof.
  intros a b m lim. induction tys as [|t tys IH]; intros base off [|g gs]; cbn [flds flds_ty fldstyO map]; try tauto.
  rewrite <- talign_eq, <- msize_eq, rR_ty, IH. tauto.
Qed.

Lemma flds_and : forall (R1 R2 : gty -> N -> gv -> Prop) ts p off l,
  flds (fun t q v => R1 t q v /\ R2 t q v) ts p off l <-> flds R1 ts p off l /\ flds R2 ts p off l.
Proof.
  intros R1 R2 ts. induction ts as [|t ts IH]; intros p off [|x l]; cbn [flds]; try tauto.
  rewrite IH. tauto.
Qed.

Lemma flat_row_raw : forall tys, flat_row (YT (map ty_gty tys)) = flat_row (YRaw tys).
Proof. intros tys. cbn [flat_row]. induction tys as [|t tys IH]; [reflexivity |]. cbn [map forallb]. rewrite IH. destruct t; reflexivity. Qed.

Lemma fldsP_sfld : forall a b m lim tys base off gs, flds_ty m lim tys base off gs ->
  (fldsP a b m tys base off gs <-> flds (sfld a b m) (map ty_gty tys) base off gs).
Proof.
  intros a b m lim. induction tys as [|t tys IH]; intros base off [|g gs] H; cbn [flds_ty] in H; try contradiction;
    cbn [fldsP flds map]; [tauto |].
  destruct H as [_ H]. rewrite <- talign_eq, <- msize_eq, (IH _ _ _ H).
  destruct t; destruct g; cbn [sfld ty_gty]; tauto.
Qed.

Lemma row_enc_psimR : forall L tys ats c rt cp c', cprim0 L (PRowEnc tys) ats c = Some (rt, cp, c') ->
  psimR L (PRowEnc tys) ats c rt cp c'.
Proof.
  intros L tys ats c rt cp c' Hc. unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. apply psimF_trap. }
  destruct ats as [|t [|t2 r]]; [apply lib_call_psimR; exact Hc | | destruct t; apply lib_call_psimR; exact Hc].
  destruct t; try (apply lib_call_psimR; exact Hc).
  destruct (tys_eqb tys tys0) eqn:E; [| discriminate]. apply tys_eqb_eq in E. subst tys0.
  injection Hc as <- <- <-.
  intros M F s st hp cE ws vs a b _ _ He Hmo Ht A Hb Hf.
  destruct (fsRs1 _ _ _ _ _ _ _ Hf) as [v [-> Rv]].
  destruct ws as [|[p|p] [|]]; destruct v; cbn [fsR] in Rv; try contradiction.
  destruct Rv as [Hp Hrel].
  apply wp_nil. intros hp' v res Gr Est Ev _.
  rewrite (arena_hp_uniq _ _ _ _ Gr A).
  apply res_inj in Est. subst res.
  unfold relt in Hrel. destruct (flat_row (YRaw tys)) eqn:Fl.
  - destruct Hrel as [gs [[vs0 [Er Ee]] [Hft HfP]]].
    cbn [prim_sem] in Ev. rewrite Er, Ee in Ev. injection Ev as <-.
    cbn [fsR]. split; [exact Hp |]. unfold relt. rewrite flat_row_raw, Fl.
    cbn [rrow]. apply flds_and. split; [apply flds_ty_iff; exact Hft | apply (fldsP_sfld _ _ _ _ _ _ _ _ Hft); exact HfP].
  - destruct Hrel as [gs [[vs0 [Er Ee]] [Hft HfO]]].
    cbn [prim_sem] in Ev. rewrite Er, Ee in Ev. injection Ev as <-.
    cbn [fsR]. split; [exact Hp |]. unfold relt. rewrite flat_row_raw, Fl.
    cbv beta iota. apply rR_flds_ty. auto.
Qed.

Lemma row_dec_psimR : forall L tys ats c rt cp c', cprim0 L (PRowDec tys) ats c = Some (rt, cp, c') ->
  psimR L (PRowDec tys) ats c rt cp c'.
Proof.
  intros L tys ats c rt cp c' Hc. unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. apply psimF_trap. }
  destruct ats as [|t [|t2 r]]; [apply lib_call_psimR; exact Hc | | destruct t; apply lib_call_psimR; exact Hc].
  destruct t; try (apply lib_call_psimR; exact Hc).
  destruct (gty_eqb (YT ts) (YT (map ty_gty tys))) eqn:E; [| discriminate]. apply gty_eqb_eq in E. injection E as ->.
  injection Hc as <- <- <-.
  intros M F s st hp cE ws vs a b _ _ He Hmo Ht A Hb Hf.
  destruct (fsRs1 _ _ _ _ _ _ _ Hf) as [v [-> Rv]].
  destruct ws as [|[p|p] [|]]; destruct v as [| | | |gs| | | | | |]; cbn [fsR] in Rv; try contradiction.
  destruct Rv as [Hp Hrel].
  assert (Hft : flds_ty (mem_bytes (s_mem s)) hp tys (Z.to_N p) 0 gs).
  { unfold relt in Hrel. destruct (flat_row (YT (map ty_gty tys))).
    - cbn [rrow] in Hrel. apply flds_ty_iff. exact (flds_and_l _ _ _ _ _ _ Hrel).
    - cbv beta iota in Hrel. apply rR_flds_ty in Hrel as [H1 _]. exact H1. }
  destruct (flds_ty_dec _ _ _ _ _ _ Hft) as [vs0 [Dv Ev0]].
  apply wp_nil. intros hp' v res Gr Est Ev _.
  rewrite (arena_hp_uniq _ _ _ _ Gr A).
  apply res_inj in Est. subst res.
  cbn [prim_sem] in Ev. rewrite Dv in Ev. injection Ev as <-.
  cbn [fsR]. split; [exact Hp |].
  unfold relt in Hrel |- *. rewrite <- flat_row_raw. destruct (flat_row (YT (map ty_gty tys))).
  - cbn [rrow] in Hrel |- *. exists gs. split; [exists vs0; split; [apply raws_map_raw | exact Ev0] |].
    apply flds_and in Hrel as [_ H2]. split; [exact Hft | apply (fldsP_sfld _ _ _ _ _ _ _ _ Hft); exact H2].
  - cbv beta iota in Hrel |- *. apply rR_flds_ty in Hrel as [_ HfO]. exists gs.
    split; [exists vs0; split; [apply raws_map_raw | exact Ev0] |]. split; [exact Hft | exact HfO].
Qed.

Print Assumptions lib_call_psimR.
Print Assumptions row_enc_psimR.
Print Assumptions row_dec_psimR.
