(** * The footprint companion of the primitives (item 8a, F2)

    [psimF L p ats c rt cp c']: the companion of [GirWasmSim.psim]: the
    code [cp] of primitive [p] on arguments of types [ats] on the stack,
    run from a state whose arguments are [fsY a b] with [b <= hp], gives a
    result that is [fsY a b] (at the top the arena then has, the words the stack
    fixes). Like [simF] it is stated apart from [psim] and used beside it
    ([wp_and]).

    Proved here:
    - [psimF_scalar]: from [psim], when the result is a scalar;
    - [lib_call_psimF]: a library call, from [GirWasmLibFoot.lib_okF];
    - [row_enc_psimF], [row_dec_psimF]: the row conversions (no code;
      [rY_ty]: [rY] at [ty_gty t] is [rmem_ty] with [rtyO]). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmRow GirWasmFoot GirWasmFootCons GirWasmLibFoot.
Import ListNotations.

Local Open Scope Z_scope.

Definition psimF (L : prim_lib) (p : prim) (ats : list gty) (c : cst) (rt : gty) (cp : list instr) (c' : cst) : Prop :=
  forall M F s st hp cE ws vs a b, lib_ok alloc L -> lib_okF alloc L -> ext c' cE -> mod_ok L M cE ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp -> (b <= hp)%N ->
    fsYs a b (mem_bytes (s_mem s)) hp ats ws vs ->
    wp M (exec F M) cp s (rev ws ++ st) (fun s' st' => forall hp' v res,
      arena (s_globals s') (s_mem s') hp' -> st' = rev res ++ st -> prim_sem p vs = Some v ->
      rflat (mem_bytes (s_mem s')) hp' rt res v -> fsY a b (mem_bytes (s_mem s')) hp' rt res v).

(** A scalar result: [psim] is enough. *)
Lemma psimF_scalar : forall L p ats c rt cp c', psim L p ats c rt cp c' -> is_scalar rt = true ->
  psimF L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' [_ W] Hs M F s st hp cE ws vs a b Hlib _ He Hmo Ht A _ Hf.
  eapply wp_mono; [| exact (W M F s st hp cE ws vs Hlib He Hmo Ht A (fsYs_rflats _ _ _ _ _ _ _ Hf))].
  intros s' st' _ hp' v res _ _ _ Hr. exact (fsY_scalar _ _ _ _ _ _ _ Hs Hr).
Qed.

(** A trap. *)
Lemma psimF_trap : forall L p ats c rt rest c', psimF L p ats c rt (IUnreachable :: rest) c'.
Proof. intros. intro. intros. apply wp_trap. Qed.

(** A call of a library instance: [inst_okF]'s [call_specF] (and
    [inst_ok]'s [call_spec] for the outcomes that are neither normal nor a
    trap). *)
Lemma lib_call_psimF : forall L p ats c rt cp c', lib_call L p ats c = Some (rt, cp, c') -> psimF L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' H. unfold lib_call in H.
  destruct (pl_inst L p ats) as [[rt0 f]|] eqn:Ei; [| discriminate]. injection H as <- <- <-.
  intros M F s st hp cE ws vs a b Hlib HlibF He Hmo Ht A Hb Hf.
  pose proof (mod_ok_inst L M c f cE Hmo He) as Ef.
  destruct (Hlib p ats rt0 f Ei) as [_ [_ Hk]].
  destruct (Hk M _ s st hp ws vs (mod_ok_prefix _ _ _ Hmo) Ef A (fsYs_rflats _ _ _ _ _ _ _ Hf)) as [Hc _].
  specialize (Hc F).
  pose proof (HlibF p ats rt0 f Ei M _ s st hp ws vs a b (mod_ok_prefix _ _ _ Hmo) Ef A Hb Hf F) as HcF.
  apply wp_cons. match goal with |- match ?o with _ => _ end => replace o with (step M (exec F M) (ICall (inst_base L + length (c_insts c))) s (rev ws ++ st)) by reflexivity end.
  destruct (step M (exec F M) (ICall (inst_base L + length (c_insts c))) s (rev ws ++ st)) as [s1 st1 | | | |];
    cbn [call_spec call_specF] in Hc, HcF; try exact I; try contradiction.
  apply wp_nil. intros hp' v res Gr Est Ev Hr.
  exact (HcF hp' res v Gr Est Ev Hr).
Qed.

(** ** The row conversions *)

Lemma cells_cellsO_iff : forall (R1 R2 O1 O2 : N -> gv -> Prop) a b m lim,
  (forall q x, R1 q x /\ O1 q x <-> R2 q x /\ O2 q x) ->
  forall l p, (cells R1 m lim p l /\ cellsO O1 a b m p l) <-> (cells R2 m lim p l /\ cellsO O2 a b m p l).
Proof.
  intros R1 R2 O1 O2 a b m lim H. induction l as [|x l IH]; intros p; cbn [cells cellsO]; [tauto |].
  pose proof (IH (ldN m p)) as I1. pose proof (H (p + payload)%N x) as I2. tauto.
Qed.

(** [rY] at an ol type's layout is [rmem_ty] with its reads outside. *)
Lemma rY_ty : forall t a b m lim q v, rY a b m lim (ty_gty t) q v <-> rmem_ty m lim t q v /\ rtyO a b m t q v.
Proof.
  induction t as [| | | |ta IHa tb IHb|ta IHa tb IHb|te IHe]; intros a b m lim q v.
  1-4: destruct v; cbn [rY rmem_ty rtyO ty_gty]; tauto.
  - destruct v as [| | | |l| | | | | |]; cbn [rY rmem_ty rtyO ty_gty]; try tauto.
    destruct l as [|x [|y [|z r]]]; cbn [rmem_ty rtyO flds]; try tauto.
    rewrite up_galign0, N.add_0_r, N.add_0_l, <- talign_eq, <- msize_eq, IHa, IHb. tauto.
  - destruct v as [| | | | |x|x| | | |]; cbn [rY rmem_ty rtyO ty_gty]; try tauto; unfold sumb.
    + rewrite IHa. tauto.
    + rewrite IHb. tauto.
  - destruct v as [| | | | | | |l| | |]; cbn [rY rmem_ty rtyO ty_gty]; try tauto.
    pose proof (cells_cellsO_iff (rY a b m lim (ty_gty te)) (rmem_ty m lim te) (fun _ _ => True) (rtyO a b m te)
                  a b m lim ltac:(intros q' x; rewrite IHe; tauto) l (ldN m q)) as I. tauto.
Qed.

Lemma rY_flds_ty : forall a b m lim tys base off gs,
  flds (rY a b m lim) (map ty_gty tys) base off gs <-> flds_ty m lim tys base off gs /\ fldstyO a b m tys base off gs.
Proof.
  intros a b m lim. induction tys as [|t tys IH]; intros base off [|g gs]; cbn [flds flds_ty fldstyO map]; try tauto.
  rewrite <- talign_eq, <- msize_eq, rY_ty, IH. tauto.
Qed.

Lemma row_enc_psimF : forall L tys ats c rt cp c', cprim0 L (PRowEnc tys) ats c = Some (rt, cp, c') ->
  psimF L (PRowEnc tys) ats c rt cp c'.
Proof.
  intros L tys ats c rt cp c' Hc. unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. apply psimF_trap. }
  destruct ats as [|t [|t2 r]]; [apply lib_call_psimF; exact Hc | | destruct t; apply lib_call_psimF; exact Hc].
  destruct t; try (apply lib_call_psimF; exact Hc).
  destruct (tys_eqb tys tys0) eqn:E; [| discriminate]. apply tys_eqb_eq in E. subst tys0.
  injection Hc as <- <- <-.
  intros M F s st hp cE ws vs a b _ _ He Hmo Ht A Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v [-> Rv]].
  destruct ws as [|[p|p] [|]]; destruct v; cbn [fsY] in Rv; try contradiction.
  destruct Rv as [Hp [gs [[vs0 [Er Ee]] [Hft HfO]]]].
  apply wp_nil. intros hp' v res Gr Est Ev _.
  rewrite (arena_hp_uniq _ _ _ _ Gr A).
  apply res_inj in Est. subst res.
  cbn [prim_sem] in Ev. rewrite Er, Ee in Ev. injection Ev as <-.
  cbn [fsY]. split; [exact Hp |]. apply rY_flds_ty. auto.
Qed.

Lemma row_dec_psimF : forall L tys ats c rt cp c', cprim0 L (PRowDec tys) ats c = Some (rt, cp, c') ->
  psimF L (PRowDec tys) ats c rt cp c'.
Proof.
  intros L tys ats c rt cp c' Hc. unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. apply psimF_trap. }
  destruct ats as [|t [|t2 r]]; [apply lib_call_psimF; exact Hc | | destruct t; apply lib_call_psimF; exact Hc].
  destruct t; try (apply lib_call_psimF; exact Hc).
  destruct (gty_eqb (YT ts) (YT (map ty_gty tys))) eqn:E; [| discriminate]. apply gty_eqb_eq in E. injection E as ->.
  injection Hc as <- <- <-.
  intros M F s st hp cE ws vs a b _ _ He Hmo Ht A Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v [-> Rv]].
  destruct ws as [|[p|p] [|]]; destruct v as [| | | |gs| | | | | |]; cbn [fsY] in Rv; try contradiction.
  destruct Rv as [Hp HfY]. apply rY_flds_ty in HfY as [Hft HfO].
  destruct (flds_ty_dec _ _ _ _ _ _ Hft) as [vs0 [Dv Ev0]].
  apply wp_nil. intros hp' v res Gr Est Ev _.
  rewrite (arena_hp_uniq _ _ _ _ Gr A).
  apply res_inj in Est. subst res.
  cbn [prim_sem] in Ev. rewrite Dv in Ev. injection Ev as <-.
  cbn [fsY]. split; [exact Hp |]. exists gs. split; [| split; [exact Hft | exact HfO]].
  exists vs0. split; [apply raws_map_raw | exact Ev0].
Qed.

Print Assumptions lib_call_psimF.
Print Assumptions row_enc_psimF.
Print Assumptions row_dec_psimF.
