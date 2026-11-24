(** * WasmPrimListEq: [PBin OEq] on lists when a side is the untyped empty list

    The compiler types [XNil] as [YL YBot] ([GirWasm.cexp]), a list whose
    only value is the empty list ([WasmPrimNil.rflat_nil]). A rule that
    compares a list with [nil] ([l == nil], or two lists one of which is
    built from [nil] only) asks for [PBin OEq] at [YL YBot] on one side or
    both (Friendzi: [[YL YBot; YL YBot]] and [[YL YS; YL YBot]]).
    [prim_sem] decodes both lists ([Gir.dec]) and compares the values, so:

    - [[YL YBot; YL YBot]]: both are empty, the answer is [true]
      ([f_eq_nil2]: the constant 1);
    - [[YL te; YL YBot]] and [[YL YBot; YL te]], [te] a list element the
      decoder always takes ([WasmRowsList.lelem]: a flat value, or a flat
      value paired with such an element): the answer is whether the other
      list is empty, i.e. whether its head pointer is 0 ([f_eq_nil_l],
      [f_eq_nil_r]: [IEqz] of that pointer).

    The results are booleans, so the footprint obligations are
    [inst_okF_scalar] and [inst_okR_scalar]. Proved: [eq_nil2_inst],
    [eq_nil_l_inst], [eq_nil_r_inst] ([inst_ok]); [listeq_st] is
    [WasmLib.st_inst]'s entry, with [listeq_st_ok], [listeq_st_okF] and
    [listeq_st_okR]'s ingredients. The unproved [GirWasmBench.cmp2_fn]
    answered these before ([mixed_lib]). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Gir WasmSub GirWasm WasmBridge GirWasmFoot GirWasmLibFoot
  WasmPrims WasmPrimToList WasmPrimNil WasmPairs WasmRowsList.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

Definition f_eq_nil2 : func := mk_func [I32; I32] [I32] [] [IConst I32 1].
Definition f_eq_nil_l : func := mk_func [I32; I32] [I32] [] [ILocalGet 0; IEqz I32].
Definition f_eq_nil_r : func := mk_func [I32; I32] [I32] [] [ILocalGet 1; IEqz I32].

(** The library entry ([WasmLib.st_inst] answers [PBin OEq] on lists by it). *)
Definition listeq_st (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PBin OEq, [YL YBot; YL YBot] => Some (YB, f_eq_nil2)
  | PBin OEq, [YL te; YL YBot] => if lelem te then Some (YB, f_eq_nil_l) else None
  | PBin OEq, [YL YBot; YL te] => if lelem te then Some (YB, f_eq_nil_r) else None
  | _, _ => None
  end.

(** ** The values *)

Definition is_nil (l : list gv) : bool := match l with [] => true | _ => false end.

Lemma eq_sem_l : forall u l, dec (GL l) = Some u ->
  prim_sem (PBin OEq) [GL l; GL []] = Some (GB (is_nil l)).
Proof.
  intros u l D. cbn [prim_sem]. rewrite D, dec_GL_nil. cbn [eval_binop enc].
  destruct l as [|x l].
  - cbn in D. injection D as <-. unfold value_eqb. destruct (value_eq_dec VNil VNil); [reflexivity | congruence].
  - rewrite dec_GL_cons in D. destruct (dec x), (dec (GL l)); try discriminate. injection D as <-.
    unfold value_eqb. destruct (value_eq_dec (VCons v v0) VNil); [discriminate | reflexivity].
Qed.

Lemma eq_sem_r : forall u l, dec (GL l) = Some u ->
  prim_sem (PBin OEq) [GL []; GL l] = Some (GB (is_nil l)).
Proof.
  intros u l D. cbn [prim_sem]. rewrite D, dec_GL_nil. cbn [eval_binop enc].
  destruct l as [|x l].
  - cbn in D. injection D as <-. unfold value_eqb. destruct (value_eq_dec VNil VNil); [reflexivity | congruence].
  - rewrite dec_GL_cons in D. destruct (dec x), (dec (GL l)); try discriminate. injection D as <-.
    unfold value_eqb. destruct (value_eq_dec VNil (VCons v v0)); [discriminate | reflexivity].
Qed.

(** A list's head word, and whether it is 0. *)
Lemma rflat_YL_ws : forall m lim te ws v, rflat m lim (YL te) ws v ->
  exists p l, ws = [V32 p] /\ v = GL l /\ 0 <= p < 2 ^ 32 /\ cells (rmem m lim te) m lim (Z.to_N p) l.
Proof.
  intros m lim te ws v H.
  destruct ws as [|[p|z] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [P C]. exists p, l. auto.
Qed.

Lemma cells_head : forall R m lim p l, 0 <= p < 2 ^ 32 -> cells R m lim (Z.to_N p) l ->
  (p =? 0) = is_nil l.
Proof.
  intros R m lim p [|x l] P C; cbn [cells is_nil] in *.
  - apply Z.eqb_eq. lia.
  - apply Z.eqb_neq. destruct C as [C _]. intros ->. apply C. reflexivity.
Qed.

(** ** The calls *)

Lemma eq_nil2_step : forall M k s st F, (1 <= F)%nat -> nth_error (wm_funcs M) k = Some f_eq_nil2 ->
  step M (exec F M) (ICall k) s (rev ([V32 0] ++ [V32 0]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 1] ++ st).
Proof.
  intros M k s st F HF Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_eq_nil2 in Hk. tl_enter Hk. cbn [seq step exec_basic mkval]. tl_done.
Qed.

Lemma eq_nil_l_step : forall M k s p st F, (1 <= F)%nat -> 0 <= p < 2 ^ 32 ->
  nth_error (wm_funcs M) k = Some f_eq_nil_l ->
  step M (exec F M) (ICall k) s (rev ([V32 p] ++ [V32 0]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 (if p =? 0 then 1 else 0)] ++ st).
Proof.
  intros M k s p st F HF Hp Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_eq_nil_l in Hk. tl_enter Hk. cbn [seq step exec_basic nth_error s_locals as_t bool_val].
  rewrite (wrap_small p) by lia. destruct (p =? 0); tl_done.
Qed.

Lemma eq_nil_r_step : forall M k s p st F, (1 <= F)%nat -> 0 <= p < 2 ^ 32 ->
  nth_error (wm_funcs M) k = Some f_eq_nil_r ->
  step M (exec F M) (ICall k) s (rev ([V32 0] ++ [V32 p]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 (if p =? 0 then 1 else 0)] ++ st).
Proof.
  intros M k s p st F HF Hp Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_eq_nil_r in Hk. tl_enter Hk. cbn [seq step exec_basic nth_error s_locals as_t bool_val].
  rewrite (wrap_small p) by lia. destruct (p =? 0); tl_done.
Qed.

(** ** The instances *)

Theorem eq_nil2_inst : forall L, inst_ok GirWasm.alloc L (PBin OEq) [YL YBot; YL YBot] YB f_eq_nil2.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_nil _ _ _ _ A1) as [-> ->]. destruct (rflat_nil _ _ _ _ A2) as [-> ->].
  change (prim_sem (PBin OEq) [GL []; GL []]) with (Some (GB (value_eqb VNil VNil))).
  replace (value_eqb VNil VNil) with true
    by (unfold value_eqb; destruct (value_eq_dec VNil VNil); congruence).
  split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (eq_nil2_step M k s st F HF Hk).
    apply (tl_spec_same s st hp YB _ [V32 1] Har). reflexivity.
  - intros v _. exists 1%nat. rewrite (eq_nil2_step M k s st 1 (le_n _) Hk). discriminate.
Qed.

Theorem eq_nil_l_inst : forall L te, lelem te = true ->
  inst_ok GirWasm.alloc L (PBin OEq) [YL te; YL YBot] YB f_eq_nil_l.
Proof.
  intros L te Hte. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_nil _ _ _ _ A2) as [-> ->].
  destruct (rflat_YL_ws _ _ _ _ _ A1) as [p [l [-> [-> [P C]]]]].
  destruct (cells_dec _ _ te Hte l _ C) as [u D].
  rewrite (eq_sem_l u l D). rewrite <- (cells_head _ _ _ p l P C).
  split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (eq_nil_l_step M k s p st F HF P Hk).
    apply (tl_spec_same s st hp YB _ [V32 (if p =? 0 then 1 else 0)] Har).
    cbn [rflat]. destruct (p =? 0); reflexivity.
  - intros v _. exists 1%nat. rewrite (eq_nil_l_step M k s p st 1 (le_n _) P Hk). discriminate.
Qed.

Theorem eq_nil_r_inst : forall L te, lelem te = true ->
  inst_ok GirWasm.alloc L (PBin OEq) [YL YBot; YL te] YB f_eq_nil_r.
Proof.
  intros L te Hte. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_nil _ _ _ _ A1) as [-> ->].
  destruct (rflat_YL_ws _ _ _ _ _ A2) as [p [l [-> [-> [P C]]]]].
  destruct (cells_dec _ _ te Hte l _ C) as [u D].
  rewrite (eq_sem_r u l D). rewrite <- (cells_head _ _ _ p l P C).
  split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (eq_nil_r_step M k s p st F HF P Hk).
    apply (tl_spec_same s st hp YB _ [V32 (if p =? 0 then 1 else 0)] Har).
    cbn [rflat]. destruct (p =? 0); reflexivity.
  - intros v _. exists 1%nat. rewrite (eq_nil_r_step M k s p st 1 (le_n _) P Hk). discriminate.
Qed.

(** ** The library entry *)

Theorem listeq_st_ok : forall L p ats rt f, listeq_st p ats = Some (rt, f) -> inst_ok GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f H. unfold listeq_st in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-;
  first [ apply eq_nil2_inst | apply eq_nil_l_inst; assumption | apply eq_nil_r_inst; assumption ].
Qed.

Theorem listeq_st_okF : forall L p ats rt f, listeq_st p ats = Some (rt, f) -> inst_okF GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f H. unfold listeq_st in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-; apply inst_okF_scalar; reflexivity.
Qed.

Lemma listeq_st_rt : forall p ats rt f, listeq_st p ats = Some (rt, f) -> rt = YB.
Proof.
  intros p ats rt f H. unfold listeq_st in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-; reflexivity.
Qed.

Print Assumptions eq_nil_l_inst.
Print Assumptions listeq_st_ok.
Print Assumptions listeq_st_okF.
