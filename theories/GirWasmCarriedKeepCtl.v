(** * Control frame of the carried keep epilogue

    A syntactic class of code: no call, global write, memory growth or
    return; every branch bounded by its nesting; local writes only to a
    scratch set [Ws], except that the cursor [kd] is written only with the
    result of the i32 binary operation just before it. Every normal or
    branching end of such code keeps the globals, the memory's pages, the
    locals' types and every other local, and leaves [kd] an in-range i32.
    The keep epilogue's table code ([keep_tabs]) is in the class, which
    gives the carried step's [step_keep_control] without any value or
    layout premise. Traps and fuel exhaustion are allowed, as in [wp]. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmLoop.
Import ListNotations.
Set Default Timeout 20.

Definition bin32 (i : instr) : bool := match i with IBin I32 _ => true | _ => false end.

Definition kc_basic (i : instr) : Prop :=
  match i with
  | IConst _ _ | IBin _ _ | IRel _ _ | IEqz _ | IWrap | IExtendS | IExtendU | IDrop | ISelect
  | INop | ILocalGet _ | IGlobalGet _ | ILoad _ _ _ | IStore _ _ _ | IMemSize | IMemFill
  | IMemCopy | IUnreachable => True
  | _ => False
  end.

(** [kci Ws kd d p i]: [i] is in the class at branch depth [d]; [p] says
    the previous instruction was an i32 binary operation. *)
Inductive kci (Ws : list nat) (kd : nat) : nat -> bool -> instr -> Prop :=
| kci_basic : forall d p i, kc_basic i -> kci Ws kd d p i
| kci_set : forall d p k, In k Ws -> k <> kd -> kci Ws kd d p (ILocalSet k)
| kci_setd : forall d, kci Ws kd d true (ILocalSet kd)
| kci_br : forall d p n, (n < d)%nat -> kci Ws kd d p (IBr n)
| kci_brif : forall d p n, (n < d)%nat -> kci Ws kd d p (IBrIf n)
| kci_block : forall d p body, kcs Ws kd (S d) false body -> kci Ws kd d p (IBlock None body)
| kci_loop : forall d p body, kcs Ws kd (S d) false body -> kci Ws kd d p (ILoop None body)
| kci_if : forall d p a b, kcs Ws kd (S d) false a -> kcs Ws kd (S d) false b ->
    kci Ws kd d p (IIf None a b)
with kcs (Ws : list nat) (kd : nat) : nat -> bool -> list instr -> Prop :=
| kcs_nil : forall d p, kcs Ws kd d p []
| kcs_cons : forall d p x r, kci Ws kd d p x -> kcs Ws kd d (bin32 x) r -> kcs Ws kd d p (x :: r).

Scheme kci_mut := Induction for kci Sort Prop
with kcs_mut := Induction for kcs Sort Prop.
Combined Scheme kc_mutind from kci_mut, kcs_mut.

Lemma kci_any : forall Ws kd d p x, kci Ws kd d false x -> kci Ws kd d p x.
Proof.
  intros Ws kd d p x H. inversion H; subst;
    first [ apply kci_basic; assumption | apply kci_set; assumption | apply kci_br; assumption
          | apply kci_brif; assumption | apply kci_block; assumption | apply kci_loop; assumption
          | apply kci_if; assumption ].
Qed.

Lemma kcs_any : forall Ws kd d p l, kcs Ws kd d false l -> kcs Ws kd d p l.
Proof.
  intros Ws kd d p l H. inversion H; subst;
    [apply kcs_nil | apply kcs_cons; [apply kci_any; assumption | assumption]].
Qed.

Lemma kcs_app : forall Ws kd d p a b,
  kcs Ws kd d p a -> kcs Ws kd d false b -> kcs Ws kd d p (a ++ b).
Proof.
  intros Ws kd d p a. revert p. induction a as [|x a IH]; intros p b Ha Hb.
  - apply kcs_any, Hb.
  - inversion Ha; subst. cbn [app]. constructor; [assumption | apply IH; assumption].
Qed.

Lemma kcs_flat_map : forall {A} Ws kd d p (f : A -> list instr) l,
  (forall x, In x l -> kcs Ws kd d false (f x)) -> kcs Ws kd d p (flat_map f l).
Proof.
  intros A Ws kd d p f l H. revert p. induction l as [|x l IH]; intros p; cbn [flat_map]; [constructor |].
  apply kcs_app; [apply kcs_any, H; left; reflexivity |].
  apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

(** ** Local writes *)

Lemma set_val_some : forall l k v l', set_val l k v = Some l' ->
  (exists w, nth_error l k = Some w /\ typeof w = typeof v) /\
  nth_error l' k = Some v /\ map typeof l' = map typeof l /\
  forall i, i <> k -> nth_error l' i = nth_error l i.
Proof.
  induction l as [|x l IH]; intros [|k] v l' E; cbn [set_val] in E; try discriminate.
  - destruct (vt_eqb (typeof x) (typeof v)) eqn:T; [| discriminate]. injection E as <-.
    assert (Ty : typeof x = typeof v) by (destruct x, v; cbn in T |- *; congruence).
    split; [exists x; split; [reflexivity | exact Ty] |].
    split; [reflexivity |]. split; [cbn [map]; rewrite Ty; reflexivity |].
    intros [|i] Ne; [congruence | reflexivity].
  - destruct (set_val l k v) as [r|] eqn:Er; [| discriminate]. injection E as <-.
    destruct (IH k v r Er) as (W & N & T & O).
    split; [exact W |]. split; [exact N |]. split; [cbn [map]; rewrite T; reflexivity |].
    intros [|i] Ne; [reflexivity |]. cbn [nth_error]. apply O. congruence.
Qed.

Lemma wrap32_range : forall z, (0 <= wrap I32 z < 2 ^ 32)%Z.
Proof. intros z. unfold wrap, modulus, width. apply Z.mod_pos_bound. lia. Qed.

(** ** The invariant and the soundness of the class *)

Section Ctl.
Variables (M : wmodule) (Ws : list nat) (kd : nat) (s0 : state).

Definition kinv (s : state) : Prop :=
  s_globals s = s_globals s0 /\ mem_pages (s_mem s) = mem_pages (s_mem s0) /\
  map typeof (s_locals s) = map typeof (s_locals s0) /\
  (forall k, ~ In k Ws -> k <> kd -> nth_error (s_locals s) k = nth_error (s_locals s0) k) /\
  exists z, nth_error (s_locals s) kd = Some (V32 z) /\ (0 <= z < 2 ^ 32)%Z.

Definition ktop (p : bool) (st : list val) : Prop :=
  p = true -> exists z st', st = V32 z :: st' /\ (0 <= z < 2 ^ 32)%Z.

Definition kres (d : nat) (o : outcome) : Prop :=
  match o with
  | ONormal s _ => kinv s
  | OBranch n s _ => (n < d)%nat /\ kinv s
  | OReturn _ _ => False
  | OTrap | OOutOfFuel => True
  end.

Definition kres_i (d : nat) (x : instr) (o : outcome) : Prop :=
  match o with
  | ONormal s st => kinv s /\ ktop (bin32 x) st
  | OBranch n s _ => (n < d)%nat /\ kinv s
  | OReturn _ _ => False
  | OTrap | OOutOfFuel => True
  end.

Definition krun (run : list instr -> state -> list val -> outcome) : Prop :=
  forall d p l s st, kcs Ws kd d p l -> kinv s -> ktop p st -> kres d (run l s st).

Ltac kred := cbv beta iota zeta delta [kres kres_i block_out bt_arity bin32].
Ltac kred_in H := cbv beta iota zeta delta [kres kres_i block_out bt_arity bin32] in H.

Lemma ktop_false : forall st, ktop false st.
Proof. intros st E. discriminate. Qed.

Lemma kinv_frame : forall s s', kinv s -> s_globals s' = s_globals s ->
  mem_pages (s_mem s') = mem_pages (s_mem s) -> s_locals s' = s_locals s -> kinv s'.
Proof.
  intros s s' (G & P & T & O & D) Eg Ep El. unfold kinv.
  rewrite Eg, Ep, El. auto.
Qed.

Lemma kinv_set : forall s k v l, kinv s -> set_val (s_locals s) k v = Some l ->
  In k Ws -> k <> kd -> kinv (with_locals s l).
Proof.
  intros s k v l (G & P & T & O & z & Ez & Rz) E Hk Nk.
  destruct (set_val_some _ _ _ _ E) as (_ & _ & Tl & Ol).
  unfold kinv, with_locals. cbn [s_globals s_mem s_locals].
  split; [exact G |]. split; [exact P |]. split; [rewrite Tl; exact T |].
  split.
  - intros i Hi Ni. rewrite Ol by (intro; subst; first [contradiction | congruence]).
    apply O; assumption.
  - exists z. rewrite Ol by (intro; subst; first [contradiction | congruence]). auto.
Qed.

Lemma kinv_setd : forall s z l, kinv s -> set_val (s_locals s) kd (V32 z) = Some l ->
  (0 <= z < 2 ^ 32)%Z -> kinv (with_locals s l).
Proof.
  intros s z l (G & P & T & O & z0 & Ez & Rz) E Rn.
  destruct (set_val_some _ _ _ _ E) as (_ & Nl & Tl & Ol).
  unfold kinv, with_locals. cbn [s_globals s_mem s_locals].
  split; [exact G |]. split; [exact P |]. split; [rewrite Tl; exact T |].
  split; [intros i Hi Ni; rewrite Ol by exact Ni; apply O; assumption |].
  exists z. auto.
Qed.

Lemma kres_i_of : forall d x o, bin32 x = false -> kres d o -> kres_i d x o.
Proof.
  intros d x o B H. destruct o as [s st|n s st|s st| |]; unfold kres_i; unfold kres in H; auto.
  split; [exact H |]. rewrite B. apply ktop_false.
Qed.

Lemma kres_block : forall d st o, kres (S d) o -> kres d (block_out 0 st o).
Proof.
  intros d st o H. destruct o as [s st'|[|n] s st'|s st'| |]; unfold block_out; cbv beta iota.
  - destruct (Nat.eqb (List.length st') 0); [exact H | exact Logic.I].
  - exact (proj2 H).
  - destruct H as [Hn H]. split; [lia | exact H].
  - exact H.
  - exact Logic.I.
  - exact Logic.I.
Qed.

Lemma kc_basic_step : forall run d i s st, kc_basic i -> kinv s ->
  kres_i d i (step M run i s st).
Proof.
  intros run d i s st B Hk.
  destruct i; cbn [kc_basic] in B; try contradiction;
    cbn [step exec_basic]; unfold exec_load, exec_store;
    repeat (cbv beta iota zeta; match goal with |- context [match ?x with _ => _ end] => destruct x end);
    kred;
    try exact Logic.I;
    try (split; [exact Hk | apply ktop_false]);
    try (split; [eapply kinv_frame; [exact Hk | reflexivity | reflexivity | reflexivity] | apply ktop_false]).
  all: try (split; [exact Hk |]; destruct t; cbn [mkval];
    [intros _; eexists _, _; split; [reflexivity | apply wrap32_range] | apply ktop_false]).
Qed.

Lemma kc_sound : forall run, krun run ->
  (forall d p x, kci Ws kd d p x -> forall s st, kinv s -> ktop p st ->
     kres_i d x (step M run x s st)) /\
  (forall d p l, kcs Ws kd d p l -> forall s st, kinv s -> ktop p st ->
     kres d (seq (step M run) l s st)).
Proof.
  intros run Run.
  apply (kc_mutind Ws kd
    (fun d p x _ => forall s st, kinv s -> ktop p st -> kres_i d x (step M run x s st))
    (fun d p l _ => forall s st, kinv s -> ktop p st -> kres d (seq (step M run) l s st))).
  - intros d p i B s st Hk T. exact (kc_basic_step run d i s st B Hk).
  - intros d p k Hk Nk s st Hs T. cbn [step exec_basic].
    destruct st as [|v st']; kred; [exact Logic.I |].
    destruct (set_val (s_locals s) k v) as [l|] eqn:E; kred; [| exact Logic.I].
    split; [exact (kinv_set s k v l Hs E Hk Nk) | apply ktop_false].
  - intros d s st Hs T. destruct (T eq_refl) as (z & st' & -> & Rz).
    cbn [step exec_basic].
    destruct (set_val (s_locals s) kd (V32 z)) as [l|] eqn:E; kred; [| exact Logic.I].
    split; [exact (kinv_setd s z l Hs E Rz) | apply ktop_false].
  - intros d p n Hn s st Hs T. cbn [step exec_basic]. kred. split; [exact Hn | exact Hs].
  - intros d p n Hn s st Hs T. cbn [step exec_basic].
    destruct st as [|[c|c] st']; kred; try exact Logic.I.
    destruct (wrap I32 c =? 0)%Z; kred; [split; [exact Hs | apply ktop_false] | split; [exact Hn | exact Hs]].
  - intros d p body Hb IH s st Hs T. cbn [step].
    apply kres_i_of; [reflexivity |]. apply kres_block.
    exact (IH s [] Hs (ktop_false [])).
  - intros d p body Hb IH s st Hs T. cbn [step].
    pose proof (IH s [] Hs (ktop_false [])) as R. revert R.
    destruct (seq (step M run) body s []) as [s1 st1|[|n] s1 st1|s1 st1| |]; intros R; cbv beta iota.
    + apply kres_i_of; [reflexivity |]. exact (kres_block d st _ R).
    + apply kres_i_of; [reflexivity |].
      apply (Run d false [ILoop None body] s1 st); [| exact (proj2 R) | apply ktop_false].
      apply kcs_cons; [apply kci_loop; exact Hb | apply kcs_nil].
    + apply kres_i_of; [reflexivity |]. exact (kres_block d st _ R).
    + destruct R.
    + exact Logic.I.
    + exact Logic.I.
  - intros d p a b Ha IHa Hb IHb s st Hs T. cbn [step].
    destruct st as [|[c|c] st']; cbv beta iota; try exact Logic.I.
    apply kres_i_of; [reflexivity |].
    destruct (wrap I32 c =? 0)%Z; cbv beta iota; apply kres_block;
      [apply IHb | apply IHa]; first [exact Hs | apply ktop_false].
  - intros d p s st Hs T. exact Hs.
  - intros d p x r Hx IHx Hr IHr s st Hs T. cbn [seq].
    pose proof (IHx s st Hs T) as R. revert R.
    destruct (step M run x s st) as [s1 st1|n s1 st1|s1 st1| |]; intros R; kred_in R.
    + destruct R as [I1 T1]. exact (IHr s1 st1 I1 T1).
    + exact R.
    + exact R.
    + exact Logic.I.
    + exact Logic.I.
Qed.

Lemma kc_exec : forall F, krun (exec F M).
Proof.
  induction F as [|F IH]; intros d p l s st H Hs T; cbn [exec]; [exact Logic.I |].
  exact (proj2 (kc_sound (exec F M) IH) d p l H s st Hs T).
Qed.

(** An arity-0 [if] whose two branches are in the class, at depth 1. *)
Lemma kc_if_wp : forall F a b rest s z st P, kinv s ->
  kcs Ws kd 1 false a -> kcs Ws kd 1 false b ->
  (forall s', kinv s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (IIf None a b :: rest) s (V32 z :: st) P.
Proof.
  intros F a b rest s z st P Hs Ha Hb Done. apply wp_cons. cbn [step bt_arity].
  pose proof (proj2 (kc_sound (exec F M) (kc_exec F))) as K.
  assert (E : forall c, kcs Ws kd 1 false c ->
    match block_out 0 st (seq (step M (exec F M)) c s []) with
    | ONormal s1 st1 => wp M (exec F M) rest s1 st1 P
    | OTrap | OOutOfFuel => True
    | _ => False
    end).
  { intros c Hc. pose proof (K 1%nat false c Hc s [] Hs (ktop_false [])) as R. revert R.
    destruct (seq (step M (exec F M)) c s []) as [s1 st1|[|n] s1 st1|s1 st1| |];
      intros R; unfold block_out; cbv beta iota.
    - destruct (Nat.eqb (List.length st1) 0) eqn:L; [| exact Logic.I].
      apply Nat.eqb_eq in L. destruct st1; [| discriminate]. exact (Done s1 R).
    - exact (Done s1 (proj2 R)).
    - destruct R as [Hn _]. lia.
    - destruct R.
    - exact Logic.I.
    - exact Logic.I. }
  destruct (wrap I32 z =? 0)%Z; [exact (E b Hb) | exact (E a Ha)].
Qed.

End Ctl.

(** ** The keep epilogue's code is in the class *)

Ltac kc_in := cbn [In]; repeat first [left; reflexivity | right].
Ltac kc_ne := match goal with Nd : NoDup _ |- ?x <> ?y =>
  let E := fresh "E" in intro E; rewrite E in Nd; clear -Nd;
  repeat match goal with H : NoDup (_ :: _) |- _ => apply NoDup_cons_iff in H; destruct H end;
  cbn [In] in *; tauto end.

Ltac kc_auto :=
  match goal with
  | |- kcs _ _ _ _ [] => apply kcs_nil
  | |- kcs _ _ _ _ (_ ++ _) => apply kcs_app; kc_auto
  | |- kcs _ _ _ _ (flat_map _ _) => apply kcs_flat_map; intros ? _; kc_auto
  | |- kcs _ _ _ _ (keep_str _ _ _ _ _ _) => unfold keep_str; kc_auto
  | |- kcs _ _ _ _ (ILocalSet _ :: _) =>
      apply kcs_cons; [first [apply kci_setd | apply kci_set; [kc_in | kc_ne]] | kc_auto]
  | |- kcs _ _ _ _ (IBlock None _ :: _) => apply kcs_cons; [apply kci_block; kc_auto | kc_auto]
  | |- kcs _ _ _ _ (ILoop None _ :: _) => apply kcs_cons; [apply kci_loop; kc_auto | kc_auto]
  | |- kcs _ _ _ _ (IIf None _ _ :: _) => apply kcs_cons; [apply kci_if; kc_auto | kc_auto]
  | |- kcs _ _ _ _ (IBr _ :: _) => apply kcs_cons; [apply kci_br; lia | kc_auto]
  | |- kcs _ _ _ _ (IBrIf _ :: _) => apply kcs_cons; [apply kci_brif; lia | kc_auto]
  | |- kcs _ _ _ _ (_ :: _) => apply kcs_cons; [apply kci_basic; exact I | kc_auto]
  end.

Lemma keep_tabs_kc : forall kp ke ks kl kd kf kq tgs sts j,
  NoDup [kp; ke; ks; kl; kd; kf; kq] ->
  kcs [kp; ke; ks; kl; kq; kf] kd 1 false (keep_tabs kp ke ks kl kd kf kq j tgs sts).
Proof.
  intros kp ke ks kl kd kf kq tgs. induction tgs as [|t tgs IH]; intros sts j Nd;
    destruct sts as [|tys sts]; cbn [keep_tabs]; try apply kcs_nil.
  apply kcs_app; [destruct t; cbv beta iota; kc_auto |].
  apply kcs_app; [unfold move_tab; cbv beta zeta; kc_auto |].
  apply kcs_app; [| apply IH; exact Nd].
  unfold keep_tab. cbv beta zeta.
  destruct (str_offs tys) as [|o os]; cbv beta iota; [apply kcs_nil | kc_auto].
Qed.

(** The whole keep epilogue as cstep emits it: control only. *)
Theorem keep_control_wp : forall M F kp ke ks kl kd kf kq kh tgs sts s hp top tail h,
  NoDup [kp; ke; ks; kl; kd; kf; kq; kh] ->
  s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N top) :: tail ->
  arena (s_globals s) (s_mem s) hp -> (top < 2 ^ 32)%N ->
  lv s kh (V32 (Z.of_N h)) ->
  wp M (exec F M)
    [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
     IGlobalGet 1; ILocalGet 0; IRel I32 RGtU;
     IIf None [IConst I32 1; ILocalSet kf] [];
     ILocalGet kf; IEqz I32;
     IIf None (keep_tabs kp ke ks kl kd kf kq 0 tgs sts) []] s []
    (fun s' st' => st' = [] /\ arena (s_globals s') (s_mem s') hp /\
       s_globals s' = V32 (Z.of_N hp) :: V32 (Z.of_N top) :: tail /\
       lv s' kh (V32 (Z.of_N h)) /\
       exists flag d, lv s' kf (V32 flag) /\ lv s' kd (V32 (Z.of_N d))).
Proof.
  intros M F kp ke ks kl kd kf kq kh tgs sts s hp top tail h Nd Eg A Top Kh.
  assert (Nd7 : NoDup [kp; ke; ks; kl; kd; kf; kq]).
  { clear -Nd. repeat match goal with H : NoDup (_ :: _) |- _ => apply NoDup_cons_iff in H; destruct H end.
    repeat constructor; cbn [In] in *; tauto. }
  assert (Nh : ~ In kh [kp; ke; ks; kl; kq; kf]).
  { assert (kp <> kh) by kc_ne. assert (ke <> kh) by kc_ne. assert (ks <> kh) by kc_ne.
    assert (kl <> kh) by kc_ne. assert (kq <> kh) by kc_ne. assert (kf <> kh) by kc_ne.
    cbn [In]. intuition. }
  assert (Nhd : kh <> kd) by kc_ne.
  assert (Nfd : kf <> kd) by kc_ne.
  assert (Rt : (0 <= Z.of_N top < 2 ^ 32)%Z) by lia.
  pose proof A as (g' & Eg' & Sz & H8 & H32 & Pg).
  apply wp_cons. cbn [step exec_basic]. rewrite Eg. cbn [nth_error].
  apply wp_cons. cbn [step exec_basic].
  destruct (set_val (s_locals s) kd (V32 (Z.of_N top))) as [l1|] eqn:E1; cbv beta iota; [| exact I].
  destruct (set_val_some _ _ _ _ E1) as (_ & N1 & T1 & O1).
  assert (I1 : kinv [kp; ke; ks; kl; kq; kf] kd (with_locals s l1) (with_locals s l1)).
  { unfold kinv. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [intros; reflexivity |]. exists (Z.of_N top). split; [exact N1 | exact Rt]. }
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  apply wp_cons. cbn [step exec_basic].
  destruct (set_val (s_locals (with_locals s l1)) kf (V32 0)) as [l2|] eqn:E2; cbv beta iota; [| exact I].
  destruct (set_val_some _ _ _ _ E2) as ((wf & Wf & Tf) & N2 & T2 & O2).
  pose proof (kinv_set [kp; ke; ks; kl; kq; kf] kd (with_locals s l1) (with_locals s l1) kf (V32 0) l2
    I1 E2 ltac:(kc_in) Nfd) as I2.
  assert (G2 : s_globals (with_locals (with_locals s l1) l2) = s_globals s) by reflexivity.
  assert (Wf' : nth_error l1 kf = Some wf) by exact Wf.
  apply wp_cons. cbn [step exec_basic]. rewrite G2, Eg. cbn [nth_error].
  apply wp_cons. cbn [step exec_basic].
  destruct (nth_error (s_locals (with_locals (with_locals s l1) l2)) 0) as [v0|]; cbv beta iota; [| exact I].
  apply wp_cons. cbn [step exec_basic]. destruct v0 as [z0|z0]; cbn [as_t]; cbv beta iota; [| exact I].
  cbn [bool_val].
  assert (Final : forall s', kinv [kp; ke; ks; kl; kq; kf] kd (with_locals s l1) s' ->
    wp M (exec F M) [] s' [] (fun s' st' => st' = [] /\ arena (s_globals s') (s_mem s') hp /\
       s_globals s' = V32 (Z.of_N hp) :: V32 (Z.of_N top) :: tail /\
       lv s' kh (V32 (Z.of_N h)) /\
       exists flag d, lv s' kf (V32 flag) /\ lv s' kd (V32 (Z.of_N d)))).
  { intros s' (G & P & T & O & z & Ez & Rz). apply wp_nil.
    cbn [with_locals s_globals s_mem s_locals] in G, P, T, O.
    split; [reflexivity |].
    split.
    - rewrite G. exists g'. split; [exact Eg' |]. unfold mem_size in *. rewrite P.
      repeat split; assumption.
    - split; [rewrite G; exact Eg |]. split.
      + unfold lv. rewrite (O kh Nh Nhd). rewrite O1 by exact Nhd. exact Kh.
      + assert (Hf : exists flag, nth_error (s_locals s') kf = Some (V32 flag)).
        { assert (Ef : nth_error (map typeof (s_locals s')) kf = Some I32).
          { rewrite T, nth_error_map, Wf'. cbn [option_map]. rewrite Tf. reflexivity. }
          rewrite nth_error_map in Ef.
          destruct (nth_error (s_locals s') kf) as [[fz|fz]|]; cbn in Ef; try discriminate.
          exists fz. reflexivity. }
        destruct Hf as [flag Hf]. exists flag, (Z.to_N z). split; [exact Hf |].
        unfold lv. rewrite Z2N.id by lia. exact Ez. }
  apply (kc_if_wp M [kp; ke; ks; kl; kq; kf] kd (with_locals s l1) F [IConst I32 1; ILocalSet kf] []);
    [exact I2 | | apply kcs_nil |].
  { apply kcs_cons; [apply kci_basic; exact I |]. apply kcs_cons; [| apply kcs_nil].
    apply kci_set; [kc_in | exact Nfd]. }
  intros s3 I3.
  apply wp_cons. cbn [step exec_basic].
  destruct (nth_error (s_locals s3) kf) as [vf|]; cbv beta iota; [| exact I].
  apply wp_cons. cbn [step exec_basic]. destruct vf as [fz|fz]; cbn [as_t]; cbv beta iota; [| exact I].
  cbn [bool_val].
  apply (kc_if_wp M [kp; ke; ks; kl; kq; kf] kd (with_locals s l1) F); [exact I3 | | apply kcs_nil | exact Final].
  apply keep_tabs_kc. exact Nd7.
Qed.

(** The keep scratch locals are cstep's last fresh locals, after kf and
    the rows epilogue's header local kh: all distinct. *)
Lemma rows_epi_kh : forall kr ts outs c epi kh c',
  rows_epi kr ts outs c = Some (epi, kh, c') ->
  kh = List.length (c_locals c) /\ List.length (c_locals c') = (List.length (c_locals c) + 7)%nat.
Proof.
  intros kr ts outs c epi kh c' H. unfold rows_epi in H.
  destruct (_ && _); [| discriminate].
  cbv beta iota zeta delta [fresh_vt] in H.
  injection H as <- <- <-. cbn [c_locals]. rewrite !length_app. cbn [List.length]. split; [reflexivity | lia].
Qed.

Lemma fresh_vt_index : forall t c k c', fresh_vt t c = (k, c') ->
  k = List.length (c_locals c) /\ List.length (c_locals c') = S (List.length (c_locals c)).
Proof.
  intros t c k c' H. unfold fresh_vt in H. injection H as <- <-. cbn [c_locals].
  rewrite length_app. cbn [List.length]. split; [reflexivity | lia].
Qed.

Lemma keep_locals_nodup : forall c3 kf c4 kr ts outs epi kh c5 kp c6 ke c7 ks c8 kl c9 kd c10 kq c11,
  fresh_vt I32 c3 = (kf, c4) -> rows_epi kr ts outs c4 = Some (epi, kh, c5) ->
  fresh_vt I32 c5 = (kp, c6) -> fresh_vt I32 c6 = (ke, c7) -> fresh_vt I32 c7 = (ks, c8) ->
  fresh_vt I32 c8 = (kl, c9) -> fresh_vt I32 c9 = (kd, c10) -> fresh_vt I32 c10 = (kq, c11) ->
  NoDup [kp; ke; ks; kl; kd; kf; kq; kh].
Proof.
  intros c3 kf c4 kr ts outs epi kh c5 kp c6 ke c7 ks c8 kl c9 kd c10 kq c11 E4 E5 E6 E7 E8 E9 E10 E11.
  destruct (fresh_vt_index _ _ _ _ E4) as [-> L4].
  destruct (rows_epi_kh _ _ _ _ _ _ _ E5) as [-> L5].
  destruct (fresh_vt_index _ _ _ _ E6) as [-> L6].
  destruct (fresh_vt_index _ _ _ _ E7) as [-> L7].
  destruct (fresh_vt_index _ _ _ _ E8) as [-> L8].
  destruct (fresh_vt_index _ _ _ _ E9) as [-> L9].
  destruct (fresh_vt_index _ _ _ _ E10) as [-> L10].
  destruct (fresh_vt_index _ _ _ _ E11) as [-> L11].
  repeat constructor; cbn [In]; lia.
Qed.

Timeout 300 Print Assumptions kc_sound.
Timeout 300 Print Assumptions keep_tabs_kc.
Timeout 300 Print Assumptions keep_control_wp.
Timeout 300 Print Assumptions keep_locals_nodup.
