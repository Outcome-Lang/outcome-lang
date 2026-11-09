(** * The compiler's simulation, with memory

    [GirWasmFrag] proved [cexp] sound on a scalar fragment, where values
    read no memory. Here the invariant is the general one, so that every
    construct (allocation, constants, primitives, loops) can be stated
    against it:

    - [minv]: the module starts with [alloc], the library and the
      instances compiled so far ([mod_ok]); the locals have the final
      types; the arena's top is [hp] ([arena]); the static data is in the
      memory below [hp] ([data_ok]); the globals and locals of the GIR
      environment are laid out in Wasm locals ([menv], [rflat] below
      [hp]), all below the compiler's local counter ([mbound]).
    - [mpost]: running the code of [e] ends with the locals at their final
      types, the locals below the counter kept, every global but the top
      kept, the arena at a top [hp' >= hp], every byte below [hp] kept
      ([grown]), and [geval]'s value of [e] laid out at its type below
      [hp'] on top of the stack.
    - [sim]: the statement for one compiled expression: the compiler's
      state only grows ([ext]), and from any state satisfying [minv] the
      code satisfies [mpost] (as a weakest precondition, [wp]).

    [sim_ok] proves [sim] for every construct proved so far ([ok]). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem.
Import ListNotations.

Local Open Scope Z_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

(** ** Compilation states grow *)

Definition ext (c c' : cst) : Prop :=
  (exists a, c_locals c' = c_locals c ++ a) /\ (exists b, c_data c' = c_data c ++ b) /\
  (exists d, c_insts c' = c_insts c ++ d).

Lemma ext_refl : forall c, ext c c.
Proof. intros c. split; [| split]; exists []; rewrite app_nil_r; reflexivity. Qed.

Lemma ext_trans : forall a b c, ext a b -> ext b c -> ext a c.
Proof.
  intros a b c [[x1 E1] [[y1 F1] [z1 G1]]] [[x2 E2] [[y2 F2] [z2 G2]]].
  split; [| split]; [exists (x1 ++ x2) | exists (y1 ++ y2) | exists (z1 ++ z2)].
  - rewrite E2, E1, <- app_assoc. reflexivity.
  - rewrite F2, F1, <- app_assoc. reflexivity.
  - rewrite G2, G1, <- app_assoc. reflexivity.
Qed.

Lemma ext_fresh : forall c x, ext c (mk_cst (c_locals c ++ x) (c_data c) (c_insts c)).
Proof.
  intros c x. split; [exists x; reflexivity |].
  split; exists []; cbn; rewrite app_nil_r; reflexivity.
Qed.

Lemma ext_length : forall c c', ext c c' -> (length (c_locals c) <= length (c_locals c'))%nat.
Proof. intros c c' [[x E] _]. rewrite E, length_app. lia. Qed.

(** ** Slices of the locals *)

Lemma lslice_nth : forall ls k n i,
  nth_error (lslice ls k n) i = if (i <? n)%nat then nth_error ls (k + i) else None.
Proof.
  intros. unfold lslice. rewrite nth_error_firstn. destruct (i <? n)%nat; [| reflexivity].
  rewrite nth_error_skipn; f_equal; lia.
Qed.

Lemma lslice_length : forall ls k n, length (lslice ls k n) = Nat.min n (length ls - k).
Proof. intros. unfold lslice. rewrite length_firstn, length_skipn. reflexivity. Qed.

Lemma lslice_ext : forall ls ls' k n,
  (forall i, (i < n)%nat -> nth_error ls (k + i) = nth_error ls' (k + i)) -> lslice ls k n = lslice ls' k n.
Proof.
  intros ls ls' k n H. apply nth_error_ext. intros i. rewrite !lslice_nth.
  destruct (Nat.ltb_spec i n); [apply H; assumption | reflexivity].
Qed.

Lemma lslice_frame : forall n ls ls' k m, frame n ls ls' -> (k + m <= n)%nat -> lslice ls' k m = lslice ls k m.
Proof. intros n ls ls' k m F H. apply lslice_ext. intros i Hi. rewrite F by lia. reflexivity. Qed.

Lemma lslice_snoc : forall ls k n w, nth_error ls (k + n) = Some w -> lslice ls k (S n) = lslice ls k n ++ [w].
Proof.
  intros ls k n w E. assert (Hl : (k + n < length ls)%nat) by (apply nth_error_Some; congruence).
  apply nth_error_ext. intros i. rewrite lslice_nth.
  destruct (Nat.lt_ge_cases i n) as [L | L].
  - rewrite nth_error_app1 by (rewrite lslice_length; lia). rewrite lslice_nth.
    replace (i <? S n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
    replace (i <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
  - rewrite nth_error_app2 by (rewrite lslice_length; lia). rewrite lslice_length.
    replace (Nat.min n (length ls - k)) with n by lia.
    destruct (Nat.eq_dec i n) as [-> | D].
    + replace (n <? S n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). rewrite Nat.sub_diag. exact E.
    + replace (i <? S n)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
      destruct (i - n)%nat as [|j] eqn:Ej; [lia |]. destruct j; reflexivity.
Qed.

Lemma wp_get_slice : forall M run n k rest s st P,
  length (lslice (s_locals s) k n) = n ->
  wp M run rest s (rev (lslice (s_locals s) k n) ++ st) P ->
  wp M run (get_vars k n ++ rest) s st P.
Proof.
  intros M run n k rest s st P L H. destruct n as [|n].
  - exact H.
  - apply wp_get_vars; [rewrite lslice_length in L; lia | exact H].
Qed.

Lemma set_vars_S : forall k n, set_vars k (S n) = ILocalSet (k + n) :: set_vars k n.
Proof. intros. unfold set_vars. rewrite List.seq_S, rev_app_distr. reflexivity. Qed.

(** Popping [ws] into locals [k ..]: only those locals change. *)
Lemma wp_set_vars : forall M run ws k s st (P : state -> list val -> Prop),
  (k + length ws <= length (s_locals s))%nat ->
  map typeof (lslice (s_locals s) k (length ws)) = map typeof ws ->
  (forall ls', map typeof ls' = map typeof (s_locals s) ->
     (forall i, (i < k \/ k + length ws <= i)%nat -> nth_error ls' i = nth_error (s_locals s) i) ->
     lslice ls' k (length ws) = ws -> P (with_locals s ls') st) ->
  wp M run (set_vars k (length ws)) s (rev ws ++ st) P.
Proof.
  intros M run ws. induction ws as [|w ws IH] using rev_ind; intros k s st P Hk Ht HP.
  - destruct s as [ls g m]. unfold wp. cbn. apply (HP ls); auto.
  - rewrite length_app in *. cbn [length] in *. rewrite Nat.add_1_r in *.
    rewrite set_vars_S, rev_app_distr. cbn [rev app].
    destruct (nth_error (s_locals s) (k + length ws)) as [w0|] eqn:E;
      [| apply nth_error_None in E; lia].
    rewrite (lslice_snoc _ _ _ _ E), !map_app in Ht. cbn [map] in Ht.
    apply app_inj_tail in Ht as [Ht1 Ht2].
    apply wp_lset with (w := w0); [exact E | exact Ht2 |].
    assert (Hl : (k + length ws < length (s_locals s))%nat) by lia.
    apply IH.
    + cbn [s_locals with_locals]. rewrite lset1_length by exact Hl. lia.
    + cbn [s_locals with_locals]. rewrite <- Ht1. f_equal. apply lslice_ext. intros i Hi.
      apply nth_error_lset1_other; [exact Hl | lia].
    + intros ls' T O Sl. cbn [s_locals with_locals] in T, O.
      change (with_locals (with_locals s (lset (s_locals s) (k + length ws) [w])) ls') with (with_locals s ls').
      apply HP.
      * rewrite T. apply (typeof_lset _ _ _ w0 E Ht2).
      * intros i Hi. rewrite O by lia. apply nth_error_lset1_other; [exact Hl | lia].
      * rewrite (lslice_snoc _ _ _ w), Sl; [reflexivity |].
        rewrite O by lia. apply nth_error_lset1_same, Hl.
Qed.

(** ** Flat values *)

Lemma rflat_shape : forall m lim t ws v, rflat m lim t ws v -> map typeof ws = flat t.
Proof.
  intros m lim t ws v H. destruct t; cbn [rflat] in H;
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    try contradiction; reflexivity.
Qed.

Lemma rflat_length : forall m lim t ws v, rflat m lim t ws v -> length ws = nflat t.
Proof. intros. unfold nflat. rewrite <- (rflat_shape m lim t ws v H), length_map. reflexivity. Qed.

Lemma rflat_bot : forall m lim ws v, rflat m lim YBot ws v -> False.
Proof. intros m lim ws v H. destruct ws; destruct v; exact H. Qed.

Lemma mono_refl : forall m lim, mono m m lim lim.
Proof. intros. split; [intros x _; reflexivity | lia]. Qed.

Lemma mono_trans : forall m1 m2 m3 l1 l2 l3, mono m1 m2 l1 l2 -> mono m2 m3 l2 l3 -> mono m1 m3 l1 l3.
Proof.
  intros m1 m2 m3 l1 l2 l3 [S1 L1] [S2 L2].
  split; [intros x Hx; rewrite S2 by lia; apply S1, Hx | lia].
Qed.

(** A value laid out at a type is laid out at any join above it. *)
Lemma rflat_join : forall a b c m lim ws v, join a b = Some c -> rflat m lim a ws v -> rflat m lim c ws v.
Proof.
  intros a b c m lim ws v Hj H.
  assert (Rj : forall x y z a0 v0, join x y = Some z -> rmem m lim x a0 v0 -> rmem m lim z a0 v0)
    by (intros; eapply join_rmem; eauto).
  destruct a as [| | | | |xs|a1 a2|x|x|x|x|xs]; [exact (False_ind _ (rflat_bot _ _ _ _ H)) | ..];
    destruct b as [| | | | |ys|b1 b2|y|y|y|y|ys]; cbn [join] in Hj; try discriminate;
    try (injection Hj as <-; exact H).
  - (* YT *)
    destruct (join_list join xs ys) as [zs|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    cbn [rflat] in *.
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end.
    destruct H as [Hp Hf]. split; [exact Hp |].
    eapply join_list_flds; [| exact E | exact Hf].
    apply Forall_forall. intros x0 _ y0 z0 a0 v0 Hj' Hv'. eapply join_rmem; eauto.
  - (* YSum *)
    destruct (join a1 b1) as [z1|] eqn:E1; [| discriminate]. destruct (join a2 b2) as [z2|] eqn:E2; [| discriminate].
    injection Hj as <-. cbn [rflat] in *.
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    destruct H as [Hp Hs]; (split; [exact Hp |]);
    (eapply sumb_mono; [apply mono_refl | intros; eapply Rj; eauto | intros; eapply Rj; eauto | exact Hs]).
  - (* YL *)
    destruct (join x y) as [zz|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-. cbn [rflat] in *.
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end.
    destruct H as [Hp Hs]. split; [exact Hp |].
    eapply cells_mono; [apply mono_refl | intros; eapply Rj; eauto | exact Hs].
  - (* YA *)
    destruct (join x y) as [zz|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-. cbn [rflat] in *.
    assert (Hgen : forall p c l, arr (rmem m lim x) (msize x) lim p c l -> arr (rmem m lim zz) (msize zz) lim p c l).
    { intros p c l [Hc [Hi He]].
      assert (Hsz : l = [] \/ msize zz = msize x).
      { destruct l as [|v0 l]; [left; reflexivity | right]. destruct He as [H0 _].
        apply (proj1 (proj2 (join_rmem x y zz m lim _ v0 E H0))). }
      destruct Hsz as [-> | Hsz].
      - split; [exact Hc |]. cbn. split; [unfold inb in *; cbn in *; lia | exact I].
      - rewrite Hsz. split; [exact Hc |]. split; [exact Hi |]. eapply elems_mono; [| exact He].
        intros a' v' H'. eapply Rj; eauto. }
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    destruct H as [Hp [Hc Hs]]; (split; [exact Hp | split; [exact Hc | apply Hgen, Hs]]).
  - (* YV *)
    destruct (join x y) as [zz|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-. cbn [rflat] in *.
    assert (Hgen : forall p c l, arr (rmem m lim x) (msize x) lim p c l -> arr (rmem m lim zz) (msize zz) lim p c l).
    { intros p c l [Hc [Hi He]].
      assert (Hsz : l = [] \/ msize zz = msize x).
      { destruct l as [|v0 l]; [left; reflexivity | right]. destruct He as [H0 _].
        apply (proj1 (proj2 (join_rmem x y zz m lim _ v0 E H0))). }
      destruct Hsz as [-> | Hsz].
      - split; [exact Hc |]. cbn. split; [unfold inb in *; cbn in *; lia | exact I].
      - rewrite Hsz. split; [exact Hc |]. split; [exact Hi |]. eapply elems_mono; [| exact He].
        intros a' v' H'. eapply Rj; eauto. }
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    destruct H as [Hp [Hc Hs]]; (split; [exact Hp | split; [exact Hc | apply Hgen, Hs]]).
  - destruct (gty_eqb x y); [injection Hj as <-; exact H | discriminate].
  - destruct (tys_eqb xs ys); [injection Hj as <-; exact H | discriminate].
Qed.

Lemma jc_comm : forall a b, jc a b = jc b a.
Proof. intros a b. destruct a, b; unfold jc; try reflexivity; apply join_comm. Qed.

(** ** The environment, laid out in locals *)

Definition gloc (m : N -> byte) (lim : N) (ls : list val) (t : gty) (k : nat) (v : gv) : Prop :=
  rflat m lim t (lslice ls k (nflat t)) v.

Definition menv (m : N -> byte) (lim : N) (ls : list val) (Es : list (gty * nat)) (vs : list gv) : Prop :=
  Forall2 (fun e v => gloc m lim ls (fst e) (snd e) v) Es vs.

Definition mbound (n : nat) (Es : list (gty * nat)) : Prop := Forall (fun e => (snd e + nflat (fst e) <= n)%nat) Es.

Lemma mbound_mono : forall n n' Es, (n <= n')%nat -> mbound n Es -> mbound n' Es.
Proof. intros n n' Es L B. eapply Forall_impl; [| exact B]. intros e He. cbn in He. lia. Qed.

Lemma mbound_app : forall n a b, mbound n a -> mbound n b -> mbound n (a ++ b).
Proof. intros. apply Forall_app. auto. Qed.

Lemma menv_after : forall m m' lim lim' ls ls' n Es vs,
  menv m lim ls Es vs -> mbound n Es -> frame n ls ls' -> mono m m' lim lim' -> menv m' lim' ls' Es vs.
Proof.
  intros m m' lim lim' ls ls' n Es vs H B F Hm. induction H as [|e v Es vs He Hr IH]; constructor.
  - inversion B as [| ? ? Be _]; subst. unfold gloc in *.
    rewrite (lslice_frame n ls ls') by assumption. eapply rflat_mono; eauto.
  - apply IH. inversion B; auto.
Qed.

Lemma menv_nth : forall m lim ls Es vs i e, menv m lim ls Es vs -> nth_error Es i = Some e ->
  exists v, nth_error vs i = Some v /\ gloc m lim ls (fst e) (snd e) v.
Proof.
  intros m lim ls Es vs i e H. revert i. induction H as [|e0 v Es vs He Hr IH]; intros [|i] E; cbn in E; try discriminate.
  - injection E as <-. exists v. auto.
  - apply IH. exact E.
Qed.

(** Fresh locals have their types. *)
Lemma fresh_types : forall ls c x sfx, map typeof ls = c_locals c ++ x ++ sfx ->
  (length (c_locals c) + length x <= length ls)%nat /\
  map typeof (lslice ls (length (c_locals c)) (length x)) = x.
Proof.
  intros ls c x sfx E. assert (Hl : length ls = (length (c_locals c) + length x + length sfx)%nat)
    by (rewrite <- (length_map typeof ls), E, !length_app; lia).
  split; [lia |].
  apply nth_error_ext. intros i. rewrite nth_error_map, lslice_nth.
  destruct (Nat.ltb_spec i (length x)).
  - assert (Ei : nth_error (map typeof ls) (length (c_locals c) + i) = nth_error x i).
    { rewrite E, nth_error_app2 by lia. replace (length (c_locals c) + i - length (c_locals c))%nat with i by lia.
      apply nth_error_app1; lia. }
    rewrite nth_error_map in Ei. exact Ei.
  - symmetry. apply nth_error_None. lia.
Qed.

Lemma fresh_at : forall ls c x cE, map typeof ls = c_locals cE ->
  ext (mk_cst (c_locals c ++ x) (c_data c) (c_insts c)) cE ->
  (length (c_locals c) + length x <= length ls)%nat /\ map typeof (lslice ls (length (c_locals c)) (length x)) = x.
Proof.
  intros ls c x cE Hm [[a Ea] _]. cbn in Ea. apply (fresh_types ls c x a). rewrite Hm, Ea, <- app_assoc. reflexivity.
Qed.

Lemma fresh_vt_at : forall ls c v cE, map typeof ls = c_locals cE ->
  ext (mk_cst (c_locals c ++ [v]) (c_data c) (c_insts c)) cE ->
  exists w, nth_error ls (length (c_locals c)) = Some w /\ typeof w = v.
Proof.
  intros ls c v cE Hm He. destruct (fresh_at ls c [v] cE Hm He) as [L T].
  cbn [length] in *. destruct (nth_error ls (length (c_locals c))) as [w|] eqn:E; [| apply nth_error_None in E; lia].
  exists w. split; [reflexivity |]. rewrite (lslice_S _ _ _ w E) in T. cbn in T. injection T as T. exact T.
Qed.

(** ** The invariants *)

(** The static data [d] is at [db], below the top. *)
Definition data_ok (db : N) (d : list byte) (m : N -> byte) (lim : N) : Prop :=
  (db + N.of_nat (length d) <= lim)%N /\ read_bytes m db (length d) = d.

Lemma data_ok_mono : forall db d m m' lim lim', mono m m' lim lim' -> data_ok db d m lim -> data_ok db d m' lim'.
Proof.
  intros db d m m' lim lim' Hm [L R]. split; [destruct Hm; lia |].
  rewrite (mono_read m m' lim lim') by (exact Hm || lia). exact R.
Qed.

(** The module's functions: [alloc], the library, the instances. *)
Definition mod_ok (L : prim_lib) (M : wmodule) (cE : cst) : Prop :=
  exists rest, wm_funcs M = alloc :: pl_funcs L ++ c_insts cE ++ rest.

Lemma mod_ok_prefix : forall L M cE, mod_ok L M cE -> lib_prefix alloc L M.
Proof. intros L M cE [r E]. exists (c_insts cE ++ r). exact E. Qed.

Lemma mod_ok_alloc : forall L M cE, mod_ok L M cE -> nth_error (wm_funcs M) 0 = Some alloc.
Proof. intros L M cE [r E]. rewrite E. reflexivity. Qed.

Lemma mod_ok_inst : forall L M c f cE, mod_ok L M cE ->
  ext (mk_cst (c_locals c) (c_data c) (c_insts c ++ [f])) cE ->
  nth_error (wm_funcs M) (inst_base L + length (c_insts c)) = Some f.
Proof.
  intros L M c f cE [r E] [_ [_ [d Ed]]]. cbn in Ed. rewrite E. unfold inst_base. cbn [nth_error Nat.add].
  rewrite nth_error_app2 by lia. replace (length (pl_funcs L) + length (c_insts c) - length (pl_funcs L))%nat
    with (length (c_insts c)) by lia.
  rewrite Ed, <- !app_assoc. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Definition minv (L : prim_lib) (db : N) (M : wmodule) (cE : cst) (Gs Rs : list (gty * nat)) (G rho : list gv)
    (n : nat) (hp : N) (s : state) : Prop :=
  mod_ok L M cE /\ map typeof (s_locals s) = c_locals cE /\ arena (s_globals s) (s_mem s) hp /\
  data_ok db (c_data cE) (mem_bytes (s_mem s)) hp /\
  menv (mem_bytes (s_mem s)) hp (s_locals s) Gs G /\ menv (mem_bytes (s_mem s)) hp (s_locals s) Rs rho /\
  mbound n Gs /\ mbound n Rs.

(** What a piece of code keeps: the locals below [n], every global but the
    top, the bytes below the old top; the arena's new top [hp']. *)
Definition grown (n : nat) (hp : N) (s : state) (hp' : N) (s' : state) : Prop :=
  frame n (s_locals s) (s_locals s') /\ tl (s_globals s') = tl (s_globals s) /\
  arena (s_globals s') (s_mem s') hp' /\ mono (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) hp hp'.

Lemma grown_trans : forall n n1 hp s hp1 s1 hp2 s2, (n <= n1)%nat ->
  grown n hp s hp1 s1 -> grown n1 hp1 s1 hp2 s2 -> grown n hp s hp2 s2.
Proof.
  intros n n1 hp s hp1 s1 hp2 s2 L [F1 [T1 [A1 M1]]] [F2 [T2 [A2 M2]]].
  split; [eapply frame_trans; [exact F1 | eapply frame_mono; [exact L | exact F2]] |].
  split; [congruence |]. split; [exact A2 | eapply mono_trans; eauto].
Qed.

Lemma grown_mono : forall n n1 hp s hp1 s1, (n <= n1)%nat -> grown n1 hp s hp1 s1 -> grown n hp s hp1 s1.
Proof. intros n n1 hp s hp1 s1 L [F R]. split; [eapply frame_mono; eauto | exact R]. Qed.

Lemma grown_refl : forall n hp s, arena (s_globals s) (s_mem s) hp -> grown n hp s hp s.
Proof. intros. split; [intros i _; reflexivity |]. split; [reflexivity |]. split; [exact H | apply mono_refl]. Qed.

Lemma grown_locals : forall n hp s ls', arena (s_globals s) (s_mem s) hp -> frame n (s_locals s) ls' ->
  grown n hp s hp (with_locals s ls').
Proof. intros. split; [exact H0 |]. split; [reflexivity |]. split; [exact H | apply mono_refl]. Qed.

(** After running [e]'s code from [s] (stack [st], top [hp]). *)
Definition mpost (G rho : list gv) (e : ge) (t : gty) (cF : list vt) (n : nat) (hp : N) (s : state) (st : list val)
    (s' : state) (st' : list val) : Prop :=
  map typeof (s_locals s') = cF /\
  exists hp', grown n hp s hp' s' /\
  exists v ws, geval G rho e = Some v /\ st' = rev ws ++ st /\ rflat (mem_bytes (s_mem s')) hp' t ws v.

(** The simulation of one compiled expression. *)
Definition sim (L : prim_lib) (db : N) (Gs Rs : list (gty * nat)) (e : ge) (c : cst) (t : gty) (code : list instr)
    (c' : cst) : Prop :=
  ext c c' /\
  forall M F G rho s st hp cE, ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
    wp M (exec F M) code s st (mpost G rho e t (c_locals cE) (length (c_locals c)) hp s st).

Lemma minv_after : forall L db M cE Gs Rs G rho n n' hp s hp1 s1,
  minv L db M cE Gs Rs G rho n hp s -> (n <= n')%nat ->
  map typeof (s_locals s1) = c_locals cE -> grown n hp s hp1 s1 ->
  minv L db M cE Gs Rs G rho n' hp1 s1.
Proof.
  intros L db M cE Gs Rs G rho n n' hp s hp1 s1 [Hmo [_ [_ [Hd [HG [HR [BG BR]]]]]]] L1 Ht [F [T [A Mo]]].
  split; [exact Hmo |]. split; [exact Ht |]. split; [exact A |]. split; [eapply data_ok_mono; eauto |].
  split; [eapply menv_after; eauto |]. split; [eapply menv_after; eauto |].
  split; eapply mbound_mono; eauto.
Qed.

Lemma minv_bind : forall L db M cE Gs Rs G rho n hp s t k v ls',
  minv L db M cE Gs Rs G rho n hp s -> (n <= k)%nat ->
  map typeof ls' = map typeof (s_locals s) -> frame k (s_locals s) ls' ->
  gloc (mem_bytes (s_mem s)) hp ls' t k v ->
  minv L db M cE Gs ((t, k) :: Rs) G (v :: rho) (k + nflat t) hp (with_locals s ls').
Proof.
  intros L db M cE Gs Rs G rho n hp s t k v ls' [Hmo [Ht [A [Hd [HG [HR [BG BR]]]]]]] Lk T F Hl.
  split; [exact Hmo |]. split; [cbn; rewrite T; exact Ht |]. split; [exact A |]. split; [exact Hd |].
  cbn [s_mem s_locals s_globals with_locals].
  split; [eapply (menv_after _ _ _ _ _ _ k); [exact HG | eapply mbound_mono; [| exact BG]; lia | exact F | apply mono_refl] |].
  split; [constructor; [exact Hl | eapply (menv_after _ _ _ _ _ _ k); [exact HR | eapply mbound_mono; [| exact BR]; lia | exact F | apply mono_refl]] |].
  split; [eapply mbound_mono; [| exact BG]; lia |].
  constructor; [cbn; lia | eapply mbound_mono; [| exact BR]; lia].
Qed.

(** ** Loads *)

Lemma ld4_range : forall m a, 0 <= ld m a 4 < 2 ^ 32.
Proof. intros. exact (ld_range m a 4). Qed.

Lemma ld8_range : forall m a, 0 <= ld m a 8 < 2 ^ 64.
Proof. intros. exact (ld_range m a 8). Qed.

Lemma wp_load32 : forall M run off rest s a st P,
  0 <= a < 2 ^ 32 -> (Z.to_N a + off + 4 <= mem_size (s_mem s))%N ->
  wp M run rest s (V32 (ld (mem_bytes (s_mem s)) (Z.to_N a + off) 4) :: st) P ->
  wp M run (ILoad I32 None off :: rest) s (V32 a :: st) P.
Proof.
  intros M run off rest s a st P Ha Hb H. apply wp_cons. cbn [step exec_basic exec_load access_width option_map].
  rewrite (wrap_small I32 a) by (rewrite modulus32; lia). unfold in_bounds.
  replace ((Z.to_N a + off + N.of_nat 4 <=? mem_size (s_mem s))%N) with true by (symmetry; apply N.leb_le; lia).
  cbn [mkval]. rewrite (wrap_small I32) by (rewrite modulus32; apply ld4_range). exact H.
Qed.

Lemma wp_load64 : forall M run off rest s a st P,
  0 <= a < 2 ^ 32 -> (Z.to_N a + off + 8 <= mem_size (s_mem s))%N ->
  wp M run rest s (V64 (ld (mem_bytes (s_mem s)) (Z.to_N a + off) 8) :: st) P ->
  wp M run (ILoad I64 None off :: rest) s (V32 a :: st) P.
Proof.
  intros M run off rest s a st P Ha Hb H. apply wp_cons. cbn [step exec_basic exec_load access_width option_map].
  rewrite (wrap_small I32 a) by (rewrite modulus32; lia). unfold in_bounds.
  replace ((Z.to_N a + off + N.of_nat 8 <=? mem_size (s_mem s))%N) with true by (symmetry; apply N.leb_le; lia).
  cbn [mkval]. rewrite (wrap_small I64) by (rewrite modulus64; apply ld8_range). exact H.
Qed.

Lemma wrap_add32 : forall x y, wrap I32 (wrap I32 x + wrap I32 y) = wrap I32 (x + y).
Proof. intros. unfold wrap. rewrite <- Z.add_mod by (unfold modulus; cbn; lia). reflexivity. Qed.

Lemma rec_addr : forall m lim t v p off a, (p < 2 ^ 32)%N -> (lim < 2 ^ 32)%N -> rmem m lim t (p + off) v ->
  a = wrap I32 (Z.of_N p + Z.of_N off) -> 0 <= a < 2 ^ 32 /\ rmem m lim t (Z.to_N a) v.
Proof.
  intros m lim t v p off a Hp H32 H ->. split; [unfold wrap, modulus; cbn [width]; apply Z.mod_pos_bound; lia |].
  destruct (N.lt_ge_cases (p + off) (2 ^ 32)) as [L | L].
  - rewrite (wrap_small I32) by (rewrite modulus32; lia). rewrite <- N2Z.inj_add, N2Z.id. exact H.
  - eapply rmem_anywhere; [exact H | lia].
Qed.

(** A value stored inline at (local [kp]) + [off], pushed as its flat
    value. *)
Lemma load_at_wp : forall M run kp off t s st p v lim (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> (p < 2 ^ 32)%N -> rmem (mem_bytes (s_mem s)) lim t (p + off) v ->
  (lim <= mem_size (s_mem s))%N -> (lim < 2 ^ 32)%N ->
  (forall ws, rflat (mem_bytes (s_mem s)) lim t ws v -> Q s (rev ws ++ st)) ->
  wp M run (load_at kp off t) s st Q.
Proof.
  intros M run kp off t s st p v lim Q Hkp Hp H Hm H32 HQ.
  assert (Ep : 0 <= Z.of_N p < 2 ^ 32) by lia.
  destruct t; destruct v; cbn [rmem] in H; try contradiction; unfold load_at; unfold inb, ldN in H.
  { apply wp_nil. apply (HQ []). exact I. }
  { apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |].
    apply wp_load32; [exact Ep | rewrite N2Z.id; lia |]. apply wp_nil. rewrite N2Z.id.
    apply (HQ [_]). exact (proj2 H). }
  { apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |].
    apply wp_load64; [exact Ep | rewrite N2Z.id; lia |]. apply wp_nil. rewrite N2Z.id.
    apply (HQ [_]). destruct H as [Hr [_ E]]. split; [exact Hr | first [exact E | symmetry; exact E]]. }
  { apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |].
    apply wp_load32; [exact Ep | rewrite N2Z.id; lia |].
    apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |].
    apply wp_load32; [exact Ep | rewrite N2Z.id; lia |]. apply wp_nil. rewrite N2Z.id, N.add_assoc.
    apply (HQ [_; _]). destruct H as [_ [Hs E]]. split; [apply ld4_range |]. split; [first [exact E | symmetry; exact E] | exact Hs]. }
  all: try (apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |];
            apply wp_load32; [exact Ep | rewrite N2Z.id; lia |];
            apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |];
            apply wp_load32; [exact Ep | rewrite N2Z.id; lia |]; apply wp_nil; rewrite N2Z.id, N.add_assoc;
            apply (HQ [_; _]); destruct H as [_ A]; split; [apply ld4_range |]; split; [apply ld4_range | exact A]; fail).
  all: try (apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |];
            apply wp_load32; [exact Ep | rewrite N2Z.id; lia |]; apply wp_nil; rewrite N2Z.id;
            apply (HQ [_]); destruct H as [_ A]; split; [apply ld4_range | exact A]; fail).
  (* records: the address, wrapped *)
  all: apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |];
       apply wp_cons; cbn [step exec_basic mkval]; apply wp_cons; cbn [step exec_basic as_t eval_bin mkval];
       apply wp_nil; rewrite ?wrap32_wrap, ?wrap_add32, ?wrap32_wrap.
  all: first [ destruct (rec_addr _ _ (YT _) (GT _) _ _ _ Hp H32 H eq_refl) as [Ha Hr]
              | destruct (rec_addr _ _ (YRaw _) (GL _) _ _ _ Hp H32 H eq_refl) as [Ha Hr] ];
       apply (HQ [_]); cbn [rflat]; split; [exact Ha | exact Hr].
Qed.

(** ** Branches join *)

Lemma arr_join : forall x y z m lim p c l, join x y = Some z ->
  arr (rmem m lim x) (msize x) lim p c l -> arr (rmem m lim z) (msize z) lim p c l.
Proof.
  intros x y z m lim p c l E [Hc [Hi He]].
  assert (Hsz : l = [] \/ msize z = msize x).
  { destruct l as [|v0 l]; [left; reflexivity | right]. destruct He as [H0 _].
    apply (proj1 (proj2 (join_rmem x y z m lim _ v0 E H0))). }
  destruct Hsz as [-> | Hsz].
  - split; [exact Hc |]. cbn. split; [unfold inb in *; cbn in *; lia | exact I].
  - rewrite Hsz. split; [exact Hc |]. split; [exact Hi |]. eapply elems_mono; [| exact He].
    intros a' v' H'. eapply join_rmem; eauto.
Qed.

Lemma typeof_lslice : forall ls ls' k n, map typeof ls = map typeof ls' ->
  map typeof (lslice ls k n) = map typeof (lslice ls' k n).
Proof.
  intros ls ls' k n E. apply nth_error_ext. intros i. rewrite !nth_error_map, !lslice_nth.
  destruct (i <? n)%nat; [| reflexivity]. rewrite <- !nth_error_map, E. reflexivity.
Qed.

(** A branch's value of type [ta] as the join [t] ([coerce]: a carried
    table read as an array). *)
Lemma coerce_ok : forall M run ta tb t k s st ws v hp (Q : state -> list val -> Prop),
  jc ta tb = Some t -> rflat (mem_bytes (s_mem s)) hp ta ws v -> arena (s_globals s) (s_mem s) hp ->
  map typeof (lslice (s_locals s) k (nflat t)) = flat t ->
  (forall ls' ws', map typeof ls' = map typeof (s_locals s) -> (forall i, i <> k -> nth_error ls' i = nth_error (s_locals s) i) ->
     rflat (mem_bytes (s_mem s)) hp t ws' v -> Q (with_locals s ls') (rev ws' ++ st)) ->
  wp M run (coerce ta t k) s (rev ws ++ st) Q.
Proof.
  intros M run ta tb t k s st ws v hp Q Hj H A Hk HQ.
  assert (Hid : forall ws', rflat (mem_bytes (s_mem s)) hp t ws' v -> wp M run [] s (rev ws' ++ st) Q).
  { intros ws' Hw. destruct s as [ls g m]. apply (HQ ls ws'); auto. }
  destruct ta as [| | | | |xs|a1 a2|x|x|x|x|xs]; [exact (False_ind _ (rflat_bot _ _ _ _ H)) | ..];
    try (apply Hid; destruct tb as [| | | | |ys|b1 b2|y|y|y|y|ys];
         try (eapply rflat_join; [exact Hj | exact H]); fail).
  - (* an array joined with a table: an array *)
    destruct tb as [| | | | |ys|b1 b2|y|y|y|y|ys];
      try (apply Hid; eapply rflat_join; [exact Hj | exact H]).
    apply Hid. cbn in Hj. destruct (join y x) as [z|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    eapply (rflat_join _ (YA y)); [| exact H]. cbn. rewrite join_comm, E. reflexivity.
  - (* a table *)
    destruct tb as [| | | | |ys|b1 b2|y|y|y|y|ys]; unfold jc in Hj; cbn [join] in Hj; try discriminate.
    + injection Hj as <-. apply Hid. exact H.
    + (* joined with an array: read its header *)
      destruct (join x y) as [z|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
      destruct ws as [|[p|p] [|]]; destruct v; cbn [rflat] in H; try contradiction.
      destruct H as [Hp [Eh [Hb [_ [_ Ha]]]]].
      destruct A as [g' [Eg [Hle [H8 [H32 Hpg]]]]]. unfold inb in Hb.
      assert (Ek : exists w0, nth_error (s_locals s) k = Some w0 /\ typeof w0 = I32).
      { assert (E0 := f_equal (fun l => nth_error l 0) Hk). cbn beta in E0.
        rewrite nth_error_map, lslice_nth in E0. cbn in E0. rewrite Nat.add_0_r in E0.
        destruct (nth_error (s_locals s) k) as [w0|]; cbn in E0; [injection E0 as E0; eauto | discriminate]. }
      destruct Ek as [w0 [E0 T0]].
      assert (Hk' : (k < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
      cbn [rev app coerce].
      apply wp_lset with (w := w0); [exact E0 | exact T0 |].
      apply wp_lget with (w := V32 p); [cbn; apply nth_error_lset1_same, Hk' |].
      apply wp_load32; [exact Hp | cbn; lia |].
      apply wp_lget with (w := V32 p); [cbn; apply nth_error_lset1_same, Hk' |].
      apply wp_load32; [exact Hp | cbn; lia |].
      unfold wp. cbn [seq].
      apply (HQ _ [V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 0) 4); V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 4) 4)]).
      * apply (typeof_lset _ _ _ w0 E0). rewrite T0. reflexivity.
      * intros i Hi. apply nth_error_lset1_other; [exact Hk' | exact Hi].
      * cbn [rflat]. split; [apply ld4_range |]. split; [apply ld4_range |]. rewrite N.add_0_r.
        unfold ldN in Ha. eapply arr_join; [exact E | exact Ha].
    + (* with a table *)
      cbn in Hj. destruct (gty_eqb x y); [injection Hj as <-; apply Hid; exact H | discriminate].
Qed.

(** A branch's value into the result's fresh locals [k ..], then pushed. *)
Lemma branch_ok : forall M run ta tb t k s ws v hp st (Q : state -> list val -> Prop),
  jc ta tb = Some t -> rflat (mem_bytes (s_mem s)) hp ta ws v -> arena (s_globals s) (s_mem s) hp ->
  (k + nflat t <= length (s_locals s))%nat -> map typeof (lslice (s_locals s) k (nflat t)) = flat t ->
  (forall ls' ws', map typeof ls' = map typeof (s_locals s) -> frame k (s_locals s) ls' ->
     rflat (mem_bytes (s_mem s)) hp t ws' v -> Q (with_locals s ls') (rev ws' ++ st)) ->
  wp M run (coerce ta t k ++ set_vars k (nflat t)) s (rev ws ++ [])
    (fun s1 st1 => st1 = [] /\ wp M run (get_vars k (nflat t)) s1 st Q).
Proof.
  intros M run ta tb t k s ws v hp st Q Hj H A Hk Ht HQ.
  apply wp_app. eapply coerce_ok; [exact Hj | exact H | exact A | exact Ht |].
  intros ls1 ws1 T1 O1 R1.
  pose proof (rflat_length _ _ _ _ _ R1) as L1.
  rewrite <- L1. apply wp_set_vars.
  - cbn. rewrite <- (length_map typeof ls1), T1, length_map. lia.
  - cbn. rewrite (typeof_lslice _ (s_locals s) _ _ T1), L1, Ht. symmetry. apply (rflat_shape _ _ _ _ _ R1).
  - intros ls2 T2 O2 S2. cbn [s_locals with_locals] in *. split; [reflexivity |].
    change (with_locals (with_locals s ls1) ls2) with (with_locals s ls2).
    rewrite <- (app_nil_r (get_vars _ _)). apply wp_get_slice; [cbn; rewrite S2; reflexivity |]. cbn [s_locals with_locals]. rewrite S2.
    apply wp_nil. apply HQ.
    + rewrite T2. exact T1.
    + intros i Hi. rewrite O2 by lia. apply O1. lia.
    + exact R1.
Qed.

(** ** Primitive calls *)

(** The code [cp] of primitive [p] on arguments of types [ats] on the
    stack. *)
Definition psim (L : prim_lib) (p : prim) (ats : list gty) (c : cst) (rt : gty) (cp : list instr) (c' : cst) : Prop :=
  ext c c' /\
  forall M F s st hp cE ws vs, lib_ok alloc L -> ext c' cE -> mod_ok L M cE ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    rflats (mem_bytes (s_mem s)) hp ats ws vs ->
    wp M (exec F M) cp s (rev ws ++ st)
      (fun s' st' => map typeof (s_locals s') = c_locals cE /\ exists hp', grown (length (c_locals c)) hp s hp' s' /\
         exists v res, prim_sem p vs = Some v /\ st' = rev res ++ st /\ rflat (mem_bytes (s_mem s')) hp' rt res v).

Lemma ext_inst : forall c f, ext c (add_inst f c).
Proof. intros c f. split; [| split]; [exists [] | exists [] | exists [f]]; cbn; rewrite ?app_nil_r; reflexivity. Qed.

(** A call of a library instance: [inst_ok]'s [call_spec]. *)
Lemma lib_call_psim : forall L p ats c rt cp c', lib_call L p ats c = Some (rt, cp, c') -> psim L p ats c rt cp c'.
Proof.
  intros L p ats c rt cp c' H. unfold lib_call in H.
  destruct (pl_inst L p ats) as [[rt0 f]|] eqn:Ei; [| discriminate]. injection H as <- <- <-.
  split; [apply ext_inst |].
  intros M F s st hp cE ws vs Hlib He Hmo Ht A Ha.
  pose proof (mod_ok_inst L M c f cE Hmo He) as Ef.
  destruct (Hlib p ats rt0 f Ei) as [_ [_ Hk]].
  destruct (Hk M _ s st hp ws vs (mod_ok_prefix _ _ _ Hmo) Ef A Ha) as [Hc _].
  specialize (Hc F). apply wp_cons. match goal with |- match ?o with _ => _ end => replace o with (step M (exec F M) (ICall (inst_base L + length (c_insts c))) s (rev ws ++ st)) by reflexivity end.
  destruct (step M (exec F M) (ICall (inst_base L + length (c_insts c))) s (rev ws ++ st)) as [s1 st1 | | | |];
    cbn [call_spec] in Hc; try exact I; try contradiction.
  destruct Hc as [v [hp' [res [Ev [Est [Hl [Hg [Ha' [Hle [Hsb Hr]]]]]]]]]]. apply wp_nil.
  split; [rewrite Hl; exact Ht |]. exists hp'.
  split; [split; [rewrite Hl; intros i _; reflexivity | split; [exact Hg | split; [exact Ha' | split; [exact Hsb | exact Hle]]]] |].
  exists v, res. auto.
Qed.

Lemma rflats_two : forall m lim t1 t2 ws vs, rflats m lim [t1; t2] ws vs ->
  exists w1 w2 v1 v2, ws = w1 ++ w2 /\ vs = [v1; v2] /\ rflat m lim t1 w1 v1 /\ rflat m lim t2 w2 v2.
Proof.
  intros m lim t1 t2 ws [|v1 [|v2 [|v3 vs]]]; cbn [rflats]; try tauto.
  intros [A [B C]]. do 4 eexists. split; [| split; [reflexivity | split; [exact A | exact B]]].
  rewrite <- (firstn_skipn (length (flat t1)) ws) at 1. f_equal.
  rewrite <- (firstn_skipn (length (flat t2)) (skipn _ ws)) at 1. rewrite C, app_nil_r. reflexivity.
Qed.

Lemma rflats_one : forall m lim t ws vs, rflats m lim [t] ws vs -> exists v, vs = [v] /\ rflat m lim t ws v.
Proof.
  intros m lim t ws [|v [|v' vs]]; cbn [rflats]; try tauto.
  intros [A B]. exists v. split; [reflexivity |].
  rewrite <- (firstn_skipn (length (flat t)) ws), B, app_nil_r. exact A.
Qed.

Lemma rflat_YI : forall m lim ws v, rflat m lim YI ws v -> exists n, ws = [V64 (wrap I64 n)] /\ v = GI n /\ in_range n = true.
Proof.
  intros m lim ws v H. destruct ws as [|[z0|z] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [R E]. subst. eauto.
Qed.

Lemma rflat_YB : forall m lim ws v, rflat m lim YB ws v -> exists b : bool, ws = [V32 (if b then 1 else 0)] /\ v = GB b.
Proof.
  intros m lim ws v H. destruct ws as [|[z|z0] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  subst. eauto.
Qed.

Ltac inline_end Ht A :=
  apply wp_nil; split; [exact Ht |]; eexists; split; [apply grown_refl, A |];
  eexists _, [_]; split; [cbn; rewrite ?value_eqb_int, ?value_eqb_bool; reflexivity | split; [reflexivity |]].

(** The fragment's operators: inline on scalars, else a library call. *)
Lemma fop_psim : forall L o ats c rt cp c', fop o = true ->
  cprim L (PBin o) ats c = Some (rt, cp, c') -> psim L (PBin o) ats c rt cp c'.
Proof.
  intros L o ats c rt cp c' Ho Hc. unfold cprim in Hc. cbn [reads_tables andb] in Hc.
  unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. split; [apply ext_refl |]. intros. apply wp_trap. }
  destruct o; try discriminate; destruct ats as [|ta [|tb [|x r]]];
    try (apply lib_call_psim; exact Hc);
    destruct ta; try (apply lib_call_psim; exact Hc); destruct tb; try (apply lib_call_psim; exact Hc);
    injection Hc as <- <- <-;
    (split; [apply ext_refl |]);
    intros M F s st hp cE ws vs _ _ _ Ht A Ha;
    destruct (rflats_two _ _ _ _ _ _ Ha) as [wa [wb [va [vb [-> [-> [Ra Rb]]]]]]];
    rewrite rev_app_distr, <- app_assoc;
    repeat match goal with
    | H : rflat _ _ YI _ _ |- _ => apply rflat_YI in H as [? [-> [-> ?]]]
    | H : rflat _ _ YB _ _ |- _ => apply rflat_YB in H as [? [-> ->]]
    end;
    cbn [rev app]; apply wp_cons; cbn [step exec_basic as_t eval_rel eval_bin];
    rewrite ?wrap64_wrap, ?wrap32_b01;
    try (rewrite !wrap_signed64 by assumption);
    try (rewrite wrap64_inj by assumption);
    inline_end Ht A;
    repeat match goal with |- context [if ?a then _ else _] => is_var a; destruct a end; reflexivity.
Qed.

Lemma not_psim : forall L ats c rt cp c', cprim L (PUn ONot) ats c = Some (rt, cp, c') -> psim L (PUn ONot) ats c rt cp c'.
Proof.
  intros L ats c rt cp c' Hc. unfold cprim in Hc. cbn [reads_tables andb] in Hc.
  unfold cprim0 in Hc. destruct (existsb (gty_eqb YBot) ats) eqn:EB.
  { injection Hc as <- <- <-. split; [apply ext_refl |]. intros. apply wp_trap. }
  destruct ats as [|ta [|tb r]]; try (apply lib_call_psim; exact Hc);
    destruct ta; try (apply lib_call_psim; exact Hc).
  injection Hc as <- <- <-. split; [apply ext_refl |].
  intros M F s st hp cE ws vs _ _ _ Ht A Ha.
  destruct (rflats_one _ _ _ _ _ Ha) as [va [-> Ra]]. apply rflat_YB in Ra as [b [-> ->]].
  cbn [rev app]. apply wp_cons. cbn [step exec_basic as_t]. rewrite wrap32_b01.
  inline_end Ht A. destruct b; reflexivity.
Qed.

(** ** Lists of expressions *)

Fixpoint cexps (L : prim_lib) (db : N) (Gs Rs : list (gty * nat)) (es : list ge) (c : cst)
    : option (list gty * list instr * cst) :=
  match es with
  | [] => Some ([], [], c)
  | e :: es' =>
      do '(t, code, c1) <- cexp L db Gs Rs e c;
      do '(ts, codes, c2) <- cexps L db Gs Rs es' c1;
      Some (t :: ts, code ++ codes, c2)
  end.

(** [cexp]'s local list compiler, applied to a list of expressions, is
    [cexps]. *)
Ltac fold_cexps L db Gs Rs :=
  match goal with
  | |- context [?F ?es ?c0] =>
      match type of es with list ge =>
      match type of c0 with cst =>
      match F with
      | cexps _ _ _ _ => fail 1
      | _ =>
        let E := fresh "E" in
        assert (E : forall l c1, F l c1 = cexps L db Gs Rs l c1);
        [ let l := fresh "l" in let a := fresh "a" in let IHl := fresh "IHl" in let c1 := fresh "c1" in
          intros l; induction l as [|a l IHl]; intros c1; [reflexivity |];
          cbn -[cexp]; destruct (cexp L db Gs Rs a c1) as [[[? ?] ?]|]; [rewrite IHl; reflexivity | reflexivity]
        | rewrite E; clear E ]
      end end end
  end.

Lemma cexp_prim : forall L db Gs Rs p es c, p <> PBin OConcat ->
  cexp L db Gs Rs (XPrim p es) c =
  (do '(ats, codes, c1) <- cexps L db Gs Rs es c;
   do '(rt, cp, c2) <- cprim L p ats c1;
   Some (rt, codes ++ cp, c2)).
Proof.
  intros L db Gs Rs p es c H. destruct p; try destruct o;
    try (exfalso; apply H; reflexivity); cbn [cexp]; fold_cexps L db Gs Rs; reflexivity.
Qed.

Lemma firstn_app_exact : forall {A} (a b : list A), firstn (length a) (a ++ b) = a.
Proof. intros A a b. induction a as [|x a IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma skipn_app_exact : forall {A} (a b : list A), skipn (length a) (a ++ b) = b.
Proof. intros A a b. induction a as [|x a IH]; cbn; [reflexivity | exact IH]. Qed.

Lemma rflats_mono : forall m m' lim lim' ts ws vs, mono m m' lim lim' -> rflats m lim ts ws vs -> rflats m' lim' ts ws vs.
Proof.
  intros m m' lim lim' ts. induction ts as [|t ts IH]; intros ws vs Hm H; destruct vs as [|v vs]; cbn [rflats] in *; auto.
  destruct H as [A B]. split; [eapply rflat_mono; eauto | apply IH; auto].
Qed.

Lemma cexps_sim : forall L db Gs Rs es c ts codes c',
  Forall (fun e => forall c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> sim L db Gs Rs e c t code c') es ->
  cexps L db Gs Rs es c = Some (ts, codes, c') ->
  ext c c' /\
  forall M F G rho s st hp cE, ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
    wp M (exec F M) codes s st (fun s' st' => map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (length (c_locals c)) hp s hp' s' /\
      exists vs wss, gevals G rho es = Some vs /\ st' = rev wss ++ st /\ rflats (mem_bytes (s_mem s')) hp' ts wss vs).
Proof.
  intros L db Gs Rs es. induction es as [|e es IH]; intros c ts codes c' Hf Hc; cbn [cexps] in Hc.
  - injection Hc as <- <- <-. split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
    destruct Hi as [_ [Ht [A _]]].
    apply wp_nil. split; [exact Ht |]. exists hp. split; [apply grown_refl, A |]. exists [], [].
    split; [reflexivity |]. split; reflexivity.
  - inversion Hf as [| ? ? He Hes]; subst.
    destruct (cexp L db Gs Rs e c) as [[[t code] c1]|] eqn:E1; [| discriminate].
    destruct (cexps L db Gs Rs es c1) as [[[ts' codes'] c2]|] eqn:E2; [| discriminate].
    injection Hc as <- <- <-.
    destruct (He _ _ _ _ E1) as [X1 W1]. destruct (IH _ _ _ _ Hes E2) as [X2 W2].
    split; [eapply ext_trans; eauto |].
    intros M F G rho s st hp cE He' Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE (ext_trans _ _ _ X2 He') Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [v [ws [Ev [-> Rv]]]]]]].
    eapply wp_mono; [| apply (W2 M F G rho s1 (rev ws ++ st) hp1 cE He'
                                (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (ext_length _ _ X1) Ht1 Gr1))].
    intros s2 st2 [Ht2 [hp2 [Gr2 [vs [wss [Evs [-> Rvs]]]]]]].
    split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
    exists (v :: vs), (ws ++ wss). split; [cbn [gevals]; rewrite Ev, Evs; reflexivity |].
    split; [rewrite rev_app_distr, <- app_assoc; reflexivity |].
    cbn [rflats]. pose proof (rflat_length _ _ _ _ _ Rv) as Lw. unfold nflat in Lw. rewrite <- Lw.
    rewrite firstn_app_exact, skipn_app_exact. split; [| exact Rvs].
    destruct Gr2 as [_ [_ [_ Mo]]]. eapply rflat_mono; eauto.
Qed.

(** ** Variables *)

Lemma minv_types : forall L db M cE Gs Rs G rho n hp s, minv L db M cE Gs Rs G rho n hp s ->
  map typeof (s_locals s) = c_locals cE.
Proof. intros. apply H. Qed.

Lemma minv_arena : forall L db M cE Gs Rs G rho n hp s, minv L db M cE Gs Rs G rho n hp s ->
  arena (s_globals s) (s_mem s) hp.
Proof. intros. apply H. Qed.

Lemma minv_mod : forall L db M cE Gs Rs G rho n hp s, minv L db M cE Gs Rs G rho n hp s -> mod_ok L M cE.
Proof. intros. apply H. Qed.

Lemma var_sim : forall M run G rho e t k s st hp cF n v,
  map typeof (s_locals s) = cF -> arena (s_globals s) (s_mem s) hp ->
  gloc (mem_bytes (s_mem s)) hp (s_locals s) t k v -> geval G rho e = Some v ->
  wp M run (get_vars k (nflat t)) s st (mpost G rho e t cF n hp s st).
Proof.
  intros M run G rho e t k s st hp cF n v Ht A Hl Ev.
  rewrite <- (app_nil_r (get_vars k (nflat t))). apply wp_get_slice; [exact (rflat_length _ _ _ _ _ Hl) |].
  apply wp_nil. split; [exact Ht |]. exists hp. split; [apply grown_refl, A |].
  exists v, (lslice (s_locals s) k (nflat t)). auto.
Qed.

Lemma wp_bind : forall M run n k ws s st (P : state -> list val -> Prop),
  length ws = n -> (k + n <= length (s_locals s))%nat -> map typeof (lslice (s_locals s) k n) = map typeof ws ->
  (forall ls', map typeof ls' = map typeof (s_locals s) ->
     (forall i, (i < k \/ k + n <= i)%nat -> nth_error ls' i = nth_error (s_locals s) i) ->
     lslice ls' k n = ws -> P (with_locals s ls') st) ->
  wp M run (set_vars k n) s (rev ws ++ st) P.
Proof. intros. subst n. apply wp_set_vars; auto. Qed.

Lemma minv_bindg : forall L db M cE Gs G n hp s t k v ls',
  minv L db M cE Gs [] G [] n hp s -> (n <= k)%nat ->
  map typeof ls' = map typeof (s_locals s) -> frame k (s_locals s) ls' ->
  gloc (mem_bytes (s_mem s)) hp ls' t k v ->
  minv L db M cE (Gs ++ [(t, k)]) [] (G ++ [v]) [] (k + nflat t) hp (with_locals s ls').
Proof.
  intros L db M cE Gs G n hp s t k v ls' [Hmo [Ht [A [Hd [HG [HR [BG BR]]]]]]] Lk T F Hl.
  split; [exact Hmo |]. split; [cbn; rewrite T; exact Ht |]. split; [exact A |]. split; [exact Hd |].
  cbn [s_mem s_locals s_globals with_locals].
  split; [apply Forall2_app; [eapply (menv_after _ _ _ _ _ _ k); [exact HG | eapply mbound_mono; [| exact BG]; lia | exact F | apply mono_refl] | constructor; [exact Hl | constructor]] |].
  split; [constructor |].
  split; [apply mbound_app; [eapply mbound_mono; [| exact BG]; lia | constructor; [cbn; lia | constructor]] | constructor].
Qed.

(** ** Sum blocks *)

(** [mk_sum tag t]: the payload of type [t] on the stack, boxed in a new
    block {tag, payload} at the arena's old top. *)
Lemma mk_sum_ok : forall tag t c mk c', mk_sum tag t c = (mk, c') -> 0 <= tag < 2 ^ 32 ->
  ext c c' /\
  forall M F s st hp cE ws v, ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    rflat (mem_bytes (s_mem s)) hp t ws v ->
    wp M (exec F M) mk s (rev ws ++ st) (fun s' st' => map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (length (c_locals c)) hp s hp' s' /\ exists p, st' = V32 (Z.of_N p) :: st /\ (p < 2 ^ 32)%N /\
        (p + payload + msize t <= hp')%N /\ ld (mem_bytes (s_mem s')) p 4 = tag /\
        rmem (mem_bytes (s_mem s')) hp' t (p + payload) v).
Proof.
  intros tag t c mk c' H Htag. unfold mk_sum, fresh, fresh_vt in H. cbn [fst snd c_locals c_data c_insts] in H.
  injection H as <- <-.
  set (c1 := mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c)).
  assert (X1 : ext c c1) by apply ext_fresh.
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  split; [exact (ext_trans _ _ _ X1 X2) |].
  intros M F s st hp cE ws v He Hf Ht0 A Hr.
  destruct (fresh_at (s_locals s) c (flat t) cE Ht0 (ext_trans _ _ _ X2 He)) as [Lk Tk].
  apply wp_app.
  apply (wp_bind M (exec F M) (nflat t) (length (c_locals c)) ws s st);
    [exact (rflat_length _ _ _ _ _ Hr) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Hr) |].
  intros ls1 T1 O1 S1.
  destruct (fresh_vt_at ls1 c1 I32 cE ltac:(rewrite T1; exact Ht0) He) as [w [Ew Tw]].
  assert (Hk1 : (length (c_locals c1) < length ls1)%nat) by (apply nth_error_Some; congruence).
  assert (Lc1 : length (c_locals c1) = (length (c_locals c) + nflat t)%nat)
    by (unfold c1, nflat; cbn [c_locals]; rewrite length_app; reflexivity).
  apply wp_app. eapply alloc_into_wp; [exact Hf | exact A | exact Ew | exact Tw |].
  intros s2 Hl2 A2 T2 Sb2.
  eapply blk_ok with (z := tag) (ws := ws) (v := v) (hp := hp).
  - rewrite Hl2. apply nth_error_lset1_same. exact Hk1.
  - cbn [step exec_basic mkval]. rewrite (wrap_small I32 tag) by (rewrite modulus32; lia). reflexivity.
  - exact Htag.
  - rewrite Hl2. rewrite (lslice_frame (length (c_locals c1)) ls1); [exact S1 | apply frame_lset; [unfold c1 in *; cbn [c_locals] in *; lia | exact Hk1] | unfold c1, nflat in *; cbn [c_locals] in *; rewrite ?length_app in *; lia].
  - eapply rflat_mono; [split; [exact Sb2 | lia] | exact Hr].
  - exact A2.
  - intros m' Hp' Hs' Hld Hrm. cbn [s_locals s_globals s_mem with_locals with_mem] in *.
    pose proof A as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
    split.
    + rewrite Hl2, (typeof_lset ls1 _ _ w Ew) by (rewrite Tw; reflexivity). rewrite T1. exact Ht0.
    + exists (hp + (payload + msize t))%N. split.
      * split; [| split; [| split]].
        -- intros i Hi. cbn [s_locals with_mem]. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || (unfold c1 in *; cbn [c_locals] in *; rewrite ?length_app in *; lia)). apply O1. lia.
        -- cbn [s_globals with_mem with_locals]. rewrite T2. reflexivity.
        -- eapply arena_pages; [exact A2 | exact Hp'].
        -- split; [intros x Hx; rewrite Hs' by exact Hx; apply Sb2, Hx | lia].
      * exists hp. split; [reflexivity |]. split; [lia |]. split; [lia |]. split; [exact Hld | exact Hrm].
Qed.

(** ** The constructs proved so far

    Each construct's case is a lemma over [sime] (the simulation of every
    compilation of a sub-expression), so that [sim_ok] here and the
    induction over every construct (with the loops, [GirWasmSimAll]) share
    them. *)

Definition sime (L : prim_lib) (db : N) (e : ge) : Prop :=
  forall Gs Rs c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> sim L db Gs Rs e c t code c'.

Lemma var_simx : forall L db i, sime L db (XVar i).
Proof.
  intros L db i Gs Rs cc t code c' Hc.
  cbn [cexp] in Hc. destruct (nth_error Rs i) as [[t0 k]|] eqn:E; [| discriminate]. injection Hc as <- <- <-.
  split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
  destruct Hi as [_ [Ht [A [_ [_ [HR _]]]]]].
  destruct (menv_nth _ _ _ _ _ _ _ HR E) as [v [Ev Hl]].
  eapply var_sim; [exact Ht | exact A | exact Hl | exact Ev].
Qed.

Lemma glob_simx : forall L db i, sime L db (XGlob i).
Proof.
  intros L db i Gs Rs cc t code c' Hc.
  cbn [cexp] in Hc. destruct (nth_error Gs i) as [[t0 k]|] eqn:E; [| discriminate]. injection Hc as <- <- <-.
  split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
  destruct Hi as [_ [Ht [A [_ [HG _]]]]].
  destruct (menv_nth _ _ _ _ _ _ _ HG E) as [v [Ev Hl]].
  eapply var_sim; [exact Ht | exact A | exact Hl | exact Ev].
Qed.

Lemma let_sim : forall L db e1 e2, sime L db e1 -> sime L db e2 -> sime L db (XLet e1 e2).
Proof.
  intros L db e1 e2 IHe1 IHe2 Gs Rs cc t code c' Hc.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs e1 cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  unfold fresh in Hc. cbn [fst snd] in Hc.
  destruct (cexp L db Gs ((ta, length (c_locals c1)) :: Rs) e2
             (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) as [[[tb cb] c3]|] eqn:E2;
    [| discriminate].
  injection Hc as <- <- <-.
  destruct (IHe1 _ _ _ _ _ _ E1) as [X1 W1].
  destruct (IHe2 _ _ _ _ _ _ E2) as [X2 W2].
  assert (X12 : ext c1 (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) by apply ext_fresh.
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X12 | exact X2]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He2 : ext (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)) cE)
    by (eapply ext_trans; [exact X2 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
  assert (L01 : (length (c_locals cc) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
  destruct (fresh_at (s_locals s1) c1 (flat ta) cE Ht1 He2) as [Lk Tk].
  apply wp_app.
  apply (wp_bind M (exec F M) (nflat ta) (length (c_locals c1)) wsa s1 st);
    [exact (rflat_length _ _ _ _ _ Ra) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Ra) |].
  intros ls2 T2 O2 S2.
  assert (F2 : frame (length (c_locals c1)) (s_locals s1) ls2) by (intros i Hi'; apply O2; lia).
  assert (Hi2 : minv L db M cE Gs ((ta, length (c_locals c1)) :: Rs) G (va :: rho)
                  (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)))) hp1 (with_locals s1 ls2)).
  { replace (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))))
      with (length (c_locals c1) + nflat ta)%nat by (cbn; rewrite length_app; reflexivity).
    apply (minv_bind _ _ _ _ _ _ _ _ (length (c_locals c1))); [exact Hi1 | lia | exact T2 | exact F2 |].
    unfold gloc. rewrite S2. exact Ra. }
  eapply wp_mono; [| apply (W2 M F G (va :: rho) (with_locals s1 ls2) st hp1 cE He Hi2)].
  intros s3 st3 [Ht3 [hp3 [Gr3 [vb [wsb [Evb [-> Rb]]]]]]].
  split; [exact Ht3 |]. exists hp3.
  split.
  { eapply grown_trans; [exact L01 | exact Gr1 |].
    eapply grown_trans; [| apply grown_locals; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi1) | exact F2] | exact Gr3].
    cbn. rewrite length_app. lia. }
  exists vb, wsb. split; [cbn [geval]; rewrite Eva; exact Evb | auto].
Qed.

Lemma if_sim : forall L db e1 e2 e3, sime L db e1 -> sime L db e2 -> sime L db e3 -> sime L db (XIf e1 e2 e3).
Proof.
  intros L db e1 e2 e3 IHe1 IHe2 IHe3 Gs Rs cc t code c' Hc.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs e1 cc) as [[[tc cc0] c1]|] eqn:E1; [| discriminate].
  destruct (gty_eqb tc YBot) eqn:Bot.
  { apply gty_eqb_eq in Bot. subst tc. injection Hc as <- <- <-.
    destruct (IHe1 _ _ _ _ _ _ E1) as [X1 W1]. split; [exact X1 |].
    intros M F G rho s st hp cE He Hi.
    apply wp_app. eapply wp_mono; [| exact (W1 M F G rho s st hp cE He Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [vc [wsc [Evc [Est Rc]]]]]]].
    exfalso. exact (rflat_bot _ _ _ _ Rc). }
  destruct (cexp L db Gs Rs e2 c1) as [[[ta ca] c2]|] eqn:E2; [| discriminate].
  destruct (cexp L db Gs Rs e3 c2) as [[[tb cb] c3]|] eqn:E3; [| discriminate].
  destruct (jc ta tb) as [t0|] eqn:J; [| discriminate].
  unfold fresh in Hc. cbn [fst snd] in Hc.
  destruct (sub tc YB) eqn:Sc; [| discriminate]. injection Hc as <- <- <-.
  destruct (IHe1 _ _ _ _ _ _ E1) as [X1 W1].
  destruct (IHe2 _ _ _ _ _ _ E2) as [X2 W2].
  destruct (IHe3 _ _ _ _ _ _ E3) as [X3 W3].
  assert (X34 : ext c3 (mk_cst (c_locals c3 ++ flat t0) (c_data c3) (c_insts c3))) by apply ext_fresh.
  split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X2 | eapply ext_trans; [exact X3 | exact X34]]] |].
  intros M F G rho s st hp cE He Hi.
  assert (He3 : ext c3 cE) by (eapply ext_trans; [exact X34 | exact He]).
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He3]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  assert (L01 : (length (c_locals cc) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply ext_length, X2).
  assert (L23 : (length (c_locals c2) <= length (c_locals c3))%nat) by (apply ext_length, X3).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vc [wsc [Evc [-> Rc]]]]]]].
  assert (Htc : tc = YB) by (destruct tc; cbn in Sc, Bot; congruence). subst tc.
  apply rflat_YB in Rc as [bc [-> ->]]. cbn [rev app].
  (* after a branch of type [tx]: its value bound into the result's locals and pushed *)
  assert (Hk : forall tx tz s2 st2 vx,
             jc tx tz = Some t0 -> geval G rho (XIf e1 e2 e3) = Some vx ->
             (map typeof (s_locals s2) = c_locals cE /\
              exists hp', grown (length (c_locals c1)) hp1 s1 hp' s2 /\
              exists v ws, Some vx = Some v /\ st2 = rev ws ++ [] /\ rflat (mem_bytes (s_mem s2)) hp' tx ws v) ->
             wp M (exec F M) (coerce tx t0 (length (c_locals c3)) ++ set_vars (length (c_locals c3)) (nflat t0)) s2 st2
               (fun s3 st3 => st3 = [] /\ wp M (exec F M) (get_vars (length (c_locals c3)) (nflat t0)) s3 st
                  (mpost G rho (XIf e1 e2 e3) t0 (c_locals cE) (length (c_locals cc)) hp s st))).
  { intros tx tz s2 st2 vx Jx Ev [Ht2 [hp2' [Gr2 [v [ws [Evx [-> Rx]]]]]]].
    injection Evx as <-.
    destruct (fresh_at (s_locals s2) c3 (flat t0) cE Ht2 He) as [Lk Tk].
    eapply branch_ok; [exact Jx | exact Rx | exact (proj1 (proj2 (proj2 Gr2))) | exact Lk | exact Tk |].
    intros ls3 ws3 T3 F3 R3.
    split; [cbn [s_locals with_locals]; rewrite T3; exact Ht2 |]. exists hp2'. split.
    - eapply grown_trans; [exact L01 | exact Gr1 |].
      eapply grown_trans; [| exact Gr2 | apply grown_locals; [exact (proj1 (proj2 (proj2 Gr2))) | exact F3]]. lia.
    - exists vx, ws3. auto. }
  apply wp_if. rewrite wrap32_b01. destruct bc; cbn [Z.eqb Pos.eqb].
  + (* then *)
    apply wp_app. eapply wp_mono; [| apply (W2 M F G rho s1 [] hp1 cE He2
                                             (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1))].
    intros s2 st2 Hp2. destruct Hp2 as [Ht2 [hp2 [Gr2 [va [wsa [Eva [-> Ra]]]]]]].
    apply (Hk ta tb s2 _ va J); [cbn [geval]; rewrite Evc; exact Eva |].
    split; [exact Ht2 |]. exists hp2. split; [exact Gr2 |]. exists va, wsa. auto.
  + (* else *)
    apply wp_app. eapply wp_mono; [| apply (W3 M F G rho s1 [] hp1 cE He3
                                             (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi (Nat.le_trans _ _ _ L01 L12) Ht1 Gr1))].
    intros s2 st2 Hp2. destruct Hp2 as [Ht2 [hp2 [Gr2 [vb [wsb [Evb [-> Rb]]]]]]].
    apply (Hk tb ta s2 _ vb); [rewrite jc_comm; exact J | cbn [geval]; rewrite Evc; exact Evb |].
    split; [exact Ht2 |]. exists hp2. split; [exact (grown_mono _ _ _ _ _ _ L12 Gr2) |].
    exists vb, wsb. auto.
Qed.

Lemma prim_simx : forall L, lib_ok alloc L -> forall db p es,
  (p = PUn ONot \/ exists o, p = PBin o /\ fop o = true) -> Forall (sime L db) es -> sime L db (XPrim p es).
Proof.
  intros L Hlib db p es Hp IHes Gs Rs cc t code c' Hc.
  rewrite cexp_prim in Hc by (destruct Hp as [-> | [o [-> Ho]]]; [discriminate | intros E; injection E as ->; discriminate]).
  destruct (cexps L db Gs Rs es cc) as [[[ats codes] c1]|] eqn:E1; [| discriminate].
  destruct (cprim L p ats c1) as [[[rt cp] c2]|] eqn:E2; [| discriminate].
  injection Hc as <- <- <-.
  assert (Hall : Forall (fun e => forall c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> sim L db Gs Rs e c t code c') es)
    by (eapply Forall_impl; [| exact IHes]; intros e He; apply He).
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Hall E1) as [X1 W1].
  assert (Ps : psim L p ats c1 rt cp c2)
    by (destruct Hp as [-> | [o [-> Ho]]]; [apply not_psim, E2 | apply fop_psim; assumption]).
  destruct Ps as [X2 W2].
  split; [eapply ext_trans; eauto |].
  intros M F G rho s st hp cE He Hi.
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE (ext_trans _ _ _ X2 He) Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [vs [wss [Evs [-> Rs1]]]]]]].
  eapply wp_mono; [| apply (W2 M F s1 st hp1 cE wss vs Hlib He (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi) Ht1
                               (proj1 (proj2 (proj2 Gr1))) Rs1)].
  intros s2 st2 [Ht2 [hp2 [Gr2 [v [res [Ev [-> Rr]]]]]]].
  split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
  exists v, res. split; [rewrite geval_prim, Evs; exact Ev | auto].
Qed.

Lemma bail_simx : forall L db, sime L db XBail.
Proof.
  intros L db Gs Rs c t code c' Hc. cbn [cexp] in Hc. injection Hc as <- <- <-. split; [apply ext_refl |]. intros. apply wp_trap.
Qed.


Fixpoint ok (e : ge) : bool :=
  match e with
  | XVar _ | XGlob _ | XBail => true
  | XConst g => match g with GU | GB _ | GI _ => true | _ => false end
  | XLet a b => ok a && ok b
  | XIf a b c => ok a && ok b && ok c
  | XInl a | XInr a => ok a
  | XPrim (PBin o) es => fop o && forallb ok es
  | XPrim (PUn ONot) es => forallb ok es
  | _ => false
  end.

Theorem sim_ok : forall L, lib_ok alloc L -> forall e db Gs Rs c t code c',
  ok e = true -> cexp L db Gs Rs e c = Some (t, code, c') -> sim L db Gs Rs e c t code c'.
Proof.
  intros L Hlib e. induction e using ge_ind'; intros db Gs Rs cc t code c' Hok Hc; cbn [ok] in Hok; try discriminate.
  - (* XVar *)
    exact (var_simx L db i Gs Rs cc t code c' Hc).
  - (* XGlob *)
    exact (glob_simx L db i Gs Rs cc t code c' Hc).
  - (* XConst *)
    destruct c; try discriminate; cbn [cexp cconst] in Hc.
    + injection Hc as <- <- <-. split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
      apply wp_nil. split; [exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists hp. split; [apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists GU, []. split; [reflexivity |]. split; [reflexivity | exact I].
    + injection Hc as <- <- <-. split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
      apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
      split; [exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists hp. split; [apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists (GB b), [V32 (wrap I32 (if b then 1 else 0))]. split; [reflexivity |]. split; [reflexivity |].
      destruct b; reflexivity.
    + destruct (in_range n) eqn:R; [| discriminate]. injection Hc as <- <- <-.
      split; [apply ext_refl |]. intros M F G rho s st hp cE He Hi.
      apply wp_cons. cbn [step exec_basic mkval]. apply wp_nil.
      split; [exact (minv_types _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists hp. split; [apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) |].
      exists (GI n), [V64 (wrap I64 n)]. split; [reflexivity |]. split; [reflexivity |]. split; [exact R | reflexivity].
  - (* XLet *)
    apply andb_true_iff in Hok as [Ha Hb].
    exact (let_sim L db e1 e2 (fun Gs Rs c t code c' => IHe1 db Gs Rs c t code c' Ha)
             (fun Gs Rs c t code c' => IHe2 db Gs Rs c t code c' Hb) Gs Rs cc t code c' Hc).
  - (* XIf *)
    apply andb_true_iff in Hok as [Hok Hb]. apply andb_true_iff in Hok as [Hc0 Ha].
    exact (if_sim L db e1 e2 e3 (fun Gs Rs c t code c' => IHe1 db Gs Rs c t code c' Hc0)
             (fun Gs Rs c t code c' => IHe2 db Gs Rs c t code c' Ha)
             (fun Gs Rs c t code c' => IHe3 db Gs Rs c t code c' Hb) Gs Rs cc t code c' Hc).
  - (* XInl *)
    cbn [cexp] in Hc. destruct (cexp L db Gs Rs e cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    destruct (mk_sum 0 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
    destruct (IHe db Gs Rs cc ta ca c1 Hok E1) as [X1 W1].
    destruct (mk_sum_ok 0 ta c1 mk c2 Em ltac:(lia)) as [X2 W2].
    split; [eapply ext_trans; eauto |]. intros M F G rho s st hp cE He Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE (ext_trans _ _ _ X2 He) Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
    eapply wp_mono; [| apply (W2 M F s1 st hp1 cE wsa va He (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi)) Ht1
                                 (proj1 (proj2 (proj2 Gr1))) Ra)].
    intros s2 st2 [Ht2 [hp2 [Gr2 [p [-> [Hp [Hb [Htg Hrm]]]]]]]].
    split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
    exists (GInl va), [V32 (Z.of_N p)]. split; [cbn [geval]; rewrite Eva; reflexivity |]. split; [reflexivity |].
    cbn [rflat]. rewrite N2Z.id. split; [lia |]. split; [unfold inb, payload in *; lia |]. split; [exact Htg | exact Hrm].
  - (* XInr *)
    cbn [cexp] in Hc. destruct (cexp L db Gs Rs e cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    destruct (mk_sum 1 ta c1) as [mk c2] eqn:Em. injection Hc as <- <- <-.
    destruct (IHe db Gs Rs cc ta ca c1 Hok E1) as [X1 W1].
    destruct (mk_sum_ok 1 ta c1 mk c2 Em ltac:(lia)) as [X2 W2].
    split; [eapply ext_trans; eauto |]. intros M F G rho s st hp cE He Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE (ext_trans _ _ _ X2 He) Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
    eapply wp_mono; [| apply (W2 M F s1 st hp1 cE wsa va He (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi)) Ht1
                                 (proj1 (proj2 (proj2 Gr1))) Ra)].
    intros s2 st2 [Ht2 [hp2 [Gr2 [p [-> [Hp [Hb [Htg Hrm]]]]]]]].
    split; [exact Ht2 |]. exists hp2. split; [eapply grown_trans; [apply ext_length, X1 | exact Gr1 | exact Gr2] |].
    exists (GInr va), [V32 (Z.of_N p)]. split; [cbn [geval]; rewrite Eva; reflexivity |]. split; [reflexivity |].
    cbn [rflat]. rewrite N2Z.id. split; [lia |]. split; [unfold inb, payload in *; lia |]. split; [exact Htg | exact Hrm].
  - (* XPrim *)
    match goal with H : Forall _ _ |- _ => rename H into IHes end.
    assert (Hpk : (p = PUn ONot \/ exists o, p = PBin o /\ fop o = true) /\ forallb ok es = true).
    { destruct p; try discriminate.
      - destruct o; try discriminate. split; [left; reflexivity | exact Hok].
      - apply andb_true_iff in Hok as [Ho Hes]. split; [right; eauto | exact Hes]. }
    destruct Hpk as [Hp Hes].
    apply (prim_simx L Hlib db p es Hp); [| exact Hc].
    apply Forall_forall. intros x Hx Gs0 Rs0 c0 t0 code0 c0' Hx'.
    apply (proj1 (Forall_forall _ _) IHes x Hx db Gs0 Rs0 c0 t0 code0 c0'); [apply (proj1 (forallb_forall _ _) Hes x Hx) | exact Hx'].
  - (* XBail *)
    cbn [cexp] in Hc. injection Hc as <- <- <-. split; [apply ext_refl |]. intros. apply wp_trap.
Qed.

(** ** Programs *)

Lemma cdefs_sim : forall L (P : ge -> bool), (forall e db, P e = true -> sime L db e) -> forall ds db Gs c Gs' code c',
  forallb P ds = true -> mbound (length (c_locals c)) Gs -> cdefs L db Gs ds c = Some (Gs', code, c') ->
  mbound (length (c_locals c')) Gs' /\ ext c c' /\
  forall M F G s st hp cE, ext c' cE -> minv L db M cE Gs [] G [] (length (c_locals c)) hp s ->
    wp M (exec F M) code s st (fun s' st' => st' = st /\ exists hp', grown (length (c_locals c)) hp s hp' s' /\
       exists G', run_defs G ds = Some G' /\ minv L db M cE Gs' [] G' [] (length (c_locals c')) hp' s').
Proof.
  intros L P HP ds. induction ds as [|d ds IH]; intros db Gs c Gs' code c' Hok BG Hc.
  - cbn in Hc. injection Hc as <- <- <-. split; [exact BG |]. split; [apply ext_refl |].
    intros M F G s st hp cE He Hi. apply wp_nil. split; [reflexivity |]. exists hp.
    split; [apply grown_refl, (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) |]. exists G. split; [reflexivity | exact Hi].
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hd Hds].
    cbn [cdefs] in Hc.
    destruct (cexp L db Gs [] d c) as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (cdefs L db (Gs ++ [(t, length (c_locals c1))]) ds
                (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Hc as <- <- <-.
    destruct (HP d db Hd Gs [] c t cd c1 E1) as [X1 W1].
    assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
    assert (BG' : mbound (length (c_locals (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))))
                         (Gs ++ [(t, length (c_locals c1))])).
    { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG]; lia | constructor; [cbn; unfold nflat; lia | constructor]]. }
    destruct (IH _ _ _ Gs2 codes c3 Hds BG' E2) as [B2 [X2 W2]].
    assert (X12 : ext c1 (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) by apply ext_fresh.
    split; [exact B2 |]. split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X12 | exact X2]] |].
    intros M F G s st hp cE He Hi.
    assert (He2 : ext (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1)) cE)
      by (eapply ext_trans; [exact X2 | exact He]).
    assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
    apply wp_app. eapply wp_mono; [| apply (W1 M F G [] s st hp cE He1 Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [v [ws [Ev [-> Rv]]]]]]].
    pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
    destruct (fresh_at (s_locals s1) c1 (flat t) cE Ht1 He2) as [Lk Tk].
    apply wp_app.
    apply (wp_bind M (exec F M) (nflat t) (length (c_locals c1)) ws s1 st);
      [exact (rflat_length _ _ _ _ _ Rv) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rv) |].
    intros ls2 T2 O2 S2.
    assert (F2 : frame (length (c_locals c1)) (s_locals s1) ls2) by (intros i Hi'; apply O2; lia).
    assert (Hi2 : minv L db M cE (Gs ++ [(t, length (c_locals c1))]) [] (G ++ [v]) []
                    (length (c_locals (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1)))) hp1 (with_locals s1 ls2)).
    { replace (length (c_locals (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))))
        with (length (c_locals c1) + nflat t)%nat by (cbn; rewrite length_app; reflexivity).
      apply (minv_bindg _ _ _ _ _ _ (length (c_locals c1))); [exact Hi1 | lia | exact T2 | exact F2 |].
      unfold gloc. rewrite S2. exact Rv. }
    eapply wp_mono; [| apply (W2 M F (G ++ [v]) (with_locals s1 ls2) st hp1 cE He Hi2)].
    intros s3 st3 [-> [hp3 [Gr3 [G' [Ed Hi3]]]]].
    split; [reflexivity |]. exists hp3. split.
    + eapply grown_trans; [exact L01 | exact Gr1 |].
      eapply grown_trans; [| apply grown_locals; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi1) | exact F2] | exact Gr3].
      cbn. rewrite length_app. lia.
    + exists G'. split; [cbn; rewrite Ev; exact Ed | exact Hi3].
Qed.

(** A compiled program of the constructs proved so far, called with a
    memory holding the static data below the arena's top, returns normally
    only with [run_prog]'s value, laid out at its type below the new top. *)
Theorem compile_value_sound : forall L (P : ge -> bool), (forall e db, P e = true -> sime L db e) ->
  forall p M rt F g m hp s st, forallb P (gp_defs p) = true -> P (gp_main p) = true ->
  compile_value L p = Some (M, rt) ->
  arena g m hp -> Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  invoke F M (entry_index M) [] g m = ONormal s st ->
  exists v hp', run_prog p [] = Some v /\ arena (s_globals s) (s_mem s) hp' /\ (hp <= hp')%N /\
    rflat (mem_bytes (s_mem s)) hp' rt (rev st) v.
Proof.
  intros L P HP p M rt F g m hp s st Hd Hmn Hc A Hdat Hi.
  unfold compile_value in Hc.
  destruct (cdefs L (heap_base 0) [] (gp_defs p) (mk_cst [] [] [])) as [[[Gs cd] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L (heap_base 0) Gs [] (gp_main p) c1) as [[[t cm] c2]|] eqn:E2; [| discriminate].
  injection Hc as <- <-.
  destruct (cdefs_sim L P HP _ _ _ _ _ _ _ Hd (Forall_nil _) E1) as [B1 [X1 W1]].
  destruct (HP _ _ Hmn _ _ _ _ _ _ E2) as [X2 W2].
  set (f := mk_func [] (flat t) (c_locals c2) (cd ++ cm)) in *.
  set (M := mk_wmodule _ _ _ _ _ _) in *.
  assert (Ef : nth_error (wm_funcs M) (entry_index M) = Some f).
  { unfold entry_index. subst M. cbn [wm_funcs].
    replace (alloc :: pl_funcs L ++ c_insts c2 ++ [f]) with ((alloc :: pl_funcs L ++ c_insts c2) ++ [f])
      by (cbn; rewrite app_assoc; reflexivity).
    rewrite length_app. cbn [length]. rewrite Nat.add_1_r. cbn [pred]. apply nth_error_last. }
  assert (Hmo : mod_ok L M c2) by (exists [f]; reflexivity).
  assert (Hdo : data_ok (heap_base 0) (c_data c2) (mem_bytes m) hp)
    by (subst M; cbn [wm_data] in Hdat; inversion Hdat; assumption).
  unfold invoke in Hi. cbn [step] in Hi. rewrite Ef in Hi. cbn in Hi.
  destruct F as [|F]; [discriminate |]. rewrite exec_S in Hi.
  set (s0 := mk_state (map default_val (c_locals c2)) g m) in *.
  assert (Hm0 : map typeof (s_locals s0) = c_locals c2) by apply typeof_defaults.
  assert (Hi0 : minv L (heap_base 0) M c2 [] [] [] [] 0 hp s0).
  { split; [exact Hmo |]. split; [exact Hm0 |]. split; [exact A |]. split; [exact Hdo |].
    split; [constructor |]. split; [constructor |]. split; constructor. }
  assert (W : wp M (exec F M) (cd ++ cm) s0 []
                 (fun s' st' => exists v ws hp', run_prog p [] = Some v /\ st' = rev ws /\
                    arena (s_globals s') (s_mem s') hp' /\ (hp <= hp')%N /\ rflat (mem_bytes (s_mem s')) hp' t ws v)).
  { apply wp_app. eapply wp_mono; [| apply (W1 M F [] s0 [] hp c2 X2 Hi0)].
    intros s1 st1 [-> [hp1 [Gr1 [G' [Ed Hi1]]]]].
    eapply wp_mono; [| apply (W2 M F G' [] s1 [] hp1 c2 (ext_refl _) Hi1)].
    intros s2 st2 [_ [hp2 [Gr2 [v [ws [Ev [-> Rv]]]]]]]. exists v, ws, hp2.
    split; [unfold run_prog; rewrite Ed; exact Ev |]. split; [apply app_nil_r |].
    destruct Gr1 as [_ [_ [_ [_ L1]]]]. destruct Gr2 as [_ [_ [A2 [_ L2]]]].
    split; [exact A2 |]. split; [lia | exact Rv]. }
  unfold wp in W.
  destruct (seq (step M (exec F M)) (cd ++ cm) s0 []) as [s1 st1 | [|k] s1 st1 | s1 st1 | |] eqn:Es;
    cbn in Hi; try discriminate; try contradiction.
  destruct W as [v [ws [hp' [Er [-> [A' [Le Rv]]]]]]].
  destruct (Nat.eqb_spec (length (rev ws)) (length (flat t))) as [Lw | Lw]; [| discriminate].
  injection Hi as <- <-. exists v, hp'. cbn [s_globals s_mem].
  split; [exact Er |]. split; [exact A' |]. split; [exact Le |]. rewrite app_nil_r, rev_involutive. exact Rv.
Qed.

Print Assumptions sim_ok.
(** For the constructs of [ok]. *)
Corollary compile_value_sound_ok : forall L p M rt F g m hp s st,
  lib_ok alloc L -> forallb ok (gp_defs p) = true -> ok (gp_main p) = true ->
  compile_value L p = Some (M, rt) ->
  arena g m hp -> Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  invoke F M (entry_index M) [] g m = ONormal s st ->
  exists v hp', run_prog p [] = Some v /\ arena (s_globals s) (s_mem s) hp' /\ (hp <= hp')%N /\
    rflat (mem_bytes (s_mem s)) hp' rt (rev st) v.
Proof.
  intros L p M rt F g m hp s st Hlib. apply (compile_value_sound L ok).
  intros e db H Gs Rs c t code c'. exact (sim_ok L Hlib e db Gs Rs c t code c' H).
Qed.

Print Assumptions compile_value_sound.
Print Assumptions compile_value_sound_ok.
Print Assumptions load_at_wp.
Print Assumptions mk_sum_ok.
