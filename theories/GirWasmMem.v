(** * Allocation and stores, for the simulation

    - [alloc_into_wp]: [alloc_into n kp] either traps or ends with the
      old top [hp] in local [kp], the arena's top at [hp + n], the other
      globals kept and every byte below [hp] kept (both the inline bump
      and the call of [alloc]).
    - [rmem_reloc]: a value stored inline keeps its meaning when its
      inline bytes are copied elsewhere (what [store_at] does to records).
    - [store_at_wp]: [store_at] writes exactly the bytes [fbytes] of the
      flat value, at its place, and nothing else.
    - [rmem_bytes]: a place holding [fbytes] of a flat value holds the
      value inline. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Locals *)

Lemma lset1_twice : forall ls k v v', (k < length ls)%nat -> lset (lset ls k [v]) k [v'] = lset ls k [v'].
Proof.
  intros ls k v v' Hk. apply nth_error_ext. intros i.
  assert (Hk' : (k < length (lset ls k [v]))%nat) by (rewrite lset1_length; exact Hk).
  destruct (Nat.eq_dec i k) as [-> | D].
  - rewrite !nth_error_lset1_same by assumption. reflexivity.
  - rewrite !nth_error_lset1_other by assumption. reflexivity.
Qed.

(** ** The allocation *)

Lemma wrap32_wrap : forall z, wrap I32 (wrap I32 z) = wrap I32 z.
Proof. intros. unfold wrap. apply Z.mod_mod. unfold modulus; cbn; lia. Qed.

Lemma shl16 : forall x, 0 <= x <= 65536 -> wrap I64 (Z.shiftl x (16 mod width I64)) = x * 65536.
Proof.
  intros x Hx. replace (16 mod width I64) with 16 by reflexivity. rewrite Z.shiftl_mul_pow2 by lia.
  change (2 ^ 16) with 65536. apply wrap_small. rewrite modulus64. lia.
Qed.

Lemma alloc_into_wp : forall M F s st kp n hp w (P : state -> list val -> Prop),
  nth_error (wm_funcs M) 0 = Some alloc -> arena (s_globals s) (s_mem s) hp ->
  nth_error (s_locals s) kp = Some w -> typeof w = I32 ->
  (forall s', s_locals s' = lset (s_locals s) kp [V32 (Z.of_N hp)] ->
     arena (s_globals s') (s_mem s') (hp + n) -> tl (s_globals s') = tl (s_globals s) ->
     same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) -> P s' st) ->
  wp M (exec F M) (alloc_into n kp) s st P.
Proof.
  intros M F [ls g m] st kp n hp w P Hf A Ew Tw HP. unfold alloc_into.
  destruct (N.ltb_spec n (2 ^ 32)) as [Hn | Hn]; [| apply wp_trap].
  pose proof A as [g' [Eg [Hle [H8 [H32 Hpg]]]]]. cbn [s_globals s_mem s_locals] in *. subst g.
  assert (Hk : (kp < length ls)%nat) by (apply nth_error_Some; congruence).
  unfold mem_size, page_size, max_pages in *.
  assert (Ehp32 : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ehp64 : wrap I64 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; rewrite modulus64; lia).
  assert (En32 : wrap I32 (Z.of_N n) = Z.of_N n) by (apply wrap_small; rewrite modulus32; lia).
  assert (En64 : wrap I64 (Z.of_N n) = Z.of_N n) by (apply wrap_small; rewrite modulus64; lia).
  assert (Es64 : wrap I64 (Z.of_N hp + Z.of_N n) = Z.of_N hp + Z.of_N n) by (apply wrap_small; rewrite modulus64; lia).
  assert (Ep32 : wrap I32 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m)) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ep64 : wrap I64 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m)) by (apply wrap_small; rewrite modulus64; lia).
  assert (E16 : wrap I64 16 = 16) by reflexivity.
  assert (Esh : wrap I64 (Z.shiftl (Z.of_N (mem_pages m)) (16 mod width I64)) = Z.of_N (mem_pages m) * 65536) by (apply shl16; lia).
  assert (Esh2 : wrap I64 (Z.of_N (mem_pages m) * 65536) = Z.of_N (mem_pages m) * 65536)
    by (apply wrap_small; rewrite modulus64; lia).
  apply wp_cons. cbn [step exec_basic nth_error].
  apply wp_lset with (w := w); [exact Ew | exact Tw |]. cbn [with_locals s_locals s_globals s_mem].
  apply wp_lget with (w := V32 (Z.of_N hp)); [cbn [s_locals]; apply nth_error_lset1_same, Hk |].
  do 8 (apply wp_cons; cbn [step exec_basic as_t eval_bin eval_rel mkval bool_val s_mem s_locals s_globals with_locals];
        repeat (first [rewrite Ehp32 | rewrite Ehp64 | rewrite En64 | rewrite Es64 | rewrite Ep32 | rewrite Ep64
                      | rewrite E16 | rewrite Esh | rewrite Esh2 | rewrite wrap64_wrap])).
  apply wp_if. rewrite ?wrap32_b01.
  destruct (Z.leb_spec (Z.of_N (mem_pages m) * 65536) (Z.of_N hp + Z.of_N n)) as [Hg | Hg]; cbn [Z.eqb Pos.eqb].
  - (* through [alloc] *)
    apply wp_cons. cbn [step exec_basic mkval]. rewrite En32.
    apply wp_cons.
    set (s1 := with_locals (mk_state ls (V32 (Z.of_N hp) :: g') m) (lset ls kp [V32 (Z.of_N hp)])).
    assert (A1 : arena (s_globals s1) (s_mem s1) hp) by exact A.
    pose proof (alloc_spec M F s1 (Z.of_N n) [] hp Hf A1 ltac:(lia)) as Ha.
    destruct (step M (exec F M) (ICall 0) s1 [V32 (Z.of_N n)]) as [s2 st2 | | | |]; try exact I; try contradiction.
    destruct Ha as [-> [Hl2 [A2 [T2 [Sb2 Ms2]]]]].
    apply wp_lset with (w := V32 (Z.of_N hp)).
    { rewrite Hl2. cbn [s1 s_locals with_locals]. apply nth_error_lset1_same, Hk. }
    { reflexivity. }
    apply wp_nil. split; [reflexivity |]. apply wp_nil. apply HP.
    + cbn [with_locals s_locals]. rewrite Hl2. cbn [s1 s_locals with_locals]. apply lset1_twice, Hk.
    + cbn [with_locals s_globals s_mem]. rewrite N2Z.id in A2. exact A2.
    + cbn [with_locals s_globals]. rewrite T2. reflexivity.
    + cbn [with_locals s_mem]. intros x Hx. apply Sb2. cbn [s1 s_mem with_locals]. unfold mem_size, page_size. lia.
  - (* the inline bump *)
    assert (Es32 : wrap I32 (Z.of_N hp + Z.of_N n) = Z.of_N hp + Z.of_N n) by (apply wrap_small; rewrite modulus32; lia).
    apply wp_lget with (w := V32 (Z.of_N hp)); [cbn [s_locals]; apply nth_error_lset1_same, Hk |].
    do 3 (apply wp_cons; cbn [step exec_basic as_t eval_bin mkval set_val vt_eqb typeof s_globals with_globals with_locals];
          repeat (first [rewrite Ehp32 | rewrite En32 | rewrite Es32 | rewrite wrap32_wrap])).
    apply wp_nil. split; [reflexivity |]. apply wp_nil. apply HP.
    + reflexivity.
    + exists g'. cbn [s_globals s_mem with_globals with_locals]. split; [rewrite N2Z.inj_add; reflexivity |]. unfold mem_size, page_size, max_pages. change (2 ^ 32)%N with 4294967296%N in *. repeat split; lia.
    + reflexivity.
    + intros x _. reflexivity.
Qed.

(** ** Layout arithmetic *)

Lemma up_ge : forall k x, (k <> 0)%N -> (x <= up k x)%N.
Proof.
  intros k x Hk. unfold up. pose proof (N.div_mod (x + (k - 1)) k Hk). pose proof (N.mod_lt (x + (k - 1)) k Hk). nia.
Qed.

Lemma galign_pos : forall t, galign t <> 0%N.
Proof. intros t. destruct t; cbn; lia. Qed.

Lemma talign_pos : forall t, talign t <> 0%N.
Proof. intros t. destruct t; cbn; lia. Qed.

Lemma fend_ge : forall ts off, (off <= fend ts off)%N.
Proof.
  unfold fend. induction ts as [|t ts IH]; intros off; cbn [fold_left]; [lia |].
  specialize (IH (up (galign t) off + msize t)%N). pose proof (up_ge (galign t) off (galign_pos t)). lia.
Qed.

Lemma ty_end_ge : forall tys off, (off <= ty_end tys off)%N.
Proof.
  unfold ty_end. induction tys as [|t tys IH]; intros off; cbn [fold_left]; [lia |].
  specialize (IH (up (talign t) off + msize_ty t)%N). pose proof (up_ge (talign t) off (talign_pos t)). lia.
Qed.

(** ** Bytes moved *)

Definition Sh (m m' : N -> byte) (a d k : N) : Prop := forall i, (i < k)%N -> m' (d + i)%N = m (a + i)%N.

Lemma Sh_sub : forall m m' a d k o j, Sh m m' a d k -> (o + j <= k)%N -> Sh m m' (a + o) (d + o) j.
Proof. intros m m' a d k o j H L i Hi. rewrite <- !N.add_assoc. apply H. lia. Qed.

Lemma ld_shift : forall f g x y k, (forall i, (i < N.of_nat k)%N -> f (x + i)%N = g (y + i)%N) -> ld f x k = ld g y k.
Proof.
  intros f g x y k H. unfold ld. f_equal. revert x y H. induction k as [|k IH]; intros x y H; cbn [read_bytes]; [reflexivity |].
  f_equal.
  - specialize (H 0%N ltac:(lia)). rewrite !N.add_0_r in H. exact H.
  - apply IH. intros i Hi. replace (N.succ x + i)%N with (x + N.succ i)%N by lia.
    replace (N.succ y + i)%N with (y + N.succ i)%N by lia. apply H. lia.
Qed.

Lemma ld_sh : forall m m' a d k o j, Sh m m' a d k -> (o + N.of_nat j <= k)%N -> ld m' (d + o) j = ld m (a + o) j.
Proof. intros. apply ld_shift. intros i Hi. rewrite <- !N.add_assoc. apply H. lia. Qed.

Lemma ld_sh0 : forall m m' a d k j, Sh m m' a d k -> (N.of_nat j <= k)%N -> ld m' d j = ld m a j.
Proof. intros. rewrite <- (N.add_0_r d), <- (N.add_0_r a). eapply ld_sh; [exact H | lia]. Qed.

Ltac reloc_ld S :=
  unfold ldN in *;
  repeat match goal with
  | |- context [ld ?m' (?d + ?o)%N ?j] => rewrite (ld_sh _ m' _ d _ o j S) by (cbn; lia)
  | |- context [ld ?m' ?d ?j] => rewrite (ld_sh0 _ m' _ d _ j S) by (cbn; lia)
  end.

Lemma rmem_ty_reloc : forall t m m' lim lim' a d v, rmem_ty m lim t a v -> mono m m' lim lim' ->
  Sh m m' a d (msize_ty t) -> (d + msize_ty t <= lim')%N -> rmem_ty m' lim' t d v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe]; intros m m' lim lim' a d v H Hm S L;
    destruct v; cbn [rmem_ty msize_ty] in *; try contradiction; try exact I; unfold inb in *.
  - destruct H as [Hb E]. split; [lia |]. reloc_ld S. exact E.
  - destruct H as [Hr [Hb E]]. split; [exact Hr |]. split; [lia |]. reloc_ld S. exact E.
  - destruct H as [Hb [Hs E]]. split; [lia |]. reloc_ld S. split; [eapply str_at_mono; eauto | exact E].
  - destruct l as [|x [|y [|z l]]]; try contradiction. destruct H as [Hx Hy].
    pose proof (up_ge (talign tb) (msize_ty ta) (talign_pos tb)) as U1.
    pose proof (up_ge 8 (up (talign tb) (msize_ty ta) + msize_ty tb) ltac:(lia)) as U2.
    split.
    + eapply IHa; [exact Hx | exact Hm | | lia]. rewrite <- (N.add_0_r a), <- (N.add_0_r d). eapply Sh_sub; [exact S | lia].
    + eapply IHb; [exact Hy | exact Hm | eapply Sh_sub; [exact S | lia] | lia].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S.
    eapply sumb_mono; [exact Hm | intros; eapply rmem_ty_mono; eauto | intros; eapply rmem_ty_mono; eauto | exact Hs].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S.
    eapply sumb_mono; [exact Hm | intros; eapply rmem_ty_mono; eauto | intros; eapply rmem_ty_mono; eauto | exact Hs].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S.
    eapply cells_mono; [exact Hm | intros; eapply rmem_ty_mono; eauto | exact Hs].
Qed.

Lemma flds_ty_reloc : forall tys m m' lim lim' a d off l, flds_ty m lim tys a off l -> mono m m' lim lim' ->
  Sh m m' a d (ty_end tys off) -> (d + ty_end tys off <= lim')%N -> flds_ty m' lim' tys d off l.
Proof.
  induction tys as [|t tys IH]; intros m m' lim lim' a d off l H Hm S L; destruct l as [|x l]; cbn [flds_ty] in *; auto.
  destruct H as [Hx Hl]. unfold ty_end in S, L. cbn [fold_left] in S, L. fold (ty_end tys (up (talign t) off + msize_ty t)%N) in S, L.
  pose proof (ty_end_ge tys (up (talign t) off + msize_ty t)%N).
  split; [| eapply IH; eauto].
  eapply rmem_ty_reloc; [exact Hx | exact Hm | eapply Sh_sub; [exact S | lia] | lia].
Qed.

Lemma rmem_reloc : forall t m m' lim lim' a d v, rmem m lim t a v -> mono m m' lim lim' ->
  Sh m m' a d (msize t) -> (d + msize t <= lim')%N -> rmem m' lim' t d v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros m m' lim lim' a d v H Hm S L; destruct v; cbn [rmem msize] in *; try contradiction; try exact I; unfold inb in *.
  - destruct H as [Hb E]. split; [lia |]. reloc_ld S. exact E.
  - destruct H as [Hr [Hb E]]. split; [exact Hr |]. split; [lia |]. reloc_ld S. exact E.
  - destruct H as [Hb [Hs E]]. split; [lia |]. reloc_ld S. split; [eapply str_at_mono; eauto | exact E].
  - (* records *)
    fold (fend ts 0) in S, L. pose proof (up_ge 8 (fend ts 0) ltac:(lia)) as U.
    assert (G : forall off l, flds (rmem m lim) ts a off l -> Sh m m' a d (fend ts off) -> (d + fend ts off <= lim')%N ->
                  flds (rmem m' lim') ts d off l).
    { clear H S L U l. induction IHts as [|t ts Ht Hts IH]; intros off l1 H1 S1 L1; destruct l1 as [|x l1]; cbn [flds] in *; auto.
      destruct H1 as [Hx Hl]. unfold fend in S1, L1. cbn [fold_left] in S1, L1. fold (fend ts (up (galign t) off + msize t)%N) in S1, L1.
      pose proof (fend_ge ts (up (galign t) off + msize t)%N).
      split; [| eapply IH; eauto].
      eapply Ht; [exact Hx | exact Hm | eapply Sh_sub; [exact S1 | lia] | lia]. }
    apply G; [exact H | intros i Hi; apply S; lia | lia].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S.
    eapply sumb_mono; [exact Hm | intros; eapply rmem_mono; eauto | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S.
    eapply sumb_mono; [exact Hm | intros; eapply rmem_mono; eauto | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S. eapply cells_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S. eapply arr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S. eapply arr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S. eapply arr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hb Hs]. split; [lia |]. reloc_ld S. eapply hdr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [gs [Hr Hf]]. exists gs. split; [exact Hr |].
    pose proof (up_ge 8 (ty_end tys 0) ltac:(lia)) as U.
    eapply flds_ty_reloc; [exact Hf | exact Hm | intros i Hi; apply S; lia | lia].
Qed.

(** ** Stores *)

(** The bytes [store_at] writes for the flat value [ws] of type [t] (a
    record's are copied from where it is). *)
Definition fbytes (m : N -> byte) (t : gty) (ws : list val) : list byte :=
  match t, ws with
  | YB, [V32 z] => le_bytes 4 (wrap I32 z)
  | YI, [V64 z] => le_bytes 8 (wrap I64 z)
  | (YS | YA _ | YV _), [V32 a; V32 b] => le_bytes 4 (wrap I32 a) ++ le_bytes 4 (wrap I32 b)
  | (YT _ | YRaw _), [V32 q] => read_bytes m (Z.to_N (wrap I32 q)) (N.to_nat (msize t))
  | (YSum _ _ | YL _ | YRef _), [V32 q] => le_bytes 4 (wrap I32 q)
  | _, _ => []
  end.

Lemma read_bytes_split : forall f a j k, read_bytes f a (j + k) = read_bytes f a j ++ read_bytes f (a + N.of_nat j) k.
Proof.
  intros f a j. revert a. induction j as [|j IH]; intros a k; cbn [read_bytes Nat.add app].
  - rewrite N.add_0_r. reflexivity.
  - rewrite IH. f_equal. f_equal. f_equal. lia.
Qed.

Lemma app_len_inj : forall {A} (a b c d : list A), length a = length c -> a ++ b = c ++ d -> a = c /\ b = d.
Proof.
  intros A a. induction a as [|x a IH]; intros b c d L E; destruct c as [|y c]; cbn in *; try discriminate; auto.
  injection E as -> E. injection L as L. destruct (IH _ _ _ L E) as [-> ->]. auto.
Qed.

Lemma read_copy : forall f d q n x, (d <= x < d + n)%N -> copy_bytes f d q n x = f (q + (x - d))%N.
Proof.
  intros f d q n x H. unfold copy_bytes.
  replace ((d <=? x)%N && (x <? d + n)%N) with true by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
  reflexivity.
Qed.

Lemma copy_out : forall f d q n x, (x < d \/ d + n <= x)%N -> copy_bytes f d q n x = f x.
Proof.
  intros f d q n x H. unfold copy_bytes.
  destruct ((d <=? x)%N && (x <? d + n)%N) eqn:E; [| reflexivity].
  apply andb_true_iff in E as [E1 E2]. apply N.leb_le in E1. apply N.ltb_lt in E2. lia.
Qed.

Lemma read_bytes_copy : forall f d q n, read_bytes (copy_bytes f d q n) d (N.to_nat n) = read_bytes f q (N.to_nat n).
Proof.
  intros f d q n. apply nth_ext with (d := x00) (d' := x00); [rewrite !read_bytes_length; reflexivity |].
  intros i Hi. rewrite read_bytes_length in Hi. rewrite !read_bytes_nth by exact Hi.
  rewrite read_copy by lia. f_equal. lia.
Qed.

Lemma wp_store32 : forall M run off rest s a z st P, 0 <= a < 2 ^ 32 -> (Z.to_N a + off + 4 <= mem_size (s_mem s))%N ->
  wp M run rest (with_mem s (mk_mem (write_bytes (mem_bytes (s_mem s)) (Z.to_N a + off) (le_bytes 4 (wrap I32 z))) (mem_pages (s_mem s)))) st P ->
  wp M run (IStore I32 None off :: rest) s (V32 z :: V32 a :: st) P.
Proof.
  intros M run off rest s a z st P Ha Hb H. apply wp_cons. cbn [step exec_basic exec_store as_t access_width].
  rewrite (wrap_small I32 a) by (rewrite modulus32; lia). unfold in_bounds.
  replace ((Z.to_N a + off + N.of_nat 4 <=? mem_size (s_mem s))%N) with true by (symmetry; apply N.leb_le; lia).
  exact H.
Qed.

Lemma wp_store64 : forall M run off rest s a z st P, 0 <= a < 2 ^ 32 -> (Z.to_N a + off + 8 <= mem_size (s_mem s))%N ->
  wp M run rest (with_mem s (mk_mem (write_bytes (mem_bytes (s_mem s)) (Z.to_N a + off) (le_bytes 8 (wrap I64 z))) (mem_pages (s_mem s)))) st P ->
  wp M run (IStore I64 None off :: rest) s (V64 z :: V32 a :: st) P.
Proof.
  intros M run off rest s a z st P Ha Hb H. apply wp_cons. cbn [step exec_basic exec_store as_t access_width].
  rewrite (wrap_small I32 a) by (rewrite modulus32; lia). unfold in_bounds.
  replace ((Z.to_N a + off + N.of_nat 8 <=? mem_size (s_mem s))%N) with true by (symmetry; apply N.leb_le; lia).
  exact H.
Qed.

Lemma lslice_at : forall ls k n i w, nth_error (lslice ls k n) i = Some w -> nth_error ls (k + i) = Some w.
Proof.
  intros ls k n i w H. unfold lslice in H. rewrite nth_error_firstn in H. destruct (i <? n)%nat; [| discriminate].
  rewrite nth_error_skipn in H. rewrite <- H. f_equal; lia.
Qed.

Lemma read_write1 : forall f a k z, read_bytes (write_bytes f a (le_bytes k z)) a k = le_bytes k z.
Proof. intros. pose proof (read_write_same f a (le_bytes k z)) as H. rewrite le_bytes_length in H. exact H. Qed.


(** The post of one store: the stack and locals and globals kept, only
    the bytes of the place changed, the place holding [bs]. *)
Definition spost (s : state) (st : list val) (a k : N) (bs : list byte) (s' : state) (st' : list val) : Prop :=
  st' = st /\ s_locals s' = s_locals s /\ s_globals s' = s_globals s /\ mem_pages (s_mem s') = mem_pages (s_mem s) /\
  (forall x, (x < a \/ a + k <= x)%N -> mem_bytes (s_mem s') x = mem_bytes (s_mem s) x) /\
  read_bytes (mem_bytes (s_mem s')) a (N.to_nat k) = bs.

Lemma store1_wp : forall M run kp k off s st p z lim,
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> nth_error (s_locals s) k = Some (V32 z) ->
  (p + off + 4 <= lim)%N -> (lim <= mem_size (s_mem s))%N -> (lim < 2 ^ 32)%N ->
  wp M run [ILocalGet kp; ILocalGet k; IStore I32 None off] s st (spost s st (p + off) 4 (le_bytes 4 (wrap I32 z))).
Proof.
  intros M run kp k off [ls g m] st p z lim Hkp Hk Hb Hm H32. cbn [s_locals s_mem] in *.
  apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |]. apply wp_lget with (w := V32 z); [exact Hk |].
  apply wp_store32; [lia | cbn [s_mem]; rewrite N2Z.id; lia |]. rewrite N2Z.id. apply wp_nil.
  unfold spost. cbn [with_mem s_mem s_locals s_globals mem_bytes mem_pages].
  repeat split; [intros x Hx; apply write_bytes_out; rewrite le_bytes_length; cbn; lia | apply read_write1].
Qed.

Lemma store64_wp : forall M run kp k off s st p z lim,
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> nth_error (s_locals s) k = Some (V64 z) ->
  (p + off + 8 <= lim)%N -> (lim <= mem_size (s_mem s))%N -> (lim < 2 ^ 32)%N ->
  wp M run [ILocalGet kp; ILocalGet k; IStore I64 None off] s st (spost s st (p + off) 8 (le_bytes 8 (wrap I64 z))).
Proof.
  intros M run kp k off [ls g m] st p z lim Hkp Hk Hb Hm H32. cbn [s_locals s_mem] in *.
  apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |]. apply wp_lget with (w := V64 z); [exact Hk |].
  apply wp_store64; [lia | cbn [s_mem]; rewrite N2Z.id; lia |]. rewrite N2Z.id. apply wp_nil.
  unfold spost. cbn [with_mem s_mem s_locals s_globals mem_bytes mem_pages].
  repeat split; [intros x Hx; apply write_bytes_out; rewrite le_bytes_length; cbn; lia | apply read_write1].
Qed.

Lemma store2_wp : forall M run kp k off s st p z1 z2 lim,
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> nth_error (s_locals s) k = Some (V32 z1) ->
  nth_error (s_locals s) (S k) = Some (V32 z2) ->
  (p + off + 8 <= lim)%N -> (lim <= mem_size (s_mem s))%N -> (lim < 2 ^ 32)%N ->
  wp M run [ILocalGet kp; ILocalGet k; IStore I32 None off; ILocalGet kp; ILocalGet (S k); IStore I32 None (off + 4)] s st
    (spost s st (p + off) 8 (le_bytes 4 (wrap I32 z1) ++ le_bytes 4 (wrap I32 z2))).
Proof.
  intros M run kp k off [ls g m] st p z1 z2 lim Hkp Hk Hk' Hb Hm H32. cbn [s_locals s_mem] in *.
  apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |]. apply wp_lget with (w := V32 z1); [exact Hk |].
  apply wp_store32; [lia | cbn [s_mem]; rewrite N2Z.id; lia |].
  apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |]. apply wp_lget with (w := V32 z2); [exact Hk' |].
  apply wp_store32; [lia | cbn [s_mem with_mem mem_pages]; rewrite N2Z.id; unfold mem_size in *; cbn [mem_pages]; lia |].
  rewrite !N2Z.id. apply wp_nil. unfold spost. cbn [with_mem s_mem s_locals s_globals mem_bytes mem_pages].
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split.
  - intros x Hx. rewrite !write_bytes_out by (rewrite le_bytes_length; cbn; lia). reflexivity.
  - change (N.to_nat 8) with (4 + 4)%nat. rewrite read_bytes_split. f_equal.
    + rewrite read_write_out by (rewrite le_bytes_length; cbn; lia). apply read_write1.
    + replace (p + off + N.of_nat 4)%N with (p + (off + 4))%N by lia. apply read_write1.
Qed.

Lemma copy_wp : forall M run kp k off n s st p q lim,
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> nth_error (s_locals s) k = Some (V32 q) -> 0 <= q < 2 ^ 32 ->
  (p + off + n <= lim)%N -> (lim <= mem_size (s_mem s))%N -> (lim < 2 ^ 32)%N ->
  wp M run [ILocalGet kp; IConst I32 (Z.of_N off); IBin I32 BAdd; ILocalGet k; IConst I32 (Z.of_N n); IMemCopy] s st
    (spost s st (p + off) n (read_bytes (mem_bytes (s_mem s)) (Z.to_N q) (N.to_nat n))).
Proof.
  intros M run kp k off n [ls g m] st p q lim Hkp Hk Hq Hb Hm H32. cbn [s_locals s_mem] in *.
  assert (Eoff : wrap I32 (Z.of_N off) = Z.of_N off) by (apply wrap_small; rewrite modulus32; lia).
  assert (Epw : wrap I32 (Z.of_N p) = Z.of_N p) by (apply wrap_small; rewrite modulus32; lia).
  assert (Epo : wrap I32 (Z.of_N p + Z.of_N off) = Z.of_N p + Z.of_N off) by (apply wrap_small; rewrite modulus32; lia).
  assert (En : wrap I32 (Z.of_N n) = Z.of_N n) by (apply wrap_small; rewrite modulus32; lia).
  assert (Eq : wrap I32 q = q) by (apply wrap_small; rewrite modulus32; lia).
  apply wp_lget with (w := V32 (Z.of_N p)); [exact Hkp |].
  apply wp_cons. cbn [step exec_basic mkval]. rewrite Eoff.
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite Epw, Eoff, Epo.
  apply wp_lget with (w := V32 q); [exact Hk |].
  apply wp_cons. cbn [step exec_basic mkval]. rewrite En.
  assert (Epo' : wrap I32 (Z.of_N (p + off)) = Z.of_N (p + off)) by (apply wrap_small; rewrite modulus32; lia).
  apply wp_cons. cbn [step exec_basic s_mem]. rewrite ?En, ?Eq, ?Epo, <- ?N2Z.inj_add, ?Epo', !N2Z.id.
  destruct (in_bounds m (Z.to_N q) n); [rewrite andb_true_r | rewrite andb_false_r; exact I].
  unfold in_bounds.
  replace ((p + off + n <=? mem_size m)%N) with true by (symmetry; apply N.leb_le; lia).
  apply wp_nil. unfold spost. cbn [with_mem s_mem s_locals s_globals mem_bytes mem_pages].
  repeat split; [intros x Hx; apply copy_out; lia | apply read_bytes_copy].
Qed.

Lemma store_at_wp : forall M run kp off t k s st ws v hp p lim,
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) ->
  lslice (s_locals s) k (nflat t) = ws -> rflat (mem_bytes (s_mem s)) hp t ws v ->
  (p + off + msize t <= lim)%N -> (lim <= mem_size (s_mem s))%N -> (lim < 2 ^ 32)%N ->
  wp M run (store_at kp off t k) s st (spost s st (p + off) (msize t) (fbytes (mem_bytes (s_mem s)) t ws)).
Proof.
  intros M run kp off t k s st ws v hp p lim Hkp Hws Hr Hb Hm H32.
  assert (At : forall i w, nth_error ws i = Some w -> nth_error (s_locals s) (k + i) = Some w)
    by (intros i w E; subst ws; eapply lslice_at; exact E).
  assert (At0 : forall w, nth_error ws 0 = Some w -> nth_error (s_locals s) k = Some w)
    by (intros w E; rewrite <- (Nat.add_0_r k); apply At, E).
  assert (At1 : forall w, nth_error ws 1 = Some w -> nth_error (s_locals s) (S k) = Some w)
    by (intros w E; rewrite <- (Nat.add_1_r k); apply At, E).
  destruct t; cbn [rflat] in Hr;
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    try contradiction; unfold store_at; cbn [fbytes msize] in *.
  all: try (apply wp_nil; unfold spost; repeat split; auto; fail).
  all: try (eapply store1_wp; [exact Hkp | apply At0; reflexivity | | exact Hm | exact H32]; lia).
  all: try (eapply store64_wp; [exact Hkp | apply At0; reflexivity | | exact Hm | exact H32]; lia).
  all: try (eapply store2_wp; [exact Hkp | apply At0; reflexivity | apply At1; reflexivity | | exact Hm | exact H32]; lia).
  all: try (destruct Hr as [Hq _]; match type of Hq with 0 <= ?q < _ => rewrite (wrap_small I32 q) by (rewrite modulus32; lia) end;
            eapply copy_wp; [exact Hkp | apply At0; reflexivity | exact Hq | | exact Hm | exact H32]; lia).
Qed.

(** ** A place holding the bytes of a flat value holds the value *)

Lemma read_sh : forall mc mf q a k, read_bytes mf a (N.to_nat k) = read_bytes mc q (N.to_nat k) -> Sh mc mf q a k.
Proof.
  intros mc mf q a k E i Hi.
  pose proof (f_equal (fun l => nth (N.to_nat i) l x00) E) as E'. cbn beta in E'.
  rewrite !read_bytes_nth in E' by lia. rewrite !N2Nat.id in E'. exact E'.
Qed.

Lemma ld_bytes : forall m a k bs, read_bytes m a k = bs -> ld m a k = le_Z bs.
Proof. intros m a k bs E. unfold ld. rewrite E. reflexivity. Qed.

Lemma le4 : forall z, 0 <= z < 2 ^ 32 -> le_Z (le_bytes 4 (wrap I32 z)) = z.
Proof.
  intros z H. rewrite le_Z_le_bytes, (wrap_small I32 z) by (rewrite modulus32; lia). apply Z.mod_small. cbn. lia.
Qed.

Lemma le8 : forall z, le_Z (le_bytes 8 (wrap I64 z)) = wrap I64 z.
Proof. intros z. rewrite le_Z_le_bytes. unfold wrap, modulus. cbn [width]. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). apply Z.mod_mod. lia. Qed.

Lemma rmem_bytes : forall t mc mf hp lim a ws v, rflat mc hp t ws v ->
  (forall x, (x < hp)%N -> mf x = mc x) -> (hp <= lim)%N -> (lim < 2 ^ 32)%N -> (a + msize t <= lim)%N ->
  read_bytes mf a (N.to_nat (msize t)) = fbytes mc t ws -> rmem mf lim t a v.
Proof.
  intros t mc mf hp lim a ws v Hr Hs Hl H32 Ha E.
  assert (Hm : mono mc mf hp lim) by (split; [intros x Hx; apply Hs, Hx | exact Hl]).
  assert (Two : forall z1 z2, 0 <= z1 < 2 ^ 32 -> 0 <= z2 < 2 ^ 32 ->
            read_bytes mf a (N.to_nat 8) = le_bytes 4 (wrap I32 z1) ++ le_bytes 4 (wrap I32 z2) ->
            ld mf a 4 = z1 /\ ld mf (a + 4)%N 4 = z2).
  { intros z1 z2 H1 H2 E2. change (N.to_nat 8) with (4 + 4)%nat in E2. rewrite read_bytes_split in E2.
    apply app_len_inj in E2 as [E3 E4]; [| rewrite read_bytes_length, le_bytes_length; reflexivity].
    replace (a + N.of_nat 4)%N with (a + 4)%N in E4 by lia.
    rewrite (ld_bytes _ _ _ _ E3), (ld_bytes _ _ _ _ E4), !le_Z_le_bytes, !(wrap_small I32) by (rewrite modulus32; lia).
    split; apply Z.mod_small; cbn; lia. }
  destruct t; cbn [rflat] in Hr;
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    try contradiction; cbn [fbytes msize rmem] in *; unfold inb, ldN in *;
    try change (N.to_nat 4) with 4%nat in E; try change (N.to_nat 8) with 8%nat in E.
  (* unit *)
  all: try exact I.
  (* bool *)
  all: try (match goal with Hz : ?z = (if ?b then 1 else 0) |- _ => subst z end;
            split; [lia |]; rewrite (ld_bytes _ _ _ _ E), le4 by (destruct b; cbn; lia); reflexivity).
  (* int *)
  all: try (match goal with Hz : in_range ?n = true /\ ?z = wrap I64 ?n |- _ => destruct Hz as [Hn ->] end;
            split; [assumption |]; split; [lia |]; rewrite (ld_bytes _ _ _ _ E), le8, wrap64_wrap; reflexivity).
  (* string *)
  all: try (match goal with Hz : 0 <= ?q < 2 ^ 32 /\ ?n = Z.of_nat (String.length ?s0) /\ str_at _ _ _ _ |- _ =>
              destruct Hz as [Hq [-> Hst]];
              pose proof Hst as [Hin _]; unfold inb in Hin;
              destruct (Two q (Z.of_nat (String.length s0)) Hq ltac:(lia) E) as [E1 E2]; rewrite E1, E2;
              split; [lia |]; split; [eapply str_at_mono; [exact Hm | exact Hst] | reflexivity] end).
  (* arrays *)
  all: try (match goal with Hz : 0 <= ?q < 2 ^ 32 /\ 0 <= ?c < 2 ^ 32 /\ _ |- _ => destruct Hz as [Hq [Hc Har]] end;
            destruct (Two _ _ Hq Hc E) as [E1 E2]; rewrite E1, E2;
            split; [lia |]; eapply arr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Har]).
  (* records *)
  all: try (match goal with Hz : 0 <= ?q < 2 ^ 32 /\ _ |- _ => destruct Hz as [Hq Hrec] end;
            rewrite (wrap_small I32) in E by (rewrite modulus32; lia);
            match goal with
            | |- flds (rmem ?mm ?ll) ?ts ?aa 0%N ?vv => change (rmem mm ll (YT ts) aa (GT vv))
            | |- exists gs, raw_row ?tys ?l gs /\ flds_ty ?mm ?ll ?tys ?aa 0%N gs => change (rmem mm ll (YRaw tys) aa (GL l))
            end;
            eapply rmem_reloc; [ | exact Hm | apply read_sh; exact E | exact Ha ]; cbn [rmem]; exact Hrec).
  (* a pointer *)
  all: try (match goal with Hz : 0 <= ?q < 2 ^ 32 /\ _ |- _ => destruct Hz as [Hq Hp] end;
            rewrite (ld_bytes _ _ _ _ E), le4 by exact Hq; split; [lia |];
            first [ eapply sumb_mono; [exact Hm | intros; eapply rmem_mono; eauto | intros; eapply rmem_mono; eauto | exact Hp]
                  | eapply cells_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hp]
                  | eapply hdr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hp] ]).
Qed.

(** ** Building a block: a sum block or a list cell *)

Lemma arena_pages : forall g m m' hp, arena g m hp -> mem_pages m' = mem_pages m -> arena g m' hp.
Proof. intros g m m' hp [g' [E [L [H8 [H32 P]]]]] Ep. exists g'. unfold mem_size in *. rewrite Ep. auto. Qed.

Lemma store_at_cont : forall M run kp off t k s st ws v hp p lim (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) ->
  lslice (s_locals s) k (nflat t) = ws -> rflat (mem_bytes (s_mem s)) hp t ws v ->
  (p + off + msize t <= lim)%N -> (lim <= mem_size (s_mem s))%N -> (lim < 2 ^ 32)%N ->
  (forall m', mem_pages m' = mem_pages (s_mem s) ->
     (forall x, (x < p + off \/ p + off + msize t <= x)%N -> mem_bytes m' x = mem_bytes (s_mem s) x) ->
     read_bytes (mem_bytes m') (p + off) (N.to_nat (msize t)) = fbytes (mem_bytes (s_mem s)) t ws ->
     Q (with_mem s m') st) ->
  wp M run (store_at kp off t k) s st Q.
Proof.
  intros M run kp off t k s st ws v hp p lim Q Hkp Hws Hr Hb Hm H32 HQ.
  eapply wp_mono; [| eapply store_at_wp; eauto].
  intros [ls' g' m'] st' [-> [Hl [Hg [Hp [Ho Hrd]]]]]. destruct s as [ls g m]. cbn in *. subst. apply HQ; auto.
Qed.

(** [i] pushes the block's first word [z] (the sum's tag, the cell's
    next); the payload of type [t] is in locals [k ..]; the block is at
    [hp], just allocated. *)
Lemma blk_ok : forall M run kp k t i z s st ws v hp (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N hp)) ->
  step M run i s (V32 (Z.of_N hp) :: st) = ONormal s (V32 z :: V32 (Z.of_N hp) :: st) -> 0 <= z < 2 ^ 32 ->
  lslice (s_locals s) k (nflat t) = ws -> rflat (mem_bytes (s_mem s)) hp t ws v ->
  arena (s_globals s) (s_mem s) (hp + (payload + msize t)) ->
  (forall m', mem_pages m' = mem_pages (s_mem s) -> (forall x, (x < hp)%N -> mem_bytes m' x = mem_bytes (s_mem s) x) ->
     ld (mem_bytes m') hp 4 = z -> rmem (mem_bytes m') (hp + (payload + msize t)) t (hp + payload) v ->
     Q (with_mem s m') (V32 (Z.of_N hp) :: st)) ->
  wp M run ([ILocalGet kp; i; IStore I32 None 0] ++ store_at kp payload t k ++ [ILocalGet kp]) s st Q.
Proof.
  intros M run kp k t i z [ls g m] st ws v hp Q Hkp Hi Hz Hws Hr A HQ. cbn [s_locals s_globals s_mem] in *.
  pose proof A as [g' [Eg [Hle [H8 [H32 Hpg]]]]]. unfold payload in *.
  cbn [app]. apply wp_lget with (w := V32 (Z.of_N hp)); [exact Hkp |].
  apply wp_cons. rewrite Hi.
  apply wp_store32; [lia | cbn [s_mem]; rewrite N2Z.id; lia |]. rewrite N2Z.id, N.add_0_r.
  set (m1 := mk_mem (write_bytes (mem_bytes m) hp (le_bytes 4 (wrap I32 z))) (mem_pages m)).
  assert (S1 : forall x, (x < hp)%N -> mem_bytes m1 x = mem_bytes m x)
    by (intros x Hx; apply write_bytes_out; left; exact Hx).
  rewrite <- app_nil_r with (l := store_at kp 8 t k ++ [ILocalGet kp]), <- app_assoc. cbn [app].
  apply wp_app.
  eapply store_at_cont with (p := hp) (lim := (hp + (8 + msize t))%N) (hp := hp) (v := v) (ws := ws).
  - exact Hkp.
  - exact Hws.
  - eapply rflat_mono; [| exact Hr]. split; [intros x Hx; apply S1, Hx | lia].
  - lia.
  - cbn [with_mem s_mem]. unfold m1, mem_size in *. cbn [mem_pages]. lia.
  - exact H32.
  - intros m' Hp' Ho Hrd. cbn [with_mem s_mem s_locals] in *.
    apply wp_lget with (w := V32 (Z.of_N hp)); [exact Hkp |]. apply wp_nil.
    replace (with_mem (with_mem (mk_state ls g m) m1) m') with (with_mem (mk_state ls g m) m') by reflexivity.
    apply HQ.
    + rewrite Hp'. reflexivity.
    + intros x Hx. rewrite Ho by lia. apply S1, Hx.
    + rewrite (ld_ext _ (mem_bytes m1)) by (intros j Hj; apply Ho; lia).
      unfold m1. cbn [mem_bytes]. rewrite ld_write. rewrite (wrap_small I32 z) by (rewrite modulus32; lia).
      apply Z.mod_small. cbn. lia.
    + eapply rmem_bytes with (hp := hp); [| | | | | exact Hrd].
      * eapply rflat_mono; [| exact Hr]. split; [intros x Hx; apply S1, Hx | lia].
      * intros x Hx. apply Ho. lia.
      * lia.
      * lia.
      * lia.
Qed.

(** ** Loads *)

Lemma rmem_ty_anywhere : forall t m lim a v, rmem_ty m lim t a v -> (lim <= a)%N -> forall a', rmem_ty m lim t a' v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe]; intros m lim a v H L a';
    destruct v; cbn [rmem_ty] in *; try contradiction; try exact I; unfold inb in *.
  - destruct H as [Hb _]. lia.
  - destruct H as [_ [Hb _]]. lia.
  - destruct H as [Hb _]. lia.
  - destruct l as [|x [|y [|z l]]]; try contradiction. destruct H as [Hx Hy].
    split; [eapply IHa; [exact Hx | lia] | eapply IHb; [exact Hy | lia]].
  - destruct H as [Hb _]. lia.
  - destruct H as [Hb _]. lia.
  - destruct H as [Hb _]. lia.
Qed.

Lemma flds_ty_anywhere : forall tys m lim a off l, flds_ty m lim tys a off l -> (lim <= a)%N -> forall a', flds_ty m lim tys a' off l.
Proof.
  induction tys as [|t tys IH]; intros m lim a off l H L a'; destruct l as [|x l]; cbn [flds_ty] in *; auto.
  destruct H as [Hx Hl]. split; [eapply rmem_ty_anywhere; [exact Hx | lia] | eapply IH; eauto].
Qed.

(** A value stored at or above the bound reads no byte, so it is at any
    address. *)
Lemma rmem_anywhere : forall t m lim a v, rmem m lim t a v -> (lim <= a)%N -> forall a', rmem m lim t a' v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros m lim a v H L a'; destruct v; cbn [rmem] in *; try contradiction; try exact I; unfold inb in *;
    try (destruct H as [Hb _]; lia); try (destruct H as [_ [Hb _]]; lia).
  - assert (G : forall off l, flds (rmem m lim) ts a off l -> flds (rmem m lim) ts a' off l).
    { clear H. induction IHts as [|t ts Ht Hts IH]; intros off l1 H1; destruct l1 as [|x l1]; cbn [flds] in *; auto.
      destruct H1 as [Hx Hl]. split; [eapply Ht; [exact Hx | lia] | apply IH, Hl]. }
    apply G, H.
  - destruct H as [gs [Hr Hf]]. exists gs. split; [exact Hr | eapply flds_ty_anywhere; [exact Hf | lia]].
Qed.


Print Assumptions alloc_into_wp.
Print Assumptions store_at_wp.
Print Assumptions rmem_bytes.
Print Assumptions rmem_reloc.
Print Assumptions blk_ok.
