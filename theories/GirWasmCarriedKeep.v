(** * One carried string: exact execution and copy/patch frame *)
From Stdlib Require Import ZArith NArith List Bool Lia String.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmAlloc GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmArith
  GirWasmTick GirWasmTickOut GirWasmFoot GirWasmFootUnion GirWasmFootOut
  GirWasmCarriedHdr.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition str_patch (m : N -> byte) (field dst src len : N) : N -> byte :=
  write_bytes (copy_bytes m dst src len) field (WasmSub.le_bytes 4 (Z.of_N dst)).

Definition keep_str_state (ks kl kd kf : nat) (o : N)
    (p d b g1 : Z) (s : state) : state :=
  let q := ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4 in
  let n := ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4 in
  let s1 := setl s ks (V32 q) in
  if g1 <=? q then
    let s2 := setl s1 kl (V32 n) in
    if n <=? b - d then
      setl (with_mem s2 (mk_mem
        (str_patch (mem_bytes (s_mem s)) (Z.to_N p + o) (Z.to_N d) (Z.to_N q) (Z.to_N n))
        (mem_pages (s_mem s)))) kd (V32 (d + n))
    else setl s2 kf (V32 1)
  else s1.

Ltac klvs :=
  match goal with
  | |- lv (with_mem ?s ?m) ?k ?v => change (lv s k v); klvs
  | |- lv (setl ?s ?k ?v) ?k _ => eapply lv_setl_same; klvs
  | |- lv (setl ?s ?k ?v) ?i _ => eapply lv_setl_other; [klvs | dk | klvs]
  | |- lv _ _ _ => eassumption
  end.
Ltac kget v := apply wp_lget' with (w := v); [klvs |].

(** A normal return has precisely this effect. Bounds on source bytes
    are unnecessary for this partial-correctness lemma: an invalid copy
    traps. [kd] is a cursor; global 1 changes only in cstep's final code. *)
Lemma keep_str_wp : forall M run kp ks kl kd kf o p d b g1 s st rest P zs zl zf,
  NoDup [0%nat; kp; ks; kl; kd; kf] ->
  lv s 0 (V32 b) -> lv s kp (V32 p) -> lv s ks (V32 zs) ->
  lv s kl (V32 zl) -> lv s kd (V32 d) -> lv s kf (V32 zf) ->
  nth_error (s_globals s) 1 = Some (V32 g1) ->
  0 <= p < 2 ^ 32 -> 0 <= g1 < 2 ^ 32 -> 0 <= d <= b -> b < 2 ^ 32 ->
  (Z.to_N p + o + 8 <= mem_size (s_mem s))%N ->
  wp M run rest (keep_str_state ks kl kd kf o p d b g1 s) st P ->
  wp M run (keep_str kp ks kl kd kf o ++ rest) s st P.
Proof.
  intros M run kp ks kl kd kf o p d b g1 s st rest P zs zl zf
    Nd K0 Kp Ks Kl Kd Kf G1 Rp Rg Db Rb Hb W.
  set (q := ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4).
  set (n := ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4).
  assert (Rq : 0 <= q < 2 ^ 32) by apply ld4_range.
  assert (Rn : 0 <= n < 2 ^ 32) by apply ld4_range.
  assert (Eq : wrap I32 q = q) by (apply wrap_small; rewrite modulus32; exact Rq).
  assert (En : wrap I32 n = n) by (apply wrap_small; rewrite modulus32; exact Rn).
  assert (Eg : wrap I32 g1 = g1) by (apply wrap_small; rewrite modulus32; exact Rg).
  assert (Ed : wrap I32 d = d) by (apply wrap_small; rewrite modulus32; lia).
  assert (Eb : wrap I32 b = b) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ebd : wrap I32 (b - d) = b - d) by (apply wrap_small; rewrite modulus32; lia).
  unfold keep_str_state in W. fold q n in W.
  unfold keep_str. cbn [app]. kget (V32 p).
  apply wp_load32; [exact Rp | lia |]. fold q.
  apply (wp_lset' M run ks _ s st P (V32 q) (V32 zs) Ks eq_refl).
  kget (V32 q). apply wp_cons. cbn [step exec_basic]. rewrite setl_globals, G1.
  apply wp_cons. cbn [step exec_basic as_t eval_rel]. rewrite Eq, Eg.
  destruct (Z.leb g1 q) eqn:Hg.
  - apply wp_if_true. kget (V32 p).
    apply wp_load32; [exact Rp | rewrite setl_mem; lia |]. rewrite setl_mem.
    replace (Z.to_N p + (o + 4))%N with (Z.to_N p + o + 4)%N by lia. fold n.
    eapply wp_lset' with (w := V32 zl); [klvs | reflexivity |].
    kget (V32 n). kget (V32 b). kget (V32 d).
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite Eb, Ed, Ebd.
    apply wp_cons. cbn [step exec_basic as_t eval_rel]. rewrite En, !Ebd.
    destruct (Z.leb n (b - d)) eqn:Hfit.
    + apply Z.leb_le in Hfit.
      assert (Edn : wrap I32 (d + n) = d + n) by (apply wrap_small; rewrite modulus32; lia).
      apply wp_if_true. kget (V32 d). kget (V32 q). kget (V32 n).
      apply wp_cons. cbn [step exec_basic]. rewrite Ed, Eq, En, !setl_mem.
      destruct (in_bounds (s_mem s) (Z.to_N d) (Z.to_N n) &&
                in_bounds (s_mem s) (Z.to_N q) (Z.to_N n)) eqn:Hcopy; [| exact I].
      kget (V32 p). kget (V32 d).
      apply wp_store32; [exact Rp | unfold mem_size in *; cbn [with_mem s_mem mem_pages]; lia |].
      rewrite Ed. kget (V32 d). kget (V32 n).
      apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite Ed, En, !Edn.
      eapply wp_lset' with (w := V32 d); [klvs | reflexivity |].
      apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
      unfold str_patch in W. rewrite Z2N.id in W by lia. exact W.
    + apply wp_if_false. apply wp_cons. cbn [step exec_basic mkval].
      eapply wp_lset' with (w := V32 zf); [klvs | reflexivity |].
      apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity | exact W].
  - apply wp_if_false. apply wp_nil. split; [reflexivity | exact W].
Qed.

Lemma keep_str_globals : forall ks kl kd kf o p d b g1 s,
  s_globals (keep_str_state ks kl kd kf o p d b g1 s) = s_globals s.
Proof.
  intros. unfold keep_str_state. repeat destruct (Z.leb _ _); reflexivity.
Qed.

Lemma keep_str_pages : forall ks kl kd kf o p d b g1 s,
  mem_pages (s_mem (keep_str_state ks kl kd kf o p d b g1 s)) = mem_pages (s_mem s).
Proof.
  intros. unfold keep_str_state. repeat destruct (Z.leb _ _); reflexivity.
Qed.

Lemma str_patch_out : forall m field dst src len x,
  (x < field \/ field + 4 <= x)%N -> (x < dst \/ dst + len <= x)%N ->
  str_patch m field dst src len x = m x.
Proof. intros. unfold str_patch. rewrite write4_out by assumption. apply copy_out. assumption. Qed.

Lemma str_patch_pointer : forall m field dst src len,
  (dst < 2 ^ 32)%N -> ldN (str_patch m field dst src len) field = dst.
Proof.
  intros. unfold ldN, str_patch. rewrite ld_write4 by lia. apply N2Z.id.
Qed.

Lemma str_patch_bytes : forall m field dst src len,
  (dst + len <= field \/ field + 4 <= dst)%N ->
  read_bytes (str_patch m field dst src len) dst (N.to_nat len) =
  read_bytes m src (N.to_nat len).
Proof.
  intros m field dst src len H. unfold str_patch.
  rewrite read_write_out by (rewrite le_bytes_length; cbn; lia).
  apply read_bytes_copy.
Qed.

(** This frame includes the row's pointer slot, not just header+gap.
    Applying a two-region output frame without excluding the pointer
    slot would miss a real write below global 1. *)
Lemma str_patch_union : forall m field dst src len lim,
  agree_union field (field + 4) dst (dst + len) lim m (str_patch m field dst src len).
Proof. intros m field dst src len lim x Hx Hf Hd. apply str_patch_out; assumption. Qed.

Lemma str_patch_fsY : forall m field dst src len lim t ws v,
  yfree t = true -> fsY2 field (field + 4) dst (dst + len) m lim t ws v ->
  fsY2 field (field + 4) dst (dst + len) (str_patch m field dst src len) lim t ws v.
Proof. intros. eapply fsY_union; [exact H | apply str_patch_union | exact H0]. Qed.

Lemma str_patch_output : forall m field dst src len lim h tys rows,
  (h + 8 <= field \/ field + 4 <= h)%N ->
  (h + 8 <= dst \/ dst + len <= h)%N ->
  out_atF field (field + 4) dst (dst + len) m lim h tys rows ->
  out_atF field (field + 4) dst (dst + len) (str_patch m field dst src len) lim h tys rows.
Proof.
  intros m field dst src len lim h tys rows Hf Hd H.
  eapply out_atF_union_write; [apply str_patch_union | | exact H].
  intros x Hx. apply str_patch_out; lia.
Qed.

(** The patched string itself is preserved by value, although its pointer
    bytes change. This case cannot be justified by a byte-agreement frame. *)
Lemma str_patch_string : forall m lim lim' field dst txt,
  rmem m lim YS field (GS txt) ->
  (field + 8 <= lim')%N -> (dst + N.of_nat (String.length txt) <= lim')%N ->
  (dst < 2 ^ 32)%N ->
  (dst + N.of_nat (String.length txt) <= field \/ field + 8 <= dst)%N ->
  rmem (str_patch m field dst (ldN m field) (N.of_nat (String.length txt)))
    lim' YS field (GS txt).
Proof.
  intros m lim lim' field dst txt [Hb [[Hs Rs] El]] Hb' Hs' Rdst Dis.
  cbn [rmem]. rewrite str_patch_pointer by exact Rdst.
  split; [exact Hb' |]. split.
  - split; [exact Hs' |]. rewrite <- Rs.
    pose proof (str_patch_bytes m field dst (ldN m field)
      (N.of_nat (String.length txt)) ltac:(lia)) as E.
    rewrite Nat2N.id in E. exact E.
  - unfold str_patch. rewrite ld_write4_out by lia.
    rewrite <- El. apply ld_ext. intros x Hx. apply copy_out. lia.
Qed.

Lemma keep_str_cursor : forall kp ks kl kd kf o p d b g1 s zs zl zf,
  NoDup [0%nat; kp; ks; kl; kd; kf] ->
  lv s ks (V32 zs) -> lv s kl (V32 zl) -> lv s kd (V32 d) -> lv s kf (V32 zf) ->
  let q := ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4 in
  let n := ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4 in
  lv (keep_str_state ks kl kd kf o p d b g1 s) kd
    (V32 (if (g1 <=? q) && (n <=? b - d) then d + n else d)).
Proof.
  intros kp ks kl kd kf o p d b g1 s zs zl zf Nd Ks Kl Kd Kf.
  cbv zeta. unfold keep_str_state.
  repeat destruct (Z.leb _ _); cbn [andb]; klvs.
Qed.

Lemma keep_str_cursor_bound : forall kp ks kl kd kf o p d b g1 s zs zl zf,
  NoDup [0%nat; kp; ks; kl; kd; kf] ->
  lv s ks (V32 zs) -> lv s kl (V32 zl) -> lv s kd (V32 d) -> lv s kf (V32 zf) ->
  d <= b -> exists d', d <= d' <= b /\
    lv (keep_str_state ks kl kd kf o p d b g1 s) kd (V32 d').
Proof.
  intros kp ks kl kd kf o p d b g1 s zs zl zf Nd Ks Kl Kd Kf Db.
  pose proof (keep_str_cursor kp ks kl kd kf o p d b g1 s zs zl zf Nd Ks Kl Kd Kf) as H.
  cbv zeta in H. destruct ((g1 <=? ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4) &&
    (ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4 <=? b - d)) eqn:E.
  - apply andb_true_iff in E as [_ E]. apply Z.leb_le in E.
    pose proof (ld4_range (mem_bytes (s_mem s)) (Z.to_N p + o + 4)).
    eexists. split; [| exact H]. lia.
  - exists d. split; [lia | exact H].
Qed.

Timeout 300 Print Assumptions keep_str_wp.
Timeout 300 Print Assumptions keep_str_globals.
Timeout 300 Print Assumptions keep_str_pages.
Timeout 300 Print Assumptions str_patch_out.
Timeout 300 Print Assumptions str_patch_pointer.
Timeout 300 Print Assumptions str_patch_bytes.
Timeout 300 Print Assumptions str_patch_union.
Timeout 300 Print Assumptions str_patch_fsY.
Timeout 300 Print Assumptions str_patch_output.
Timeout 300 Print Assumptions str_patch_string.
Timeout 300 Print Assumptions keep_str_cursor.
Timeout 300 Print Assumptions keep_str_cursor_bound.
