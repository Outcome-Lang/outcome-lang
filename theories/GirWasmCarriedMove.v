(** * Exact execution of the carried row-buffer move *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmAlloc GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmArith
  GirWasmTickOut GirWasmCarriedHdr GirWasmCarriedKeep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition moved_bytes (m : N -> byte) (j : nat) (dst src n : N) : N -> byte :=
  write_bytes (write_bytes (copy_bytes m dst src n) (tab_hdr j) (le_bytes 4 (Z.of_N dst)))
    (tab_hdr j + 12) (le_bytes 4 0).

Definition move_tab_state (kp kq kd kf j : nat) (tys : list ty)
    (d b g1 : Z) (s : state) : state :=
  let h := tab_hdr j in
  let rs := Z.of_N (msize (YT (map ty_gty tys))) in
  let m := mem_bytes (s_mem s) in
  let p := ld m h 4 in
  let cnt := ld m (h + 4) 4 in
  let cap := ld m (h + 8) 4 in
  let s1 := setl s kp (V32 p) in
  if g1 <=? p then
    if cap * rs <=? b - d then
      setl (with_mem (setl s1 kq (V32 (cap * rs)))
        (mk_mem
          (write_bytes
            (write_bytes (copy_bytes m (Z.to_N d) (Z.to_N p) (Z.to_N (cnt * rs))) h (le_bytes 4 d))
            (h + 12) (le_bytes 4 0))
          (mem_pages (s_mem s)))) kd (V32 (d + cap * rs))
    else setl s1 kf (V32 1)
  else s1.

Lemma move_tab_wp : forall M run kp kq kd kf j tys d b g1 s st rest P zp zq zf,
  NoDup [0%nat; kp; kq; kd; kf] ->
  lv s 0 (V32 b) -> lv s kp (V32 zp) -> lv s kq (V32 zq) ->
  lv s kd (V32 d) -> lv s kf (V32 zf) ->
  nth_error (s_globals s) 1 = Some (V32 g1) ->
  0 <= g1 < 2 ^ 32 -> 0 <= d <= b -> b < 2 ^ 32 ->
  (tab_hdr j + 16 <= mem_size (s_mem s))%N -> (tab_hdr j < 2 ^ 32)%N ->
  (msize (YT (map ty_gty tys)) < 2 ^ 32)%N ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4 <= ld (mem_bytes (s_mem s)) (tab_hdr j + 8) 4 ->
  wp M run rest (move_tab_state kp kq kd kf j tys d b g1 s) st P ->
  wp M run (move_tab kp kq kd kf j tys ++ rest) s st P.
Proof.
  intros M run kp kq kd kf j tys d b g1 s st rest P zp zq zf
    Nd K0 Kp Kq Kd Kf G1 Rg Db Rb Hb Rh Rsz Hcc W.
  set (h := tab_hdr j) in *.
  set (rs := Z.of_N (msize (YT (map ty_gty tys)))) in *.
  set (p := ld (mem_bytes (s_mem s)) h 4).
  set (cnt := ld (mem_bytes (s_mem s)) (h + 4) 4) in *.
  set (cap := ld (mem_bytes (s_mem s)) (h + 8) 4) in *.
  assert (Rp : 0 <= p < 2 ^ 32) by apply ld4_range.
  assert (Rc : 0 <= cnt < 2 ^ 32) by apply ld4_range.
  assert (Ra : 0 <= cap < 2 ^ 32) by apply ld4_range.
  assert (Rrs : 0 <= rs < 2 ^ 32) by (unfold rs; lia).
  assert (Rmul : 0 <= cap * rs < 2 ^ 64).
  { split; [apply Z.mul_nonneg_nonneg; lia |].
    change (cap * rs < (2 ^ 32) * (2 ^ 32)). apply Z.mul_lt_mono_nonneg; lia. }
  assert (Lmul : 0 <= cnt * rs <= cap * rs).
  { split; [apply Z.mul_nonneg_nonneg; lia |]. apply Z.mul_le_mono_nonneg_r; lia. }
  assert (Eh : wrap I32 (Z.of_N h) = Z.of_N h) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ep : wrap I32 p = p) by (apply wrap_small; rewrite modulus32; exact Rp).
  assert (Ec : wrap I32 cnt = cnt) by (apply wrap_small; rewrite modulus32; exact Rc).
  assert (Ea : wrap I32 cap = cap) by (apply wrap_small; rewrite modulus32; exact Ra).
  assert (Eg : wrap I32 g1 = g1) by (apply wrap_small; rewrite modulus32; exact Rg).
  assert (Ed : wrap I32 d = d) by (apply wrap_small; rewrite modulus32; lia).
  assert (Eb : wrap I32 b = b) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ebd : wrap I32 (b - d) = b - d) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ers32 : wrap I32 rs = rs) by (apply wrap_small; rewrite modulus32; exact Rrs).
  assert (Ers64 : wrap I64 rs = rs) by (apply wrap_small; rewrite modulus64; lia).
  assert (Ea64 : wrap I64 cap = cap) by (apply wrap_small; rewrite modulus64; lia).
  assert (Eprod : wrap I64 (cap * rs) = cap * rs) by (apply wrap_small; rewrite modulus64; exact Rmul).
  assert (Ebd64 : wrap I64 (b - d) = b - d) by (apply wrap_small; rewrite modulus64; lia).
  unfold move_tab_state in W. fold h rs p cnt cap in W.
  unfold move_tab. fold h rs. cbn [app].
  apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
  apply wp_load32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id, N.add_0_r. fold p.
  apply (wp_lset' M run kp _ s st P (V32 p) (V32 zp) Kp eq_refl).
  kget (V32 p). apply wp_cons. cbn [step exec_basic]. rewrite setl_globals, G1.
  apply wp_cons. cbn [step exec_basic as_t eval_rel]. rewrite Ep, Eg.
  destruct (Z.leb g1 p) eqn:Ekeep.
  - apply wp_if_true. apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
    apply wp_load32; [lia | rewrite N2Z.id, setl_mem; lia |]. rewrite N2Z.id, setl_mem. fold cap.
    apply wp_cons. cbn [step exec_basic]. rewrite Ea.
    apply wp_cons. cbn [step exec_basic mkval]. rewrite Ers64.
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite Ea64, Ers64, !Eprod.
    kget (V32 b). kget (V32 d).
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite Eb, Ed, !Ebd.
    apply wp_cons. cbn [step exec_basic]. rewrite !Ebd.
    apply wp_cons. cbn [step exec_basic as_t eval_rel]. rewrite !Eprod, Ebd64.
    destruct (Z.leb (cap * rs) (b - d)) eqn:Efit.
    + apply Z.leb_le in Efit.
      assert (Ecap32 : wrap I32 (cap * rs) = cap * rs) by (apply wrap_small; rewrite modulus32; lia).
      assert (Ecnt32 : wrap I32 (cnt * rs) = cnt * rs) by (apply wrap_small; rewrite modulus32; lia).
      assert (Eend : wrap I32 (d + cap * rs) = d + cap * rs) by (apply wrap_small; rewrite modulus32; lia).
      apply wp_if_true. apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
      apply wp_load32; [lia | rewrite N2Z.id, setl_mem; lia |]. rewrite N2Z.id, setl_mem. fold cap.
      apply wp_cons. cbn [step exec_basic mkval]. rewrite Ers32.
      apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite Ea, Ers32, !Ecap32.
      eapply wp_lset' with (w := V32 zq); [klvs | reflexivity |].
      kget (V32 d). kget (V32 p).
      apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
      apply wp_load32; [lia | rewrite N2Z.id, !setl_mem; lia |]. rewrite N2Z.id, !setl_mem. fold cnt.
      apply wp_cons. cbn [step exec_basic mkval]. rewrite Ers32.
      apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite Ec, Ers32, !Ecnt32.
      apply wp_cons. cbn [step exec_basic]. rewrite Ed, Ep, !Ecnt32, !setl_mem.
      destruct (in_bounds (s_mem s) (Z.to_N d) (Z.to_N (cnt * rs)) &&
        in_bounds (s_mem s) (Z.to_N p) (Z.to_N (cnt * rs))) eqn:Ecopy; [| exact I].
      apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh. kget (V32 d).
      apply wp_store32; [lia | rewrite N2Z.id; unfold mem_size in *; cbn [with_mem s_mem mem_pages]; lia |].
      rewrite N2Z.id, N.add_0_r, Ed.
      apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
      apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0.
      apply wp_store32; [lia | rewrite N2Z.id; unfold mem_size in *; cbn [with_mem s_mem mem_pages]; lia |].
      rewrite N2Z.id. change (wrap I32 0) with 0.
      kget (V32 d). kget (V32 (cap * rs)).
      apply wp_cons. cbn [step exec_basic as_t eval_bin mkval]. rewrite Ed, Ecap32, !Eend.
      eapply wp_lset' with (w := V32 d); [klvs | reflexivity |].
      apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity | exact W].
    + apply wp_if_false. apply wp_cons. cbn [step exec_basic mkval].
      eapply wp_lset' with (w := V32 zf); [klvs | reflexivity |].
      apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity | exact W].
  - apply wp_if_false. apply wp_nil. split; [reflexivity | exact W].
Qed.

Lemma move_tab_globals : forall kp kq kd kf j tys d b g1 s,
  s_globals (move_tab_state kp kq kd kf j tys d b g1 s) = s_globals s.
Proof. intros. unfold move_tab_state. repeat destruct (Z.leb _ _); reflexivity. Qed.

Lemma move_tab_pages : forall kp kq kd kf j tys d b g1 s,
  mem_pages (s_mem (move_tab_state kp kq kd kf j tys d b g1 s)) = mem_pages (s_mem s).
Proof. intros. unfold move_tab_state. repeat destruct (Z.leb _ _); reflexivity. Qed.

Lemma moved_bytes_out : forall m j dst src n x,
  (x < tab_hdr j \/ tab_hdr j + 16 <= x)%N ->
  (x < dst \/ dst + n <= x)%N -> moved_bytes m j dst src n x = m x.
Proof.
  intros. unfold moved_bytes. rewrite !write4_out by lia. apply copy_out. assumption.
Qed.

Lemma moved_bytes_rows : forall m j dst src n,
  (dst + n <= tab_hdr j \/ tab_hdr j + 16 <= dst)%N ->
  read_bytes (moved_bytes m j dst src n) dst (N.to_nat n) = read_bytes m src (N.to_nat n).
Proof.
  intros m j dst src n Dis. unfold moved_bytes.
  rewrite read_write_out by (rewrite le_bytes_length, N2Nat.id; cbn [N.of_nat]; lia).
  rewrite read_write_out by (rewrite le_bytes_length, N2Nat.id; cbn [N.of_nat]; lia).
  apply read_bytes_copy.
Qed.

Lemma moved_bytes_header : forall m j dst src n,
  (dst < 2 ^ 32)%N -> (dst + n <= tab_hdr j \/ tab_hdr j + 16 <= dst)%N ->
  ldN (moved_bytes m j dst src n) (tab_hdr j) = dst /\
  ld (moved_bytes m j dst src n) (tab_hdr j + 4) 4 = ld m (tab_hdr j + 4) 4 /\
  ld (moved_bytes m j dst src n) (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4 /\
  ld (moved_bytes m j dst src n) (tab_hdr j + 12) 4 = 0.
Proof.
  intros m j dst src n Rd Dis. unfold moved_bytes. split.
  - unfold ldN. rewrite ld_write4_out by lia. rewrite ld_write4 by lia. apply N2Z.id.
  - split.
    + rewrite !ld_write4_out by lia. apply ld_ext. intros x Hx. apply copy_out. lia.
    + split.
      * rewrite !ld_write4_out by lia. apply ld_ext. intros x Hx. apply copy_out. lia.
      * apply ld_write4. lia.
Qed.

Lemma move_tab_cursor : forall kp kq kd kf j tys d b g1 s zp zq zf,
  NoDup [0%nat; kp; kq; kd; kf] ->
  lv s kp (V32 zp) -> lv s kq (V32 zq) -> lv s kd (V32 d) -> lv s kf (V32 zf) ->
  let p := ld (mem_bytes (s_mem s)) (tab_hdr j) 4 in
  let cap := ld (mem_bytes (s_mem s)) (tab_hdr j + 8) 4 in
  let rs := Z.of_N (msize (YT (map ty_gty tys))) in
  lv (move_tab_state kp kq kd kf j tys d b g1 s) kd
    (V32 (if (g1 <=? p) && (cap * rs <=? b - d) then d + cap * rs else d)).
Proof.
  intros kp kq kd kf j tys d b g1 s zp zq zf Nd Kp Kq Kd Kf.
  cbv zeta. unfold move_tab_state. repeat destruct (Z.leb _ _); cbn [andb]; klvs.
Qed.

Lemma move_tab_state_mem : forall kp kq kd kf j tys d b g1 s,
  0 <= d ->
  let m := mem_bytes (s_mem s) in
  let p := ld m (tab_hdr j) 4 in
  let cnt := ld m (tab_hdr j + 4) 4 in
  let cap := ld m (tab_hdr j + 8) 4 in
  let rs := Z.of_N (msize (YT (map ty_gty tys))) in
  mem_bytes (s_mem (move_tab_state kp kq kd kf j tys d b g1 s)) =
    if (g1 <=? p) && (cap * rs <=? b - d)
    then moved_bytes m j (Z.to_N d) (Z.to_N p) (Z.to_N (cnt * rs)) else m.
Proof.
  intros kp kq kd kf j tys d b g1 s Hd. cbv zeta.
  unfold move_tab_state, moved_bytes. rewrite Z2N.id by exact Hd.
  repeat destruct (Z.leb _ _); reflexivity.
Qed.

Timeout 300 Print Assumptions move_tab_wp.
Timeout 300 Print Assumptions move_tab_globals.
Timeout 300 Print Assumptions move_tab_pages.
Timeout 300 Print Assumptions moved_bytes_out.
Timeout 300 Print Assumptions moved_bytes_rows.
Timeout 300 Print Assumptions moved_bytes_header.
Timeout 300 Print Assumptions move_tab_cursor.
Timeout 300 Print Assumptions move_tab_state_mem.
