(** * WasmClosureBase: tools for the proof of [WasmClosure2.f_closure2]

    The instance's body runs with the parameters [P] (the arguments' flat
    words, the edges' header or words, the fuel) followed by the 33 locals
    of [clq_locals]; the locals are kept as a function [f : nat -> Z]
    ([enc f]: an i32 local [k] holds [V32 (f k)], an i64 one [V64 (f k)]),
    so that a local set is [fupd] and the invariants speak of [f]. Reads
    and writes of locals, loads and stores, the allocator and the
    branches are lemmas here, used by the [sx] tactic, which runs code one
    instruction at a time inside [GirWasmLoop.wpx]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop.
From OC Require GirWasmProof WasmMerge.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Locals *)

Definition slot (k : nat) : vt := nth k clq_locals I32.
Definition vat (t : vt) (z : Z) : val := match t with I32 => V32 z | I64 => V64 z end.

Fixpoint encs (f : nat -> Z) (i n : nat) : list val :=
  match n with O => [] | S n' => vat (slot i) (f i) :: encs f (S i) n' end.

Definition enc (f : nat -> Z) : list val := encs f 0 33.

Definition fupd (f : nat -> Z) (k : nat) (z : Z) (j : nat) : Z := if Nat.eqb j k then z else f j.
Arguments fupd f k z j /.

Lemma encs_nth : forall f n i k, (k < n)%nat -> nth_error (encs f i n) k = Some (vat (slot (i + k)) (f (i + k)%nat)).
Proof.
  intros f n. induction n as [|n IH]; intros i k H; [lia |].
  destruct k as [|k]; cbn [encs nth_error].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH by lia. replace (S i + k)%nat with (i + S k)%nat by lia. reflexivity.
Qed.

Lemma encs_ext : forall f g n i, (forall j, (i <= j)%nat -> f j = g j) -> encs f i n = encs g i n.
Proof.
  intros f g n. induction n as [|n IH]; intros i H; cbn [encs]; [reflexivity |].
  rewrite H by lia. f_equal. apply IH. intros j Hj. apply H. lia.
Qed.

Lemma typeof_vat : forall t z, typeof (vat t z) = t.
Proof. intros [] z; reflexivity. Qed.

Lemma vt_eqb_refl : forall t, vt_eqb t t = true.
Proof. intros []; reflexivity. Qed.

Lemma encs_set : forall f n i k z t, (k < n)%nat -> slot (i + k) = t ->
  set_val (encs f i n) k (vat t z) = Some (encs (fupd f (i + k)%nat z) i n).
Proof.
  intros f n. induction n as [|n IH]; intros i k z t H Hs; [lia |].
  destruct k as [|k]; cbn [encs set_val].
  - rewrite Nat.add_0_r in Hs |- *. rewrite !typeof_vat, Hs, vt_eqb_refl.
    cbn [fupd]. rewrite Nat.eqb_refl. f_equal. f_equal.
    apply encs_ext. intros j Hj. cbn [fupd]. destruct (Nat.eqb_spec j i); [lia | reflexivity].
  - replace (i + S k)%nat with (S i + k)%nat in Hs |- * by lia.
    rewrite (IH (S i) k z t) by (first [lia | exact Hs]).
    f_equal. f_equal. cbn [fupd]. destruct (Nat.eqb_spec i (S i + k)); [lia | reflexivity].
Qed.

Lemma enc_ext : forall f g, (forall j, f j = g j) -> enc f = enc g.
Proof. intros f g H. unfold enc. apply encs_ext. intros j _. apply H. Qed.

Lemma getE : forall f k, (k < 33)%nat -> nth_error (enc f) k = Some (vat (slot k) (f k)).
Proof. intros f k H. unfold enc. rewrite encs_nth by exact H. reflexivity. Qed.

Lemma setE32 : forall f k z, (k < 33)%nat -> slot k = I32 -> set_val (enc f) k (V32 z) = Some (enc (fupd f k z)).
Proof. intros f k z H Hs. exact (encs_set f 33 0 k z I32 H Hs). Qed.

Lemma setE64 : forall f k z, (k < 33)%nat -> slot k = I64 -> set_val (enc f) k (V64 z) = Some (enc (fupd f k z)).
Proof. intros f k z H Hs. exact (encs_set f 33 0 k z I64 H Hs). Qed.

Lemma set_val_app : forall P X k v,
  set_val (P ++ X) (length P + k) v = option_map (fun r => P ++ r) (set_val X k v).
Proof.
  induction P as [|x P IH]; intros X k v; cbn [app length Nat.add].
  - destruct (set_val X k v); reflexivity.
  - cbn [set_val]. rewrite IH. destruct (set_val X k v); reflexivity.
Qed.

Lemma nth_app_len : forall (P X : list val) k, nth_error (P ++ X) (length P + k) = nth_error X k.
Proof. intros P X k. rewrite nth_error_app2 by lia. f_equal. lia. Qed.

Lemma getL : forall P f k, (k < 33)%nat -> nth_error (P ++ enc f) (length P + k) = Some (vat (slot k) (f k)).
Proof. intros P f k H. rewrite nth_app_len. apply getE, H. Qed.

Lemma getL0 : forall P f, nth_error (P ++ enc f) (length P) = Some (V32 (f 0%nat)).
Proof. intros P f. rewrite <- (Nat.add_0_r (length P)). apply getL. lia. Qed.

Lemma setL32 : forall P f k z, (k < 33)%nat -> slot k = I32 ->
  set_val (P ++ enc f) (length P + k) (V32 z) = Some (P ++ enc (fupd f k z)).
Proof. intros P f k z H Hs. rewrite set_val_app, setE32 by assumption. reflexivity. Qed.

Lemma setL64 : forall P f k z, (k < 33)%nat -> slot k = I64 ->
  set_val (P ++ enc f) (length P + k) (V64 z) = Some (P ++ enc (fupd f k z)).
Proof. intros P f k z H Hs. rewrite set_val_app, setE64 by assumption. reflexivity. Qed.

Lemma setL0 : forall P f z, set_val (P ++ enc f) (length P) (V32 z) = Some (P ++ enc (fupd f 0 z)).
Proof. intros P f z. rewrite <- (Nat.add_0_r (length P)). apply setL32; [lia | reflexivity]. Qed.

Lemma getP : forall (P X : list val) i v, nth_error P i = Some v -> nth_error (P ++ X) i = Some v.
Proof.
  intros P X i v H. rewrite nth_error_app1; [exact H |]. apply nth_error_Some. congruence.
Qed.

(** The locals of [ks] may differ. *)
Definition agree (f f' : nat -> Z) (ks : list nat) : Prop := forall j, ~ In j ks -> f' j = f j.

Lemma agree_refl : forall f ks, agree f f ks.
Proof. intros f ks j _. reflexivity. Qed.

Lemma agree_trans : forall f g h ks, agree f g ks -> agree g h ks -> agree f h ks.
Proof. intros f g h ks A B j Hj. rewrite B, A by exact Hj. reflexivity. Qed.

Lemma agree_fupd : forall f g ks k z, agree f g ks -> In k ks -> agree f (fupd g k z) ks.
Proof.
  intros f g ks k z A Hk j Hj. unfold fupd. destruct (Nat.eqb_spec j k) as [->|_]; [contradiction | apply A, Hj].
Qed.

Lemma agree_sub : forall f g ks ks', agree f g ks -> incl ks ks' -> agree f g ks'.
Proof. intros f g ks ks' A I j Hj. apply A. intros H. apply Hj, I, H. Qed.

(** ** Values *)

Lemma w32 : forall z, 0 <= z < 2 ^ 32 -> wrap I32 z = z.
Proof. intros z H. unfold wrap, modulus, width. apply Z.mod_small. exact H. Qed.

Lemma w64 : forall z, 0 <= z < 2 ^ 64 -> wrap I64 z = z.
Proof. intros z H. unfold wrap, modulus, width. apply Z.mod_small. exact H. Qed.

Lemma w32_64 : forall z, wrap I32 (wrap I64 z) = wrap I32 z.
Proof.
  intros z. unfold wrap, modulus, width.
  rewrite (Z.mod_eq z (2 ^ 64)) by lia.
  replace (z - 2 ^ 64 * (z / 2 ^ 64)) with (z + (- (z / 2 ^ 64) * 2 ^ 32) * 2 ^ 32) by ring.
  apply Z_mod_plus_full.
Qed.

Lemma w32_range : forall z, 0 <= wrap I32 z < 2 ^ 32.
Proof. intros z. unfold wrap, modulus, width. apply Z.mod_pos_bound. lia. Qed.

Lemma w64_range : forall z, 0 <= wrap I64 z < 2 ^ 64.
Proof. intros z. unfold wrap, modulus, width. apply Z.mod_pos_bound. lia. Qed.

Lemma sgn64 : forall n, - 2 ^ 63 <= n < 2 ^ 63 -> signed I64 (wrap I64 n) = n.
Proof.
  intros n H. unfold signed, wrap, modulus, width. rewrite Z.mod_mod by lia.
  destruct (Z_lt_le_dec n 0) as [Hn|Hn].
  - replace (n mod 2 ^ 64) with (n + 2 ^ 64).
    + destruct (Z.ltb_spec (n + 2 ^ 64) (2 ^ (64 - 1))); lia.
    + symmetry. rewrite <- (Z_mod_plus_full n 1). apply Z.mod_small. lia.
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec n (2 ^ (64 - 1))); lia.
Qed.

Lemma w64_eqb : forall x y, - 2 ^ 63 <= x < 2 ^ 63 -> - 2 ^ 63 <= y < 2 ^ 63 ->
  (wrap I64 x =? wrap I64 y) = (x =? y).
Proof.
  intros x y Hx Hy. rewrite <- (sgn64 x Hx) at 2. rewrite <- (sgn64 y Hy) at 2.
  destruct (Z.eqb_spec (wrap I64 x) (wrap I64 y)) as [E|E]; [rewrite E; symmetry; apply Z.eqb_refl |].
  symmetry. apply Z.eqb_neq. intros E'. apply E. rewrite (sgn64 x Hx), (sgn64 y Hy) in E'. subst. reflexivity.
Qed.

Lemma w64_nonneg : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> wrap I64 x < 2 ^ 63 -> 0 <= x.
Proof.
  intros x H W. destruct (Z_lt_le_dec x 0) as [N|N]; [| exact N]. exfalso.
  unfold wrap, modulus, width in W. rewrite <- (Z_mod_plus_full x 1) in W. rewrite Z.mod_small in W by lia. lia.
Qed.

Lemma w64_sub : forall a b, wrap I64 (wrap I64 a - wrap I64 b) = wrap I64 (a - b).
Proof. intros. rewrite wrap_sub_l, wrap_sub_r. reflexivity. Qed.

Lemma w64_add : forall a b, wrap I64 (wrap I64 a + wrap I64 b) = wrap I64 (a + b).
Proof. intros. rewrite wrap_add_l, wrap_add_r. reflexivity. Qed.

Lemma w32_sub : forall a b, wrap I32 (wrap I32 a - wrap I32 b) = wrap I32 (a - b).
Proof. intros. rewrite wrap_sub_l, wrap_sub_r. reflexivity. Qed.

Lemma w32_add : forall a b, wrap I32 (wrap I32 a + wrap I32 b) = wrap I32 (a + b).
Proof. intros. rewrite wrap_add_l, wrap_add_r. reflexivity. Qed.

Lemma bool01 : forall (c : bool), wrap I32 (if c then 1 else 0) = if c then 1 else 0.
Proof. intros []; reflexivity. Qed.

Lemma lor01 : forall (a c : bool), Z.lor (if a then 1 else 0) (if c then 1 else 0) = if a || c then 1 else 0.
Proof. intros [] []; reflexivity. Qed.

Lemma land01 : forall (a c : bool), Z.land (if a then 1 else 0) (if c then 1 else 0) = if a && c then 1 else 0.
Proof. intros [] []; reflexivity. Qed.

Lemma eqz01 : forall (c : bool), ((if c then 1 else 0) =? 0) = negb c.
Proof. intros []; reflexivity. Qed.

Lemma shl2 : forall z, Z.shiftl z 2 = z * 4.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.
Lemma shl3 : forall z, Z.shiftl z 3 = z * 8.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.
Lemma shl4 : forall z, Z.shiftl z 4 = z * 16.
Proof. intros. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

Lemma ld_range' : forall m a k, 0 <= ld m a k < 2 ^ (8 * Z.of_nat k).
Proof. intros. apply GirWasmProof.ld_range. Qed.

(** ** Branches *)

Definition bpost (oof : Prop) M run rest st (P : state -> list val -> Prop) (B : nat -> state -> list val -> Prop)
  : state -> list val -> Prop := fun s1 st1 => st1 = [] -> wpx oof M run rest s1 st P B.

Definition bbr (oof : Prop) M run rest st (P : state -> list val -> Prop) (B : nat -> state -> list val -> Prop)
  : nat -> state -> list val -> Prop :=
  fun n s1 st1 => match n with O => wpx oof M run rest s1 st P B | S k => B k s1 st1 end.

Lemma wpx_if : forall oof M run a b rest s z st P B,
  (wrap I32 z <> 0 -> wpx oof M run a s [] (bpost oof M run rest st P B) (bbr oof M run rest st P B)) ->
  (wrap I32 z = 0 -> wpx oof M run b s [] (bpost oof M run rest st P B) (bbr oof M run rest st P B)) ->
  wpx oof M run (IIf None a b :: rest) s (V32 z :: st) P B.
Proof.
  intros oof M run a b rest s z st P B Ha Hb. apply wpx_cons. cbn [step].
  destruct (Z.eqb_spec (wrap I32 z) 0) as [E|E].
  - specialize (Hb E). unfold wpx in Hb.
    destruct (seq (step M run) b s []) as [s1 st1 | [|k] s1 st1 | | |]; cbn [block_out bt_arity] in *; auto.
    destruct st1; cbn; [apply Hb; reflexivity | exact I].
  - specialize (Ha E). unfold wpx in Ha.
    destruct (seq (step M run) a s []) as [s1 st1 | [|k] s1 st1 | | |]; cbn [block_out bt_arity] in *; auto.
    destruct st1; cbn; [apply Ha; reflexivity | exact I].
Qed.

Lemma wpx_ifb : forall oof M run a b rest s (c : bool) st P B,
  (c = true -> wpx oof M run a s [] (bpost oof M run rest st P B) (bbr oof M run rest st P B)) ->
  (c = false -> wpx oof M run b s [] (bpost oof M run rest st P B) (bbr oof M run rest st P B)) ->
  wpx oof M run (IIf None a b :: rest) s (V32 (if c then 1 else 0) :: st) P B.
Proof.
  intros oof M run a b rest s c st P B Ha Hb. apply wpx_if; destruct c; cbn; intros E;
    first [apply Ha; reflexivity | apply Hb; reflexivity | exfalso; apply E; reflexivity | discriminate E].
Qed.

Lemma wpx_brifb : forall oof M run n rest s (c : bool) st P B,
  (c = false -> wpx oof M run rest s st P B) -> (c = true -> B n s st) ->
  wpx oof M run (IBrIf n :: rest) s (V32 (if c then 1 else 0) :: st) P B.
Proof. intros. apply wpx_brif. destruct c; cbn; auto. Qed.

Lemma wpx_step : forall oof M run i rest s st s1 st1 P B,
  step M run i s st = ONormal s1 st1 -> wpx oof M run rest s1 st1 P B -> wpx oof M run (i :: rest) s st P B.
Proof. intros oof M run i rest s st s1 st1 P B E H. apply wpx_cons. rewrite E. exact H. Qed.

(** The end of a branch, back in the enclosing sequence. *)
Lemma bpost_nil : forall oof M run rest st P B s, wpx oof M run rest s st P B -> bpost oof M run rest st P B s [].
Proof. intros. intros _. exact H. Qed.

(** ** Memory *)

Lemma inb_ok : forall m a k, (a + k <= mem_size m)%N -> in_bounds m a k = true.
Proof. intros m a k H. unfold in_bounds. apply N.leb_le. exact H. Qed.

Lemma ld64_ok : forall s a st off, (Z.to_N (wrap I32 a) + off + 8 <= mem_size (s_mem s))%N ->
  exec_load s (V32 a :: st) I64 None off = ONormal s (V64 (ld (mem_bytes (s_mem s)) (Z.to_N (wrap I32 a) + off) 8) :: st).
Proof.
  intros s a st off H. unfold exec_load. cbn [access_width option_map]. rewrite inb_ok by exact H.
  cbn [mkval]. rewrite w64; [reflexivity |]. pose proof (ld_range' (mem_bytes (s_mem s)) (Z.to_N (wrap I32 a) + off) 8).
  exact H0.
Qed.

Lemma ld32_ok : forall s a st off, (Z.to_N (wrap I32 a) + off + 4 <= mem_size (s_mem s))%N ->
  exec_load s (V32 a :: st) I32 None off = ONormal s (V32 (ld (mem_bytes (s_mem s)) (Z.to_N (wrap I32 a) + off) 4) :: st).
Proof.
  intros s a st off H. unfold exec_load. cbn [access_width option_map]. rewrite inb_ok by exact H.
  cbn [mkval]. rewrite w32; [reflexivity |]. pose proof (ld_range' (mem_bytes (s_mem s)) (Z.to_N (wrap I32 a) + off) 4).
  exact H0.
Qed.

Lemma ld8_ok : forall s a st off, (Z.to_N (wrap I32 a) + off + 1 <= mem_size (s_mem s))%N ->
  exec_load s (V32 a :: st) I32 (Some (P8, SX_U)) off =
  ONormal s (V32 (ld (mem_bytes (s_mem s)) (Z.to_N (wrap I32 a) + off) 1) :: st).
Proof.
  intros s a st off H. unfold exec_load. cbn [access_width option_map fst]. rewrite inb_ok by exact H.
  cbn [mkval]. rewrite w32; [reflexivity |]. pose proof (ld_range' (mem_bytes (s_mem s)) (Z.to_N (wrap I32 a) + off) 1).
  cbn in H0 |- *. lia.
Qed.

Definition wr (m : mem) (a : N) (bs : list byte) : mem := mk_mem (write_bytes (mem_bytes m) a bs) (mem_pages m).

Lemma st64_ok : forall s a z st off, (Z.to_N (wrap I32 a) + off + 8 <= mem_size (s_mem s))%N ->
  exec_store s (V64 z :: V32 a :: st) I64 None off =
  ONormal (with_mem s (wr (s_mem s) (Z.to_N (wrap I32 a) + off) (le_bytes 8 (wrap I64 z)))) st.
Proof. intros s a z st off H. unfold exec_store. cbn [as_t access_width]. rewrite inb_ok by exact H. reflexivity. Qed.

Lemma st32_ok : forall s a z st off, (Z.to_N (wrap I32 a) + off + 4 <= mem_size (s_mem s))%N ->
  exec_store s (V32 z :: V32 a :: st) I32 None off =
  ONormal (with_mem s (wr (s_mem s) (Z.to_N (wrap I32 a) + off) (le_bytes 4 (wrap I32 z)))) st.
Proof. intros s a z st off H. unfold exec_store. cbn [as_t access_width]. rewrite inb_ok by exact H. reflexivity. Qed.

Lemma st8_ok : forall s a z st off, (Z.to_N (wrap I32 a) + off + 1 <= mem_size (s_mem s))%N ->
  exec_store s (V32 z :: V32 a :: st) I32 (Some P8) off =
  ONormal (with_mem s (wr (s_mem s) (Z.to_N (wrap I32 a) + off) (le_bytes 1 (wrap I32 z)))) st.
Proof. intros s a z st off H. unfold exec_store. cbn [as_t access_width]. rewrite inb_ok by exact H. reflexivity. Qed.

Definition flm (m : mem) (a n : N) (v : Z) : mem := mk_mem (fill_bytes (mem_bytes m) a n (byte_of_Z v)) (mem_pages m).

Lemma fill_ok : forall M s n v d st, (Z.to_N (wrap I32 d) + Z.to_N (wrap I32 n) <= mem_size (s_mem s))%N ->
  exec_basic M IMemFill s (V32 n :: V32 v :: V32 d :: st) =
  ONormal (with_mem s (flm (s_mem s) (Z.to_N (wrap I32 d)) (Z.to_N (wrap I32 n)) v)) st.
Proof. intros M s n v d st H. cbn [exec_basic]. rewrite inb_ok by exact H. reflexivity. Qed.

Lemma wr_pages : forall m a bs, mem_pages (wr m a bs) = mem_pages m.
Proof. reflexivity. Qed.
Lemma fl_pages : forall m a n v, mem_pages (flm m a n v) = mem_pages m.
Proof. reflexivity. Qed.
Lemma wr_size : forall m a bs, mem_size (wr m a bs) = mem_size m.
Proof. reflexivity. Qed.
Lemma fl_size : forall m a n v, mem_size (flm m a n v) = mem_size m.
Proof. reflexivity. Qed.

(** Reads after a write. *)
Lemma ld_wr_out : forall m a bs b k, (b + N.of_nat k <= a \/ a + N.of_nat (length bs) <= b)%N ->
  ld (mem_bytes (wr m a bs)) b k = ld (mem_bytes m) b k.
Proof. intros. apply GirWasmProof.ld_write_out. exact H. Qed.

Lemma ld_wr_same : forall m a k z, ld (mem_bytes (wr m a (le_bytes k z))) a k = z mod 2 ^ (8 * Z.of_nat k).
Proof. intros. apply GirWasmProof.ld_write. Qed.

Lemma byte_wr_out : forall m a bs x, (x < a \/ a + N.of_nat (length bs) <= x)%N -> mem_bytes (wr m a bs) x = mem_bytes m x.
Proof. intros. apply GirWasmProof.write_bytes_out. exact H. Qed.

Lemma ld_fl_out : forall m a n v b k, (b + N.of_nat k <= a \/ a + n <= b)%N ->
  ld (mem_bytes (flm m a n v)) b k = ld (mem_bytes m) b k.
Proof.
  intros m a n v b k H. apply GirWasmProof.ld_ext. intros i Hi. cbn [flm mem_bytes]. unfold fill_bytes.
  destruct ((a <=? i)%N && (i <? a + n)%N) eqn:E; [| reflexivity].
  apply andb_true_iff in E as [E1 E2]. apply N.leb_le in E1. apply N.ltb_lt in E2. lia.
Qed.

Lemma byte_fl : forall m a n v x, mem_bytes (flm m a n v) x = if (a <=? x)%N && (x <? a + n)%N then byte_of_Z v else mem_bytes m x.
Proof. reflexivity. Qed.

(** A byte read as a number. *)
Lemma ld1 : forall m a, ld m a 1 = Z_of_byte (m a).
Proof. intros m a. unfold ld. cbn [read_bytes le_Z]. lia. Qed.

(** ** The allocator inside a run *)

Lemma wpx_alloc : forall M F L g' m t n st rest P B,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> F <> O ->
  arena (V32 (Z.of_N t) :: g') m t -> 0 <= n < 2 ^ 32 ->
  (forall m', arena (V32 (Z.of_N (t + Z.to_N n)) :: g') m' (t + Z.to_N n) -> same_below t (mem_bytes m) (mem_bytes m') ->
     wpx False M (exec F M) rest (mk_state L (V32 (Z.of_N (t + Z.to_N n)) :: g') m') (V32 (Z.of_N t) :: st) P B) ->
  wpx False M (exec F M) (ICall 0 :: rest) (mk_state L (V32 (Z.of_N t) :: g') m) (V32 n :: st) P B.
Proof.
  intros M F L g' m t n st rest P B H0 HF Har Hn H. apply wpx_cons.
  destruct (WasmMerge.alloc_step M F L g' m t n st H0 HF Har Hn) as [E | [m' [E [A S]]]]; rewrite E; [exact I |].
  apply H; assumption.
Qed.

(** ** The tactic *)

Lemma slot_eq : forall k, slot k = nth k clq_locals I32.
Proof. reflexivity. Qed.

Ltac cst :=
  try change (byte_of_Z 0) with x00;
  repeat match goal with
  | |- context [wrap ?t ?c] =>
      lazymatch c with
      | Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac
      | clq_max64 => idtac | clq_min64 => idtac | 2 ^ _ => idtac | 2 ^ _ - 1 => idtac
      end;
      let v := eval vm_compute in (wrap t c) in change (wrap t c) with v
  | |- context [?c mod width ?t] =>
      lazymatch c with Z0 => idtac | Zpos _ => idtac end;
      let v := eval vm_compute in (c mod width t) in change (c mod width t) with v
  end.

(** Reads and writes of locals. *)
Lemma nth0 : forall (x : val) l, nth_error (x :: l) 0 = Some x.
Proof. reflexivity. Qed.

Ltac locs :=
  repeat first
    [ rewrite nth0
    | rewrite getL0
    | rewrite setL0
    | rewrite getL by lia
    | rewrite setL32 by (first [lia | reflexivity])
    | rewrite setL64 by (first [lia | reflexivity])
    | match goal with H : nth_error ?P ?i = Some ?v |- context [nth_error (?P ++ ?X) ?i] =>
        rewrite (getP P X i v H) end ].

Ltac wsimp1 :=
  first
    [ rewrite wrap_wrap
    | rewrite w32_64
    | rewrite w64_sub
    | rewrite w64_add
    | rewrite w32_sub
    | rewrite w32_add
    | rewrite wrap_sub_r
    | rewrite wrap_add_r
    | rewrite wrap_sub_l
    | rewrite wrap_add_l
    | rewrite bool01
    | rewrite lor01
    | rewrite land01
    | rewrite eqz01
    | rewrite shl2 | rewrite shl3 | rewrite shl4
    | match goal with H : wrap _ _ = _ |- _ => rewrite H end
    | match goal with H : ?f ?k = _ |- context [?f ?k] => is_var f; rewrite H end
    | match goal with H : ld ?m ?a ?k = _ |- context [ld ?m ?a ?k] => rewrite H end
    | match goal with A : agree ?f0 ?f ?ks |- context [?f ?k] =>
        rewrite (A k) by (let H := fresh in intro H; cbn in H; lia) end
    | match goal with |- context [wrap I32 ?x] => rewrite (w32 x) by lia end
    | match goal with |- context [signed I64 (wrap I64 ?x)] => rewrite (sgn64 x) by lia end
    | match goal with |- context [wrap I64 ?x =? wrap I64 ?y] => rewrite (w64_eqb x y) by lia end
    | match goal with |- context [wrap I64 ?x] => rewrite (w64 x) by lia end ].

Ltac sxc :=
  cbn [step exec_basic as_t eval_rel eval_bin bool_val typeof vt_eqb mkval
       block_out bt_arity with_locals with_mem s_locals s_mem s_globals List.app
       Nat.eqb Nat.leb Datatypes.length fupd vat slot nth clq_locals width];
  unfold with_locals, with_mem, bool_val; cbn [s_locals s_mem s_globals].

Ltac mside := cbn [s_mem]; rewrite ?wr_size, ?fl_size; repeat wsimp1; lia.

Ltac ldst :=
  first
    [ rewrite ld64_ok by mside | rewrite ld32_ok by mside | rewrite ld8_ok by mside
    | rewrite st64_ok by mside | rewrite st32_ok by mside | rewrite st8_ok by mside
    | rewrite inb_ok by mside ].

Ltac sx := repeat (progress (sxc; cst; locs; repeat wsimp1; repeat ldst)).

(** A local's value through the sets and the [agree]s. *)
Ltac fget := repeat (progress (cbn [fupd Nat.eqb]; repeat wsimp1)); try reflexivity; try lia.

(** One instruction (a branch's end, an [if], a [br_if] on a test, a
    [br], a trap, or a plain instruction). *)
Ltac stp :=
  lazymatch goal with
  | |- wpx _ _ _ [] _ [] (bpost _ _ _ _ _ _ _) _ => apply wpx_nil; intros _
  | |- wpx _ _ _ [] _ _ _ _ => apply wpx_nil
  | |- wpx _ _ _ (IIf None _ _ :: _) _ _ _ _ => first [apply wpx_ifb; intros ? | apply wpx_if; intros ?]
  | |- wpx _ _ _ (IBrIf _ :: _) _ _ _ _ => first [apply wpx_brifb; intros ? | apply wpx_brif]
  | |- wpx _ _ _ (IUnreachable :: _) _ _ _ _ => apply wpx_trap
  | |- wpx _ _ _ (IBr _ :: _) _ _ _ _ => apply wpx_br
  | |- wpx _ _ _ (ICall _ :: _) _ _ _ _ => fail "a call"
  | |- wpx _ _ _ (IBlock _ _ :: _) _ _ _ _ => fail "a block"
  | |- wpx _ _ _ (_ :: _) _ _ _ _ => eapply wpx_step; [sx; reflexivity |]
  end.

Ltac stps := repeat stp.

Ltac bools :=
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : (_ || _) = true |- _ => apply orb_true_iff in H
  | H : (_ || _) = false |- _ => apply orb_false_iff in H as [? ?]
  | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
  | H : (_ && _) = false |- _ => apply andb_false_iff in H
  end.

(** [agree] goals, by the locals set, through the [agree] hypotheses. *)
Ltac agr :=
  let j := fresh "j" in let Hj := fresh "Hj" in
  intros j Hj;
  repeat (cbn [fupd];
    repeat match goal with
    | |- context [Nat.eqb j ?k] => destruct (Nat.eqb_spec j k) as [->|?]; [exfalso; apply Hj; cbn; tauto |]
    end;
    first [reflexivity
          | match goal with A : agree _ ?f _ |- context [?f j] =>
              rewrite A; [| let Hk := fresh in intros Hk; apply Hj; cbn in Hk |- *; tauto] end
          | match goal with H : wrap _ _ = _ |- _ => rewrite H end]).

Lemma same_below_wr : forall T m0 m a bs, same_below T m0 (mem_bytes m) -> (T <= a)%N ->
  same_below T m0 (mem_bytes (wr m a bs)).
Proof. intros T m0 m a bs S H x Hx. rewrite byte_wr_out by lia. apply S, Hx. Qed.

(** ** Local numbering: [f k] is local [b + k] *)

Notation kEp := 0%nat. Notation kEn := 1%nat. Notation kI := 2%nat. Notation kLo := 3%nat.
Notation kHi := 4%nat. Notation kX := 5%nat. Notation kY := 6%nat. Notation kR := 7%nat.
Notation kRuns := 8%nat. Notation kSeen := 9%nat. Notation kQ := 10%nat. Notation kTi := 11%nat.
Notation kDi := 12%nat. Notation kKey := 13%nat. Notation kQh := 14%nat. Notation kQt := 15%nat.
Notation kLend := 16%nat. Notation kLv := 17%nat. Notation kMaxlv := 18%nat. Notation kCnt := 19%nat.
Notation kOut := 20%nat. Notation kOutn := 21%nat. Notation kJ := 22%nat. Notation kJend := 23%nat.
Notation kZ := 24%nat. Notation kP := 25%nat. Notation kA := 26%nat. Notation kB := 27%nat.
Notation kPp := 28%nat. Notation kLo1 := 29%nat. Notation kR1 := 30%nat. Notation kOff := 31%nat.
Notation kHi1 := 32%nat.

(** ** [clq_mm]: the least and greatest second column *)

Definition r64 (z : Z) : Prop := - 2 ^ 63 <= z < 2 ^ 63.

Lemma mm_ok : forall M F P g m f y lo hi rest st Q B,
  f kY = wrap I64 y -> f kLo = wrap I64 lo -> f kHi = wrap I64 hi -> r64 y -> r64 lo -> r64 hi ->
  wpx False M (exec F M) rest
    (mk_state (P ++ enc (fupd (fupd f kLo (wrap I64 (Z.min lo y))) kHi (wrap I64 (Z.max hi y)))) g m) st Q B ->
  wpx False M (exec F M) (clq_mm (length P) ++ rest) (mk_state (P ++ enc f) g m) st Q B.
Proof.
  intros M F P g m f y lo hi rest st Q B Hy Hl Hh Ry Rl Rh K. unfold r64 in *.
  unfold clq_mm. cbn [app]. stps; bools;
    match goal with |- wpx _ _ _ _ (mk_state (P ++ enc ?f1) g m) _ _ _ =>
      replace (enc f1) with (enc (fupd (fupd f kLo (wrap I64 (Z.min lo y))) kHi (wrap I64 (Z.max hi y)))); [exact K |]
    end;
    apply enc_ext; intros j; cbn [fupd];
    destruct (Nat.eqb_spec j kHi); destruct (Nat.eqb_spec j kLo); subst; rewrite ?Hl, ?Hh; try reflexivity; f_equal; lia.
Qed.

