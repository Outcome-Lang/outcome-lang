(** * The tick theorem of the GIR-to-WebAssembly compiler

    [compile_tick L nt p ins outs] is the module the host runs once per
    tick (docs/archive/research/wasm_backend.md, "Entry ABI"): the host writes
    [WasmCodec.encode_rels ins facts b] at [b], raises the arena's top past
    it, calls the entry ["tick"] on [b] and decodes the header it returns
    with [WasmCodec.decode_rels outs]. This file proves that a normal
    return decodes to exactly what GIR computes:

    - the boundary on the way in ([enc_rels_rflat]): the bytes the codec
      writes are, read through [GirWasm]'s representation, each input
      relation as an array of native rows ([rflat] at [YV (YRaw tys)]) of
      the boxed facts [raw_rel rows] that [GirGen.ir_exec_ref] passes;
    - the boundary on the way out ([dec_rows_elems]): an array of native
      rows laid out by [rmem] decodes with [WasmCodec]'s decoder to the
      rows the boxed values stand for;
    - the prologue [in_globals] (each relation's (ptr, count) from the
      header into its locals), the program ([cdefs], [cexp], by the
      simulation [sime] of any fragment), and the epilogue [out_code] (each
      output list counted, copied into a fresh array, its (ptr, count)
      into a fresh header);
    - [compile_tick_sound]: if the entry returns normally with [h], then
      [GirGen.ir_exec_ref p facts = Some rows] and the host's decode of the
      header at [h] is [Some rows] (when every output relation is one the
      codec handles, [wc_oks]; else the decoder refuses, [None]). *)

From Stdlib Require Import Ascii String ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmFoldL GirWasmMap GirWasmArith WasmCodec.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Reading the module's memory as the codec does *)

(** The host's byte reader on a module memory ([GirWasmTests.getm]; the
    runtime's [byte_get] of its byte view). *)
Definition getm (m : mem) : nat -> option ascii :=
  fun a => if (N.of_nat a <? mem_size m)%N then Some (ascii_of_byte (mem_bytes m (N.of_nat a))) else None.

Lemma byte_ascii_val : forall c, Z_of_byte (byte_of_ascii c) = b_val c.
Proof.
  intros [b0 b1 b2 b3 b4 b5 b6 b7].
  destruct b0, b1, b2, b3, b4, b5, b6, b7; vm_compute; reflexivity.
Qed.

Lemma le_Z_ascii : forall l, le_Z (map byte_of_ascii l) = le_val l.
Proof. induction l as [|c l IH]; cbn; [reflexivity |]. rewrite byte_ascii_val, IH. reflexivity. Qed.

Lemma le_val_byte : forall bs, le_val (map ascii_of_byte bs) = le_Z bs.
Proof.
  intros bs. rewrite <- le_Z_ascii, map_map. f_equal. rewrite <- (map_id bs) at 2. apply map_ext.
  intros b. apply byte_of_ascii_of_byte.
Qed.

(** Bytes the codec's reader sees are the memory's. *)
Lemma agrees_read : forall m a l, wc_agrees (getm m) a l ->
  read_bytes (mem_bytes m) (N.of_nat a) (length l) = map byte_of_ascii l /\
  (l = [] \/ (N.of_nat (a + length l) <= mem_size m)%N).
Proof.
  intros m a l. revert a. induction l as [|c l IH]; intros a H; [split; [reflexivity | left; reflexivity] |].
  assert (H0 := H 0%nat ltac:(cbn; lia)). rewrite Nat.add_0_r in H0. cbn in H0. unfold getm in H0.
  destruct (N.ltb_spec (N.of_nat a) (mem_size m)) as [Lt | Ge]; [| discriminate]. injection H0 as H0.
  assert (Hr : wc_agrees (getm m) (S a) l).
  { intros i Hi. replace (S a + i)%nat with (a + S i)%nat by lia. apply (H (S i)). cbn. lia. }
  destruct (IH (S a) Hr) as [R B]. cbn [read_bytes length map]. split.
  - rewrite <- H0, byte_of_ascii_of_byte. f_equal. rewrite <- R. f_equal. lia.
  - right. destruct B as [-> | B]; cbn in *; lia.
Qed.

Lemma agrees_ld : forall m a l, wc_agrees (getm m) a l -> ld (mem_bytes m) (N.of_nat a) (length l) = le_val l.
Proof. intros m a l H. unfold ld. rewrite (proj1 (agrees_read m a l H)). apply le_Z_ascii. Qed.

Lemma read_getm : forall m a k, (N.of_nat (a + k) <= mem_size m)%N ->
  wc_read (getm m) a k = Some (map ascii_of_byte (read_bytes (mem_bytes m) (N.of_nat a) k)).
Proof.
  intros m a k Hk. apply wc_read_agrees_n; [| rewrite length_map, read_bytes_length; reflexivity].
  intros i Hi. rewrite length_map, read_bytes_length in Hi. unfold getm.
  destruct (N.ltb_spec (N.of_nat (a + i)) (mem_size m)) as [Lt | Ge]; [| lia].
  rewrite nth_error_map. rewrite (nth_error_nth' _ x00) by (rewrite read_bytes_length; exact Hi).
  rewrite read_bytes_nth by exact Hi. cbn. f_equal. f_equal. f_equal. lia.
Qed.

(** ** Layout: the codec's and the compiler's agree on flat columns *)

Lemma up_nat : forall k off, (0 < k)%nat -> N.of_nat (wc_up k off) = up (N.of_nat k) (N.of_nat off).
Proof.
  intros k off Hk. unfold wc_up, up. rewrite Nat2N.inj_mul, Nat2N.inj_div, Nat2N.inj_add, Nat2N.inj_sub. reflexivity.
Qed.

Lemma talign_flat : forall t, wc_flat t = true -> talign t = N.of_nat (t_align t).
Proof. intros [] H; cbn in *; congruence. Qed.

Lemma msize_flat : forall t, wc_flat t = true -> msize_ty t = N.of_nat (t_size t).
Proof. intros [] H; cbn in *; congruence. Qed.

Lemma up_flat : forall t off, wc_flat t = true -> up (talign t) (N.of_nat off) = N.of_nat (wc_up (t_align t) off).
Proof. intros t off H. rewrite talign_flat by exact H. symmetry. apply up_nat, t_align_pos. Qed.

Lemma ty_end_cols : forall ts off, forallb wc_flat ts = true -> ty_end ts (N.of_nat off) = N.of_nat (cols_end ts off).
Proof.
  induction ts as [|t ts IH]; intros off H; [reflexivity |]. cbn [forallb] in H. apply andb_true_iff in H as [Ht Hs].
  unfold ty_end. cbn [fold_left cols_end]. fold (ty_end ts (up (talign t) (N.of_nat off) + msize_ty t)%N).
  rewrite up_flat, msize_flat by exact Ht. rewrite <- Nat2N.inj_add. apply IH, Hs.
Qed.

Lemma msize_raw : forall ts, forallb wc_flat ts = true -> msize (YRaw ts) = N.of_nat (row_size ts).
Proof.
  intros ts H. cbn [msize]. change 0%N with (N.of_nat 0). rewrite ty_end_cols by exact H.
  unfold row_size. rewrite up_nat by lia. reflexivity.
Qed.

(** ** The boundary on the way in *)

Definition raw_row_of (vs : list value) : gv := GL (map GRaw vs).
Definition raw_rel (rows : list (list value)) : gv := GL (map raw_row_of rows).

Lemma raws_map : forall vs, raws (map GRaw vs) = Some vs.
Proof. induction vs as [|v vs IH]; [reflexivity |]. unfold raws in *. cbn. rewrite IH. reflexivity. Qed.

Lemma ZN_nat : forall n, Z.to_N (Z.of_nat n) = N.of_nat n.
Proof. intros n. lia. Qed.

Lemma NZ_nat : forall z, N.of_nat (Z.to_nat z) = Z.to_N z.
Proof. intros z. lia. Qed.

Lemma las_length : forall s, length (list_ascii_of_string s) = String.length s.
Proof. induction s as [|c s IH]; cbn; congruence. Qed.

Lemma u32_le : forall n, (Z.of_nat n < 2 ^ 32) -> le_val (enc_u32 n) = Z.of_nat n.
Proof. intros n H. apply u32_val, H. Qed.

Lemma enc_field_rmem : forall m lim t v sp fb sb x,
  enc_field t v sp = Some (fb, sb) -> wc_agrees (getm m) x fb -> wc_agrees (getm m) sp sb ->
  (x + length fb <= lim)%nat -> (sp + length sb <= lim)%nat ->
  exists g, enc_ty t v = Some g /\ rmem_ty (mem_bytes m) (N.of_nat lim) t (N.of_nat x) g.
Proof.
  intros m lim t v sp fb sb x H Hf Hs Lf Ls. unfold inb.
  destruct t, v; cbn [enc_field] in H; try discriminate.
  - apply some_pair in H as [<- <-]. exists GU. split; reflexivity.
  - apply some_pair in H as [<- <-]. exists (GB b). split; [reflexivity |]. cbn [rmem_ty].
    rewrite enc_u32_length in Lf. split; [unfold inb; lia |].
    pose proof (agrees_ld m x _ Hf) as E. rewrite enc_u32_length in E. rewrite E.
    destruct b; rewrite u32_le by (cbn; lia); reflexivity.
  - destruct (Gir.in_range z) eqn:Er; [| discriminate]. apply some_pair in H as [<- <-].
    exists (GI z). cbn [enc_ty]. rewrite Er. split; [reflexivity |]. cbn [rmem_ty].
    rewrite enc_i64_length in Lf. split; [exact Er |]. split; [unfold inb; lia |].
    pose proof (agrees_ld m x _ Hf) as E. rewrite enc_i64_length in E. rewrite E.
    unfold enc_i64. rewrite le_val_bytes by (rewrite pow_8_8; apply Z.mod_pos_bound; lia).
    unfold wrap. rewrite modulus64. reflexivity.
  - destruct (Z.ltb_spec (Z.of_nat (sp + length (list_ascii_of_string s))) (2 ^ 32)) as [Eb | Eb]; [| discriminate].
    apply some_pair in H as [<- <-]. exists (GS s). split; [reflexivity |]. cbn [rmem_ty].
    rewrite length_app, !enc_u32_length in Lf. split; [unfold inb; lia |].
    apply wc_agrees_app in Hf as [Hp Hn]. rewrite enc_u32_length in Hn.
    pose proof (agrees_ld m x _ Hp) as Ep. rewrite enc_u32_length, u32_le in Ep by lia.
    pose proof (agrees_ld m (x + 4) _ Hn) as En. rewrite enc_u32_length, u32_le in En by lia.
    replace (N.of_nat (x + 4)) with (N.of_nat x + 4)%N in En by lia.
    pose proof (agrees_read m sp _ Hs) as [Rs _].
    assert (Ls' : length (list_ascii_of_string s) = String.length s) by apply las_length.
    split.
    + unfold str_at, ldN. rewrite Ep, ZN_nat. unfold inb. rewrite <- Ls'. split; [lia |].
      rewrite Rs. reflexivity.
    + rewrite En, Ls'. reflexivity.
Qed.

Lemma enc_cols_flds : forall m lim ts vs off sp rb sb a,
  enc_cols ts vs off sp = Some (rb, sb) -> wc_agrees (getm m) (a + off) rb -> wc_agrees (getm m) sp sb ->
  (a + cols_end ts off <= lim)%nat -> (sp + length sb <= lim)%nat ->
  exists gs, row_enc ts vs = Some gs /\ flds_ty (mem_bytes m) (N.of_nat lim) ts (N.of_nat a) (N.of_nat off) gs.
Proof.
  intros m lim. induction ts as [|t ts IH]; intros vs off sp rb sb a H Hr Hs Lr Ls;
    destruct vs as [|v vs]; cbn [enc_cols] in H; try discriminate.
  - exists []. split; reflexivity.
  - destruct (enc_field t v sp) as [[fb sf]|] eqn:Ef; [| discriminate].
    destruct (enc_cols ts vs (wc_up (t_align t) off + t_size t) (sp + length sf)) as [[rb' sb']|] eqn:Ec; [| discriminate].
    apply some_pair in H as [<- <-].
    pose proof (wc_up_ge (t_align t) off (t_align_pos t)) as Hge.
    pose proof (enc_field_len _ _ _ _ _ Ef) as Lfb. pose proof (enc_field_flat _ _ _ _ Ef) as Fl.
    apply wc_agrees_app in Hr as [_ Hr]. rewrite wc_zeros_length in Hr.
    apply wc_agrees_app in Hr as [Hf Hr].
    apply wc_agrees_app in Hs as [Hsf Hs]. rewrite length_app in Ls.
    cbn [cols_end] in Lr. pose proof (cols_end_ge ts (wc_up (t_align t) off + t_size t)) as Hce.
    destruct (enc_field_rmem m lim t v sp fb sf (a + wc_up (t_align t) off) Ef) as [g [Eg Rg]];
      [eapply wc_agrees_at; [| exact Hf]; lia | exact Hsf | lia | lia |].
    destruct (IH vs _ _ rb' sb' a Ec) as [gs [Egs Rgs]];
      [eapply wc_agrees_at; [| exact Hr]; rewrite Lfb; lia | exact Hs | lia | lia |].
    exists (g :: gs). cbn [row_enc]. rewrite Eg, Egs. split; [reflexivity |].
    cbn [flds_ty]. rewrite up_flat by exact Fl. rewrite msize_flat by exact Fl.
    rewrite <- !Nat2N.inj_add. split; [exact Rg | exact Rgs].
Qed.

Lemma enc_rows_elems : forall m lim ts rows sp rbs sbs a, forallb wc_flat ts = true ->
  enc_rows ts rows sp = Some (rbs, sbs) -> wc_agrees (getm m) a rbs -> wc_agrees (getm m) sp sbs ->
  (a + length rows * row_size ts <= lim)%nat -> (sp + length sbs <= lim)%nat ->
  elems (rmem (mem_bytes m) (N.of_nat lim) (YRaw ts)) (msize (YRaw ts)) (N.of_nat a) (map raw_row_of rows).
Proof.
  intros m lim ts. induction rows as [|r rows IH]; intros sp rbs sbs a Fl H Hr Hs Lr Ls; cbn [enc_rows] in H; [exact I |].
  destruct (enc_row ts r sp) as [[rb sb]|] eqn:E1; [| discriminate].
  destruct (enc_rows ts rows (sp + length sb)) as [[rbs' sbs']|] eqn:E2; [| discriminate].
  apply some_pair in H as [<- <-]. cbn [map elems].
  apply wc_agrees_app in Hr as [Hrb Hr]. apply wc_agrees_app in Hs as [Hsb Hs].
  pose proof (enc_row_len _ _ _ _ _ E1) as Lrb. rewrite Lrb in Hr. rewrite length_app in Ls. cbn [length] in Lr.
  split.
  - unfold enc_row in E1. destruct (enc_cols ts r 0 sp) as [[rb0 sb0]|] eqn:Ec; [| discriminate].
    apply some_pair in E1 as [Erb Esb]. subst sb0. rewrite <- Erb in Hrb. apply wc_agrees_app in Hrb as [Hrb _].
    pose proof (cols_end_ge ts 0). pose proof (wc_up_ge 8 (cols_end ts 0) ltac:(lia)).
    destruct (enc_cols_flds m lim ts r 0 sp rb0 sb a Ec) as [gs [Eg Rg]];
      [eapply wc_agrees_at; [| exact Hrb]; lia | exact Hsb | unfold row_size in Lr; nia | lia |].
    cbn [rmem raw_row_of]. exists gs. split; [exists r; split; [apply raws_map | exact Eg] | exact Rg].
  - assert (Ea : (N.of_nat a + msize (YRaw ts))%N = N.of_nat (a + row_size ts)) by (rewrite msize_raw by exact Fl; lia).
    rewrite Ea.
    apply (IH (sp + length sb)%nat rbs' sbs'); [exact Fl | exact E2 | exact Hr | exact Hs | lia | lia].
Qed.

(** A relation's image, read as the compiler's input array. *)
Lemma encode_facts_rflat : forall m lim ts rows base img p n,
  encode_facts ts rows base = Some (img, (p, n)) -> wc_agrees (getm m) base img -> (base + length img <= lim)%nat ->
  rflat (mem_bytes m) (N.of_nat lim) (YV (YRaw ts)) [V32 (Z.of_nat p); V32 (Z.of_nat n)] (raw_rel rows).
Proof.
  intros m lim ts rows base img p n H Hm L.
  destruct (encode_facts_bounds _ _ _ _ _ _ H) as (-> & -> & _ & Hb & Hc & Hle).
  unfold encode_facts in H.
  destruct (wc_ok ts (length rows)) eqn:Ew; [| discriminate].
  assert (Fl : forallb wc_flat ts = true) by (unfold wc_ok in Ew; apply andb_true_iff in Ew; tauto).
  destruct (enc_rows ts rows (base + length rows * row_size ts)) as [[rbs sbs]|] eqn:Er; [| discriminate].
  destruct (_ && _); [| discriminate]. injection H as <-.
  apply wc_agrees_app in Hm as [Hm _]. apply wc_agrees_app in Hm as [Hrb Hsb].
  pose proof (enc_rows_len _ _ _ _ _ Er) as Lr. rewrite Lr in Hsb.
  rewrite !length_app in L. rewrite length_app in Hle.
  cbn [rflat raw_rel]. split; [lia |]. split; [lia |]. unfold arr. rewrite length_map.
  split; [split; lia |]. split.
  - unfold inb. rewrite msize_raw by exact Fl. rewrite ZN_nat. lia.
  - rewrite ZN_nat. apply (enc_rows_elems m lim ts rows _ rbs sbs base Fl Er Hrb Hsb); lia.
Qed.

(** The relations at [a] (after the header): relation [i]'s (ptr, count)
    is [hs]'s [i]th, and it is [rflat]. *)
Lemma enc_rels_at_rflat : forall m lim schemas facts a imgs hs,
  enc_rels_at schemas facts a = Some (imgs, hs) -> wc_agrees (getm m) a imgs -> (a + length imgs <= lim)%nat ->
  length hs = length schemas /\ length facts = length schemas /\
  forall i ts rows pc, nth_error schemas i = Some ts -> nth_error facts i = Some rows -> nth_error hs i = Some pc ->
    rflat (mem_bytes m) (N.of_nat lim) (YV (YRaw ts)) [V32 (Z.of_nat (fst pc)); V32 (Z.of_nat (snd pc))] (raw_rel rows).
Proof.
  intros m lim. induction schemas as [|ts ss IH]; intros facts a imgs hs H Hm L;
    destruct facts as [|rows fs]; cbn [enc_rels_at] in H; try discriminate.
  - apply some_pair in H as [<- <-]. split; [reflexivity |]. split; [reflexivity |]. intros [|i]; discriminate.
  - destruct (encode_facts ts rows a) as [[img [p n]]|] eqn:E1; [| discriminate].
    destruct (enc_rels_at ss fs (a + length img)) as [[imgs' hs']|] eqn:E2; [| discriminate].
    apply some_pair in H as [<- <-]. apply wc_agrees_app in Hm as [Hm1 Hm2]. rewrite length_app in L.
    destruct (IH fs _ imgs' hs' E2 Hm2 ltac:(lia)) as [Lh [Lf R]].
    split; [cbn; lia |]. split; [cbn; lia |].
    intros [|i] ts' rows' pc Es Ef Eh; cbn in Es, Ef, Eh.
    + injection Es as <-. injection Ef as <-. injection Eh as <-. cbn [fst snd].
      apply (encode_facts_rflat m lim ts rows a img p n E1 Hm1). lia.
    + exact (R i ts' rows' pc Es Ef Eh).
Qed.

(** The host's image of the inputs at [b], read by the compiler: header
    word pairs [hs], and each relation an input array. *)
Theorem enc_rels_rflat : forall m lim schemas facts b img,
  encode_rels schemas facts b = Some img -> wc_agrees (getm m) b img -> (b + length img <= lim)%nat ->
  exists hs, length hs = length schemas /\ length facts = length schemas /\
    (forall i pc, nth_error hs i = Some pc ->
       ld (mem_bytes m) (N.of_nat (b + 8 * i)) 4 = Z.of_nat (fst pc) /\
       ld (mem_bytes m) (N.of_nat (b + 8 * i + 4)) 4 = Z.of_nat (snd pc) /\
       (Z.of_nat (fst pc) < 2 ^ 32) /\ (Z.of_nat (snd pc) < 2 ^ 32)) /\
    (forall i ts rows pc, nth_error schemas i = Some ts -> nth_error facts i = Some rows -> nth_error hs i = Some pc ->
       rflat (mem_bytes m) (N.of_nat lim) (YV (YRaw ts)) [V32 (Z.of_nat (fst pc)); V32 (Z.of_nat (snd pc))] (raw_rel rows)).
Proof.
  intros m lim schemas facts b img H Hm L. unfold encode_rels in H.
  destruct (enc_rels_at schemas facts (b + 8 * length schemas)) as [[imgs hs]|] eqn:E; [| discriminate].
  injection H as <-. apply wc_agrees_app in Hm as [Hh Hi].
  destruct (enc_rels_at_spec _ _ _ _ _ E) as (Hl & _ & _ & Hf).
  rewrite enc_hdr_length, Hl in Hi. rewrite length_app, enc_hdr_length, Hl in L.
  destruct (enc_rels_at_rflat m lim schemas facts _ imgs hs E Hi ltac:(lia)) as [_ [Lf R]].
  exists hs. split; [exact Hl |]. split; [exact Lf |]. split; [| exact R].
  intros i pc Ei. pose proof (proj1 (Forall_forall _ _) Hf pc (nth_error_In _ _ Ei)) as (_ & Hp & Hc).
  enough (Hld : ld (mem_bytes m) (N.of_nat (b + 8 * i)) 4 = Z.of_nat (fst pc) /\
                ld (mem_bytes m) (N.of_nat (b + 8 * i + 4)) 4 = Z.of_nat (snd pc)) by tauto.
  assert (Hf2 : Forall (fun pc => Z.of_nat (fst pc) < 2 ^ 32 /\ Z.of_nat (snd pc) < 2 ^ 32) hs)
    by (eapply Forall_impl; [| exact Hf]; intros ? (_ & ? & ?); auto).
  clear R E Hi L Hl Hp Hc Hf. rename Hf2 into Hf. revert i b Hh Ei Hf. induction hs as [|pc0 hs IH]; intros i b Hh Ei Hf; [destruct i; discriminate |].
  unfold enc_hdr in Hh. cbn [map concat] in Hh. rewrite <- app_assoc in Hh.
  apply wc_agrees_app in Hh as [H1 Hh]. apply wc_agrees_app in Hh as [H2 Hh].
  rewrite !enc_u32_length in H2, Hh. fold (enc_hdr hs) in Hh. inversion Hf as [| ? ? [B1 B2] Hf']; subst.
  destruct i as [|i]; cbn in Ei.
  - injection Ei as <-. pose proof (agrees_ld m b _ H1) as E1. pose proof (agrees_ld m (b + 4) _ H2) as E2.
    rewrite enc_u32_length in E1, E2. replace (b + 8 * 0)%nat with b by lia. rewrite E1, E2.
    rewrite !u32_le by lia. auto.
  - assert (Hh' : wc_agrees (getm m) (b + 8) (enc_hdr hs)) by (repeat rewrite enc_u32_length in Hh; eapply wc_agrees_at; [| exact Hh]; lia).
    destruct (IH i (b + 8)%nat Hh' Ei Hf') as [E1 E2].
    replace (b + 8 * S i)%nat with (b + 8 + 8 * i)%nat by lia. auto.
Qed.

Print Assumptions enc_rels_rflat.

(** ** The boundary on the way out *)

Lemma ld_getm : forall m a k, (N.of_nat a + N.of_nat k <= mem_size m)%N ->
  exists l, wc_read (getm m) a k = Some l /\ le_val l = ld (mem_bytes m) (N.of_nat a) k /\
            map byte_of_ascii l = read_bytes (mem_bytes m) (N.of_nat a) k.
Proof.
  intros m a k H. rewrite (read_getm m a k) by lia. eexists. split; [reflexivity |].
  split; [apply le_val_byte |]. rewrite map_map. rewrite <- (map_id (read_bytes _ _ _)) at 2. apply map_ext.
  intros b. apply byte_of_ascii_of_byte.
Qed.

Lemma s64_wrap : forall z, Gir.in_range z = true -> s64 (wrap I64 z) = z.
Proof.
  intros z Hr. apply in_range_i64 in Hr. unfold wrap. rewrite modulus64. unfold s64.
  destruct (Z.ltb_spec z 0) as [Lt | Ge].
  - replace (z mod 2 ^ 64) with (z + 2 ^ 64) by (apply Z.mod_unique with (-1); lia).
    destruct (Z.ltb_spec (z + 2 ^ 64) (2 ^ 63)); lia.
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec z (2 ^ 63)); lia.
Qed.

Lemma rmem_ty_dec : forall m lim t v g a, wc_flat t = true -> enc_ty t v = Some g ->
  rmem_ty (mem_bytes m) lim t (N.of_nat a) g -> (lim <= mem_size m)%N ->
  dec_field (getm m) t a = Some v.
Proof.
  intros m lim t v g a Fl Ee H Hl. unfold inb in H.
  destruct t; try discriminate; destruct v; cbn [enc_ty] in Ee; try discriminate; cbn [dec_field];
    cbn [rmem_ty] in H; unfold inb in H.
  - reflexivity.
  - injection Ee as <-. destruct H as [Hb E].
    destruct (ld_getm m a 4) as [l [El [Vl _]]]; [lia |]. rewrite El, Vl, E. destruct b; reflexivity.
  - destruct (Gir.in_range z) eqn:Er; [| discriminate]. injection Ee as <-. destruct H as [_ [Hb E]].
    destruct (ld_getm m a 8) as [l [El [Vl _]]]; [lia |]. rewrite El, Vl, E, s64_wrap, Er by exact Er. reflexivity.
  - injection Ee as <-. destruct H as [Hb [[Hsb Hs] E]].
    destruct (ld_getm m a 4) as [l1 [El1 [Vl1 _]]]; [lia |].
    destruct (ld_getm m (a + 4) 4) as [l2 [El2 [Vl2 _]]]; [lia |].
    rewrite El1, El2. unfold dec_u32. rewrite Vl1, Vl2.
    replace (N.of_nat (a + 4)) with (N.of_nat a + 4)%N by lia. rewrite E, Nat2Z.id.
    unfold ldN in Hsb, Hs. pose proof (ld4_range (mem_bytes m) (N.of_nat a)) as R4.
    destruct (ld_getm m (Z.to_nat (ld (mem_bytes m) (N.of_nat a) 4)) (String.length s)) as [l3 [El3 [_ Bl3]]].
    { rewrite NZ_nat. unfold inb in Hsb. lia. }
    rewrite El3. f_equal. f_equal. rewrite NZ_nat, Hs in Bl3. unfold str_bytes in Bl3.
    rewrite <- (string_of_list_ascii_of_string s). f_equal.
    apply (f_equal (map ascii_of_byte)) in Bl3. rewrite !map_map in Bl3.
    rewrite !(map_ext (fun x => ascii_of_byte (byte_of_ascii x)) (fun x => x) ascii_of_byte_of_ascii), !map_id in Bl3.
    exact Bl3.
Qed.

Lemma flds_dec : forall m lim ts vs gs a off, forallb wc_flat ts = true -> row_enc ts vs = Some gs ->
  flds_ty (mem_bytes m) lim ts (N.of_nat a) (N.of_nat off) gs -> (lim <= mem_size m)%N ->
  dec_cols (getm m) ts a off = Some vs.
Proof.
  intros m lim. induction ts as [|t ts IH]; intros vs gs a off Fl Er H Hl;
    destruct vs as [|v vs]; cbn [row_enc] in Er; try discriminate; [reflexivity |].
  cbn [forallb] in Fl. apply andb_true_iff in Fl as [Ft Fs].
  destruct (enc_ty t v) as [g|] eqn:Eg; [| discriminate].
  destruct (row_enc ts vs) as [gs'|] eqn:Egs; [| discriminate]. injection Er as <-.
  cbn [flds_ty] in H. destruct H as [Hx Hr].
  rewrite up_flat in Hx, Hr by exact Ft. rewrite msize_flat in Hr by exact Ft. rewrite <- !Nat2N.inj_add in Hx, Hr.
  cbn [dec_cols]. rewrite (rmem_ty_dec m lim t v g _ Ft Eg Hx Hl).
  rewrite (IH vs gs' a _ Fs Egs Hr Hl). reflexivity.
Qed.

(** A boxed row's native values. *)
Definition unrow (g : gv) : option (list value) := match g with GL l => raws l | _ => None end.

Lemma elems_dec : forall m lim ts l rows a, forallb wc_flat ts = true ->
  elems (rmem (mem_bytes m) lim (YRaw ts)) (msize (YRaw ts)) (N.of_nat a) l ->
  all_some (map unrow l) = Some rows -> (lim <= mem_size m)%N ->
  WasmCodec.dec_rows (getm m) ts a (length l) = Some rows.
Proof.
  intros m lim ts. induction l as [|x l IH]; intros rows a Fl H Ea Hl; cbn in Ea.
  - injection Ea as <-. reflexivity.
  - destruct (unrow x) as [vs|] eqn:Ex; [| discriminate].
    destruct (all_some (map unrow l)) as [rs|] eqn:Er; [| discriminate]. injection Ea as <-.
    destruct H as [Hx Hr]. destruct x; cbn [rmem] in Hx; try contradiction.
    destruct Hx as [gs [[vs' [Ev Eg]] Hf]]. cbn [unrow] in Ex. rewrite Ex in Ev. injection Ev as <-.
    cbn [length WasmCodec.dec_rows]. change 0%N with (N.of_nat 0) in Hf.
    rewrite (flds_dec m lim ts vs gs a 0 Fl Eg Hf Hl).
    assert (Ea : (N.of_nat a + msize (YRaw ts))%N = N.of_nat (a + row_size ts)) by (rewrite msize_raw by exact Fl; lia).
    rewrite Ea in Hr. rewrite (IH rs _ Fl Hr eq_refl Hl). reflexivity.
Qed.

(** An output relation's (ptr, count) at [a], and its rows. *)
Definition out_at (m : N -> byte) (lim a : N) (ts : list ty) (rows : list (list value)) : Prop :=
  inb lim a 8 /\ exists l, ld m (a + 4) 4 = Z.of_nat (length l) /\
    inb lim (ldN m a) (msize (YRaw ts) * N.of_nat (length l)) /\
    elems (rmem m lim (YRaw ts)) (msize (YRaw ts)) (ldN m a) l /\ all_some (map unrow l) = Some rows.

Fixpoint wc_oks (ss : list (list ty)) (rs : list (list (list value))) : bool :=
  match ss, rs with
  | t :: ss', r :: rs' => wc_ok t (length r) && wc_oks ss' rs'
  | _, _ => true
  end.

Lemma out_at_dec : forall m lim a ts rows, forallb wc_flat ts = true -> out_at (mem_bytes m) lim a ts rows ->
  (lim <= mem_size m)%N ->
  exists p c, wc_read (getm m) (N.to_nat a) 4 = Some p /\ wc_read (getm m) (N.to_nat a + 4) 4 = Some c /\
    decode_facts (getm m) ts (dec_u32 p) (dec_u32 c) = if wc_ok ts (length rows) then Some rows else None.
Proof.
  intros m lim a ts rows Fl [Hb [l [Ec [Hi [He Ea]]]]] Hl. unfold inb in Hb.
  destruct (ld_getm m (N.to_nat a) 4) as [p [Ep [Vp _]]]; [lia |].
  destruct (ld_getm m (N.to_nat a + 4) 4) as [c [Ec' [Vc _]]]; [lia |].
  exists p, c. split; [exact Ep |]. split; [exact Ec' |].
  assert (Lr : length rows = length l).
  { clear -Ea. revert rows Ea. induction l as [|x l IH]; intros rows Ea; cbn in Ea; [injection Ea as <-; reflexivity |].
    destruct (unrow x); [| discriminate]. destruct (all_some (map unrow l)) eqn:E; [| discriminate].
    injection Ea as <-. cbn. f_equal. apply IH. reflexivity. }
  unfold dec_u32. rewrite Vp, Vc. rewrite N2Nat.id. replace (N.of_nat (N.to_nat a + 4)) with (a + 4)%N by lia.
  rewrite Ec, Nat2Z.id. unfold decode_facts. rewrite Lr.
  destruct (wc_ok ts (length l)); [| reflexivity].
  apply (elems_dec m lim ts l rows); [exact Fl | | exact Ea | exact Hl].
  unfold ldN in He. rewrite NZ_nat. exact He.
Qed.

(** The header at [h]: output [j]'s (ptr, count) at [h + 8 j]. *)
Theorem decode_outs : forall m lim outs rowss h, forallb (forallb wc_flat) outs = true ->
  length rowss = length outs -> (lim <= mem_size m)%N ->
  (forall j ts rows, nth_error outs j = Some ts -> nth_error rowss j = Some rows ->
     out_at (mem_bytes m) lim (h + 8 * N.of_nat j) ts rows) ->
  decode_rels (getm m) outs (N.to_nat h) = if wc_oks outs rowss then Some rowss else None.
Proof.
  intros m lim. induction outs as [|ts outs IH]; intros rowss h Fl Lr Hl H; destruct rowss as [|rows rowss];
    cbn in Lr; try discriminate; [reflexivity |].
  cbn [forallb] in Fl. apply andb_true_iff in Fl as [F1 F2].
  assert (H0 := H 0%nat ts rows eq_refl eq_refl). replace (h + 8 * N.of_nat 0)%N with h in H0 by lia.
  destruct (out_at_dec m lim h ts rows F1 H0 Hl) as [p [c [Ep [Ec Ed]]]].
  cbn [decode_rels]. rewrite Ep, Ec, Ed. cbn [wc_oks].
  destruct (wc_ok ts (length rows)); cbn [andb]; [| reflexivity].
  replace (N.to_nat h + 8)%nat with (N.to_nat (h + 8)) by lia.
  rewrite (IH rowss (h + 8)%N F2 ltac:(lia) Hl).
  - destruct (wc_oks outs rowss); reflexivity.
  - intros j ts' rows' E1 E2. replace (h + 8 + 8 * N.of_nat j)%N with (h + 8 * N.of_nat (S j))%N by lia.
    exact (H (S j) ts' rows' E1 E2).
Qed.

Print Assumptions decode_outs.

(** ** A list's cells are fewer than [2^32]

    Cell [i]'s address determines the rest of the chain, which ends at 0
    after exactly [length l] steps; so the addresses before the end are
    distinct, nonzero, and below [lim < 2^32]. *)

Lemma cptr_add : forall m p i k, cptr m p (i + k) = cptr m (cptr m p i) k.
Proof. intros m p i. revert p. induction i as [|i IH]; intros p k; [reflexivity |]. cbn [cptr Nat.add]. apply IH. Qed.

Lemma nodup_map_seq : forall (f : nat -> nat) n s,
  (forall i k, (s <= i < s + n)%nat -> (s <= k < s + n)%nat -> f i = f k -> i = k) -> NoDup (map f (List.seq s n)).
Proof.
  induction n as [|n IH]; intros s H; cbn [List.seq map]; constructor.
  - intros Hin. apply in_map_iff in Hin as [i [Ei Hi]]. apply in_seq in Hi.
    assert (i = s) by (apply H; lia). lia.
  - apply IH. intros i k Hi Hk E. apply H; lia.
Qed.

Lemma cells_len : forall R m lim p l, cells R m lim p l -> (lim < 2 ^ 32)%N -> (Z.of_nat (length l) < 2 ^ 32).
Proof.
  intros R m lim p l Hc Hl. set (n := length l).
  assert (Nz : forall i, (i < n)%nat -> cptr m p i <> 0%N /\ (cptr m p i + 8 <= lim)%N).
  { intros i Hi. destruct (nth_error l i) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold n in Hi; lia].
    destruct (cells_at R m lim l p i x Hc Ex) as [H0 [Hb _]]. unfold inb, payload in Hb. auto. }
  assert (Zn : cptr m p n = 0%N).
  { pose proof (cells_skip R m lim l p n Hc ltac:(unfold n; lia)) as Hs. unfold n in Hs.
    rewrite skipn_all in Hs. exact Hs. }
  assert (Inj : forall i k, (i < n)%nat -> (k < n)%nat -> cptr m p i = cptr m p k -> i = k).
  { intros i k Hi Hk E. destruct (Nat.lt_trichotomy i k) as [Lt | [Eq | Gt]]; [exfalso | exact Eq | exfalso].
    - assert (E2 : cptr m p (i + (n - k)) = cptr m p (k + (n - k))) by (rewrite !cptr_add, E; reflexivity).
      replace (k + (n - k))%nat with n in E2 by lia. rewrite Zn in E2. apply (proj1 (Nz (i + (n - k))%nat ltac:(lia))). exact E2.
    - assert (E2 : cptr m p (k + (n - i)) = cptr m p (i + (n - i))) by (rewrite !cptr_add, E; reflexivity).
      replace (i + (n - i))%nat with n in E2 by lia. rewrite Zn in E2. apply (proj1 (Nz (k + (n - i))%nat ltac:(lia))). exact E2. }
  set (xs := map (fun i => N.to_nat (cptr m p i)) (List.seq 0 n)).
  assert (Nd : NoDup xs).
  { apply nodup_map_seq. intros i k Hi Hk E. cbv beta in E. apply Inj; [lia | lia |]. lia. }
  assert (Inc : incl xs (List.seq 0 (N.to_nat lim))).
  { intros y Hy. unfold xs in Hy. apply in_map_iff in Hy as [i [<- Hi]]. apply in_seq in Hi.
    apply in_seq. destruct (Nz i ltac:(lia)). lia. }
  pose proof (NoDup_incl_length Nd Inc) as Ln. unfold xs in Ln. rewrite length_map, !length_seq in Ln. lia.
Qed.

(** ** The prologue: [in_globals] *)

Lemma in_globals_static : forall tss i c Gs code c', in_globals i tss c = (Gs, code, c') ->
  c' = mk_cst (c_locals c ++ repeat I32 (2 * length tss)) (c_data c) (c_insts c) /\ length Gs = length tss /\
  forall j tys, nth_error tss j = Some tys -> nth_error Gs j = Some (YV (YRaw tys), (length (c_locals c) + 2 * j)%nat).
Proof.
  induction tss as [|tys tss IH]; intros i c Gs code c' H; cbn [in_globals] in H.
  - injection H as <- <- <-. destruct c; cbn. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    intros [|j]; discriminate.
  - unfold fresh in H. cbn [fst snd] in H.
    destruct (in_globals (S i) tss (mk_cst (c_locals c ++ flat (YV (YRaw tys))) (c_data c) (c_insts c)))
      as [[Gs1 code1] c2] eqn:E. injection H as <- <- <-.
    destruct (IH _ _ _ _ _ E) as [-> [L R]]. cbn [c_locals c_data c_insts flat length].
    split; [rewrite <- app_assoc; replace (2 * S (length tss))%nat with (S (S (2 * length tss))) by lia; reflexivity |].
    split; [cbn; lia |].
    intros [|j] tys1 Ej; cbn in Ej |- *.
    + injection Ej as <-. rewrite Nat.add_0_r. reflexivity.
    + rewrite (R j tys1 Ej). f_equal. f_equal. cbn [c_locals]. rewrite ?length_app. cbn [flat length]. lia.
Qed.

Lemma in_globals_wp : forall M run tss i c Gs code c' s st (P : state -> list val -> Prop) bz (hs : list (Z * Z)),
  in_globals i tss c = (Gs, code, c') ->
  lv s 0 (V32 bz) -> 0 <= bz < 2 ^ 32 -> (1 <= length (c_locals c))%nat ->
  (length (c_locals c) + 2 * length tss <= length (s_locals s))%nat ->
  map typeof (lslice (s_locals s) (length (c_locals c)) (2 * length tss)) = repeat I32 (2 * length tss) ->
  length hs = length tss ->
  (forall j pc, nth_error hs j = Some pc ->
     (Z.to_N bz + N.of_nat (8 * (i + j)) + 8 <= mem_size (s_mem s))%N /\
     ld (mem_bytes (s_mem s)) (Z.to_N bz + N.of_nat (8 * (i + j))) 4 = fst pc /\
     ld (mem_bytes (s_mem s)) (Z.to_N bz + N.of_nat (8 * (i + j) + 4)) 4 = snd pc) ->
  (forall ls1, map typeof ls1 = map typeof (s_locals s) ->
     (forall x, (x < length (c_locals c) \/ length (c_locals c) + 2 * length tss <= x)%nat ->
        nth_error ls1 x = nth_error (s_locals s) x) ->
     (forall j pc, nth_error hs j = Some pc ->
        lslice ls1 (length (c_locals c) + 2 * j) 2 = [V32 (fst pc); V32 (snd pc)]) ->
     P (with_locals s ls1) st) ->
  wp M run code s st P.
Proof.
  intros M run. induction tss as [|tys tss IH]; intros i c Gs code c' s st P bz hs H Hb Rb L1 Ll Ty Lh Hh HP;
    cbn [in_globals] in H.
  - injection H as <- <- <-. apply wp_nil. destruct s as [ls g m]. cbn in *.
    replace (mk_state ls g m) with (with_locals (mk_state ls g m) ls) by reflexivity. apply HP; [reflexivity | auto |].
    intros j pc E. destruct hs; [destruct j; discriminate | cbn in Lh; discriminate].
  - unfold fresh in H. cbn [fst snd] in H.
    destruct (in_globals (S i) tss (mk_cst (c_locals c ++ flat (YV (YRaw tys))) (c_data c) (c_insts c)))
      as [[Gs1 code1] c2] eqn:E. injection H as <- <- <-.
    destruct hs as [|pc0 hs]; [discriminate |]. cbn [length] in Lh. injection Lh as Lh.
    set (k := length (c_locals c)) in *. cbn [length] in Ll, Ty.
    replace (2 * S (length tss))%nat with (S (S (2 * length tss))) in Ll, Ty by lia.
    destruct (nth_error (s_locals s) k) as [w0|] eqn:Ew0; [| apply nth_error_None in Ew0; lia].
    destruct (nth_error (s_locals s) (S k)) as [w1|] eqn:Ew1; [| apply nth_error_None in Ew1; lia].
    rewrite (lslice_S _ _ _ w0 Ew0), (lslice_S _ _ _ w1 Ew1) in Ty. cbn [map repeat] in Ty.
    injection Ty as Tw0 Tw1 Ty.
    destruct (Hh 0%nat pc0 eq_refl) as [B0 [E0a E0b]]. rewrite Nat.add_0_r in B0, E0a, E0b.
    cbn [app].
    apply wp_lget with (w := V32 bz); [exact Hb |].
    apply wp_load32; [exact Rb | lia |].
    match goal with |- context [ld ?m ?x 4] => replace (ld m x 4) with (fst pc0) by (rewrite <- E0a; f_equal) end.
    apply wp_lset with (w := w0); [exact Ew0 | rewrite Tw0; reflexivity |].
    set (s1 := with_locals s (lset (s_locals s) k [V32 (fst pc0)])).
    assert (Hk : (k < length (s_locals s))%nat) by lia.
    apply wp_lget with (w := V32 bz); [cbn [s1 s_locals with_locals]; rewrite nth_error_lset1_other by lia; exact Hb |].
    apply wp_load32; [exact Rb | cbn [s1 s_mem with_locals]; lia |]. cbn [s1 s_mem with_locals].
    match goal with |- context [ld ?m ?x 4] => replace (ld m x 4) with (snd pc0) by (rewrite <- E0b; f_equal) end.
    apply wp_lset with (w := w1); [cbn [s1 s_locals with_locals]; rewrite nth_error_lset1_other by lia; exact Ew1 | rewrite Tw1; reflexivity |].
    set (s2 := with_locals s1 (lset (s_locals s1) (S k) [V32 (snd pc0)])).
    assert (T2 : map typeof (s_locals s2) = map typeof (s_locals s)).
    { cbn [s2 s1 s_locals with_locals].
      rewrite (typeof_lset _ (S k) _ w1) by (try (rewrite nth_error_lset1_other by lia; exact Ew1); rewrite Tw1; reflexivity).
      apply (typeof_lset _ k _ w0 Ew0). rewrite Tw0. reflexivity. }
    assert (O2 : forall x, x <> k -> x <> S k -> nth_error (s_locals s2) x = nth_error (s_locals s) x).
    { intros x D1 D2. cbn [s2 s1 s_locals with_locals].
      rewrite nth_error_lset1_other by (rewrite ?lset1_length; lia). apply nth_error_lset1_other; lia. }
    assert (A1 : nth_error (s_locals s2) k = Some (V32 (fst pc0))).
    { cbn [s2 s1 s_locals with_locals]. rewrite nth_error_lset1_other by (rewrite ?lset1_length; lia).
      apply nth_error_lset1_same. lia. }
    assert (A2 : nth_error (s_locals s2) (S k) = Some (V32 (snd pc0))).
    { cbn [s2 s1 s_locals with_locals]. apply nth_error_lset1_same. rewrite lset1_length; lia. }
    eapply (IH (S i) _ Gs1 code1 c2 s2 st P bz hs E).
    + unfold lv. rewrite O2 by lia. exact Hb.
    + exact Rb.
    + cbn. rewrite length_app. lia.
    + cbn [c_locals]. rewrite length_app. cbn [flat length].
      assert (Lx : length (s_locals s2) = length (s_locals s)) by (rewrite <- (length_map typeof), T2, length_map; reflexivity).
      lia.
    + cbn [c_locals]. rewrite length_app. cbn [flat length].
      assert (Ty' : map typeof (lslice (s_locals s) (S (S k)) (2 * length tss)) = repeat I32 (2 * length tss)) by exact Ty.
      rewrite <- Ty'. unfold lslice. rewrite <- !firstn_map, <- !skipn_map. f_equal.
      apply nth_error_ext. intros x. rewrite !nth_error_skipn, !nth_error_map.
      rewrite O2 by lia. f_equal. f_equal. lia.
    + exact Lh.
    + intros j pc Ej. destruct (Hh (S j) pc Ej) as [B [Ea Eb]]. cbn [s2 s1 s_mem with_locals].
      replace (S i + j)%nat with (i + S j)%nat by lia. auto.
    + intros ls1 T1 O1 S1. cbn [s2 s1 with_locals s_globals s_mem s_locals] in *.
      change (P (with_locals s ls1) st).
      cbn [c_locals] in O1, S1. rewrite length_app in O1, S1. cbn [flat length] in O1, S1. fold k in O1, S1.
      apply HP.
      * rewrite T1. exact T2.
      * intros x Hx. cbn [length] in Hx. rewrite O1 by lia. apply O2; lia.
      * intros [|j] pc Ej; cbn in Ej.
        { injection Ej as <-. rewrite Nat.add_0_r.
          assert (B1 : nth_error ls1 k = Some (V32 (fst pc0))) by (rewrite O1 by lia; exact A1).
          assert (B2 : nth_error ls1 (S k) = Some (V32 (snd pc0))) by (rewrite O1 by lia; exact A2).
          rewrite (lslice_S _ _ _ _ B1), (lslice_S _ _ _ _ B2). reflexivity. }
        { replace (k + 2 * S j)%nat with (k + 2 + 2 * j)%nat by lia. exact (S1 j pc Ej). }
Qed.

Print Assumptions in_globals_wp.

(** ** The epilogue's two loops over an output list's cells *)

Lemma setl_ne : forall s k v x w, lv s k w -> x <> k -> nth_error (s_locals (setl s k v)) x = nth_error (s_locals s) x.
Proof.
  intros s k v x w H D. unfold setl. cbn [s_locals with_locals]. apply nth_error_lset1_other; [| exact D].
  eapply lv_length. exact H.
Qed.

Ltac sne := match goal with |- context [nth_error (s_locals (setl ?s ?k ?v)) ?x] =>
  match goal with H : lv s k _ |- _ => rewrite (setl_ne s k v x _ H) by (auto || lia) end end.

Lemma wrap64_small : forall z, 0 <= z < 2 ^ 64 -> wrap I64 z = z.
Proof. intros z H. apply wrap_small. rewrite modulus64. exact H. Qed.

(** The first loop: [kn] counts the cells from [kc]. *)
Lemma count_loop_wp : forall M F kc kn (R : N -> gv -> Prop) m0 lim l c0 s st rest P,
  kc <> kn -> cells R m0 lim c0 l -> (lim < 2 ^ 32)%N -> same_below lim m0 (mem_bytes (s_mem s)) ->
  (lim <= mem_size (s_mem s))%N ->
  lv s kc (V32 (Z.of_N c0)) -> lv s kn (V64 0) ->
  (forall s', map typeof (s_locals s') = map typeof (s_locals s) -> s_globals s' = s_globals s -> s_mem s' = s_mem s ->
     (forall x, x <> kc -> x <> kn -> nth_error (s_locals s') x = nth_error (s_locals s) x) ->
     lv s' kn (V64 (Z.of_nat (length l))) -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (IBlock None [ILoop None [ILocalGet kc; IEqz I32; IBrIf 1;
     ILocalGet kn; IConst I64 1; IBin I64 BAdd; ILocalSet kn;
     ILocalGet kc; ILoad I32 None 0; ILocalSet kc; IBr 0]] :: rest) s st P.
Proof.
  intros M F kc kn R m0 lim l c0 s st rest P D Hc Hl Sb Hm Kc Kn HQ.
  set (n := length l).
  assert (Ln : Z.of_nat n < 2 ^ 32) by exact (cells_len R m0 lim c0 l Hc Hl).
  set (Inv := fun i s' => (i <= n)%nat /\ map typeof (s_locals s') = map typeof (s_locals s) /\
     s_globals s' = s_globals s /\ s_mem s' = s_mem s /\
     (forall x, x <> kc -> x <> kn -> nth_error (s_locals s') x = nth_error (s_locals s) x) /\
     lv s' kc (V32 (Z.of_N (cptr m0 c0 i))) /\ lv s' kn (V64 (Z.of_nat i))).
  change (IBlock None [ILoop None [ILocalGet kc; IEqz I32; IBrIf 1;
     ILocalGet kn; IConst I64 1; IBin I64 BAdd; ILocalSet kn;
     ILocalGet kc; ILoad I32 None 0; ILocalSet kc; IBr 0]])
    with (loop ([ILocalGet kc; IEqz I32] ++ IBrIf 1 :: [ILocalGet kn; IConst I64 1; IBin I64 BAdd; ILocalSet kn;
     ILocalGet kc; ILoad I32 None 0; ILocalSet kc] ++ [IBr 0])).
  apply (wp_guarded_loop M _ _ Inv (Inv n) n F 0%nat s st rest P).
  - intros F' j s' [Hj [T [G [Me [O [Kc' Kn']]]]]].
    set (c := cptr m0 c0 j) in *.
    assert (Hcr : (c < 2 ^ 32)%N) by (apply (cptr_range R m0 lim l c0 j Hc Hj Hl)).
    assert (Hcs : cells R m0 lim c (skipn j l)) by (apply cells_skip; [exact Hc | exact Hj]).
    apply wp_lget with (w := V32 (Z.of_N c)); [exact Kc' |].
    apply wp_cons. cbn [step exec_basic as_t bool_val]. rewrite wrap32_small by lia. apply wp_nil.
    eexists. split; [reflexivity |].
    destruct (Z.eqb_spec (Z.of_N c) 0) as [Ez | Ez].
    + rewrite if_wrap1. assert (Ec : c = 0%N) by lia.
      apply (cells_end _ _ _ _ _ Hcs) in Ec.
      assert (j = n) by (apply (f_equal (@length gv)) in Ec; rewrite length_skipn in Ec; cbn in Ec; unfold n in *; lia).
      subst j. repeat split; assumption.
    + rewrite if_wrap0.
      assert (Hjn : (j < n)%nat).
      { destruct (Nat.lt_ge_cases j n) as [L | L]; [exact L |]. exfalso. apply Ez.
        assert (E : skipn j l = []) by (apply skipn_all2; unfold n in L; lia).
        rewrite E in Hcs. cbn in Hcs. rewrite Hcs. reflexivity. }
      split; [exact Hjn |].
      destruct (nth_error l j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold n in Hjn; lia].
      destruct (cells_at R m0 lim l c0 j x Hc Ex) as [Hc0 [Hcb _]]. fold c in Hc0, Hcb. unfold inb, payload in Hcb.
      apply wp_lget with (w := V64 (Z.of_nat j)); [exact Kn' |].
      apply wp_cons. cbn [step exec_basic mkval].
      apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
      match goal with |- wp _ _ _ _ (V64 ?x :: _) _ => replace x with (Z.of_nat (S j))
        by (wsimp; change (wrap I64 1) with 1; rewrite wrap64_small; lia) end.
      apply (wp_lset' M _ kn _ s' [] _ (V64 (Z.of_nat (S j))) (V64 (Z.of_nat j)) Kn' eq_refl).
      set (s1 := setl s' kn (V64 (Z.of_nat (S j)))).
      assert (Kc1 : lv s1 kc (V32 (Z.of_N c))) by (unfold lv, s1; sne; exact Kc').
      apply wp_lget with (w := V32 (Z.of_N c)); [exact Kc1 |].
      apply wp_load32; [lia | unfold s1; rewrite setl_mem, Me, N2Z.id; lia |].
      assert (Eld : ld (mem_bytes (s_mem s1)) (Z.to_N (Z.of_N c) + 0) 4 = Z.of_N (cptr m0 c0 (S j))).
      { unfold s1. rewrite setl_mem, Me, N2Z.id, N.add_0_r.
        rewrite (mono_ld m0 (mem_bytes (s_mem s)) lim lim) by (split; [exact Sb | lia] || lia).
        rewrite cptr_S. fold c. unfold ldN. rewrite Z2N.id by (apply ld4_range). reflexivity. }
      rewrite Eld.
      apply (wp_lset' M _ kc [] s1 [] _ (V32 (Z.of_N (cptr m0 c0 (S j)))) (V32 (Z.of_N c)) Kc1 eq_refl).
      apply wp_nil.
      split; [lia |].
      split; [rewrite (typeof_setl s1 kc (V32 (Z.of_N (cptr m0 c0 (S j)))) (V32 (Z.of_N c)) Kc1 eq_refl); unfold s1;
              rewrite (typeof_setl s' kn (V64 (Z.of_nat (S j))) (V64 (Z.of_nat j)) Kn' eq_refl); exact T |].
      split; [rewrite setl_globals; unfold s1; rewrite setl_globals; exact G |].
      split; [rewrite setl_mem; unfold s1; rewrite setl_mem; exact Me |].
      split; [intros y D1 D2; sne; unfold s1; sne; apply O; assumption |].
      split; [eapply lv_setl_same; exact Kc1 |].
      apply lv_setl_ne; [eapply lv_setl_same; exact Kn' | congruence | eapply lv_length; exact Kc1].
  - split; [lia |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [intros; reflexivity |]. split; [exact Kc | exact Kn].
  - intros s' [Hj [T [G [Me [O [_ Kn']]]]]]. apply HQ; assumption.
Qed.

Print Assumptions count_loop_wp.

(** The second loop: each cell's payload ([rs] bytes) copied to [ki],
    one after another from [d]. *)
Lemma copy_loop_wp : forall M F kc ki (R : N -> gv -> Prop) m0 lim l c0 d rs s st rest P,
  kc <> ki -> cells R m0 lim c0 l -> (lim < 2 ^ 32)%N -> same_below lim m0 (mem_bytes (s_mem s)) ->
  (lim <= mem_size (s_mem s))%N -> (lim <= d)%N ->
  (d + rs * N.of_nat (length l) <= mem_size (s_mem s))%N -> (d + rs * N.of_nat (length l) < 2 ^ 32)%N ->
  lv s kc (V32 (Z.of_N c0)) -> lv s ki (V32 (Z.of_N d)) ->
  (forall s', map typeof (s_locals s') = map typeof (s_locals s) -> s_globals s' = s_globals s ->
     mem_pages (s_mem s') = mem_pages (s_mem s) ->
     (forall x, x <> kc -> x <> ki -> nth_error (s_locals s') x = nth_error (s_locals s) x) ->
     (forall x, (x < d \/ d + rs * N.of_nat (length l) <= x)%N -> mem_bytes (s_mem s') x = mem_bytes (s_mem s) x) ->
     (forall i, (i < length l)%nat -> exists mc, same_below lim m0 mc /\
        Sh mc (mem_bytes (s_mem s')) (cptr m0 c0 i + payload) (d + N.of_nat i * rs) rs) ->
     wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (IBlock None [ILoop None [ILocalGet kc; IEqz I32; IBrIf 1;
     ILocalGet ki; ILocalGet kc; IConst I32 (Z.of_N payload); IBin I32 BAdd; IConst I32 (Z.of_N rs); IMemCopy;
     ILocalGet ki; IConst I32 (Z.of_N rs); IBin I32 BAdd; ILocalSet ki;
     ILocalGet kc; ILoad I32 None 0; ILocalSet kc; IBr 0]] :: rest) s st P.
Proof.
  intros M F kc ki R m0 lim l c0 d rs s st rest P D Hc Hl Sb Hm Hd Hds Hd32 Kc Ki HQ.
  set (n := length l) in *.
  assert (Ln : Z.of_nat n < 2 ^ 32) by exact (cells_len R m0 lim c0 l Hc Hl).
  set (Inv := fun i s' => (i <= n)%nat /\ map typeof (s_locals s') = map typeof (s_locals s) /\
     s_globals s' = s_globals s /\ mem_pages (s_mem s') = mem_pages (s_mem s) /\
     (forall x, x <> kc -> x <> ki -> nth_error (s_locals s') x = nth_error (s_locals s) x) /\
     (forall x, (x < d \/ d + rs * N.of_nat i <= x)%N -> mem_bytes (s_mem s') x = mem_bytes (s_mem s) x) /\
     (forall i', (i' < i)%nat -> exists mc, same_below lim m0 mc /\
        Sh mc (mem_bytes (s_mem s')) (cptr m0 c0 i' + payload) (d + N.of_nat i' * rs) rs) /\
     lv s' kc (V32 (Z.of_N (cptr m0 c0 i))) /\ lv s' ki (V32 (Z.of_N (d + N.of_nat i * rs)))).
  change (IBlock None [ILoop None [ILocalGet kc; IEqz I32; IBrIf 1;
     ILocalGet ki; ILocalGet kc; IConst I32 (Z.of_N payload); IBin I32 BAdd; IConst I32 (Z.of_N rs); IMemCopy;
     ILocalGet ki; IConst I32 (Z.of_N rs); IBin I32 BAdd; ILocalSet ki;
     ILocalGet kc; ILoad I32 None 0; ILocalSet kc; IBr 0]])
    with (loop ([ILocalGet kc; IEqz I32] ++ IBrIf 1 :: [
     ILocalGet ki; ILocalGet kc; IConst I32 (Z.of_N payload); IBin I32 BAdd; IConst I32 (Z.of_N rs); IMemCopy;
     ILocalGet ki; IConst I32 (Z.of_N rs); IBin I32 BAdd; ILocalSet ki;
     ILocalGet kc; ILoad I32 None 0; ILocalSet kc] ++ [IBr 0])).
  apply (wp_guarded_loop M _ _ Inv (Inv n) n F 0%nat s st rest P).
  - intros F' j s' [Hj [T [G [Pg [O [Mo [Shs [Kc' Ki']]]]]]]].
    set (c := cptr m0 c0 j) in *.
    assert (Hcr : (c < 2 ^ 32)%N) by (apply (cptr_range R m0 lim l c0 j Hc Hj Hl)).
    assert (Hcs : cells R m0 lim c (skipn j l)) by (apply cells_skip; [exact Hc | exact Hj]).
    apply wp_lget with (w := V32 (Z.of_N c)); [exact Kc' |].
    apply wp_cons. cbn [step exec_basic as_t bool_val]. rewrite wrap32_small by lia. apply wp_nil.
    eexists. split; [reflexivity |].
    destruct (Z.eqb_spec (Z.of_N c) 0) as [Ez | Ez].
    + rewrite if_wrap1. assert (Ec : c = 0%N) by lia.
      apply (cells_end _ _ _ _ _ Hcs) in Ec.
      assert (j = n) by (apply (f_equal (@length gv)) in Ec; rewrite length_skipn in Ec; cbn in Ec; unfold n in *; lia).
      subst j. repeat split; assumption.
    + rewrite if_wrap0.
      assert (Hjn : (j < n)%nat).
      { destruct (Nat.lt_ge_cases j n) as [L | L]; [exact L |]. exfalso. apply Ez.
        assert (E : skipn j l = []) by (apply skipn_all2; unfold n in L; lia).
        rewrite E in Hcs. cbn in Hcs. rewrite Hcs. reflexivity. }
      split; [exact Hjn |].
      destruct (nth_error l j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold n in Hjn; lia].
      destruct (cells_at R m0 lim l c0 j x Hc Ex) as [Hc0 [Hcb _]]. fold c in Hc0, Hcb. unfold inb, payload in Hcb.
      assert (Hjr : (d + N.of_nat j * rs + rs <= d + rs * N.of_nat n)%N) by nia.
      assert (Hrs : (rs < 2 ^ 32)%N) by nia.
      set (a := (d + N.of_nat j * rs)%N) in *.
      apply wp_lget with (w := V32 (Z.of_N a)); [exact Ki' |].
      apply wp_lget with (w := V32 (Z.of_N c)); [exact Kc' |].
      apply wp_cons. cbn [step exec_basic mkval].
      apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
      apply wp_cons. cbn [step exec_basic mkval].
      apply wp_cons. cbn [step exec_basic].
      change (Z.of_N payload) with 8.
      replace (wrap I32 (wrap I32 (wrap I32 (Z.of_N c) + wrap I32 (wrap I32 8)))) with (Z.of_N (c + 8))
        by (wsimp; rewrite wrap32_small; lia).
      rewrite (wrap32_small (wrap I32 (Z.of_N rs))) by (rewrite wrap32_small; lia).
      rewrite (wrap32_small (Z.of_N rs)) by lia.
      rewrite (wrap32_small (Z.of_N a)) by lia.
      rewrite (wrap32_small (Z.of_N (c + 8))) by lia.
      rewrite !N2Z.id.
      destruct (in_bounds (s_mem s') a rs && in_bounds (s_mem s') (c + 8) rs) eqn:Eb; [| exact I].
      cbv beta iota.
      set (m1 := copy_bytes (mem_bytes (s_mem s')) a (c + 8) rs).
      set (s1 := with_mem s' (mk_mem m1 (mem_pages (s_mem s')))).
      apply wp_lget with (w := V32 (Z.of_N a)); [exact Ki' |].
      apply wp_cons. cbn [step exec_basic mkval].
      apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
      match goal with |- wp _ _ _ _ (V32 ?x :: _) _ => replace x with (Z.of_N (d + N.of_nat (S j) * rs))
        by (wsimp; rewrite wrap32_small; [unfold a; nia | unfold a; nia]) end.
      apply (wp_lset' M _ ki _ s1 [] _ (V32 (Z.of_N (d + N.of_nat (S j) * rs))) (V32 (Z.of_N a)) Ki' eq_refl).
      assert (Ki1 : lv s1 ki (V32 (Z.of_N a))) by exact Ki'.
      set (s2 := setl s1 ki (V32 (Z.of_N (d + N.of_nat (S j) * rs)))).
      assert (Kc2 : lv s2 kc (V32 (Z.of_N c))) by (unfold lv, s2; sne; exact Kc').
      apply wp_lget with (w := V32 (Z.of_N c)); [exact Kc2 |].
      assert (Ms2 : mem_size (s_mem s2) = mem_size (s_mem s))
        by (unfold s2; rewrite setl_mem; unfold s1, mem_size; cbn [with_mem s_mem mem_pages]; rewrite Pg; reflexivity).
      apply wp_load32; [lia | rewrite N2Z.id, Ms2; lia |].
      assert (Eld : ld (mem_bytes (s_mem s2)) (Z.to_N (Z.of_N c) + 0) 4 = Z.of_N (cptr m0 c0 (S j))).
      { unfold s2. rewrite setl_mem. unfold s1. cbn [with_mem s_mem mem_bytes]. unfold m1. rewrite N2Z.id, N.add_0_r.
        rewrite (ld_ext _ (mem_bytes (s_mem s')) c 4) by (intros y Hy; apply copy_out; unfold a; lia).
        rewrite (ld_ext _ m0 c 4) by (intros y Hy; rewrite Mo by lia; apply Sb; lia).
        rewrite cptr_S. fold c. unfold ldN. rewrite Z2N.id by (apply ld4_range). reflexivity. }
      rewrite Eld.
      apply (wp_lset' M _ kc [] s2 [] _ (V32 (Z.of_N (cptr m0 c0 (S j)))) (V32 (Z.of_N c)) Kc2 eq_refl).
      apply wp_nil.
      assert (Mem3 : mem_bytes (s_mem (setl s2 kc (V32 (Z.of_N (cptr m0 c0 (S j)))))) = m1)
        by (rewrite setl_mem; unfold s2; rewrite setl_mem; reflexivity).
      split; [lia |].
      split; [rewrite (typeof_setl s2 kc (V32 (Z.of_N (cptr m0 c0 (S j)))) (V32 (Z.of_N c)) Kc2 eq_refl); unfold s2;
              rewrite (typeof_setl s1 ki (V32 (Z.of_N (d + N.of_nat (S j) * rs))) (V32 (Z.of_N a)) Ki' eq_refl); exact T |].
      split; [rewrite setl_globals; unfold s2; rewrite setl_globals; exact G |].
      split; [rewrite setl_mem; unfold s2; rewrite setl_mem; exact Pg |].
      split; [intros y D1 D2; sne; unfold s2; sne; apply O; assumption |].
      split.
      { intros y Hy. rewrite Mem3. unfold m1. rewrite copy_out by (unfold a; nia). apply Mo. nia. }
      split.
      { intros i' Hi'. rewrite Mem3. destruct (Nat.eq_dec i' j) as [-> | Dij].
        - exists (mem_bytes (s_mem s')). split.
          + intros y Hy. rewrite Mo by lia. apply Sb. exact Hy.
          + intros y Hy. unfold m1. rewrite read_copy by (unfold a; lia). fold c. f_equal. unfold a, payload. lia.
        - destruct (Shs i' ltac:(lia)) as [mc [Smc Shc]]. exists mc. split; [exact Smc |].
          intros y Hy. unfold m1. rewrite copy_out by (unfold a; nia). apply Shc. exact Hy. }
      split; [eapply lv_setl_same; exact Kc2 |].
      apply lv_setl_ne; [eapply lv_setl_same; exact Ki' | congruence | eapply lv_length; exact Kc2].
  - split; [lia |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [intros; reflexivity |]. split; [intros; reflexivity |]. split; [intros; lia |].
    split; [exact Kc | replace (d + N.of_nat 0 * rs)%N with d by lia; exact Ki].
  - intros s' [Hj [T [G [Pg [O [Mo [Shs _]]]]]]]. apply HQ; try assumption.
Qed.

Print Assumptions copy_loop_wp.

(** ** The epilogue's invariant

    After the main's record (laid out in [m0] below [hp0]) and the header
    at [h] (its [n] slots, [hp0 <= h]), outputs [pre] are done: slot [i]
    holds output [i]'s (ptr, count), its rows [rd]'s [i]th. Each done
    output is stated for every memory [m'] that keeps its bytes (below
    [hp0], its slot, its rows [q, q + c)), so later writes elsewhere keep
    it; those bytes are below the arena's top. *)
Definition oinv (m0 : N -> byte) (hp0 h : N) (n : nat) (pre : list (list ty)) (rd : list (list (list value)))
    (s : state) (hp : N) : Prop :=
  arena (s_globals s) (s_mem s) hp /\ (hp0 <= h)%N /\ (h + 8 * N.of_nat n <= hp)%N /\
  same_below hp0 m0 (mem_bytes (s_mem s)) /\ length rd = length pre /\ (length pre <= n)%nat /\
  forall i ts rows, nth_error pre i = Some ts -> nth_error rd i = Some rows ->
    exists q c L, (q + c <= hp)%N /\ (q + c <= hp0 \/ h + 8 * N.of_nat n <= q)%N /\
      (h + 8 * N.of_nat n <= L)%N /\ (L <= hp)%N /\
      forall m' lim, (L <= lim)%N ->
        (forall x, (x < hp0 \/ (h + 8 * N.of_nat i <= x < h + 8 * N.of_nat i + 8) \/ (q <= x < q + c))%N ->
           m' x = mem_bytes (s_mem s) x) ->
        out_at m' lim (h + 8 * N.of_nat i) ts rows.

(** Writes at or above the top, or into the slots not done yet, keep it. *)
Lemma oinv_frame : forall m0 hp0 h n pre rd s hp s' hp',
  oinv m0 hp0 h n pre rd s hp -> arena (s_globals s') (s_mem s') hp' -> (hp <= hp')%N ->
  (forall x, (x < hp)%N -> ~ (h + 8 * N.of_nat (length pre) <= x < h + 8 * N.of_nat n)%N ->
     mem_bytes (s_mem s') x = mem_bytes (s_mem s) x) ->
  oinv m0 hp0 h n pre rd s' hp'.
Proof.
  intros m0 hp0 h n pre rd s hp s' hp' [A [H1 [H2 [Sb [Lr [Lp Ho]]]]]] A' Le Hk.
  split; [exact A' |]. split; [exact H1 |]. split; [lia |].
  split; [intros x Hx; rewrite Hk by lia; apply Sb, Hx |].
  split; [exact Lr |]. split; [exact Lp |].
  intros i ts rows Ei Er. assert (Hi : (i < length pre)%nat) by (apply nth_error_Some; congruence).
  destruct (Ho i ts rows Ei Er) as [q [c [L [Q1 [Q2 [Q3 [Q4 Q5]]]]]]].
  exists q, c, L. split; [lia |]. split; [exact Q2 |]. split; [exact Q3 |]. split; [lia |].
  intros m' lim HL Hm. apply Q5; [exact HL |]. intros x Hx. rewrite Hm by exact Hx. apply Hk; lia.
Qed.

(** One more output done. *)
Lemma oinv_snoc : forall m0 hp0 h n pre rd s hp ts rows q c L,
  oinv m0 hp0 h n pre rd s hp -> (length pre < n)%nat ->
  (q + c <= hp)%N -> (q + c <= hp0 \/ h + 8 * N.of_nat n <= q)%N ->
  (h + 8 * N.of_nat n <= L)%N -> (L <= hp)%N ->
  (forall m' lim, (L <= lim)%N ->
     (forall x, (x < hp0 \/ (h + 8 * N.of_nat (length pre) <= x < h + 8 * N.of_nat (length pre) + 8) \/ (q <= x < q + c))%N ->
        m' x = mem_bytes (s_mem s) x) ->
     out_at m' lim (h + 8 * N.of_nat (length pre)) ts rows) ->
  oinv m0 hp0 h n (pre ++ [ts]) (rd ++ [rows]) s hp.
Proof.
  intros m0 hp0 h n pre rd s hp ts rows q c L [A [H1 [H2 [Sb [Lr [Lp Ho]]]]]] Lt Q1 Q2 Q3 Q4 Q5.
  split; [exact A |]. split; [exact H1 |]. split; [exact H2 |]. split; [exact Sb |].
  split; [rewrite !length_app; cbn; lia |]. split; [rewrite length_app; cbn; lia |].
  intros i ts' rows' Ei Er. destruct (Nat.lt_ge_cases i (length pre)) as [Li | Li].
  - rewrite nth_error_app1 in Ei by exact Li. rewrite nth_error_app1 in Er by lia. exact (Ho i ts' rows' Ei Er).
  - rewrite nth_error_app2 in Ei by exact Li. rewrite nth_error_app2 in Er by lia. rewrite Lr in Er.
    assert (Hl1 : (i - length pre < length [ts])%nat) by (apply nth_error_Some; congruence).
    cbn [length] in Hl1. assert (Ei' : i = length pre) by lia. subst i.
    rewrite Nat.sub_diag in Ei, Er. cbn in Ei, Er. injection Ei as <-. injection Er as <-.
    exists q, c, L. auto.
Qed.

Definition unrows_w (g : gv) : option (list (list value)) :=
  match g with GL l => all_some (map unrow l) | _ => None end.

Lemma all_some_intro : forall {A B} (f : A -> option B) l, (forall x, In x l -> exists y, f x = Some y) ->
  exists ys, all_some (map f l) = Some ys /\ length ys = length l.
Proof.
  intros A B f. induction l as [|x l IH]; intros H; [exists []; split; reflexivity |].
  destruct (H x (or_introl eq_refl)) as [y Ey]. destruct IH as [ys [Eys Ly]]; [intros z Hz; apply H; right; exact Hz |].
  exists (y :: ys). cbn. rewrite Ey, Eys. split; [reflexivity | cbn; lia].
Qed.

Lemma raw_unrow : forall m lim ts a x, rmem m lim (YRaw ts) a x -> exists vs, unrow x = Some vs.
Proof.
  intros m lim ts a x H. destruct x; cbn [rmem] in H; try contradiction.
  destruct H as [gs [[vs [Ev _]] _]]. exists vs. exact Ev.
Qed.

Lemma elems_in : forall (R : N -> gv -> Prop) sz p l x, elems R sz p l -> In x l -> exists a, R a x.
Proof.
  intros R sz p l. revert p. induction l as [|y l IH]; intros p x H Hx; [destruct Hx |].
  destruct H as [Hy Hl]. destruct Hx as [<- | Hx]; [eauto | eapply IH; eauto].
Qed.

Lemma cells_in : forall (R : N -> gv -> Prop) m lim p l x, cells R m lim p l -> In x l -> exists a, R a x.
Proof.
  intros R m lim p l. revert p. induction l as [|y l IH]; intros p x H Hx; [destruct Hx |].
  destruct H as [_ [_ [Hy Hl]]]. destruct Hx as [<- | Hx]; [eauto | eapply IH; eauto].
Qed.

Lemma elems_intro : forall (R : N -> gv -> Prop) sz p l,
  (forall i x, nth_error l i = Some x -> R (p + N.of_nat i * sz)%N x) -> elems R sz p l.
Proof.
  intros R sz p l. revert p. induction l as [|x l IH]; intros p H; [exact I |]. split.
  - specialize (H 0%nat x eq_refl). rewrite N.mul_0_l, N.add_0_r in H. exact H.
  - apply IH. intros i y Ey. specialize (H (S i) y Ey). replace (p + sz + N.of_nat i * sz)%N with (p + N.of_nat (S i) * sz)%N by lia.
    exact H.
Qed.

Lemma flat_col_wc : forall ts, forallb flat_col ts = forallb wc_flat ts.
Proof. induction ts as [|t ts IH]; [reflexivity |]. cbn. rewrite IH. destruct t; reflexivity. Qed.

(** An output that is already an array ([YV]): its (ptr, count) into the
    header. *)
Lemma outv_wp : forall M F kr kh j off tys m0 hp0 h n pre rd pz a v s hp st rest (P : state -> list val -> Prop),
  kr <> kh -> lv s kr (V32 pz) -> lv s kh (V32 (Z.of_N h)) -> 0 <= pz < 2 ^ 32 -> a = (Z.to_N pz + off)%N ->
  rmem m0 hp0 (YV (YRaw tys)) a v -> forallb wc_flat tys = true ->
  oinv m0 hp0 h n pre rd s hp -> length pre = j -> (j < n)%nat -> (hp0 <= hp)%N ->
  (forall s' rows, oinv m0 hp0 h n (pre ++ [tys]) (rd ++ [rows]) s' hp -> unrows_w v = Some rows ->
     s_locals s' = s_locals s -> s_globals s' = s_globals s -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) ([ILocalGet kh; ILocalGet kr; ILoad I32 None off; IStore I32 None (N.of_nat (8 * j));
                    ILocalGet kh; ILocalGet kr; ILoad I32 None (off + 4); IStore I32 None (N.of_nat (8 * j + 4))] ++ rest) s st P.
Proof.
  intros M F kr kh j off tys m0 hp0 h n pre rd pz a v s hp st rest P Dk Kr Kh Rp Ea Hv Fl Hi Lj Hj Lh HQ.
  pose proof Hi as [A [H1 [H2 [Sb [Lr [Lp Ho]]]]]].
  pose proof A as [g' [_ [Hle [_ [H32 _]]]]].
  destruct v as [| | | | | | | l | | | ]; cbn [rmem] in Hv; try contradiction.
  destruct Hv as [Hb [[Ec Ec32] [Hin He]]]. unfold inb in Hb, Hin.
  set (q := ldN m0 a). set (cnt := ld m0 (a + 4) 4).
  assert (Eq : ld (mem_bytes (s_mem s)) a 4 = Z.of_N q).
  { unfold q, ldN. rewrite Z2N.id by apply ld4_range. apply ld_ext. intros y Hy. apply Sb. lia. }
  assert (Ecn : ld (mem_bytes (s_mem s)) (a + 4) 4 = cnt).
  { unfold cnt. apply ld_ext. intros y Hy. apply Sb. lia. }
  assert (Hq32 : (q < 2 ^ 32)%N) by (unfold q, ldN; pose proof (ld4_range m0 a); lia).
  destruct (all_some_intro unrow l) as [rows [Erows _]].
  { intros x Hx. destruct (elems_in _ _ _ _ x He Hx) as [b Hb']. exact (raw_unrow _ _ _ _ _ Hb'). }
  cbn [app].
  apply wp_lget with (w := V32 (Z.of_N h)); [exact Kh |].
  apply wp_lget with (w := V32 pz); [exact Kr |].
  apply wp_load32; [exact Rp | rewrite <- Ea; lia |]. rewrite <- Ea, Eq.
  apply wp_store32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id, wrap32_small by lia.
  set (m1 := write_bytes (mem_bytes (s_mem s)) (h + N.of_nat (8 * j)) (WasmSub.le_bytes 4 (Z.of_N q))).
  set (s1 := with_mem s (mk_mem m1 (mem_pages (s_mem s)))).
  apply wp_lget with (w := V32 (Z.of_N h)); [exact Kh |].
  apply wp_lget with (w := V32 pz); [exact Kr |].
  assert (Ecn1 : ld (mem_bytes (s_mem s1)) (Z.to_N pz + (off + 4)) 4 = cnt).
  { rewrite N.add_assoc, <- Ea. cbn [s1 with_mem s_mem mem_bytes]. unfold m1.
    rewrite ld_write_out by (rewrite GirWasmProof.le_bytes_length; cbn [length]; lia). exact Ecn. }
  apply wp_load32; [exact Rp | cbn [s1 with_mem s_mem]; unfold mem_size in *; cbn [mem_pages]; lia |]. rewrite Ecn1.
  apply wp_store32; [lia | rewrite N2Z.id; cbn [s1 with_mem s_mem]; unfold mem_size in *; cbn [mem_pages]; lia |].
  rewrite N2Z.id, (wrap32_small cnt) by (unfold cnt; apply ld4_range).
  set (m2 := write_bytes (mem_bytes (s_mem s1)) (h + N.of_nat (8 * j + 4)) (WasmSub.le_bytes 4 cnt)).
  set (s2 := with_mem s1 (mk_mem m2 (mem_pages (s_mem s1)))).
  assert (M2out : forall x, (x < h + 8 * N.of_nat j \/ h + 8 * N.of_nat j + 8 <= x)%N -> m2 x = mem_bytes (s_mem s) x).
  { intros x Hx. unfold m2. rewrite write_bytes_out by (rewrite GirWasmProof.le_bytes_length; cbn [length]; lia).
    cbn [s1 with_mem s_mem mem_bytes]. unfold m1. apply write_bytes_out. rewrite GirWasmProof.le_bytes_length. cbn [length]. lia. }
  assert (M2q : ld m2 (h + 8 * N.of_nat j) 4 = Z.of_N q).
  { unfold m2. rewrite ld_write_out by (rewrite GirWasmProof.le_bytes_length; cbn [length]; lia).
    cbn [s1 with_mem s_mem mem_bytes]. unfold m1. replace (h + 8 * N.of_nat j)%N with (h + N.of_nat (8 * j))%N by lia.
    rewrite ld_write. apply Z.mod_small. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). lia. }
  assert (M2c : ld m2 (h + 8 * N.of_nat j + 4) 4 = cnt).
  { unfold m2. replace (h + 8 * N.of_nat j + 4)%N with (h + N.of_nat (8 * j + 4))%N by lia.
    rewrite ld_write. apply Z.mod_small. pose proof (ld4_range m0 (a + 4)). unfold cnt. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). lia. }
  assert (A2 : arena (s_globals s2) (s_mem s2) hp) by (apply (arena_pages _ (s_mem s)); [exact A | reflexivity]).
  apply HQ with (rows := rows).
  - eapply oinv_snoc with (q := q) (c := (msize (YRaw tys) * N.of_nat (length l))%N) (L := hp).
    + eapply oinv_frame; [exact Hi | exact A2 | lia |]. intros x Hx Hn. cbn [s2 with_mem s_mem mem_bytes].
      apply M2out. rewrite Lj in Hn. lia.
    + lia.
    + lia.
    + left. lia.
    + exact H2.
    + lia.
    + intros m' lim HL Hm. rewrite Lj. split; [unfold inb; lia |]. exists l.
      assert (Hm2 : forall x, (h + 8 * N.of_nat j <= x < h + 8 * N.of_nat j + 8)%N -> m' x = m2 x)
        by (intros x Hx; rewrite Hm by (right; left; rewrite Lj; exact Hx); reflexivity).
      assert (Hm0 : forall x, (x < hp0)%N -> m' x = m0 x)
        by (intros x Hx; rewrite Hm by (left; exact Hx); cbn [s2 with_mem s_mem mem_bytes]; rewrite M2out by lia; apply Sb, Hx).
      assert (Eq' : ldN m' (h + 8 * N.of_nat j) = q).
      { unfold ldN. rewrite (ld_ext m' m2) by (intros y Hy; apply Hm2; lia). rewrite M2q. apply N2Z.id. }
      split; [rewrite (ld_ext m' m2) by (intros y Hy; apply Hm2; lia); rewrite M2c; unfold cnt; lia |].
      rewrite Eq'. split; [unfold inb; lia |]. split; [| exact Erows].
      eapply elems_mono_s; [| exact He]. split; [intros x Hx; apply Hm0, Hx | lia].
  - cbn [unrows_w]. exact Erows.
  - reflexivity.
  - reflexivity.
Qed.

Print Assumptions outv_wp.

