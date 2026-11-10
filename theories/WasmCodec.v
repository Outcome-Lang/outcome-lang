(** * WasmCodec: ol facts to and from a Wasm module's linear memory

    The host side of the Wasm backend (docs/archive/research/wasm_backend.md,
    "Layout as implemented by the codec") moves a tick's input facts into
    the module's memory and reads output facts back. This file defines that
    byte layout, the encoder, the decoder, and proves they agree.

    Bytes are [ascii] (8 bits; extracted to OCaml's [char]). Columns are of
    the flat types [TInt], [TBool], [TStr], [TUnit] (other column types are
    refused: [encode_facts] and [decode_facts] give [None]):
    - [TInt]: a little-endian two's complement i64, 8-byte aligned; only
      integers in GIR's range ([Gir.in_range], so within an i64);
    - [TBool]: an i32, 0 or 1, 4-byte aligned;
    - [TStr]: two i32, the address of the string's bytes and their number,
      4-byte aligned; the bytes are placed after the rows;
    - [TUnit]: nothing.
    A row is its columns in order, each at the next offset aligned for its
    type, the row padded to a multiple of 8 bytes ([row_size]). A relation
    at address [base] is its rows, contiguous from [base], then the bytes of
    its strings, in row and column order, then zero padding to a multiple of
    8: the module sees it as (ptr, count) = ([base], number of rows). A list
    of relations ([encode_rels]) is a header of one (ptr i32, count i32)
    pair per relation at [base], then each relation's image in turn.

    Memory is read through a function [get : nat -> option ascii] (the byte
    at an address, [None] outside memory), so the decoder runs on the
    module's memory itself.

    Main results:
    - [decode_encode]: if the memory holds [encode_facts ts rows base]'s
      image at [base] (whatever it holds elsewhere), [decode_facts] at the
      (ptr, count) the encoder returned gives [rows] back. So the decoder
      reads only inside the image.
    - [decode_rels_encode]: the same for a list of relations and its header.
    - [encode_facts_bounds], [encode_rels_bounds]: the image is a multiple
      of 8 bytes and ends below 2^32 (it fits a wasm32 memory), the pointer
      is [base], the count the number of rows.
    - [row_size_mod8], [col_offs_aligned]: rows are multiples of 8 bytes
      and every column is aligned for its type (with [base] 8-aligned, every
      i64 is 8-aligned in memory).
    - [encode_facts_typed]: only rows that [Gir.row_enc] accepts (well
      typed, integers in GIR's range) are encoded.
    Encoding is a function of [ts], [rows] and [base] alone (deterministic
    by construction). *)

From Stdlib Require Import ZArith NArith String Ascii List Bool Lia Arith.
From OC Require Import Types Gir.
Import ListNotations.

(** ** Bytes and little-endian numbers *)

Definition wc_zeros (n : nat) : list ascii := repeat Ascii.zero n.

Definition b_of (z : Z) : ascii := ascii_of_N (Z.to_N (z mod 256)).
Definition b_val (c : ascii) : Z := Z.of_N (N_of_ascii c).

(** The [n] low bytes of [u], least significant first, and back. *)
Fixpoint le_bytes (n : nat) (u : Z) : list ascii :=
  match n with
  | O => []
  | S n' => b_of u :: le_bytes n' (u / 256)
  end.

Fixpoint le_val (l : list ascii) : Z :=
  match l with
  | [] => 0%Z
  | c :: r => (b_val c + 256 * le_val r)%Z
  end.

(** An i64: the integer modulo 2^64, and back (signed). *)
Definition enc_i64 (z : Z) : list ascii := le_bytes 8 (z mod 2 ^ 64).
Definition s64 (u : Z) : Z := if (u <? 2 ^ 63)%Z then u else (u - 2 ^ 64)%Z.

(** An unsigned i32 (addresses, lengths, counts, booleans). *)
Definition enc_u32 (n : nat) : list ascii := le_bytes 4 (Z.of_nat n).
Definition dec_u32 (l : list ascii) : nat := Z.to_nat (le_val l).

#[local] Arguments enc_u32 : simpl never.
#[local] Arguments enc_i64 : simpl never.

Lemma b_val_of : forall z, b_val (b_of z) = (z mod 256)%Z.
Proof.
  intros z. unfold b_val, b_of. pose proof (Z.mod_pos_bound z 256 ltac:(lia)).
  rewrite N_ascii_embedding by lia. lia.
Qed.

Lemma le_bytes_length : forall n u, length (le_bytes n u) = n.
Proof. induction n; intros u; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.

Lemma le_val_bytes : forall n u, (0 <= u < 2 ^ (8 * Z.of_nat n))%Z -> le_val (le_bytes n u) = u.
Proof.
  induction n as [|n IH]; intros u Hu.
  - simpl in *. lia.
  - assert (Hp : (2 ^ (8 * Z.of_nat (S n)) = 2 ^ (8 * Z.of_nat n) * 256)%Z).
    { rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia. reflexivity. }
    rewrite Hp in Hu. cbn [le_bytes le_val]. rewrite b_val_of.
    rewrite IH.
    + pose proof (Z.div_mod u 256 ltac:(lia)). lia.
    + split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; lia.
Qed.

Lemma pow_8_8 : (2 ^ (8 * Z.of_nat 8) = 2 ^ 64)%Z.
Proof. reflexivity. Qed.

Lemma pow_8_4 : (2 ^ (8 * Z.of_nat 4) = 2 ^ 32)%Z.
Proof. reflexivity. Qed.

Lemma s64_enc : forall z, (- 2 ^ 63 <= z < 2 ^ 63)%Z -> s64 (le_val (enc_i64 z)) = z.
Proof.
  intros z Hz. unfold enc_i64.
  rewrite le_val_bytes by (rewrite pow_8_8; apply Z.mod_pos_bound; lia).
  unfold s64. destruct (Z.leb_spec 0 z) as [Hp | Hn].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec z (2 ^ 63)); lia.
  - rewrite <- (Z_mod_plus_full z 1 (2 ^ 64)). rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec (z + 1 * 2 ^ 64) (2 ^ 63)); lia.
Qed.

Lemma u32_enc : forall n, (Z.of_nat n < 2 ^ 32)%Z -> dec_u32 (enc_u32 n) = n.
Proof.
  intros n Hn. unfold dec_u32, enc_u32. rewrite le_val_bytes by (rewrite pow_8_4; lia). apply Nat2Z.id.
Qed.

Lemma u32_val : forall n, (Z.of_nat n < 2 ^ 32)%Z -> le_val (enc_u32 n) = Z.of_nat n.
Proof. intros n Hn. unfold enc_u32. apply le_val_bytes. rewrite pow_8_4. lia. Qed.

Lemma enc_u32_length : forall n, length (enc_u32 n) = 4.
Proof. intros; apply le_bytes_length. Qed.

Lemma enc_i64_length : forall z, length (enc_i64 z) = 8.
Proof. intros; apply le_bytes_length. Qed.

Lemma in_range_i64 : forall z, Gir.in_range z = true -> (- 2 ^ 63 <= z < 2 ^ 63)%Z.
Proof.
  intros z H. unfold Gir.in_range, int_min, int_max in H. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1, H2. lia.
Qed.

(** ** Memory: reading, and holding an image *)

(** [n] bytes from address [a], or [None] if any is outside memory. A loop
    with an accumulator (no deep recursion on long strings), stopping at the
    first byte outside memory. *)
Fixpoint wc_read_rev (get : nat -> option ascii) (a n : nat) (acc : list ascii) : option (list ascii) :=
  match n with
  | O => Some acc
  | S n' => match get a with Some c => wc_read_rev get (S a) n' (c :: acc) | None => None end
  end.

Definition wc_read (get : nat -> option ascii) (a n : nat) : option (list ascii) :=
  match wc_read_rev get a n [] with Some l => Some (rev l) | None => None end.

(** The memory holds [l] at address [a]. *)
Definition wc_agrees (get : nat -> option ascii) (a : nat) (l : list ascii) : Prop :=
  forall i, i < length l -> get (a + i) = nth_error l i.

Lemma wc_agrees_app : forall get a l1 l2,
  wc_agrees get a (l1 ++ l2) -> wc_agrees get a l1 /\ wc_agrees get (a + length l1) l2.
Proof.
  intros get a l1 l2 H. split.
  - intros i Hi. rewrite H by (rewrite length_app; lia). apply nth_error_app1. exact Hi.
  - intros i Hi. rewrite <- Nat.add_assoc, H by (rewrite length_app; lia).
    rewrite nth_error_app2 by lia. f_equal. lia.
Qed.

Lemma wc_agrees_at : forall get a b l, a = b -> wc_agrees get a l -> wc_agrees get b l.
Proof. intros; subst; assumption. Qed.

Lemma wc_read_rev_agrees : forall get l a acc,
  wc_agrees get a l -> wc_read_rev get a (length l) acc = Some (rev l ++ acc).
Proof.
  intros get l. induction l as [|c l IH]; intros a acc H; [reflexivity |].
  cbn [length wc_read_rev].
  assert (Ha : get a = Some c). { specialize (H 0 ltac:(simpl; lia)). rewrite Nat.add_0_r in H. exact H. }
  rewrite Ha, IH.
  - cbn [rev]. rewrite <- app_assoc. reflexivity.
  - intros i Hi. replace (S a + i) with (a + S i) by lia. apply H. simpl. lia.
Qed.

Lemma wc_read_agrees : forall get a l, wc_agrees get a l -> wc_read get a (length l) = Some l.
Proof.
  intros get a l H. unfold wc_read. rewrite wc_read_rev_agrees by exact H.
  rewrite app_nil_r, rev_involutive. reflexivity.
Qed.

Lemma wc_read_agrees_n : forall get a l n, wc_agrees get a l -> length l = n -> wc_read get a n = Some l.
Proof. intros; subst; apply wc_read_agrees; assumption. Qed.

(** ** Layout *)

(** The column types the codec handles. *)
Definition wc_flat (t : ty) : bool :=
  match t with TInt | TBool | TStr | TUnit => true | _ => false end.

Definition t_size (t : ty) : nat :=
  match t with TInt => 8 | TBool => 4 | TStr => 8 | _ => 0 end.

Definition t_align (t : ty) : nat :=
  match t with TInt => 8 | TBool | TStr => 4 | _ => 1 end.

(** [off] rounded up to a multiple of [k]. *)
Definition wc_up (k off : nat) : nat := (off + (k - 1)) / k * k.

Lemma wc_up_ge : forall k off, 0 < k -> off <= wc_up k off.
Proof.
  intros k off Hk. unfold wc_up.
  pose proof (Nat.div_mod (off + (k - 1)) k ltac:(lia)).
  pose proof (Nat.mod_upper_bound (off + (k - 1)) k ltac:(lia)). nia.
Qed.

Lemma wc_up_mod : forall k off, 0 < k -> wc_up k off mod k = 0.
Proof. intros k off Hk. unfold wc_up. apply Nat.Div0.mod_mul. Qed.

Lemma t_align_pos : forall t, 0 < t_align t.
Proof. destruct t; simpl; lia. Qed.

(** Where a row's columns end, from offset [off]. *)
Fixpoint cols_end (ts : list ty) (off : nat) : nat :=
  match ts with
  | [] => off
  | t :: ts' => cols_end ts' (wc_up (t_align t) off + t_size t)
  end.

(** Each column's offset in the row. *)
Fixpoint col_offs (ts : list ty) (off : nat) : list nat :=
  match ts with
  | [] => []
  | t :: ts' => wc_up (t_align t) off :: col_offs ts' (wc_up (t_align t) off + t_size t)
  end.

Definition row_size (ts : list ty) : nat := wc_up 8 (cols_end ts 0).

Lemma cols_end_ge : forall ts off, off <= cols_end ts off.
Proof.
  induction ts as [|t ts IH]; intros off; simpl; [lia |].
  pose proof (wc_up_ge (t_align t) off (t_align_pos t)). specialize (IH (wc_up (t_align t) off + t_size t)). lia.
Qed.

Theorem row_size_mod8 : forall ts, row_size ts mod 8 = 0.
Proof. intros ts. apply wc_up_mod. lia. Qed.

Theorem col_offs_aligned : forall ts off, Forall2 (fun t o => o mod t_align t = 0) ts (col_offs ts off).
Proof.
  induction ts as [|t ts IH]; intros off; simpl; constructor.
  - apply wc_up_mod, t_align_pos.
  - apply IH.
Qed.

(** The layout as one function of the column types, for the compiler
    ([theories/GirWasm.v] imports or restates it): each column's offset in
    the row, and the row's size (padded to 8). [enc_cols] and [dec_cols]
    read column [i] at exactly offset [i] of this list ([dec_cols_offs]),
    and [decode_encode] makes the encoder agree. *)
Definition row_layout (ts : list ty) : list N * N :=
  (map N.of_nat (col_offs ts 0), N.of_nat (row_size ts)).

Theorem row_layout_aligned : forall ts,
  Forall2 (fun t o => (o mod N.of_nat (t_align t) = 0)%N) ts (fst (row_layout ts)) /\
  (snd (row_layout ts) mod 8 = 0)%N.
Proof.
  intros ts. unfold row_layout. simpl. split.
  - generalize (col_offs_aligned ts 0). generalize (col_offs ts 0). intros os H.
    induction H; constructor; [| exact IHForall2].
    rewrite <- Nat2N.inj_mod, H. reflexivity.
  - rewrite <- (Nat2N.inj_mod _ 8). rewrite row_size_mod8. reflexivity.
Qed.

(** ** Encoding *)

(** One column's bytes, and the string bytes it places at [sp]. *)
Definition enc_field (t : ty) (v : value) (sp : nat) : option (list ascii * list ascii) :=
  match t, v with
  | TInt, VInt z => if Gir.in_range z then Some (enc_i64 z, []) else None
  | TBool, VBool b => Some (enc_u32 (if b then 1 else 0), [])
  | TStr, VStr s =>
      let bs := list_ascii_of_string s in
      if (Z.of_nat (sp + length bs) <? 2 ^ 32)%Z then Some (enc_u32 sp ++ enc_u32 (length bs), bs) else None
  | TUnit, VUnit => Some ([], [])
  | _, _ => None
  end.

(** A row's columns from offset [off] (with the padding before each), and
    its strings' bytes from address [sp]. *)
Fixpoint enc_cols (ts : list ty) (vs : list value) (off sp : nat) : option (list ascii * list ascii) :=
  match ts, vs with
  | [], [] => Some ([], [])
  | t :: ts', v :: vs' =>
      let o := wc_up (t_align t) off in
      match enc_field t v sp with
      | Some (fb, sb) =>
          match enc_cols ts' vs' (o + t_size t) (sp + length sb) with
          | Some (rb, sb') => Some (wc_zeros (o - off) ++ fb ++ rb, sb ++ sb')
          | None => None
          end
      | None => None
      end
  | _, _ => None
  end.

Definition enc_row (ts : list ty) (vs : list value) (sp : nat) : option (list ascii * list ascii) :=
  match enc_cols ts vs 0 sp with
  | Some (rb, sb) => Some (rb ++ wc_zeros (row_size ts - length rb), sb)
  | None => None
  end.

Fixpoint enc_rows (ts : list ty) (rows : list (list value)) (sp : nat) : option (list ascii * list ascii) :=
  match rows with
  | [] => Some ([], [])
  | r :: rs =>
      match enc_row ts r sp with
      | Some (rb, sb) =>
          match enc_rows ts rs (sp + length sb) with
          | Some (rbs, sbs) => Some (rb ++ rbs, sb ++ sbs)
          | None => None
          end
      | None => None
      end
  end.

(** The relations the codec handles: flat columns, and when rows take no
    bytes (no columns, or only [TUnit] ones) at most one row, so a count read
    from junk memory cannot make the decoder build billions of empty rows (a
    set of facts with such rows has at most one anyway). *)
Definition wc_ok (ts : list ty) (n : nat) : bool :=
  forallb wc_flat ts && (negb (Nat.eqb (row_size ts) 0) || Nat.leb n 1).

(** A relation's image at [base], and its (ptr, count). *)
Definition encode_facts (ts : list ty) (rows : list (list value)) (base : nat)
  : option (list ascii * (nat * nat)) :=
  if wc_ok ts (length rows) then
    match enc_rows ts rows (base + length rows * row_size ts) with
    | Some (rbs, sbs) =>
        let body := rbs ++ sbs in
        let img := body ++ wc_zeros (wc_up 8 (length body) - length body) in
        if (Z.of_nat (base + length img) <? 2 ^ 32)%Z && (Z.of_nat (length rows) <? 2 ^ 32)%Z
        then Some (img, (base, length rows)) else None
    | None => None
    end
  else None.

(** The header of a list of relations: (ptr, count) pairs as i32s. *)
Definition enc_hdr (hs : list (nat * nat)) : list ascii :=
  concat (map (fun pc => enc_u32 (fst pc) ++ enc_u32 (snd pc)) hs).

(** Relations' images one after the other, from address [a]. *)
Fixpoint enc_rels_at (schemas : list (list ty)) (facts : list (list (list value))) (a : nat)
  : option (list ascii * list (nat * nat)) :=
  match schemas, facts with
  | [], [] => Some ([], [])
  | ts :: ss, rows :: fs =>
      match encode_facts ts rows a with
      | Some (img, h) =>
          match enc_rels_at ss fs (a + length img) with
          | Some (imgs, hs) => Some (img ++ imgs, h :: hs)
          | None => None
          end
      | None => None
      end
  | _, _ => None
  end.

(** A list of relations at [base]: the header, then the relations. *)
Definition encode_rels (schemas : list (list ty)) (facts : list (list (list value))) (base : nat)
  : option (list ascii) :=
  match enc_rels_at schemas facts (base + 8 * length schemas) with
  | Some (imgs, hs) => Some (enc_hdr hs ++ imgs)
  | None => None
  end.

(** The same images as native strings (what the host writes into memory). *)
Definition encode_facts_s (ts : list ty) (rows : list (list value)) (base : nat) : option (string * (nat * nat)) :=
  match encode_facts ts rows base with Some (img, h) => Some (string_of_list_ascii img, h) | None => None end.

Definition encode_rels_s (schemas : list (list ty)) (facts : list (list (list value))) (base : nat) : option string :=
  match encode_rels schemas facts base with Some img => Some (string_of_list_ascii img) | None => None end.

(** ** Decoding *)

Definition dec_field (get : nat -> option ascii) (t : ty) (a : nat) : option value :=
  match t with
  | TInt =>
      match wc_read get a 8 with
      | Some l => let z := s64 (le_val l) in if Gir.in_range z then Some (VInt z) else None
      | None => None
      end
  | TBool =>
      match wc_read get a 4 with
      | Some l => let u := le_val l in
                  if (u =? 0)%Z then Some (VBool false) else if (u =? 1)%Z then Some (VBool true) else None
      | None => None
      end
  | TStr =>
      match wc_read get a 4, wc_read get (a + 4) 4 with
      | Some p, Some n =>
          match wc_read get (dec_u32 p) (dec_u32 n) with
          | Some bs => Some (VStr (string_of_list_ascii bs))
          | None => None
          end
      | _, _ => None
      end
  | TUnit => Some VUnit
  | _ => None
  end.

(** The row at [a], its columns from offset [off]. *)
Fixpoint dec_cols (get : nat -> option ascii) (ts : list ty) (a off : nat) : option (list value) :=
  match ts with
  | [] => Some []
  | t :: ts' =>
      let o := wc_up (t_align t) off in
      match dec_field get t (a + o) with
      | Some v => match dec_cols get ts' a (o + t_size t) with Some vs => Some (v :: vs) | None => None end
      | None => None
      end
  end.

Fixpoint dec_rows (get : nat -> option ascii) (ts : list ty) (a n : nat) : option (list (list value)) :=
  match n with
  | O => Some []
  | S n' =>
      match dec_cols get ts a 0 with
      | Some r => match dec_rows get ts (a + row_size ts) n' with Some rs => Some (r :: rs) | None => None end
      | None => None
      end
  end.

(** The relation of column types [ts] at (ptr, count). *)
Definition decode_facts (get : nat -> option ascii) (ts : list ty) (p n : nat) : option (list (list value)) :=
  if wc_ok ts n then dec_rows get ts p n else None.

(** The relations whose header is at [h]. *)
Fixpoint decode_rels (get : nat -> option ascii) (schemas : list (list ty)) (h : nat)
  : option (list (list (list value))) :=
  match schemas with
  | [] => Some []
  | ts :: ss =>
      match wc_read get h 4, wc_read get (h + 4) 4 with
      | Some p, Some c =>
          match decode_facts get ts (dec_u32 p) (dec_u32 c) with
          | Some r => match decode_rels get ss (h + 8) with Some rs => Some (r :: rs) | None => None end
          | None => None
          end
      | _, _ => None
      end
  end.

(** The decoder reads each column at its offset in [col_offs] (so at
    [row_layout]'s, for a row at [a]). *)
Lemma dec_cols_offs : forall get ts a off,
  dec_cols get ts a off = all_some (map (fun to => dec_field get (fst to) (a + snd to)) (combine ts (col_offs ts off))).
Proof.
  intros get. induction ts as [|t ts IH]; intros a off; [reflexivity |].
  simpl. destruct (dec_field get t (a + wc_up (t_align t) off)); [| reflexivity].
  rewrite IH. reflexivity.
Qed.

(** ** Round trip *)

(** [injection] would normalize the images; this keeps them folded. *)
Lemma some_pair : forall {A B} (a a' : A) (b b' : B), Some (a, b) = Some (a', b') -> a = a' /\ b = b'.
Proof. intros A B a a' b b' H. inversion H. auto. Qed.


Lemma wc_zeros_length : forall n, length (wc_zeros n) = n.
Proof. intros; apply repeat_length. Qed.

Lemma enc_field_len : forall t v sp fb sb, enc_field t v sp = Some (fb, sb) -> length fb = t_size t.
Proof.
  intros t v sp fb sb H. destruct t, v; cbn [enc_field] in H; try discriminate.
  - apply some_pair in H as [<- <-]. reflexivity.
  - apply some_pair in H as [<- <-]. apply enc_u32_length.
  - destruct (Gir.in_range z); [apply some_pair in H as [<- <-]; apply enc_i64_length | discriminate].
  - destruct (Z.ltb _ _); [| discriminate].
    apply some_pair in H as [<- <-]. rewrite length_app, !enc_u32_length. reflexivity.
Qed.

Lemma enc_field_flat : forall t v sp r, enc_field t v sp = Some r -> wc_flat t = true.
Proof. intros t v sp r H. destruct t, v; cbn [enc_field] in H; try discriminate; reflexivity. Qed.

Lemma dec_field_enc : forall get t v sp fb sb a,
  enc_field t v sp = Some (fb, sb) -> wc_agrees get a fb -> wc_agrees get sp sb -> dec_field get t a = Some v.
Proof.
  intros get t v sp fb sb a H Hf Hs. destruct t, v; cbn [enc_field] in H; try discriminate.
  - reflexivity.
  - apply some_pair in H as [<- <-]. cbn [dec_field].
    rewrite (wc_read_agrees_n get a _ 4 Hf (enc_u32_length _)).
    destruct b; rewrite u32_val by (simpl; lia); reflexivity.
  - destruct (Gir.in_range z) eqn:Er; [| discriminate]. apply some_pair in H as [<- <-]. cbn [dec_field].
    rewrite (wc_read_agrees_n get a _ 8 Hf (enc_i64_length _)).
    rewrite s64_enc by (apply in_range_i64; exact Er). rewrite Er. reflexivity.
  - destruct (Z.ltb _ _) eqn:Eb; [| discriminate].
    apply Z.ltb_lt in Eb. apply some_pair in H as [<- <-]. cbn [dec_field].
    apply wc_agrees_app in Hf as [Hp Hn]. rewrite enc_u32_length in Hn.
    rewrite (wc_read_agrees_n get a _ 4 Hp (enc_u32_length _)).
    rewrite (wc_read_agrees_n get (a + 4) _ 4 Hn (enc_u32_length _)).
    rewrite !u32_enc by lia.
    rewrite (wc_read_agrees get sp _ Hs). rewrite string_of_list_ascii_of_string. reflexivity.
Qed.

Lemma enc_cols_len : forall ts vs off sp rb sb,
  enc_cols ts vs off sp = Some (rb, sb) -> length rb = cols_end ts off - off.
Proof.
  induction ts as [|t ts IH]; intros vs off sp rb sb H; destruct vs as [|v vs]; simpl in H; try discriminate.
  - apply some_pair in H as [<- <-]. simpl. lia.
  - destruct (enc_field t v sp) as [[fb sf]|] eqn:Ef; [| discriminate].
    destruct (enc_cols ts vs (wc_up (t_align t) off + t_size t) (sp + length sf)) as [[rb' sb']|] eqn:Ec; [| discriminate].
    apply some_pair in H as [<- <-]. apply IH in Ec. apply enc_field_len in Ef. simpl.
    rewrite !length_app, wc_zeros_length, Ef, Ec.
    pose proof (wc_up_ge (t_align t) off (t_align_pos t)).
    pose proof (cols_end_ge ts (wc_up (t_align t) off + t_size t)). lia.
Qed.

Lemma dec_cols_enc : forall get ts vs off sp rb sb a,
  enc_cols ts vs off sp = Some (rb, sb) -> wc_agrees get (a + off) rb -> wc_agrees get sp sb ->
  dec_cols get ts a off = Some vs.
Proof.
  intros get. induction ts as [|t ts IH]; intros vs off sp rb sb a H Hr Hs;
    destruct vs as [|v vs]; simpl in H; try discriminate.
  - reflexivity.
  - destruct (enc_field t v sp) as [[fb sf]|] eqn:Ef; [| discriminate].
    destruct (enc_cols ts vs (wc_up (t_align t) off + t_size t) (sp + length sf)) as [[rb' sb']|] eqn:Ec; [| discriminate].
    apply some_pair in H as [<- <-]. simpl.
    pose proof (wc_up_ge (t_align t) off (t_align_pos t)) as Hge.
    apply wc_agrees_app in Hr as [_ Hr]. rewrite wc_zeros_length in Hr.
    apply wc_agrees_app in Hr as [Hf Hr].
    apply wc_agrees_app in Hs as [Hsf Hs].
    rewrite (dec_field_enc get t v sp fb sf (a + wc_up (t_align t) off) Ef) by
      (first [exact Hsf | eapply wc_agrees_at; [| exact Hf]; lia]).
    rewrite (IH vs _ _ rb' sb' a Ec); [reflexivity | | exact Hs].
    eapply wc_agrees_at; [| exact Hr]. rewrite (enc_field_len _ _ _ _ _ Ef). lia.
Qed.

Lemma enc_row_len : forall ts vs sp rb sb, enc_row ts vs sp = Some (rb, sb) -> length rb = row_size ts.
Proof.
  intros ts vs sp rb sb H. unfold enc_row in H.
  destruct (enc_cols ts vs 0 sp) as [[rb0 sb0]|] eqn:E; [| discriminate]. apply some_pair in H as [<- <-].
  apply enc_cols_len in E. rewrite length_app, wc_zeros_length.
  pose proof (wc_up_ge 8 (cols_end ts 0) ltac:(lia)). unfold row_size in *. lia.
Qed.

Lemma enc_rows_len : forall ts rows sp rbs sbs,
  enc_rows ts rows sp = Some (rbs, sbs) -> length rbs = length rows * row_size ts.
Proof.
  induction rows as [|r rows IH]; intros sp rbs sbs H; simpl in H.
  - apply some_pair in H as [<- <-]. reflexivity.
  - destruct (enc_row ts r sp) as [[rb sb]|] eqn:E1; [| discriminate].
    destruct (enc_rows ts rows (sp + length sb)) as [[rbs' sbs']|] eqn:E2; [| discriminate].
    apply some_pair in H as [<- <-]. rewrite length_app, (enc_row_len _ _ _ _ _ E1), (IH _ _ _ E2). simpl. lia.
Qed.

Lemma dec_rows_enc : forall get ts rows sp rbs sbs a,
  enc_rows ts rows sp = Some (rbs, sbs) -> wc_agrees get a rbs -> wc_agrees get sp sbs ->
  dec_rows get ts a (length rows) = Some rows.
Proof.
  intros get ts. induction rows as [|r rows IH]; intros sp rbs sbs a H Hr Hs; simpl in H.
  - reflexivity.
  - destruct (enc_row ts r sp) as [[rb sb]|] eqn:E1; [| discriminate].
    destruct (enc_rows ts rows (sp + length sb)) as [[rbs' sbs']|] eqn:E2; [| discriminate].
    apply some_pair in H as [<- <-]. cbn [length dec_rows].
    apply wc_agrees_app in Hr as [Hrb Hr]. apply wc_agrees_app in Hs as [Hsb Hs].
    rewrite (enc_row_len _ _ _ _ _ E1) in Hr.
    unfold enc_row in E1. destruct (enc_cols ts r 0 sp) as [[rb0 sb0]|] eqn:Ec; [| discriminate].
    apply some_pair in E1 as [<- <-]. apply wc_agrees_app in Hrb as [Hrb _].
    rewrite (dec_cols_enc get ts r 0 sp rb0 sb0 a Ec) by (first [exact Hsb | eapply wc_agrees_at; [| exact Hrb]; lia]).
    rewrite (IH _ _ _ _ E2 Hr Hs). reflexivity.
Qed.

Theorem decode_encode : forall get ts rows base img p n,
  encode_facts ts rows base = Some (img, (p, n)) -> wc_agrees get base img ->
  decode_facts get ts p n = Some rows.
Proof.
  intros get ts rows base img p n H Hm. unfold encode_facts in H.
  destruct (wc_ok ts (length rows)) eqn:Ef; [| discriminate].
  destruct (enc_rows ts rows (base + length rows * row_size ts)) as [[rbs sbs]|] eqn:Er; [| discriminate].
  destruct (_ && _); [| discriminate]. injection H as <- <- <-.
  unfold decode_facts. rewrite Ef.
  apply wc_agrees_app in Hm as [Hm _]. apply wc_agrees_app in Hm as [Hrb Hsb].
  rewrite (enc_rows_len _ _ _ _ _ Er) in Hsb.
  exact (dec_rows_enc get ts rows _ rbs sbs base Er Hrb Hsb).
Qed.

(** ** Bounds *)

Lemma wc_up8_len : forall (l : list ascii), (length l + (wc_up 8 (length l) - length l)) mod 8 = 0.
Proof.
  intros l. pose proof (wc_up_ge 8 (length l) ltac:(lia)). replace (length l + _) with (wc_up 8 (length l)) by lia.
  apply wc_up_mod. lia.
Qed.

Theorem encode_facts_bounds : forall ts rows base img p n,
  encode_facts ts rows base = Some (img, (p, n)) ->
  p = base /\ n = length rows /\ length img mod 8 = 0 /\ (Z.of_nat (base + length img) < 2 ^ 32)%Z /\
  (Z.of_nat n < 2 ^ 32)%Z /\ length rows * row_size ts <= length img.
Proof.
  intros ts rows base img p n H. unfold encode_facts in H.
  destruct (wc_ok ts (length rows)); [| discriminate].
  destruct (enc_rows ts rows (base + length rows * row_size ts)) as [[rbs sbs]|] eqn:Er; [| discriminate].
  destruct (_ <? _)%Z eqn:E1; [| discriminate]. destruct (Z.of_nat (length rows) <? 2 ^ 32)%Z eqn:E2; [| discriminate].
  simpl in H. injection H as <- <- <-. apply Z.ltb_lt in E1, E2.
  repeat split; try lia.
  - rewrite length_app, wc_zeros_length. apply wc_up8_len.
  - rewrite !length_app, (enc_rows_len _ _ _ _ _ Er). lia.
Qed.

(** ** The encoded rows are GIR rows *)

Lemma enc_field_ty : forall t v sp r, enc_field t v sp = Some r -> exists g, enc_ty t v = Some g.
Proof.
  intros t v sp r H. destruct t, v; cbn [enc_field] in H; try discriminate; simpl.
  - eexists; reflexivity.
  - eexists; reflexivity.
  - destruct (Gir.in_range z); [eexists; reflexivity | discriminate].
  - eexists; reflexivity.
Qed.

Lemma enc_cols_row_enc : forall ts vs off sp r, enc_cols ts vs off sp = Some r -> exists gs, row_enc ts vs = Some gs.
Proof.
  induction ts as [|t ts IH]; intros vs off sp r H; destruct vs as [|v vs]; simpl in H; try discriminate.
  - exists []. reflexivity.
  - destruct (enc_field t v sp) as [[fb sf]|] eqn:Ef; [| discriminate].
    destruct (enc_cols ts vs (wc_up (t_align t) off + t_size t) (sp + length sf)) as [r'|] eqn:Ec; [| discriminate].
    destruct (enc_field_ty _ _ _ _ Ef) as [g Hg]. destruct (IH _ _ _ _ Ec) as [gs Hgs].
    exists (g :: gs). simpl. rewrite Hg, Hgs. reflexivity.
Qed.

Theorem encode_facts_typed : forall ts rows base r,
  encode_facts ts rows base = Some r -> Forall (fun vs => exists gs, row_enc ts vs = Some gs) rows.
Proof.
  intros ts rows base r H. unfold encode_facts in H.
  destruct (wc_ok ts (length rows)); [| discriminate].
  destruct (enc_rows ts rows (base + length rows * row_size ts)) as [[rbs sbs]|] eqn:Er; [| discriminate].
  clear H. revert Er. generalize (base + length rows * row_size ts) as sp. revert rbs sbs.
  induction rows as [|vs rows IH]; intros rbs sbs sp Er; constructor; simpl in Er.
  - destruct (enc_row ts vs sp) as [[rb sb]|] eqn:E1; [| discriminate].
    unfold enc_row in E1. destruct (enc_cols ts vs 0 sp) eqn:Ec; [| discriminate].
    eapply enc_cols_row_enc; exact Ec.
  - destruct (enc_row ts vs sp) as [[rb sb]|] eqn:E1; [| discriminate].
    destruct (enc_rows ts rows (sp + length sb)) as [[rbs' sbs']|] eqn:E2; [| discriminate].
    eapply IH; exact E2.
Qed.

(** ** Lists of relations *)

Lemma enc_hdr_length : forall hs, length (enc_hdr hs) = 8 * length hs.
Proof.
  induction hs as [|[p c] hs IH]; [reflexivity |]. unfold enc_hdr in *. cbn [map concat fst snd].
  rewrite !length_app, !enc_u32_length, IH. simpl. lia.
Qed.

Lemma enc_rels_at_spec : forall schemas facts a imgs hs,
  enc_rels_at schemas facts a = Some (imgs, hs) ->
  length hs = length schemas /\ (Z.of_nat a <= Z.of_nat (a + length imgs))%Z /\
  (imgs = [] \/ (Z.of_nat (a + length imgs) < 2 ^ 32)%Z) /\
  Forall (fun pc => a <= fst pc /\ (Z.of_nat (fst pc) < 2 ^ 32)%Z /\ (Z.of_nat (snd pc) < 2 ^ 32)%Z) hs.
Proof.
  induction schemas as [|ts ss IH]; intros facts a imgs hs H; destruct facts as [|rows fs]; simpl in H; try discriminate.
  - apply some_pair in H as [<- <-]. simpl. repeat split; auto; lia.
  - destruct (encode_facts ts rows a) as [[img [p n]]|] eqn:E1; [| discriminate].
    destruct (enc_rels_at ss fs (a + length img)) as [[imgs' hs']|] eqn:E2; [| discriminate].
    apply some_pair in H as [<- <-].
    destruct (encode_facts_bounds _ _ _ _ _ _ E1) as (-> & -> & _ & Hb & Hn & _).
    destruct (IH _ _ _ _ E2) as (Hl & Ha & Hend & Hf).
    simpl. rewrite length_app. split; [lia |]. split; [lia |]. split.
    + right. destruct Hend as [-> | Hend]; simpl in *; lia.
    + constructor.
      * simpl. lia.
      * eapply Forall_impl; [| exact Hf]. intros [p c] (H1 & H2 & H3). simpl in *. lia.
Qed.

Lemma decode_rels_at : forall get schemas facts a imgs hs h,
  enc_rels_at schemas facts a = Some (imgs, hs) -> wc_agrees get a imgs -> wc_agrees get h (enc_hdr hs) ->
  decode_rels get schemas h = Some facts.
Proof.
  intros get. induction schemas as [|ts ss IH]; intros facts a imgs hs h H Hm Hh;
    destruct facts as [|rows fs]; simpl in H; try discriminate.
  - reflexivity.
  - destruct (encode_facts ts rows a) as [[img [p n]]|] eqn:E1; [| discriminate].
    destruct (enc_rels_at ss fs (a + length img)) as [[imgs' hs']|] eqn:E2; [| discriminate].
    apply some_pair in H as [<- <-].
    destruct (encode_facts_bounds _ _ _ _ _ _ E1) as (Hp & Hn & _ & Hb & Hc & _).
    apply wc_agrees_app in Hm as [Hm1 Hm2].
    unfold enc_hdr in Hh. cbn [map concat] in Hh. rewrite <- app_assoc in Hh.
    apply wc_agrees_app in Hh as [Hh1 Hh]. apply wc_agrees_app in Hh as [Hh2 Hh3].
    rewrite !enc_u32_length in Hh2, Hh3. simpl fst in Hh1. simpl snd in Hh2.
    simpl. rewrite (wc_read_agrees_n get h _ 4 Hh1 (enc_u32_length _)).
    rewrite (wc_read_agrees_n get (h + 4) _ 4 Hh2 (enc_u32_length _)).
    rewrite !u32_enc by lia.
    rewrite (decode_encode get ts rows a img p n E1 Hm1).
    rewrite (IH fs _ imgs' hs' (h + 8) E2 Hm2); [reflexivity |].
    eapply wc_agrees_at; [| exact Hh3]. rewrite enc_u32_length. lia.
Qed.

Theorem decode_rels_encode : forall get schemas facts base img,
  encode_rels schemas facts base = Some img -> wc_agrees get base img ->
  decode_rels get schemas base = Some facts.
Proof.
  intros get schemas facts base img H Hm. unfold encode_rels in H.
  destruct (enc_rels_at schemas facts (base + 8 * length schemas)) as [[imgs hs]|] eqn:E; [| discriminate].
  injection H as <-. apply wc_agrees_app in Hm as [Hh Hi].
  destruct (enc_rels_at_spec _ _ _ _ _ E) as (Hl & _).
  rewrite enc_hdr_length, Hl in Hi.
  exact (decode_rels_at get schemas facts _ imgs hs base E Hi Hh).
Qed.

Theorem encode_rels_bounds : forall schemas facts base img,
  encode_rels schemas facts base = Some img ->
  8 * length schemas <= length img /\
  (length img = 8 * length schemas \/ (Z.of_nat (base + length img) < 2 ^ 32)%Z) /\
  exists hs, length hs = length schemas /\ firstn (8 * length schemas) img = enc_hdr hs /\
    Forall (fun pc => base + 8 * length schemas <= fst pc /\ (Z.of_nat (fst pc) < 2 ^ 32)%Z /\
                      (Z.of_nat (snd pc) < 2 ^ 32)%Z) hs.
Proof.
  intros schemas facts base img H. unfold encode_rels in H.
  destruct (enc_rels_at schemas facts (base + 8 * length schemas)) as [[imgs hs]|] eqn:E; [| discriminate].
  injection H as <-. destruct (enc_rels_at_spec _ _ _ _ _ E) as (Hl & _ & Hend & Hf).
  rewrite length_app, enc_hdr_length, Hl. repeat split; [lia | |].
  - destruct Hend as [-> | Hend]; [left; simpl; lia | right; lia].
  - exists hs. repeat split; [exact Hl | | exact Hf].
    rewrite <- Hl, <- enc_hdr_length, firstn_app, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all.
Qed.

(** The string forms hold the same bytes. *)
Lemma encode_facts_s_spec : forall ts rows base s h,
  encode_facts_s ts rows base = Some (s, h) ->
  exists img, encode_facts ts rows base = Some (img, h) /\ list_ascii_of_string s = img.
Proof.
  intros ts rows base s h H. unfold encode_facts_s in H.
  destruct (encode_facts ts rows base) as [[img h']|]; [| discriminate]. apply some_pair in H as [<- <-].
  exists img. split; [reflexivity | apply list_ascii_of_string_of_list_ascii].
Qed.

Lemma encode_rels_s_spec : forall schemas facts base s,
  encode_rels_s schemas facts base = Some s ->
  exists img, encode_rels schemas facts base = Some img /\ list_ascii_of_string s = img.
Proof.
  intros schemas facts base s H. unfold encode_rels_s in H.
  destruct (encode_rels schemas facts base) as [img|]; [| discriminate]. injection H as <-.
  exists img. split; [reflexivity | apply list_ascii_of_string_of_list_ascii].
Qed.

(** ** What the host calls

    The host (runtime/wasmrt/wasmio.ml) calls these two. They are the
    definitions above, so every theorem about [encode_rels_s] and
    [decode_rels] holds of them; extraction/Extract.v realizes them as
    native loops over bytes (TRUSTED, linear, no character lists), and
    runtime/test/wasm_codec_agrees.ml checks the realizations against the
    extracted definitions on random facts and memories. *)
Definition encode_rels_n (schemas : list (list ty)) (facts : list (list (list value))) (base : nat) : option string :=
  encode_rels_s schemas facts base.

(** The host's memory reader gives a byte as a number (no option to
    allocate per byte): below 256 the byte, 256 or more outside memory. *)
Definition byte_get (getb : nat -> nat) (a : nat) : option ascii :=
  let v := getb a in if Nat.ltb v 256 then Some (ascii_of_nat v) else None.

(** [getw] and [gets] read the same memory in bigger pieces: [getw a] the
    little-endian u32 at [a] (2^32 or more if any of its 4 bytes is outside
    memory), [gets a n] the [n] bytes from [a] as a string ([None] if any is
    outside; called only with [n > 0]). The definition does not use them;
    the realization reads with them, which gives the definition's result
    when they agree with [getb] (the host builds all three from one view of
    the memory: runtime/wasmrt/wasmio.ml). *)
Definition decode_rels_n (getb getw : nat -> nat) (gets : nat -> nat -> option string)
  (schemas : list (list ty)) (h : nat) : option (list (list (list value))) :=
  decode_rels (byte_get getb) schemas h.

Theorem decode_rels_n_encode : forall getb getw gets schemas facts base s,
  encode_rels_n schemas facts base = Some s -> wc_agrees (byte_get getb) base (list_ascii_of_string s) ->
  decode_rels_n getb getw gets schemas base = Some facts.
Proof.
  intros getb getw gets schemas facts base s H Hm. unfold encode_rels_n, decode_rels_n in *.
  destruct (encode_rels_s_spec _ _ _ _ H) as (img & He & Hs). rewrite Hs in Hm.
  exact (decode_rels_encode _ schemas facts base img He Hm).
Qed.

(** A reader that gives each byte of the image as its code agrees with it. *)
Lemma byte_get_agrees : forall getb a l,
  (forall i, i < length l -> exists c, nth_error l i = Some c /\ getb (a + i) = nat_of_ascii c) ->
  wc_agrees (byte_get getb) a l.
Proof.
  intros getb a l H i Hi. destruct (H i Hi) as (c & Hc & Hg). rewrite Hc. unfold byte_get. rewrite Hg.
  pose proof (nat_ascii_bounded c) as Hb. apply Nat.ltb_lt in Hb. rewrite Hb, ascii_nat_embedding. reflexivity.
Qed.
