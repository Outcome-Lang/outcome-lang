(** * WasmAppendPRun: the pieces of [WasmAppendP.f_append_p], run

    Each piece of [PAppend] is code over the function's locals: the
    parameters [P] (the accumulator and the arguments), then the scratch
    locals [SL w base d x t cnt q i ch] (indices [length P + 0 .. 8]). A
    piece run from the cursor [d] leaves [d] past the bytes it wrote
    ([wrote]: those bytes at [d], every other byte as it was) and changes
    only the scratch locals. Here: the locals' plumbing, literals
    ([GirWasmBench.put_lit]: 8-, 4-, 2-, 1-byte constant stores), the [RIf]
    and [RStr] pieces, and the escape loop. The number piece is in
    [WasmAppendPShow]. *)

From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Gir WasmSub GirWasm GirWasmBench WasmPrims WasmArena WasmShow WasmEscape.
From OC Require Import WasmAppendP.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Locals *)

Definition SL (w base d x t cnt q i ch : Z) : list val :=
  [V64 w; V32 base; V32 d; V64 x; V64 t; V32 cnt; V32 q; V32 i; V32 ch].

Lemma nth_scr : forall (P S : list val) j, nth_error (P ++ S) (List.length P + j) = nth_error S j.
Proof. intros P S j. rewrite nth_error_app2 by lia. f_equal. lia. Qed.

Lemma set_scr : forall (P S : list val) j v,
  set_val (P ++ S) (List.length P + j) v = match set_val S j v with Some S' => Some (P ++ S') | None => None end.
Proof.
  induction P as [|x P IH]; intros S j v; cbn [List.length List.app Nat.add].
  - destruct (set_val S j v); reflexivity.
  - cbn [set_val]. rewrite IH. destruct (set_val S j v); reflexivity.
Qed.

Lemma nth_par : forall (P S : list val) k v, nth_error P k = Some v -> nth_error (P ++ S) k = Some v.
Proof. intros P S k v H. rewrite nth_error_app1; [exact H | apply nth_error_Some; congruence]. Qed.

Lemma wrap_small_t : forall t z, 0 <= z < modulus t -> wrap t z = z.
Proof. intros t z H. unfold wrap. apply Z.mod_small. exact H. Qed.

(** Straight-line code over [P ++ SL ...]. *)
Ltac ap_red := repeat (progress (
  cbn [seq step exec_basic as_t eval_rel eval_bin WasmSub.bool_val typeof vt_eqb
       block_out bt_arity with_locals with_mem mkval s_locals s_mem s_globals
       Nat.eqb Nat.leb negb Datatypes.length firstn mem_pages mem_bytes andb exec_store exec_load
       access_width option_map fst snd List.app Z.eqb Pos.eqb read_bytes le_Z];
  repeat match goal with H : nth_error ?P ?k = Some ?v |- context [nth_error (?P ++ ?S) ?k] =>
           rewrite (nth_par P S k v H) end;
  rewrite ?nth_scr, ?set_scr;
  try unfold SL; try unfold with_locals; try unfold with_mem; cbn [s_locals s_globals s_mem];
  repeat match goal with |- context [nth_error (?a :: ?l) ?j] =>
           let r := eval cbn [nth_error] in (nth_error (a :: l) j) in progress change (nth_error (a :: l) j) with r end;
  repeat match goal with |- context [set_val (?a :: ?l) ?j ?v] =>
           let r := eval cbn [set_val typeof vt_eqb] in (set_val (a :: l) j v) in progress change (set_val (a :: l) j v) with r end;
  rewrite ?wrap_wrap, ?wrap1, ?wrap0;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
  repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

(** ** Writes *)

(** [m'] is [m] with [bs] at [d]. *)
Definition wrote (m m' : mem) (d : Z) (bs : list byte) : Prop :=
  mem_pages m' = mem_pages m /\ forall x, mem_bytes m' x = write_bytes (mem_bytes m) (Z.to_N d) bs x.

Lemma wrote_nil : forall m d, wrote m m d [].
Proof.
  intros m d. split; [reflexivity |]. intros x. unfold write_bytes. cbn [List.length].
  destruct (N.leb_spec (Z.to_N d) x); destruct (N.ltb_spec x (Z.to_N d + N.of_nat 0)); cbn [andb]; try lia; reflexivity.
Qed.

Lemma wrote_write : forall m d bs, 0 <= d ->
  wrote m (mk_mem (write_bytes (mem_bytes m) (Z.to_N d) bs) (mem_pages m)) d bs.
Proof. intros m d bs Hd. split; reflexivity. Qed.

Lemma wrote_app : forall m1 m2 m3 d b1 b2, 0 <= d ->
  wrote m1 m2 d b1 -> wrote m2 m3 (d + Z.of_nat (List.length b1)) b2 -> wrote m1 m3 d (b1 ++ b2).
Proof.
  intros m1 m2 m3 d b1 b2 Hd [P12 W12] [P23 W23]. split; [congruence |]. intros x.
  rewrite W23. unfold write_bytes at 1. rewrite W12. unfold write_bytes. rewrite length_app.
  replace (Z.to_N (d + Z.of_nat (List.length b1))) with (Z.to_N d + N.of_nat (List.length b1))%N by lia.
  destruct (N.leb_spec (Z.to_N d + N.of_nat (List.length b1)) x);
  destruct (N.ltb_spec x (Z.to_N d + N.of_nat (List.length b1) + N.of_nat (List.length b2)));
  destruct (N.leb_spec (Z.to_N d) x); destruct (N.ltb_spec x (Z.to_N d + N.of_nat (List.length b1)));
  destruct (N.ltb_spec x (Z.to_N d + N.of_nat (List.length b1 + List.length b2))); cbn [andb]; try lia;
  first [rewrite app_nth2 by lia; f_equal; lia | rewrite app_nth1 by lia; reflexivity | reflexivity].
Qed.

Lemma wrote_app_back : forall m1 m2 m3 d b1 b2, 0 <= d ->
  wrote m1 m2 (d + Z.of_nat (List.length b2)) b1 -> wrote m2 m3 d b2 -> wrote m1 m3 d (b2 ++ b1).
Proof.
  intros m1 m2 m3 d b1 b2 Hd [P12 W12] [P23 W23]. split; [congruence |]. intros x.
  rewrite W23. unfold write_bytes at 1. rewrite W12. unfold write_bytes. rewrite length_app.
  replace (Z.to_N (d + Z.of_nat (List.length b2))) with (Z.to_N d + N.of_nat (List.length b2))%N by lia.
  destruct (N.leb_spec (Z.to_N d + N.of_nat (List.length b2)) x);
  destruct (N.ltb_spec x (Z.to_N d + N.of_nat (List.length b2) + N.of_nat (List.length b1)));
  destruct (N.leb_spec (Z.to_N d) x); destruct (N.ltb_spec x (Z.to_N d + N.of_nat (List.length b2)));
  destruct (N.ltb_spec x (Z.to_N d + N.of_nat (List.length b2 + List.length b1))); cbn [andb]; try lia;
  first [rewrite app_nth2 by lia; f_equal; lia | rewrite app_nth1 by lia; reflexivity | reflexivity].
Qed.

Lemma wrote_out : forall m m' d bs x, wrote m m' d bs -> 0 <= d ->
  (x < Z.to_N d \/ Z.to_N d + N.of_nat (List.length bs) <= x)%N -> mem_bytes m' x = mem_bytes m x.
Proof.
  intros m m' d bs x [_ W] Hd Hx. rewrite W. unfold write_bytes.
  destruct (N.leb_spec (Z.to_N d) x); destruct (N.ltb_spec x (Z.to_N d + N.of_nat (List.length bs))); cbn [andb];
    try lia; reflexivity.
Qed.

Lemma wrote_in : forall m m' d bs j, wrote m m' d bs -> 0 <= d -> (j < List.length bs)%nat ->
  mem_bytes m' (Z.to_N d + N.of_nat j)%N = nth j bs x00.
Proof.
  intros m m' d bs j [_ W] Hd Hj. rewrite W. unfold write_bytes.
  destruct (N.leb_spec (Z.to_N d) (Z.to_N d + N.of_nat j));
  destruct (N.ltb_spec (Z.to_N d + N.of_nat j) (Z.to_N d + N.of_nat (List.length bs))); cbn [andb]; try lia.
  f_equal. lia.
Qed.

Lemma wrote_size : forall m m' d bs, wrote m m' d bs -> mem_size m' = mem_size m.
Proof. intros m m' d bs [P _]. unfold mem_size. rewrite P. reflexivity. Qed.

(** Bytes below the cursor stay. *)
Lemma bytes_at_wrote : forall m m' d bs p A, wrote m m' d bs -> 0 <= d ->
  p + Z.of_nat (List.length A) <= d -> bytes_at m p A -> bytes_at m' p A.
Proof.
  intros m m' d bs p A Hw Hd Hl [B0 [B1 [B2 B3]]]. unfold bytes_at. rewrite (wrote_size _ _ _ _ Hw).
  repeat split; try lia. intros j Hj. rewrite (wrote_out m m' d bs) by (exact Hw || lia). apply B3. exact Hj.
Qed.

(** ** Constant stores *)

Definition byte_rng (z : Z) : Prop := 0 <= z < 256.

Lemma le_val_rng : forall bs, Forall byte_rng bs -> 0 <= le_val bs < 2 ^ (8 * Z.of_nat (List.length bs)).
Proof.
  induction bs as [|b bs IH]; intros H; [cbn; lia |]. inversion H as [|? ? Hb Hr]; subst.
  specialize (IH Hr). unfold byte_rng in Hb. cbn [le_val fold_right List.length]. fold (le_val bs).
  rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.

Lemma byte_of_Z_add : forall b X, byte_of_Z (b + 256 * X) = byte_of_Z b.
Proof.
  intros b X. unfold byte_of_Z. rewrite (Z.mul_comm 256 X), Z.mod_add by lia. reflexivity.
Qed.

Lemma le_val_bytes : forall bs, Forall byte_rng bs -> le_bytes (List.length bs) (le_val bs) = map byte_of_Z bs.
Proof.
  induction bs as [|b bs IH]; intros H; [reflexivity |]. inversion H as [|? ? Hb Hr]; subst. unfold byte_rng in Hb.
  cbn [List.length le_bytes le_val fold_right map]. fold (le_val bs).
  rewrite byte_of_Z_add. f_equal.
  replace ((b + 256 * le_val bs) / 256) with (le_val bs); [exact (IH Hr) |].
  rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma Forall_firstn_ : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n l H. revert n. induction H as [|x l Hx Hl IH]; intros [|n]; cbn; constructor; auto.
Qed.

Lemma Forall_skipn_ : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n l H. revert n. induction H as [|x l Hx Hl IH]; intros [|n]; cbn; try constructor; auto.
Qed.

Lemma wrap_sgn : forall t v, 0 <= v < 2 ^ width t -> wrap t (wrap t (sgn (width t) v)) = v.
Proof.
  intros t v H. rewrite wrap_wrap. unfold sgn, wrap, modulus.
  destruct (v <? 2 ^ (width t - 1)).
  - apply Z.mod_small. exact H.
  - replace (v - 2 ^ width t) with (v + (-1) * 2 ^ width t) by lia.
    rewrite Z.mod_add by (destruct t; cbn; lia). apply Z.mod_small. exact H.
Qed.

Section Run.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome).

  (** One constant store of [length bs] bytes. *)
  Lemma store_chunk : forall t pk z kd off L gs m st d bs,
    access_width t pk = Some (List.length bs) -> Forall byte_rng bs -> wrap t (wrap t z) = le_val bs ->
    nth_error L kd = Some (V32 d) -> 0 <= d < 2 ^ 32 ->
    d + Z.of_N off + Z.of_nat (List.length bs) <= Z.of_N (mem_size m) ->
    seq (step M run) [ILocalGet kd; IConst t z; IStore t pk off] (mk_state L gs m) st =
      ONormal (mk_state L gs (mk_mem (write_bytes (mem_bytes m) (Z.to_N (d + Z.of_N off)) (map byte_of_Z bs))
                                     (mem_pages m))) st.
  Proof.
    intros t pk z kd off L gs m st d bs Hw Hb Hz Hk Hd Hs.
    assert (Wd : wrap I32 d = d) by (apply wrap_small; lia).
    assert (E : as_t t (mkval t z) = Some (le_val bs)) by (destruct t; cbn [as_t mkval]; rewrite Hz; reflexivity).
    assert (Ib : in_bounds m (Z.to_N (d + Z.of_N off)) (N.of_nat (List.length bs)) = true)
      by (unfold in_bounds; apply N.leb_le; lia).
    cbn [seq step exec_basic s_locals]. rewrite Hk. cbn [seq step exec_basic exec_store s_locals s_mem].
    rewrite E, Hw. cbn beta iota. rewrite Wd.
    replace (Z.to_N d + off)%N with (Z.to_N (d + Z.of_N off)) by lia. rewrite Ib.
    cbn [seq with_mem s_locals s_globals s_mem]. rewrite le_val_bytes by exact Hb. reflexivity.
  Qed.

  Lemma put_lit_go_run : forall fuel bs kd off L gs m st d,
    nth_error L kd = Some (V32 d) -> 0 <= d -> d + Z.of_N off + Z.of_nat (List.length bs) <= Z.of_N (mem_size m) ->
    d < 2 ^ 32 -> (List.length bs <= fuel)%nat -> Forall byte_rng bs ->
    exists m', seq (step M run) (put_lit_go fuel kd off bs) (mk_state L gs m) st = ONormal (mk_state L gs m') st /\
      wrote m m' (d + Z.of_N off) (map byte_of_Z bs).
  Proof.
    induction fuel as [|fuel IH]; intros bs kd off L gs m st d Hk Hd Hs H32 Hf Hz.
    - destruct bs; cbn in Hf; [| lia]. exists m. split; [destruct m; reflexivity | apply wrote_nil].
    - destruct bs as [|z0 r]; [exists m; split; [destruct m; reflexivity | apply wrote_nil] |].
      set (bs := z0 :: r) in *.
      assert (Step : forall (k : nat) t pk c, (k <= List.length bs)%nat -> (0 < k)%nat ->
        access_width t pk = Some k -> wrap t (wrap t c) = le_val (firstn k bs) ->
        exists m', seq (step M run) ([ILocalGet kd; IConst t c; IStore t pk off] ++ put_lit_go fuel kd (off + N.of_nat k) (skipn k bs))
                     (mk_state L gs m) st = ONormal (mk_state L gs m') st /\ wrote m m' (d + Z.of_N off) (map byte_of_Z bs)).
      { intros k t pk c Hk1 Hk0 Haw Hc.
        assert (Lf : List.length (firstn k bs) = k) by (rewrite length_firstn; lia).
        assert (Ls : List.length (skipn k bs) = (List.length bs - k)%nat) by (rewrite length_skipn; lia).
        rewrite seq_app.
        rewrite (store_chunk t pk c kd off L gs m st d (firstn k bs)); [| rewrite Lf; exact Haw | apply Forall_firstn_; exact Hz
               | exact Hc | exact Hk | lia | rewrite Lf; lia].
        destruct (IH (skipn k bs) kd (off + N.of_nat k)%N L gs
                    (mk_mem (write_bytes (mem_bytes m) (Z.to_N (d + Z.of_N off)) (map byte_of_Z (firstn k bs))) (mem_pages m))
                    st d Hk Hd ltac:(unfold mem_size in *; cbn [mem_pages]; rewrite Ls; lia) H32
                    ltac:(rewrite Ls; cbn [List.length bs] in *; lia) ltac:(apply Forall_skipn_; exact Hz)) as [m' [E W]].
        exists m'. split; [exact E |].
        rewrite <- (firstn_skipn k bs), map_app. apply wrote_app with
          (mk_mem (write_bytes (mem_bytes m) (Z.to_N (d + Z.of_N off)) (map byte_of_Z (firstn k bs))) (mem_pages m)); [lia | apply wrote_write; lia |].
        rewrite length_map, Lf. replace (d + Z.of_N off + Z.of_nat k) with (d + Z.of_N (off + N.of_nat k)) by lia. exact W. }
      assert (Fz : Forall byte_rng bs) by exact Hz.
      cbn [put_lit_go].
      change (match bs with [] => [] | _ :: _ => _ end) with
        (if (8 <=? List.length bs)%nat then
            [ILocalGet kd; IConst I64 (sgn 64 (le_val (firstn 8 bs))); IStore I64 None off] ++ put_lit_go fuel kd (off + 8)%N (skipn 8 bs)
          else if (4 <=? List.length bs)%nat then
            [ILocalGet kd; IConst I32 (sgn 32 (le_val (firstn 4 bs))); IStore I32 None off] ++ put_lit_go fuel kd (off + 4)%N (skipn 4 bs)
          else if (2 <=? List.length bs)%nat then
            [ILocalGet kd; IConst I32 (le_val (firstn 2 bs)); IStore I32 (Some P16) off] ++ put_lit_go fuel kd (off + 2)%N (skipn 2 bs)
          else [ILocalGet kd; IConst I32 (le_val (firstn 1 bs)); IStore I32 (Some P8) off] ++ put_lit_go fuel kd (off + 1)%N (skipn 1 bs)).
      assert (Rk : forall k, (k <= List.length bs)%nat -> 0 <= le_val (firstn k bs) < 2 ^ (8 * Z.of_nat k)).
      { intros k Hk'. pose proof (le_val_rng (firstn k bs) (Forall_firstn_ _ k bs Fz)) as R. rewrite length_firstn in R.
        replace (Nat.min k (List.length bs)) with k in R by lia. exact R. }
      destruct (Nat.leb_spec 8 (List.length bs)) as [L8|L8].
      { apply (Step 8%nat I64 None); [lia | lia | reflexivity |]. apply (wrap_sgn I64). exact (Rk 8%nat L8). }
      destruct (Nat.leb_spec 4 (List.length bs)) as [L4|L4].
      { apply (Step 4%nat I32 None); [lia | lia | reflexivity |]. apply (wrap_sgn I32). exact (Rk 4%nat L4). }
      destruct (Nat.leb_spec 2 (List.length bs)) as [L2|L2].
      { apply (Step 2%nat I32 (Some P16)); [lia | lia | reflexivity |]. pose proof (Rk 2%nat L2) as R. cbn in R.
        rewrite wrap_wrap. apply wrap_small_t. cbn. lia. }
      { apply (Step 1%nat I32 (Some P8)); [cbn [bs List.length]; lia | lia | reflexivity |].
        pose proof (Rk 1%nat ltac:(cbn [bs List.length]; lia)) as R. cbn in R.
        rewrite wrap_wrap. apply wrap_small_t. cbn. lia. }
  Qed.

  (** A literal at the cursor, the cursor past it. *)
  Lemma put_lit_run : forall bs P w base d x t cnt q i ch gs m st,
    Forall byte_rng bs -> 0 <= d -> d + Z.of_nat (List.length bs) <= Z.of_N (mem_size m) ->
    d + Z.of_nat (List.length bs) < 2 ^ 32 ->
    exists m', seq (step M run) (put_lit (List.length P + 2) bs) (mk_state (P ++ SL w base d x t cnt q i ch) gs m) st =
      ONormal (mk_state (P ++ SL w base (d + Z.of_nat (List.length bs)) x t cnt q i ch) gs m') st /\
      wrote m m' d (map byte_of_Z bs).
  Proof.
    intros bs P w base d x t cnt q i ch gs m st Hz Hd Hs H32.
    destruct bs as [|z0 r].
    - exists m. cbn [put_lit List.length map]. rewrite Z.add_0_r. split; [destruct m; reflexivity | apply wrote_nil].
    - set (bs := z0 :: r) in *.
      change (put_lit (List.length P + 2) bs) with
        (put_lit_go (List.length bs) (List.length P + 2) 0 bs ++
         [get (List.length P + 2); i32 (Z.of_nat (List.length bs)); add32; set (List.length P + 2)]).
      rewrite seq_app.
      destruct (put_lit_go_run (List.length bs) bs (List.length P + 2) 0 (P ++ SL w base d x t cnt q i ch) gs m st d)
        as [m' [E W]]; [rewrite nth_scr; reflexivity | lia | cbn [Z.of_N]; lia | lia | lia | exact Hz |].
      rewrite E. exists m'. split; [| rewrite Z.add_0_r in W; exact W].
      assert (Wd : wrap I32 d = d) by (apply wrap_small; lia).
      assert (Wl : wrap I32 (Z.of_nat (List.length bs)) = Z.of_nat (List.length bs)) by (apply wrap_small; lia).
      assert (Wdl : wrap I32 (d + Z.of_nat (List.length bs)) = d + Z.of_nat (List.length bs)) by (apply wrap_small; lia).
      unfold get, i32, add32, set. ap_red. reflexivity.
  Qed.
End Run.

(** ** Strings as constants *)

Lemma byte_of_Z_ascii : forall c, byte_of_Z (Z.of_nat (nat_of_ascii c)) = byte_of_ascii c.
Proof. intros [[] [] [] [] [] [] [] []]; reflexivity. Qed.

Lemma ascii_rng : forall c, byte_rng (Z.of_nat (nat_of_ascii c)).
Proof. intros c. unfold byte_rng. pose proof (nat_ascii_bounded c). lia. Qed.

Lemma str_zs_bytes : forall s, map byte_of_Z (str_zs s) = list_byte_of_string s.
Proof.
  induction s as [|c s IH]; [reflexivity |]. unfold str_zs in *. cbn [list_ascii_of_string map].
  rewrite byte_of_Z_ascii, IH. reflexivity.
Qed.

Lemma str_zs_len : forall s, List.length (str_zs s) = String.length s.
Proof. induction s as [|c s IH]; [reflexivity |]. unfold str_zs in *. cbn. rewrite IH. reflexivity. Qed.

Lemma str_zs_rng : forall s, Forall byte_rng (str_zs s).
Proof. induction s as [|c s IH]; [constructor |]. unfold str_zs in *. cbn. constructor; [apply ascii_rng | exact IH]. Qed.

(** ** The pieces *)

(** A piece's outcome: the bytes [bs] written at [d], the cursor past them,
    other scratch locals anything. *)
Definition pdone (o : outcome) (P : list val) (w base d : Z) (gs : list val) (m : mem) (bs : list byte) : Prop :=
  exists x t cnt q i ch m', o = ONormal (mk_state (P ++ SL w base (d + Z.of_nat (List.length bs)) x t cnt q i ch) gs m') [] /\
    wrote m m' d bs.

Section Pieces.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome).

  Lemma lit_piece : forall s P w base d x t cnt q i ch gs m,
    0 <= d -> d + Z.of_nat (String.length s) <= Z.of_N (mem_size m) -> d + Z.of_nat (String.length s) < 2 ^ 32 ->
    pdone (seq (step M run) (put_lit (List.length P + 2) (str_zs s)) (mk_state (P ++ SL w base d x t cnt q i ch) gs m) [])
      P w base d gs m (list_byte_of_string s).
  Proof.
    intros s P w base d x t cnt q i ch gs m Hd Hs H32.
    destruct (put_lit_run M run (str_zs s) P w base d x t cnt q i ch gs m [] (str_zs_rng s) Hd)
      as [m' [E W]]; [rewrite str_zs_len; exact Hs | rewrite str_zs_len; exact H32 |].
    rewrite str_zs_bytes in W. rewrite str_zs_len in E.
    exists x, t, cnt, q, i, ch, m'. rewrite list_byte_of_string_length. split; [exact E | exact W].
  Qed.

  Lemma if_piece : forall pk (b : bool) s1 s2 P w base d x t cnt q i ch gs m,
    nth_error P pk = Some (V32 (if b then 1 else 0)) -> 0 <= d ->
    d + Z.max (Z.of_nat (String.length s1)) (Z.of_nat (String.length s2)) <= Z.of_N (mem_size m) ->
    d + Z.max (Z.of_nat (String.length s1)) (Z.of_nat (String.length s2)) < 2 ^ 32 ->
    pdone (seq (step M run) [get pk; IIf None (put_lit (List.length P + 2) (str_zs s1)) (put_lit (List.length P + 2) (str_zs s2))]
             (mk_state (P ++ SL w base d x t cnt q i ch) gs m) [])
      P w base d gs m (list_byte_of_string (if b then s1 else s2)).
  Proof.
    intros pk b s1 s2 P w base d x t cnt q i ch gs m Hk Hd Hs H32.
    unfold get. cbn [seq step exec_basic s_locals]. rewrite (nth_par P _ pk _ Hk). cbn [seq step].
    destruct b; cbn [wrap modulus width Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.modulo Z.eqb]; cbn -[put_lit].
    - destruct (lit_piece s1 P w base d x t cnt q i ch gs m Hd ltac:(lia) ltac:(lia)) as [x' [t' [c' [q' [i' [h' [m' [E W]]]]]]]].
      rewrite E. cbn [block_out bt_arity List.length Nat.eqb List.app seq]. exists x', t', c', q', i', h', m'. split; [reflexivity | exact W].
    - destruct (lit_piece s2 P w base d x t cnt q i ch gs m Hd ltac:(lia) ltac:(lia)) as [x' [t' [c' [q' [i' [h' [m' [E W]]]]]]]].
      rewrite E. cbn [block_out bt_arity List.length Nat.eqb List.app seq]. exists x', t', c', q', i', h', m'. split; [reflexivity | exact W].
  Qed.

  Lemma str_piece : forall pk p s P w base d x t cnt q i ch gs m,
    nth_error P pk = Some (V32 p) -> nth_error P (S pk) = Some (V32 (Z.of_nat (String.length s))) ->
    bytes_at m p (list_byte_of_string s) -> 0 <= d ->
    d + Z.of_nat (String.length s) <= Z.of_N (mem_size m) -> d + Z.of_nat (String.length s) < 2 ^ 32 ->
    pdone (seq (step M run) [get (List.length P + 2); get pk; get (S pk); IMemCopy; get (List.length P + 2); get (S pk); add32;
                             set (List.length P + 2)] (mk_state (P ++ SL w base d x t cnt q i ch) gs m) [])
      P w base d gs m (list_byte_of_string s).
  Proof.
    intros pk p s P w base d x t cnt q i ch gs m Hp Hl HA Hd Hs H32.
    pose proof HA as [A0 [A1 [A2 A3]]]. rewrite list_byte_of_string_length in A1, A2.
    set (n := Z.of_nat (String.length s)) in *.
    assert (Wd : wrap I32 d = d) by (apply wrap_small; lia).
    assert (Wp : wrap I32 p = p) by (apply wrap_small; lia).
    assert (Wn : wrap I32 n = n) by (apply wrap_small; lia).
    assert (Wdn : wrap I32 (d + n) = d + n) by (apply wrap_small; lia).
    assert (Ib : in_bounds m (Z.to_N d) (Z.to_N n) && in_bounds m (Z.to_N p) (Z.to_N n) = true)
      by (apply andb_true_iff; split; unfold in_bounds; apply N.leb_le; lia).
    unfold get, set, add32. ap_red. rewrite Ib. ap_red.
    exists x, t, cnt, q, i, ch, (mk_mem (copy_bytes (mem_bytes m) (Z.to_N d) (Z.to_N p) (Z.to_N n)) (mem_pages m)).
    rewrite list_byte_of_string_length. split; [reflexivity |].
    split; [reflexivity |]. intros y. cbn [mem_bytes]. unfold copy_bytes, write_bytes.
    rewrite list_byte_of_string_length. fold n.
    destruct (N.leb_spec (Z.to_N d) y); destruct (N.ltb_spec y (Z.to_N d + Z.to_N n));
      destruct (N.ltb_spec y (Z.to_N d + N.of_nat (String.length s))); cbn [andb]; try lia; try reflexivity.
    replace (Z.to_N p + (y - Z.to_N d))%N with (Z.to_N p + N.of_nat (N.to_nat (y - Z.to_N d)))%N by lia.
    apply A3. rewrite list_byte_of_string_length. lia.
  Qed.

  (** The escape test. *)
  Lemma esc_test_run : forall P w base d x t cnt q i b gs m st,
    seq (step M run) (esc_test (List.length P + 8)) (mk_state (P ++ SL w base d x t cnt q i (Z_of_byte b)) gs m) st =
      ONormal (mk_state (P ++ SL w base d x t cnt q i (Z_of_byte b)) gs m) (V32 (if spc_z (Z_of_byte b) then 1 else 0) :: st).
  Proof.
    intros P w base d x t cnt q i b gs m st. unfold esc_test, get, i32, i64. ap_red.
    destruct b; vm_compute; reflexivity.
  Qed.
End Pieces.

(** ** The escape piece *)

Ltac evz := repeat match goal with
  | H : ?x = ?k |- context [?x =? ?k] => rewrite (proj2 (Z.eqb_eq x k) H)
  | H : ?x <> ?k |- context [?x =? ?k] => rewrite (proj2 (Z.eqb_neq x k) H)
  end.

Section Esc.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome).

  Ltac ent_case Lit EE :=
    match goal with |- context [put_lit _ ?zs] =>
      let Hz := fresh "Hz" in let E1 := fresh "E1" in let W1 := fresh "W1" in let m1 := fresh "m1" in
      assert (Hz : esc_b _ = map byte_of_Z zs) by (rewrite EE; evz; reflexivity);
      destruct (Lit zs Hz ltac:(repeat constructor; unfold byte_rng; lia) ltac:(cbn; lia)) as [m1 [E1 W1]];
      unfold SL in E1; rewrite E1; ap_red; exists m1; split; [reflexivity | exact W1]
    end.

  Lemma ent_run : forall b P w base d x t cnt q i gs m st,
    spc_z (Z_of_byte b) = true -> 0 <= d -> d + 6 <= Z.of_N (mem_size m) -> d + 6 < 2 ^ 32 ->
    exists m', seq (step M run) (esc_ent (List.length P + 2) (List.length P + 8))
                 (mk_state (P ++ SL w base d x t cnt q i (Z_of_byte b)) gs m) st =
      ONormal (mk_state (P ++ SL w base (d + Z.of_nat (List.length (esc_b b))) x t cnt q i (Z_of_byte b)) gs m') st /\
      wrote m m' d (esc_b b).
  Proof.
    intros b P w base d x t cnt q i gs m st Hs Hd Hm H32.
    pose proof (WasmEscape.esc_ent b Hs) as EE. pose proof (Z_of_byte_bound b) as Bv.
    set (v := Z_of_byte b) in *.
    assert (Wv : wrap I32 v = v) by (apply wrap_small; lia).
    assert (W60 : wrap I32 60 = 60) by reflexivity.
    assert (W62 : wrap I32 62 = 62) by reflexivity.
    assert (W38 : wrap I32 38 = 38) by reflexivity.
    assert (W34 : wrap I32 34 = 34) by reflexivity.
    assert (Lit : forall zs, esc_b b = map byte_of_Z zs -> Forall byte_rng zs -> (List.length zs <= 6)%nat ->
      exists m', seq (step M run) (put_lit (List.length P + 2) zs) (mk_state (P ++ SL w base d x t cnt q i v) gs m) [] =
        ONormal (mk_state (P ++ SL w base (d + Z.of_nat (List.length (esc_b b))) x t cnt q i v) gs m') [] /\
        wrote m m' d (esc_b b)).
    { intros zs E Fz Lz. rewrite E, length_map. apply put_lit_run; [exact Fz | lia | lia | lia]. }
    assert (Fin : forall zs, esc_b b = map byte_of_Z zs -> Forall byte_rng zs -> (List.length zs <= 6)%nat ->
      exists m', block_out 0 st (seq (step M run) (put_lit (List.length P + 2) zs)
                                  (mk_state (P ++ SL w base d x t cnt q i v) gs m) []) =
        ONormal (mk_state (P ++ SL w base (d + Z.of_nat (List.length (esc_b b))) x t cnt q i v) gs m') st /\
        wrote m m' d (esc_b b)).
    { intros zs E Fz Lz. destruct (Lit zs E Fz Lz) as [m' [E1 W1]]. exists m'. rewrite E1. split; [reflexivity | exact W1]. }
    unfold esc_ent, get, i32. ap_red.
    destruct (Z.eqb_spec v 60) as [E60|N60]; ap_red.
    { ent_case Lit EE. }
    destruct (Z.eqb_spec v 62) as [E62|N62]; ap_red.
    { ent_case Lit EE. }
    destruct (Z.eqb_spec v 38) as [E38|N38]; ap_red.
    { ent_case Lit EE. }
    destruct (Z.eqb_spec v 34) as [E34|N34]; ap_red.
    { ent_case Lit EE. }
    { ent_case Lit EE. }
  Qed.

  Lemma put1_run : forall b P w base d x t cnt q i gs m st,
    0 <= d -> d + 1 <= Z.of_N (mem_size m) -> d + 1 < 2 ^ 32 ->
    seq (step M run) (esc_put1 (List.length P + 2) (List.length P + 8)) (mk_state (P ++ SL w base d x t cnt q i (Z_of_byte b)) gs m) st =
      ONormal (mk_state (P ++ SL w base (d + 1) x t cnt q i (Z_of_byte b)) gs
                 (mk_mem (write_bytes (mem_bytes m) (Z.to_N d) [b]) (mem_pages m))) st.
  Proof.
    intros b P w base d x t cnt q i gs m st Hd Hm H32.
    pose proof (Z_of_byte_bound b) as Bv.
    assert (Wd : wrap I32 d = d) by (apply wrap_small; lia).
    assert (Wd1 : wrap I32 (d + 1) = d + 1) by (apply wrap_small; lia).
    assert (Wv : wrap I32 (Z_of_byte b) = Z_of_byte b) by (apply wrap_small; lia).
    assert (Ib : in_bounds m (Z.to_N d + 0) (N.of_nat 1) = true) by (unfold in_bounds; apply N.leb_le; lia).
    unfold esc_put1, get, i32, add32, set. ap_red.
    cbn [le_bytes]. rewrite byte_of_Z_of_byte, N.add_0_r. reflexivity.
  Qed.

  (** One byte of the escape loop. *)
  Lemma esc_iter : forall P pp p A w base d0 x t cnt q ch gs m0 m j,
    nth_error P pp = Some (V32 p) -> nth_error P (S pp) = Some (V32 (Z.of_nat (List.length A))) ->
    bytes_at m0 p A -> p + Z.of_nat (List.length A) <= d0 ->
    (j < List.length A)%nat -> wrote m0 m d0 (outp A j) ->
    d0 + 6 * Z.of_nat (List.length A) <= Z.of_N (mem_size m0) -> d0 + 6 * Z.of_nat (List.length A) < 2 ^ 32 ->
    exists m', seq (step M run) (esc_lbody pp (List.length P + 2) (List.length P + 7) (List.length P + 8))
       (mk_state (P ++ SL w base (d0 + Z.of_nat (List.length (outp A j))) x t cnt q (Z.of_nat j) ch) gs m) [] =
     OBranch 0 (mk_state (P ++ SL w base (d0 + Z.of_nat (List.length (outp A (S j)))) x t cnt q (Z.of_nat (S j))
                            (Z_of_byte (nth j A x00))) gs m') [] /\
     wrote m0 m' d0 (outp A (S j)).
  Proof.
    intros P pp p A w base d0 x t cnt q ch gs m0 m j Hp Hl HA Hpd Hj Hw Hs H32.
    pose proof HA as [A0 [A1 [A2 A3]]].
    pose proof (outp_len_le A j) as Le6. pose proof (outp_S A j Hj) as OS.
    pose proof (esc_b_len (nth j A x00)) as Lb.
    assert (Hd0 : 0 <= d0) by lia.
    set (b := nth j A x00) in *. set (d := d0 + Z.of_nat (List.length (outp A j))).
    set (n := Z.of_nat (List.length A)) in *.
    assert (Sz : mem_size m = mem_size m0) by exact (wrote_size _ _ _ _ Hw).
    assert (Wn : wrap I32 n = n) by (apply wrap_small; lia).
    assert (Wj : wrap I32 (Z.of_nat j) = Z.of_nat j) by (apply wrap_small; lia).
    assert (Wj1 : wrap I32 (Z.of_nat j + 1) = Z.of_nat j + 1) by (apply wrap_small; lia).
    assert (Wp : wrap I32 p = p) by (apply wrap_small; lia).
    assert (Wpj : wrap I32 (p + Z.of_nat j) = p + Z.of_nat j) by (apply wrap_small; lia).
    assert (Ge : (n <=? Z.of_nat j) = false) by (apply Z.leb_gt; lia).
    assert (Ib : in_bounds m (Z.to_N (p + Z.of_nat j) + 0) (N.of_nat 1) = true)
      by (unfold in_bounds; apply N.leb_le; rewrite Sz; lia).
    assert (Rd : mem_bytes m (Z.to_N (p + Z.of_nat j) + 0)%N = b).
    { rewrite (wrote_out m0 m d0 (outp A j)) by (exact Hw || lia).
      replace (Z.to_N (p + Z.of_nat j) + 0)%N with (Z.to_N p + N.of_nat j)%N by lia. apply A3. exact Hj. }
    unfold esc_lbody, get, set, i32, add32. ap_red. rewrite Ge. ap_red. rewrite Rd, wrap_byte.
    rewrite seq_app.
    pose proof (esc_test_run M run P w base d x t cnt q (Z.of_nat j + 1) b gs m []) as T. unfold SL in T. rewrite T.
    ap_red.
    replace (Z.of_nat (S j)) with (Z.of_nat j + 1) by lia.
    assert (Hd : 0 <= d) by (unfold d; lia).
    destruct (spc_z (Z_of_byte b)) eqn:Sp; ap_red.
    - destruct (ent_run b P w base d x t cnt q (Z.of_nat j + 1) gs m [] Sp Hd ltac:(unfold d; rewrite Sz; lia) ltac:(unfold d; lia))
        as [m' [E W]].
      unfold SL in E. rewrite E. ap_red. exists m'.
      assert (Ed : d + Z.of_nat (List.length (esc_b b)) = d0 + Z.of_nat (List.length (outp A (S j))))
        by (rewrite OS, length_app; unfold d; lia).
      rewrite Ed. split; [reflexivity |].
      rewrite OS. apply wrote_app with m; [lia | exact Hw | exact W].
    - pose proof (WasmEscape.esc_plain b Sp) as EP.
      pose proof (put1_run b P w base d x t cnt q (Z.of_nat j + 1) gs m [] Hd ltac:(unfold d; rewrite Sz; lia)
                    ltac:(unfold d; lia)) as E. unfold SL in E. rewrite E.
      ap_red. eexists.
      assert (Ed : d + 1 = d0 + Z.of_nat (List.length (outp A (S j))))
        by (rewrite OS, length_app, EP; unfold d; cbn [List.length]; lia).
      rewrite Ed. split; [reflexivity |].
      rewrite OS, EP. apply wrote_app with m; [lia | exact Hw |]. fold d. apply wrote_write. lia.
  Qed.

End Esc.

Section EscLoop.
  Variable M : wmodule.

  (** The loop, from byte [j] on. *)
  Lemma esc_loop : forall k P pp p A w base d0 x t cnt q ch gs m0 m j F,
    nth_error P pp = Some (V32 p) -> nth_error P (S pp) = Some (V32 (Z.of_nat (List.length A))) ->
    bytes_at m0 p A -> p + Z.of_nat (List.length A) <= d0 ->
    (j + k = List.length A)%nat -> wrote m0 m d0 (outp A j) ->
    d0 + 6 * Z.of_nat (List.length A) <= Z.of_N (mem_size m0) -> d0 + 6 * Z.of_nat (List.length A) < 2 ^ 32 ->
    (k < F)%nat ->
    exists ch' m', step M (exec F M) (ILoop None (esc_lbody pp (List.length P + 2) (List.length P + 7) (List.length P + 8)))
       (mk_state (P ++ SL w base (d0 + Z.of_nat (List.length (outp A j))) x t cnt q (Z.of_nat j) ch) gs m) [] =
     OBranch 0 (mk_state (P ++ SL w base (d0 + Z.of_nat (List.length (outp A (List.length A)))) x t cnt q
                            (Z.of_nat (List.length A)) ch') gs m') [] /\
     wrote m0 m' d0 (outp A (List.length A)).
  Proof.
    induction k as [|k IH]; intros P pp p A w base d0 x t cnt q ch gs m0 m j F Hp Hl HA Hpd Hk Hw Hs H32 HF.
    - assert (Ej : j = List.length A) by lia. subst j. exists ch, m.
      pose proof HA as [A0 [A1 [A2 A3]]].
      assert (Wn : wrap I32 (Z.of_nat (List.length A)) = Z.of_nat (List.length A)) by (apply wrap_small; lia).
      cbn [step]. unfold esc_lbody at 1, get. ap_red. rewrite Z.leb_refl. ap_red. split; [reflexivity | exact Hw].
    - assert (Hj : (j < List.length A)%nat) by lia.
      destruct (esc_iter M (exec F M) P pp p A w base d0 x t cnt q ch gs m0 m j Hp Hl HA Hpd Hj Hw Hs H32) as [m1 [E1 W1]].
      cbn [step]. rewrite E1. destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH P pp p A w base d0 x t cnt q (Z_of_byte (nth j A x00)) gs m0 m1 (S j) F Hp Hl HA Hpd
                  ltac:(lia) W1 Hs H32 ltac:(lia)) as [ch' [m' [E W]]].
      exists ch', m'. rewrite E. split; [reflexivity | exact W].
  Qed.

  Lemma esc_piece : forall F P pp p s w base d x t cnt q i ch gs m,
    nth_error P pp = Some (V32 p) -> nth_error P (S pp) = Some (V32 (Z.of_nat (String.length s))) ->
    bytes_at m p (list_byte_of_string s) -> p + Z.of_nat (String.length s) <= d ->
    d + 6 * Z.of_nat (String.length s) <= Z.of_N (mem_size m) -> d + 6 * Z.of_nat (String.length s) < 2 ^ 32 ->
    (String.length s < F)%nat ->
    pdone (seq (step M (exec F M)) (esc_p pp (List.length P + 2) (List.length P + 7) (List.length P + 8))
             (mk_state (P ++ SL w base d x t cnt q i ch) gs m) [])
      P w base d gs m (list_byte_of_string (escape s)).
  Proof.
    intros F P pp p s w base d x t cnt q i ch gs m Hp Hl HA Hpd Hs H32 HF.
    rewrite <- list_byte_of_string_length in *.
    set (A := list_byte_of_string s) in *.
    pose proof HA as [A0 [A1 [A2 A3]]].
    rewrite escape_bytes. fold A. rewrite <- outp_all.
    destruct (esc_loop (List.length A) P pp p A w base d x t cnt q ch gs m m 0 F Hp Hl HA Hpd ltac:(lia)
                (wrote_nil m d) Hs H32 HF) as [ch' [m' [E W]]].
    change (Z.of_nat (List.length (outp A 0))) with 0 in E. change (Z.of_nat 0) with 0 in E.
    rewrite Z.add_0_r in E. unfold SL in E.
    unfold esc_p, i32, set.
    remember (ILoop None (esc_lbody pp (List.length P + 2) (List.length P + 7) (List.length P + 8))) as LOOP eqn:HL.
    assert (W0 : wrap I32 0 = 0) by reflexivity.
    ap_red. subst LOOP. rewrite E. cbn [block_out bt_arity Nat.leb firstn List.app seq].
    exists x, t, cnt, q, (Z.of_nat (List.length A)), ch', m'. split; [reflexivity | exact W].
  Qed.
End EscLoop.
