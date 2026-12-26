(** * Pure, total, first-order expressions. *)

From Stdlib Require Import ZArith String Ascii List Bool Lia.
From OC Require Import Types Crypto.
Import ListNotations.

Inductive unop : Type :=
| ONot | ONeg | OStrLen
| OShow     (* int -> str, decimal *)
| OEscape   (* str -> str, HTML-escapes the five special characters *)
| OJoin     (* list str -> str, concatenation (linear, unlike repeated ++) *)
| OParseInt (* str -> int: optional '-', then leading decimal digits; 0 if none *)
| OChars    (* str -> list str: the string's characters (bytes), each as a string *)
| OLower    (* str -> str: ASCII letters A-Z to a-z, everything else kept *)
| OUpper    (* str -> str: ASCII letters a-z to A-Z, everything else kept *)
| OSha256   (* str -> str: SHA-256 of the bytes, 64 lower-case hex digits (Crypto.v) *)
| OCharLen  (* str -> int: the characters (code points) of UTF-8 text: bytes that do not continue one *)
| OFromByte (* int -> str: the one-byte string of a byte 0..255, "" for any other number *)
| ORev.     (* list t -> list t: the list reversed *)

(** ** UTF-8

    A string is bytes; text is UTF-8. [utf8_valid] is RFC 3629's definition
    (Table 3-7 of the Unicode standard): no overlong forms, no surrogates,
    nothing above U+10FFFF. [char_count] counts the bytes that begin a
    character, so on valid text it is the number of code points. Extraction
    runs both as OCaml's own functions; [runtime/test/platform_agrees.ml]
    checks them against these definitions. *)
Definition in_range (lo hi n : nat) : bool := Nat.leb lo n && Nat.leb n hi.

Definition cont (c : ascii) : bool := in_range 128 191 (nat_of_ascii c).

Fixpoint utf8_bytes (l : list ascii) : bool :=
  match l with
  | [] => true
  | c :: r =>
      let b := nat_of_ascii c in
      if Nat.ltb b 128 then utf8_bytes r
      else if in_range 194 223 b then
        match r with c1 :: r' => cont c1 && utf8_bytes r' | [] => false end
      else if in_range 224 239 b then
        match r with
        | c1 :: c2 :: r' =>
            let n1 := nat_of_ascii c1 in
            (if Nat.eqb b 224 then in_range 160 191 n1 else if Nat.eqb b 237 then in_range 128 159 n1 else cont c1)
            && cont c2 && utf8_bytes r'
        | _ => false
        end
      else if in_range 240 244 b then
        match r with
        | c1 :: c2 :: c3 :: r' =>
            let n1 := nat_of_ascii c1 in
            (if Nat.eqb b 240 then in_range 144 191 n1 else if Nat.eqb b 244 then in_range 128 143 n1 else cont c1)
            && cont c2 && cont c3 && utf8_bytes r'
        | _ => false
        end
      else false
  end.

Definition utf8_valid (s : string) : bool := utf8_bytes (list_ascii_of_string s).

Fixpoint char_count_l (l : list ascii) : nat :=
  match l with [] => 0 | c :: r => (if cont c then 0 else 1) + char_count_l r end.

Definition char_count (s : string) : nat := char_count_l (list_ascii_of_string s).

(** Decimal printing. Integers are binary ([positive]), so the decimal digits
    are built by "double and add" over the bits, using only [nat] addition and
    comparison on single digits (native after extraction). Digits are kept
    least significant first. *)
Fixpoint dbl_add (ds : list nat) (carry : nat) : list nat :=
  match ds with
  | [] => if Nat.eqb carry 0 then [] else [carry]
  | d :: ds' =>
      let x := d + d + carry in
      if Compare_dec.leb 10 x then (x - 10) :: dbl_add ds' 1 else x :: dbl_add ds' 0
  end.

Fixpoint pos_digits (p : positive) : list nat :=
  match p with
  | xH => [1]
  | xO p' => dbl_add (pos_digits p') 0
  | xI p' => dbl_add (pos_digits p') 1
  end.

Definition digit_char (d : nat) : ascii :=
  match d with
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
  | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"
  end%char.

Definition digits_str (ds : list nat) : string :=
  fold_left (fun acc d => String (digit_char d) acc) ds EmptyString.

Definition show_int_ref (z : Z) : string :=
  match z with
  | Z0 => "0"
  | Zpos p => digits_str (pos_digits p)
  | Zneg p => String "-"%char (digits_str (pos_digits p))
  end.

(** The fast path: with integers extracted to native big integers, division
    and remainder by 10 are single machine operations, so digits come off the
    bottom directly. [show_int_eq] proves it prints exactly what [show_int_ref]
    does. Beyond 19 digits the digits come from [big_digits] below. *)
(* Integer literals are top-level constants so the extracted code builds them
   once, not on every call. *)
Definition z_1 : Z := 1.  Definition z_2 : Z := 2.  Definition z_3 : Z := 3.
Definition z_4 : Z := 4.  Definition z_5 : Z := 5.  Definition z_6 : Z := 6.
Definition z_7 : Z := 7.  Definition z_8 : Z := 8.  Definition z_9 : Z := 9.
Definition z_ten : Z := 10.

(* A digit by equality tests: [Z.eqb] is cheaper than an ordered comparison
   on native big integers, so this beats a binary search on [Z.ltb]. *)
Definition digit_char_z (d : Z) : ascii :=
  if Z.eqb d 0 then "0" else if Z.eqb d z_1 then "1" else if Z.eqb d z_2 then "2"
  else if Z.eqb d z_3 then "3" else if Z.eqb d z_4 then "4" else if Z.eqb d z_5 then "5"
  else if Z.eqb d z_6 then "6" else if Z.eqb d z_7 then "7" else if Z.eqb d z_8 then "8"
  else "9".

(* The digits as a character list, turned into a string once at the end
   ([string_of_list_ascii], native after extraction): one allocation instead
   of two per digit. *)
Fixpoint dec_digits (fuel : nat) (n : Z) (acc : list ascii) : list ascii :=
  match fuel with
  | O => acc
  | S f =>
      (* quotient and remainder from one division *)
      let qr := Z.div_eucl n z_ten in
      let acc' := digit_char_z (snd qr) :: acc in
      if Z.ltb n z_ten then acc' else dec_digits f (fst qr) acc'
  end.

Definition dec_bound : Z := 10000000000000000000.

(** *** Long numbers

    Taking one digit at a time from a number of [n] digits (or adding one at
    a time to it) costs the square of [n], and the text of a number may come
    from a client. A long number is split in halves instead: its digits in
    base [b] are its digits in base [b * b], each split in two, and the value
    of digits in base [b] is the value in base [b * b] of the digits taken in
    pairs. So nearly all the work is in a few multiplications and divisions
    of long numbers, which the big integer library does in less than
    quadratic time. The fuel bounds the number of squarings (64: more digits
    than any memory holds); when it runs out, the reference is used. *)
Definition big_fuel : nat := 8 * 8.

(** The digits [l] (the most significant first) of base [b * b], as digits
    of base [b], the least significant first, before [acc]. *)
Fixpoint halve_go (b : Z) (l acc : list Z) : list Z :=
  match l with
  | [] => acc
  | y :: r => let qr := Z.div_eucl y b in halve_go b r (snd qr :: fst qr :: acc)
  end.

(** The digits of [n] in base [b], the most significant first. *)
Fixpoint big_digits (fuel : nat) (b n : Z) : option (list Z) :=
  if Z.ltb n b then Some [n]
  else
    match fuel with
    | O => None
    | S f =>
        match big_digits f (b * b)%Z n with
        | Some (y :: r) =>
            Some (rev_append
                    (halve_go b r (if Z.ltb y b then [y] else let qr := Z.div_eucl y b in [snd qr; fst qr])) [])
        | _ => None
        end
    end.

(** Pairs of digits [l] (the least significant first) of base [b], as digits
    of base [b * b], the most significant first, before [acc]. *)
Fixpoint pair_go (b : Z) (l acc : list Z) : list Z :=
  match l with
  | x :: y :: r => pair_go b r ((x + b * y)%Z :: acc)
  | [x] => x :: acc
  | [] => acc
  end.

(** The value of the digits [l] in base [b], the least significant first:
    by definition, and computed. *)
Fixpoint big_value_ref (b : Z) (l : list Z) : Z :=
  match l with [] => 0 | d :: r => d + b * big_value_ref b r end%Z.

Fixpoint big_value (fuel : nat) (b : Z) (l : list Z) : Z :=
  match l with
  | [] => 0%Z
  | [x] => x
  | _ => match fuel with
         | O => big_value_ref b l
         | S f => big_value f (b * b)%Z (rev_append (pair_go b l []) [])
         end
  end.

Definition show_pos (p : positive) : string :=
  if Z.ltb (Zpos p) dec_bound then string_of_list_ascii (dec_digits 19 (Zpos p) [])
  else match big_digits big_fuel z_ten (Zpos p) with
       | Some ds => string_of_list_ascii (map digit_char_z ds)
       | None => digits_str (pos_digits p)
       end.

Definition show_int (z : Z) : string :=
  match z with
  | Z0 => "0"
  | Zpos p => show_pos p
  | Zneg p => String "-"%char (show_pos p)
  end.

(** *** [show_int] agrees with [show_int_ref]

    Both produce the canonical little-endian digit list of the number (digits
    in [0, 10), most significant one nonzero), which is unique. *)

Section ShowIntEq.
Local Open Scope Z_scope.

Fixpoint lval (l : list Z) : Z := match l with [] => 0 | d :: r => d + 10 * lval r end.

Inductive canon_d : list Z -> Prop :=
| cd_one : forall d : Z, 0 < d < 10 -> canon_d [d]
| cd_cons : forall (d : Z) r, 0 <= d < 10 -> canon_d r -> canon_d (d :: r).

Lemma lval_pos : forall l, canon_d l -> 0 < lval l.
Proof. intros l H. induction H; cbn [lval]; lia. Qed.

Lemma canon_d_unique : forall a b, canon_d a -> canon_d b -> lval a = lval b -> a = b.
Proof.
  intros a b Ha. revert b. induction Ha as [d Hd | d r Hd Hr IH]; intros b Hb E;
    destruct Hb as [d' Hd' | d' r' Hd' Hr']; cbn [lval] in E.
  - f_equal. lia.
  - pose proof (lval_pos r' Hr'). lia.
  - pose proof (lval_pos r Hr). lia.
  - pose proof (lval_pos r Hr). pose proof (lval_pos r' Hr').
    assert (d = d') by lia. subst d'. f_equal. apply IH; auto. lia.
Qed.

Lemma canon_d_digits : forall l, canon_d l -> Forall (fun d => 0 <= d < 10) l.
Proof. intros l H. induction H; constructor; auto; lia. Qed.

Lemma dbl_add_ok : forall ds c, canon_d (map Z.of_nat ds) -> (c <= 1)%nat ->
  canon_d (map Z.of_nat (dbl_add ds c)) /\
  lval (map Z.of_nat (dbl_add ds c)) = 2 * lval (map Z.of_nat ds) + Z.of_nat c.
Proof.
  induction ds as [|d ds IH]; intros c H Hc; [inversion H |].
  cbn [dbl_add]. destruct (Compare_dec.leb 10 (d + d + c)%nat) eqn:E;
    [apply Compare_dec.leb_complete in E | apply Compare_dec.leb_complete_conv in E].
  - destruct ds as [|d' ds'].
    + inversion H as [x Hx | x r Hx Hr]; subst; [| inversion Hr].
      cbn [map lval dbl_add Nat.eqb]. split; [| lia]. apply cd_cons; [lia | apply cd_one; lia].
    + inversion H as [x Hx | x r Hx Hr]; subst.
      destruct (IH 1%nat Hr (le_n 1)) as [C L].
      split; [apply cd_cons; [lia | exact C] |].
      cbn [map lval] in *. rewrite L. lia.
  - destruct ds as [|d' ds'].
    + inversion H as [x Hx | x r Hx Hr]; subst; [| inversion Hr].
      cbn [map lval dbl_add Nat.eqb]. split; [apply cd_one; lia | lia].
    + inversion H as [x Hx | x r Hx Hr]; subst.
      destruct (IH 0%nat Hr (Nat.le_0_l 1)) as [C L].
      split; [apply cd_cons; [lia | exact C] |].
      cbn [map lval] in *. rewrite L. lia.
Qed.

Lemma pos_digits_ok : forall p,
  canon_d (map Z.of_nat (pos_digits p)) /\ lval (map Z.of_nat (pos_digits p)) = Zpos p.
Proof.
  induction p as [p [C L] | p [C L] |]; cbn [pos_digits].
  - destruct (dbl_add_ok (pos_digits p) 1%nat C (le_n 1)) as [C' L'].
    split; [exact C' |]. rewrite L', L. lia.
  - destruct (dbl_add_ok (pos_digits p) 0%nat C (Nat.le_0_l 1)) as [C' L'].
    split; [exact C' |]. rewrite L', L. lia.
  - split; [apply cd_one; lia | reflexivity].
Qed.

Fixpoint zdig (fuel : nat) (n : Z) : list Z :=
  match fuel with
  | O => []
  | S f => Z.modulo n 10 :: (if Z.ltb n 10 then [] else zdig f (Z.div n 10))
  end.

Lemma zdig_ok : forall fuel n, 0 < n < 10 ^ Z.of_nat fuel ->
  canon_d (zdig fuel n) /\ lval (zdig fuel n) = n.
Proof.
  induction fuel as [|f IH]; intros n Hn; [simpl in Hn; lia |].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hn by lia.
  cbn [zdig]. destruct (Z.ltb n 10) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E].
  - rewrite Z.mod_small by lia. split; [apply cd_one; lia | cbn [lval]; lia].
  - assert (Hq : 0 < n / 10 < 10 ^ Z.of_nat f).
    { split; [apply Z.div_str_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    destruct (IH (n / 10) Hq) as [C L].
    pose proof (Z.mod_pos_bound n 10) as B. pose proof (Z.div_mod n 10) as DM.
    split; [apply cd_cons; [lia | exact C] |]. cbn [lval]. rewrite L. lia.
Qed.

Lemma dec_digits_fold : forall fuel n acc,
  string_of_list_ascii (dec_digits fuel n acc) =
  fold_left (fun acc d => String (digit_char_z d) acc) (zdig fuel n) (string_of_list_ascii acc).
Proof.
  induction fuel as [|f IH]; intros n acc; [reflexivity |].
  cbn [dec_digits zdig]. unfold z_ten.
  change (snd (Z.div_eucl n 10)) with (Z.modulo n 10). change (fst (Z.div_eucl n 10)) with (Z.div n 10).
  destruct (Z.ltb n 10); [reflexivity |]. simpl. apply IH.
Qed.

Lemma digit_char_z_nat : forall d, (d < 10)%nat -> digit_char_z (Z.of_nat d) = digit_char d.
Proof. intros d Hd. do 10 (destruct d as [|d]; [reflexivity |]). lia. Qed.

Lemma fold_digits : forall ds acc, Forall (fun d => 0 <= d < 10) (map Z.of_nat ds) ->
  fold_left (fun acc d => String (digit_char_z d) acc) (map Z.of_nat ds) acc =
  fold_left (fun acc d => String (digit_char d) acc) ds acc.
Proof.
  induction ds as [|d ds IH]; intros acc H; [reflexivity |].
  inversion H as [|x l Hd Hr]; subst. simpl. rewrite digit_char_z_nat by lia. apply IH. exact Hr.
Qed.

(** [big_value] and [big_digits] are the values and the digits they say. *)

Lemma big_value_app : forall b l1 l2,
  big_value_ref b (l1 ++ l2) = big_value_ref b l1 + b ^ Z.of_nat (length l1) * big_value_ref b l2.
Proof.
  intros b l1 l2. induction l1 as [|d l1 IH]; [cbn [app big_value_ref length Z.of_nat Z.pow]; lia |].
  cbn [app big_value_ref length]. rewrite Nat2Z.inj_succ, Z.pow_succ_r, IH by lia. ring.
Qed.

Fixpoint dig_pairs (b : Z) (l : list Z) : list Z :=
  match l with x :: y :: r => (x + b * y) :: dig_pairs b r | _ => l end.

Lemma dig_pairs_ind : forall (P : list Z -> Prop), P [] -> (forall x, P [x]) ->
  (forall x y r, P r -> P (x :: y :: r)) -> forall l, P l.
Proof.
  intros P H0 H1 H2 l. assert (G : P l /\ forall x, P (x :: l)); [| tauto].
  induction l as [|x l [IH1 IH2]]; [split; auto |]. split; [apply IH2 |]. intros y. apply H2, IH1.
Qed.

Lemma pair_go_rev : forall b l acc, pair_go b l acc = rev (dig_pairs b l) ++ acc.
Proof.
  intros b l. induction l as [| x | x y r IH] using dig_pairs_ind; intros acc; [reflexivity | reflexivity |].
  cbn [pair_go dig_pairs rev]. rewrite IH, <- app_assoc. reflexivity.
Qed.

Lemma dig_pairs_value : forall b l, big_value_ref (b * b) (dig_pairs b l) = big_value_ref b l.
Proof.
  intros b l. induction l as [| x | x y r IH] using dig_pairs_ind; [reflexivity | cbn; ring |].
  cbn [dig_pairs big_value_ref]. rewrite IH. ring.
Qed.

Theorem big_value_eq : forall fuel b l, big_value fuel b l = big_value_ref b l.
Proof.
  induction fuel as [|f IH]; intros b [|x [|y r]]; cbn [big_value]; try reflexivity;
    try (cbn [big_value_ref]; ring).
  rewrite IH, rev_append_rev, app_nil_r, pair_go_rev, app_nil_r, rev_involutive. apply dig_pairs_value.
Qed.

Lemma halve_go_ok : forall b l acc, 0 < b -> Forall (fun d => 0 <= d < b * b) l -> Forall (fun d => 0 <= d < b) acc ->
  Forall (fun d => 0 <= d < b) (halve_go b l acc) /\
  big_value_ref b (halve_go b l acc) =
    big_value_ref (b * b) (rev l) + (b * b) ^ Z.of_nat (length l) * big_value_ref b acc /\
  exists pre, halve_go b l acc = pre ++ acc.
Proof.
  intros b l. induction l as [|y r IH]; intros acc Hb Hl Ha.
  - cbn [halve_go rev big_value_ref length Z.of_nat Z.pow]. split; [exact Ha |]. split; [lia | exists []; reflexivity].
  - inversion Hl as [|y' r' Hy Hr]; subst. cbn [halve_go rev length].
    change (snd (Z.div_eucl y b)) with (Z.modulo y b). change (fst (Z.div_eucl y b)) with (Z.div y b).
    pose proof (Z.mod_pos_bound y b Hb) as Bm. pose proof (Z.div_mod y b ltac:(lia)) as DM.
    assert (Bd : 0 <= y / b < b) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    destruct (IH (Z.modulo y b :: Z.div y b :: acc) Hb Hr) as [F [V [pre P]]].
    { constructor; [exact Bm |]. constructor; [exact Bd | exact Ha]. }
    split; [exact F |]. split.
    + rewrite V, big_value_app, length_rev, Nat2Z.inj_succ, Z.pow_succ_r by lia. cbn [big_value_ref].
      replace (y mod b + b * (y / b + b * big_value_ref b acc)) with (y + b * b * big_value_ref b acc) by lia. ring.
    + exists (pre ++ [Z.modulo y b; Z.div y b]). rewrite P, <- app_assoc. reflexivity.
Qed.

Theorem big_digits_ok : forall fuel b n ds, 1 < b -> 0 < n -> big_digits fuel b n = Some ds ->
  Forall (fun d => 0 <= d < b) ds /\ big_value_ref b (rev ds) = n /\ exists d r, ds = d :: r /\ 0 < d.
Proof.
  induction fuel as [|f IH]; intros b n ds Hb Hn H; cbn [big_digits] in H;
    (destruct (Z.ltb n b) eqn:E; [apply Z.ltb_lt in E; injection H as <- | apply Z.ltb_ge in E]).
  1, 3: split; [constructor; [lia | constructor] |]; split; [cbn; ring | exists n, []; split; [reflexivity | lia]].
  - discriminate.
  - destruct (big_digits f (b * b) n) as [[|y r]|] eqn:D; try discriminate. injection H as <-.
    destruct (IH (b * b) n (y :: r) ltac:(nia) Hn D) as [F [V [d [r' [Ed Hd]]]]]. injection Ed as <- <-.
    inversion F as [|y' r' Hy Hr]; subst y' r'.
    set (top := if Z.ltb y b then [y] else let qr := Z.div_eucl y b in [snd qr; fst qr]).
    assert (T : Forall (fun d => 0 <= d < b) top /\ big_value_ref b top = y /\ exists pre d, top = pre ++ [d] /\ 0 < d).
    { unfold top. destruct (Z.ltb y b) eqn:Ey; [apply Z.ltb_lt in Ey | apply Z.ltb_ge in Ey].
      - split; [constructor; [lia | constructor] |]. split; [cbn; ring | exists [], y; split; [reflexivity | lia]].
      - cbv zeta. change (snd (Z.div_eucl y b)) with (Z.modulo y b). change (fst (Z.div_eucl y b)) with (Z.div y b).
        pose proof (Z.mod_pos_bound y b ltac:(lia)) as Bm. pose proof (Z.div_mod y b ltac:(lia)) as DM.
        assert (Bd : 0 < y / b < b) by (split; [apply Z.div_str_pos; lia | apply Z.div_lt_upper_bound; lia]).
        split; [constructor; [exact Bm | constructor; [lia | constructor]] |].
        split; [cbn [big_value_ref]; lia | exists [Z.modulo y b], (Z.div y b); split; [reflexivity | lia]]. }
    destruct T as [Ft [Vt [pre0 [d0 [Et Hd0]]]]].
    destruct (halve_go_ok b r top ltac:(lia) Hr Ft) as [Fs [Vs [pre Ps]]].
    rewrite rev_append_rev, app_nil_r. split; [apply Forall_rev, Fs |]. split.
    + rewrite rev_involutive, Vs, Vt. cbn [rev] in V. rewrite big_value_app, length_rev in V. cbn [big_value_ref] in V. lia.
    + rewrite Ps, Et, !rev_app_distr. exists d0, (rev pre0 ++ rev pre). split; [reflexivity | exact Hd0].
Qed.

Lemma canon_d_app : forall l d, Forall (fun d => 0 <= d < 10) l -> 0 < d < 10 -> canon_d (l ++ [d]).
Proof.
  intros l d H Hd. induction H as [|x l Hx Hl IH]; cbn [app]; [apply cd_one, Hd | apply cd_cons; assumption].
Qed.

Lemma lval_big : forall l, lval l = big_value_ref 10 l.
Proof. induction l as [|d l IH]; [reflexivity |]. cbn [lval big_value_ref]. rewrite IH. reflexivity. Qed.

Lemma digits_str_las : forall ds acc,
  fold_left (fun acc d => String (digit_char d) acc) ds (string_of_list_ascii acc) =
  string_of_list_ascii (rev_append (map digit_char ds) acc).
Proof. induction ds as [|d ds IH]; intros acc; [reflexivity |]. cbn [fold_left map rev_append]. apply (IH (digit_char d :: acc)). Qed.

Lemma big_digits_str : forall p ds, big_digits big_fuel z_ten (Zpos p) = Some ds ->
  string_of_list_ascii (map digit_char_z ds) = digits_str (pos_digits p).
Proof.
  intros p ds H. destruct (big_digits_ok big_fuel 10 (Zpos p) ds ltac:(lia) ltac:(lia) H) as [F [V [d [r [E Hd]]]]].
  destruct (pos_digits_ok p) as [Cp Lp].
  assert (C : canon_d (rev ds)).
  { subst ds. inversion F as [|d' r' Hd' Hr]; subst. cbn [rev]. apply canon_d_app; [apply Forall_rev, Hr | lia]. }
  assert (R : rev ds = map Z.of_nat (pos_digits p)).
  { apply canon_d_unique; [exact C | exact Cp |]. rewrite Lp, lval_big. exact V. }
  symmetry. etransitivity; [exact (digits_str_las (pos_digits p) []) |]. symmetry.
  rewrite rev_append_rev, app_nil_r. f_equal.
  rewrite <- (rev_involutive ds), R, map_rev, map_map. f_equal. apply map_ext_in. intros x Hx.
  apply digit_char_z_nat. pose proof (canon_d_digits _ Cp) as Fp. rewrite Forall_forall in Fp.
  specialize (Fp (Z.of_nat x) (in_map Z.of_nat _ _ Hx)). lia.
Qed.

Lemma show_pos_eq : forall p, show_pos p = digits_str (pos_digits p).
Proof.
  intros p. unfold show_pos. destruct (Z.ltb (Zpos p) dec_bound) eqn:B;
    [| destruct (big_digits big_fuel z_ten (Zpos p)) as [ds|] eqn:D; [exact (big_digits_str p ds D) | reflexivity]].
  apply Z.ltb_lt in B.
  assert (Hb : dec_bound = 10 ^ Z.of_nat 19) by reflexivity. rewrite Hb in B.
  destruct (zdig_ok 19 (Zpos p) (conj (eq_refl : 0 < Zpos p) B)) as [Cz Lz].
  destruct (pos_digits_ok p) as [Cp Lp].
  rewrite dec_digits_fold, (canon_d_unique _ _ Cz Cp (eq_trans Lz (eq_sym Lp))).
  unfold digits_str. apply fold_digits, canon_d_digits, Cp.
Qed.

Theorem show_int_eq : forall z, show_int z = show_int_ref z.
Proof. intros [| p | p]; simpl; rewrite ?show_pos_eq; reflexivity. Qed.

End ShowIntEq.

(** Decimal parsing: reads digits until the first non-digit. *)
Fixpoint parse_digits (l : list ascii) (acc : Z) : Z :=
  match l with
  | [] => acc
  | c :: l' =>
      let n := nat_of_ascii c in
      if (Nat.leb 48 n && Nat.leb n 57)%bool
      then parse_digits l' (acc * z_ten + Z.of_nat (n - 48))%Z
      else acc
  end.

Definition parse_int_ref (s : string) : Z :=
  match list_ascii_of_string s with
  | c :: l => if Ascii.eqb c "-"%char then (- parse_digits l 0)%Z else parse_digits (c :: l) 0
  | [] => 0%Z
  end.

(** A digit's value, from the character's bits. *)
Definition digit_z (c : ascii) : option Z :=
  match c with
  | Ascii b0 b1 b2 b3 b4 b5 b6 b7 =>
      if (negb b7 && negb b6 && b5 && b4 && negb (b3 && (b2 || b1)))%bool then
        Some (if b3 then (if b0 then z_9 else z_8)
              else if b2 then (if b1 then (if b0 then z_7 else z_6) else (if b0 then z_5 else z_4))
              else if b1 then (if b0 then z_3 else z_2) else (if b0 then z_1 else 0%Z))
      else None
  end.

(** The digits at the front of [l], the least significant first, before [acc]. *)
Fixpoint scan_digits (l : list ascii) (acc : list Z) : list Z :=
  match l with
  | [] => acc
  | c :: l' => match digit_z c with Some d => scan_digits l' (d :: acc) | None => acc end
  end.

(** Up to this many characters, one digit at a time is the fastest. *)
Definition short_digits : nat := 5 * 8.

(** [parse_int_ref], in less than quadratic time ([big_value]). *)
Definition parse_int (s : string) : Z :=
  if Nat.leb (String.length s) short_digits then parse_int_ref s
  else
    let digits := fun l => big_value big_fuel z_ten (scan_digits l []) in
    match list_ascii_of_string s with
    | c :: l => if Ascii.eqb c "-"%char then (- digits l)%Z else digits (c :: l)
    | [] => 0%Z
    end.

Lemma digit_z_eq : forall c, digit_z c =
  let n := nat_of_ascii c in if (Nat.leb 48 n && Nat.leb n 57)%bool then Some (Z.of_nat (n - 48)) else None.
Proof. intros [[] [] [] [] [] [] [] []]; vm_compute; reflexivity. Qed.

Lemma scan_digits_value : forall l acc,
  big_value_ref 10 (scan_digits l acc) = parse_digits l (big_value_ref 10 acc).
Proof.
  induction l as [|c l IH]; intros acc; [reflexivity |]. cbn [scan_digits parse_digits]. rewrite digit_z_eq. cbv zeta.
  destruct (Nat.leb 48 (nat_of_ascii c) && Nat.leb (nat_of_ascii c) 57)%bool; [| reflexivity].
  rewrite IH. cbn [big_value_ref]. f_equal. unfold z_ten. ring.
Qed.

Theorem parse_int_eq : forall s, parse_int s = parse_int_ref s.
Proof.
  intros s. unfold parse_int. destruct (Nat.leb (String.length s) short_digits); [reflexivity |]. cbv zeta.
  unfold parse_int_ref. unfold z_ten.
  destruct (list_ascii_of_string s) as [|c l]; [reflexivity |].
  rewrite !big_value_eq, !scan_digits_value. reflexivity.
Qed.

(** Character equality via bytes, which extracts to native comparison. *)
Definition ceq (a b : ascii) : bool := Byte.eqb (byte_of_ascii a) (byte_of_ascii b).

(** HTML escaping, done on the character list (linear once extracted). *)
Fixpoint escape_chars (l : list ascii) : list ascii :=
  match l with
  | [] => []
  | c :: l' =>
      let rest := escape_chars l' in
      if ceq c "<"%char then ["&"; "l"; "t"; ";"]%char ++ rest
      else if ceq c ">"%char then ["&"; "g"; "t"; ";"]%char ++ rest
      else if ceq c "&"%char then ["&"; "a"; "m"; "p"; ";"]%char ++ rest
      else if ceq c """"%char then ["&"; "q"; "u"; "o"; "t"; ";"]%char ++ rest
      else if ceq c "'"%char then ["&"; "#"; "3"; "9"; ";"]%char ++ rest
      else c :: rest
  end.

Definition escape_ref (s : string) : string :=
  string_of_list_ascii (escape_chars (list_ascii_of_string s)).

(** Rewriting a string character by character: [f c = Some t] replaces [c]
    by [t], [None] keeps it. Extraction realizes this (and only this) with an
    OCaml buffer; [runtime/test/escape_agrees.ml] checks the realization
    against this definition. *)
Definition str_rewrite (f : ascii -> option string) (s : string) : string :=
  string_of_list_ascii
    (flat_map (fun c => match f c with Some t => list_ascii_of_string t | None => [c] end)
              (list_ascii_of_string s)).

Definition esc_char (c : ascii) : option string :=
  if ceq c "<"%char then Some "&lt;"%string
  else if ceq c ">"%char then Some "&gt;"%string
  else if ceq c "&"%char then Some "&amp;"%string
  else if ceq c """"%char then Some "&quot;"%string
  else if ceq c "'"%char then Some "&#39;"%string
  else None.

Definition escape (s : string) : string := str_rewrite esc_char s.

(** The characters of a string, as a list value of one-character strings. *)
Fixpoint chars_val (l : list ascii) : value :=
  match l with
  | [] => VNil
  | c :: r => VCons (VStr (String c EmptyString)) (chars_val r)
  end.

Definition low_char_ref (c : ascii) : option string :=
  let n := nat_of_ascii c in
  if (Nat.leb 65 n && Nat.leb n 90)%bool then Some (String (ascii_of_nat (n + 32)) EmptyString) else None.

Definition up_char_ref (c : ascii) : option string :=
  let n := nat_of_ascii c in
  if (Nat.leb 97 n && Nat.leb n 122)%bool then Some (String (ascii_of_nat (n - 32)) EmptyString) else None.

(** The same on the character's bits (no conversion through [nat]): a letter
    has bits 7, 6, 5 = 0, 1, x and a low five bits from 1 to 26; changing
    case flips bit 5. [low_char_eq] and [up_char_eq] show these are the
    definitions above. *)
Definition letter_bits (b0 b1 b2 b3 b4 b6 b7 : bool) : bool :=
  negb b7 && b6 && (b0 || b1 || b2 || b3 || b4) && negb (b4 && b3 && (b2 || (b1 && b0))).

Definition low_char (c : ascii) : option string :=
  match c with
  | Ascii b0 b1 b2 b3 b4 b5 b6 b7 =>
      if letter_bits b0 b1 b2 b3 b4 b6 b7 && negb b5
      then Some (String (Ascii b0 b1 b2 b3 b4 true b6 b7) EmptyString) else None
  end.

Definition up_char (c : ascii) : option string :=
  match c with
  | Ascii b0 b1 b2 b3 b4 b5 b6 b7 =>
      if letter_bits b0 b1 b2 b3 b4 b6 b7 && b5
      then Some (String (Ascii b0 b1 b2 b3 b4 false b6 b7) EmptyString) else None
  end.

Lemma low_char_eq : forall c, low_char c = low_char_ref c.
Proof. intros [[] [] [] [] [] [] [] []]; vm_compute; reflexivity. Qed.

Lemma up_char_eq : forall c, up_char c = up_char_ref c.
Proof. intros [[] [] [] [] [] [] [] []]; vm_compute; reflexivity. Qed.

Definition lower (s : string) : string := str_rewrite low_char s.

Definition upper (s : string) : string := str_rewrite up_char s.

Lemma escape_eq : forall s, escape s = escape_ref s.
Proof.
  intros s. unfold escape, escape_ref, str_rewrite. f_equal.
  induction (list_ascii_of_string s) as [|c l IH]; [reflexivity |].
  cbn [flat_map escape_chars]. rewrite IH. unfold esc_char.
  destruct (ceq c "<"); [reflexivity |]. destruct (ceq c ">"); [reflexivity |].
  destruct (ceq c "&"); [reflexivity |]. destruct (ceq c """"); [reflexivity |].
  destruct (ceq c "'"); reflexivity.
Qed.

(** Escaped text never contains a [<]: it cannot open an HTML tag. *)
Lemma escape_no_lt : forall s, ~ In "<"%char (list_ascii_of_string (escape s)).
Proof.
  intros s. rewrite escape_eq. unfold escape_ref. rewrite list_ascii_of_string_of_list_ascii.
  induction (list_ascii_of_string s) as [|c l IH]; simpl; [tauto |].
  destruct (ceq c "<") eqn:E1; [| destruct (ceq c ">") eqn:E2;
    [| destruct (ceq c "&") eqn:E3; [| destruct (ceq c """") eqn:E4;
    [| destruct (ceq c "'") eqn:E5]]]];
    intros H; simpl in H; repeat (destruct H as [H | H]; [try discriminate H |]); auto.
  subst c. discriminate E1.
Qed.

(** ** Byte strings: slices, single bytes, search, splitting, repetition

    Each operation is defined on the string's list of bytes (the [_l]
    functions, plain structural recursion), and the core's operation
    ([str_slice], [str_byte], [str_of_byte], [str_find], [str_splits],
    [str_repeat]) is that definition applied to the string. Extraction runs
    the core's operations as OCaml's own string functions ([String.sub], a
    search loop, [Bytes.blit_string]) instead of building lists;
    [runtime/test/bytes_agrees.ml] checks each realization against its [_l]
    definition on random strings and edge cases. All are total. Positions
    count bytes from 0. *)

(** [slice_l l i n]: the bytes at the positions [p] with [i <= p < i + n]
    that the list has: the window [[i, i + n)] cut down to the string. A
    window outside the string, or [n <= 0], gives no bytes. *)
Fixpoint slice_l (l : list ascii) (i n : Z) : list ascii :=
  match l with
  | [] => []
  | c :: r =>
      if (Z.leb i 0 && Z.ltb 0 (i + n))%bool then c :: slice_l r (i - 1) n
      else slice_l r (i - 1) n
  end.

Definition str_slice (s : string) (i n : Z) : string :=
  string_of_list_ascii (slice_l (list_ascii_of_string s) i n).

(** [cslice_l l k i n]: the same, counted in characters, as [char_count]
    counts them: a character is a byte that does not continue one ([cont])
    with the continuation bytes after it. [k] is the number of the character
    the byte before [l] belongs to (-1 at the start: continuation bytes
    before any character belong to none and are never taken). The result is
    the bytes of characters [i] to [i + n - 1], of those the string has; on
    valid UTF-8 it never cuts a character in half. *)
Fixpoint cslice_l (l : list ascii) (k i n : Z) : list ascii :=
  match l with
  | [] => []
  | c :: r =>
      let k' := if cont c then k else (k + 1)%Z in
      if (Z.leb 0 k' && Z.leb i k' && Z.ltb k' (i + n))%bool then c :: cslice_l r k' i n
      else cslice_l r k' i n
  end.

Definition str_slice_chars (s : string) (i n : Z) : string :=
  string_of_list_ascii (cslice_l (list_ascii_of_string s) (-1) i n).

(** [byte_l l i]: the byte at position [i], as a number from 0 to 255, or
    -1 if there is none (a negative [i], or [i] at or past the end). *)
Fixpoint byte_l (l : list ascii) (i : Z) : Z :=
  match l with
  | [] => (-1)%Z
  | c :: r => if Z.eqb i 0 then Z.of_nat (nat_of_ascii c) else byte_l r (i - 1)
  end.

Definition str_byte (s : string) (i : Z) : Z := byte_l (list_ascii_of_string s) i.

(** [of_byte_l n]: the byte [n], for [n] from 0 to 255; nothing otherwise. *)
Definition of_byte_l (n : Z) : list ascii :=
  if (Z.leb 0 n && Z.leb n 255)%bool then [ascii_of_N (Z.to_N n)] else [].

Definition str_of_byte (n : Z) : string := string_of_list_ascii (of_byte_l n).

(** [pre_l p l]: [p] is a prefix of [l]. *)
Fixpoint pre_l (p l : list ascii) : bool :=
  match p, l with
  | [], _ => true
  | c :: p', d :: l' => Ascii.eqb c d && pre_l p' l'
  | _ :: _, [] => false
  end.

(** [find_l l sub from k], where [l] is the string from position [k] on: the
    first position [p], with [p >= from] and [p >= k], at which [sub]
    occurs, or -1. The empty string occurs at every position from 0 to the
    length (the end included), so [str_find s "" from] is [max from 0] when
    that is at most [len s]. A negative [from] searches from 0. *)
Fixpoint find_l (l sub : list ascii) (from k : Z) : Z :=
  if (Z.leb from k && pre_l sub l)%bool then k
  else match l with [] => (-1)%Z | _ :: r => find_l r sub from (k + 1) end.

Definition str_find (s sub : string) (from : Z) : Z :=
  find_l (list_ascii_of_string s) (list_ascii_of_string sub) from 0.

(** [split_go sep l skip cur]: [cur] is the piece read so far, last byte
    first; the first [skip] bytes of [l] are the rest of a separator just
    found. Occurrences of [sep] are taken from left to right, without
    overlapping. *)
Fixpoint split_go (sep l : list ascii) (skip : nat) (cur : list ascii) : list (list ascii) :=
  match l with
  | [] => [rev cur]
  | c :: r =>
      match skip with
      | S k => split_go sep r k cur
      | O =>
          if pre_l sep l then rev cur :: split_go sep r (pred (length sep)) []
          else split_go sep r O (c :: cur)
      end
  end.

(** The pieces of [l] between the occurrences of [sep]: one more piece than
    there are occurrences, so splitting [""] gives one empty piece, and a
    separator at either end gives an empty piece there. An empty separator
    does not split: the one piece is [l]. *)
Definition split_l (sep l : list ascii) : list (list ascii) :=
  match sep with [] => [l] | _ :: _ => split_go sep l O [] end.

Definition str_splits (s sep : string) : list string :=
  map string_of_list_ascii (split_l (list_ascii_of_string sep) (list_ascii_of_string s)).

(** [repeat_l k l]: [l], [k] times. *)
Fixpoint repeat_l (k : nat) (l : list ascii) : list ascii :=
  match k with O => [] | S k' => l ++ repeat_l k' l end.

(** [s], [n] times; the empty string for [n <= 0]. *)
Definition str_repeat (s : string) (n : Z) : string :=
  string_of_list_ascii (repeat_l (Z.to_nat n) (list_ascii_of_string s)).

(** A list of strings as a list value. *)
Fixpoint strs_val (l : list string) : value :=
  match l with [] => VNil | s :: r => VCons (VStr s) (strs_val r) end.

(** A list value reversed onto [acc] (tail recursive, so linear once
    extracted). *)
Fixpoint rev_val (v acc : value) : option value :=
  match v with
  | VNil => Some acc
  | VCons h t => rev_val t (VCons h acc)
  | _ => None
  end.

(** *** What the definitions say

    Facts about the operations, for a reader (the property checker treats
    the operations as opaque, apart from evaluating them on constants). *)

(** A byte is from 0 to 255, or -1. *)
Lemma byte_l_range : forall l i, (-1 <= byte_l l i <= 255)%Z.
Proof.
  induction l as [| c r IH]; intros i; simpl; [lia |].
  destruct (Z.eqb i 0); [| apply IH]. pose proof (nat_ascii_bounded c). lia.
Qed.

(** A slice has only bytes of the window that lie in the string; so at most
    [n] of them. *)
Lemma slice_l_length : forall l i n,
  (Z.of_nat (length (slice_l l i n)) <= Z.max 0 (Z.min (i + n) (Z.of_nat (length l)) - Z.max i 0))%Z.
Proof.
  induction l as [| c r IH]; intros i n; simpl; [lia |].
  specialize (IH (i - 1)%Z n).
  destruct (Z.leb i 0) eqn:E1; destruct (Z.ltb 0 (i + n)) eqn:E2; simpl;
    try apply Z.leb_le in E1; try apply Z.leb_gt in E1; try apply Z.ltb_lt in E2; try apply Z.ltb_ge in E2;
    simpl length in *; lia.
Qed.

Corollary slice_l_le : forall l i n, (Z.of_nat (length (slice_l l i n)) <= Z.max 0 n)%Z.
Proof. intros l i n. pose proof (slice_l_length l i n). lia. Qed.

(** A position [find_l] gives is at or after [from], and [sub] occurs there. *)
Lemma find_l_sound : forall l sub from k,
  find_l l sub from k = (-1)%Z \/
  ((from <= find_l l sub from k)%Z /\ (k <= find_l l sub from k)%Z /\
   pre_l sub (skipn (Z.to_nat (find_l l sub from k - k)) l) = true).
Proof.
  induction l as [| c r IH]; intros sub from k; simpl.
  - destruct (Z.leb from k && pre_l sub [])%bool eqn:E; [| auto].
    apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1.
    right. rewrite Z.sub_diag. simpl. split; [lia | split; [lia | exact E2]].
  - destruct (Z.leb from k && pre_l sub (c :: r))%bool eqn:E.
    + apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1.
      right. rewrite Z.sub_diag. simpl. split; [lia | split; [lia | exact E2]].
    + destruct (IH sub from (k + 1)%Z) as [H | [H1 [H2 H3]]]; [left; exact H | right].
      split; [lia | split; [lia |]].
      replace (Z.to_nat (find_l r sub from (k + 1) - k)) with (S (Z.to_nat (find_l r sub from (k + 1) - (k + 1)))) by lia.
      exact H3.
Qed.

(** Joining the pieces with the separator gives back the string. *)
Fixpoint join_l (sep : list ascii) (ps : list (list ascii)) : list ascii :=
  match ps with
  | [] => []
  | p :: r => match r with [] => p | _ :: _ => p ++ sep ++ join_l sep r end
  end.

Lemma pre_l_app : forall p l, pre_l p l = true -> l = p ++ skipn (length p) l.
Proof.
  induction p as [| a p IH]; intros l H; [reflexivity |].
  destruct l as [| b l]; simpl in H; [discriminate |].
  apply andb_true_iff in H as [H1 H2]. apply Ascii.eqb_eq in H1. subst b.
  simpl. f_equal. apply IH. exact H2.
Qed.

Lemma split_go_cons : forall sep l skip cur, exists p r, split_go sep l skip cur = p :: r.
Proof.
  intros sep l. induction l as [| c l IH]; intros skip cur; simpl; [eauto |].
  destruct skip; [destruct (pre_l sep (c :: l)) |]; eauto.
Qed.

Lemma split_go_join : forall sep, sep <> [] -> forall l skip cur,
  join_l sep (split_go sep l skip cur) = rev cur ++ skipn skip l.
Proof.
  intros sep Hs l. induction l as [| c l IH]; intros skip cur.
  - simpl. rewrite skipn_nil, app_nil_r. reflexivity.
  - simpl. destruct skip as [| k]; [| apply IH].
    destruct (pre_l sep (c :: l)) eqn:P.
    + destruct (split_go_cons sep l (pred (length sep)) []) as [p [r Q]].
      cbn [join_l]. rewrite Q. rewrite <- Q, IH. simpl. f_equal.
      pose proof (pre_l_app sep (c :: l) P) as E. rewrite E.
      destruct sep as [| a sep']; [congruence |]. reflexivity.
    + rewrite IH. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Theorem split_l_join : forall sep l, join_l sep (split_l sep l) = l.
Proof.
  intros [| a sep] l; [reflexivity |].
  unfold split_l. rewrite split_go_join by discriminate. reflexivity.
Qed.

(** [repeat_l k l] has [k] times the bytes of [l]. *)
Lemma repeat_l_length : forall k l, length (repeat_l k l) = k * length l.
Proof. induction k as [| k IH]; intros l; simpl; [reflexivity |]. rewrite length_app, IH. reflexivity. Qed.

Lemma strs_val_ok : forall l, check_value (strs_val l) (TList TStr) = true.
Proof. induction l as [| s r IH]; simpl; [reflexivity | exact IH]. Qed.

Lemma rev_val_ok : forall v acc t, check_value v (TList t) = true -> check_value acc (TList t) = true ->
  exists r, rev_val v acc = Some r /\ check_value r (TList t) = true.
Proof.
  induction v; intros acc t Hv Ha; simpl in Hv; try discriminate.
  - exists acc. split; [reflexivity | exact Ha].
  - apply andb_true_iff in Hv as [Hh Ht]. simpl. apply IHv2; [exact Ht |].
    simpl. rewrite Hh, Ha. reflexivity.
Qed.

Inductive binop : Type :=
| OAdd | OSub | OMul | ODiv | OMod   (* int -> int -> int; x / 0 = 0 as in Z *)
| OLt | OLe                          (* int -> int -> bool *)
| OEq                                (* t -> t -> bool, structural equality *)
| OAnd | OOr                         (* bool -> bool -> bool *)
| OConcat                            (* str -> str -> str *)
| OPrefix                            (* str -> str -> bool: is a a prefix of b *)
| OHmac                              (* str -> str -> str: HMAC-SHA256 with key a of message b, hex *)
| OPwHash                            (* str -> str -> str: PBKDF2-HMAC-SHA256 of password a with salt b, hex *)
| OSlice                             (* str -> (int * int) -> str: s, (i, n): the bytes i .. i+n-1 that s has *)
| OByte                              (* str -> int -> int: the byte at a position, 0..255, or -1 *)
| OFind                              (* str -> (str * int) -> int: s, (sub, from): first position >= from of sub, or -1 *)
| OSplit                             (* str -> str -> list str: the pieces between occurrences of a separator *)
| ORepeat                            (* str -> int -> str: s, n times *)
| OSliceChars.                       (* str -> (int * int) -> str: OSlice counted in characters *)

(** Constants, [inl]/[inr] and [nil] carry the type annotations needed for
    algorithmic type checking. *)
Inductive expr : Type :=
| EVar (x : string)
| EConst (v : value) (t : ty)
| EUn (o : unop) (a : expr)
| EBin (o : binop) (a b : expr)
| EPair (a b : expr)
| EFst (a : expr)
| ESnd (a : expr)
| EInl (tr : ty) (a : expr)
| EInr (tl : ty) (a : expr)
| ECase (a : expr) (x : string) (l : expr) (y : string) (r : expr)
| EIf (c a b : expr)
| ELet (x : string) (a b : expr)
| ENil (t : ty)
| ECons (h tl : expr)
(** [EFold l i x acc b]: right fold over [l] starting from [i]; [b] sees the
    element as [x] and the accumulator as [acc]. *)
| EFold (l i : expr) (x acc : string) (b : expr).

Definition ctx := list (string * ty).
Definition env := list (string * value).

(** ** Typing *)

Definition unop_ty (o : unop) (t : ty) : option ty :=
  match o, t with
  | ONot, TBool => Some TBool
  | ONeg, TInt => Some TInt
  | OStrLen, TStr => Some TInt
  | OCharLen, TStr => Some TInt
  | OShow, TInt => Some TStr
  | OEscape, TStr => Some TStr
  | OJoin, TList TStr => Some TStr
  | OParseInt, TStr => Some TInt
  | OChars, TStr => Some (TList TStr)
  | OLower, TStr => Some TStr
  | OUpper, TStr => Some TStr
  | OSha256, TStr => Some TStr
  | OFromByte, TInt => Some TStr
  | ORev, TList t => Some (TList t)
  | _, _ => None
  end.

Definition binop_ty (o : binop) (a b : ty) : option ty :=
  match o with
  | OAdd | OSub | OMul | ODiv | OMod =>
      match a, b with TInt, TInt => Some TInt | _, _ => None end
  | OLt | OLe =>
      match a, b with TInt, TInt => Some TBool | _, _ => None end
  | OEq => if ty_eqb a b then Some TBool else None
  | OAnd | OOr =>
      match a, b with TBool, TBool => Some TBool | _, _ => None end
  | OConcat =>
      match a, b with TStr, TStr => Some TStr | _, _ => None end
  | OPrefix =>
      match a, b with TStr, TStr => Some TBool | _, _ => None end
  | OHmac | OPwHash =>
      match a, b with TStr, TStr => Some TStr | _, _ => None end
  | OSlice =>
      match a, b with TStr, TProd TInt TInt => Some TStr | _, _ => None end
  | OByte =>
      match a, b with TStr, TInt => Some TInt | _, _ => None end
  | OFind =>
      match a, b with TStr, TProd TStr TInt => Some TInt | _, _ => None end
  | OSplit =>
      match a, b with TStr, TStr => Some (TList TStr) | _, _ => None end
  | ORepeat =>
      match a, b with TStr, TInt => Some TStr | _, _ => None end
  | OSliceChars =>
      match a, b with TStr, TProd TInt TInt => Some TStr | _, _ => None end
  end.

Fixpoint typeof (G : ctx) (e : expr) : option ty :=
  match e with
  | EVar x => lookup G x
  | EConst v t => if check_value v t then Some t else None
  | EUn o a =>
      match typeof G a with Some ta => unop_ty o ta | None => None end
  | EBin o a b =>
      match typeof G a, typeof G b with
      | Some ta, Some tb => binop_ty o ta tb
      | _, _ => None
      end
  | EPair a b =>
      match typeof G a, typeof G b with
      | Some ta, Some tb => Some (TProd ta tb)
      | _, _ => None
      end
  | EFst a => match typeof G a with Some (TProd ta _) => Some ta | _ => None end
  | ESnd a => match typeof G a with Some (TProd _ tb) => Some tb | _ => None end
  | EInl tr a => match typeof G a with Some ta => Some (TSum ta tr) | None => None end
  | EInr tl a => match typeof G a with Some ta => Some (TSum tl ta) | None => None end
  | ECase a x l y r =>
      match typeof G a with
      | Some (TSum ta tb) =>
          match typeof ((x, ta) :: G) l, typeof ((y, tb) :: G) r with
          | Some t1, Some t2 => if ty_eqb t1 t2 then Some t1 else None
          | _, _ => None
          end
      | _ => None
      end
  | EIf c a b =>
      match typeof G c, typeof G a, typeof G b with
      | Some TBool, Some t1, Some t2 => if ty_eqb t1 t2 then Some t1 else None
      | _, _, _ => None
      end
  | ELet x a b =>
      match typeof G a with Some ta => typeof ((x, ta) :: G) b | None => None end
  | ENil t => Some (TList t)
  | ECons h tl =>
      match typeof G h, typeof G tl with
      | Some th, Some (TList te) => if ty_eqb th te then Some (TList te) else None
      | _, _ => None
      end
  | EFold l i x acc b =>
      match typeof G l, typeof G i with
      | Some (TList te), Some ta =>
          match typeof ((x, te) :: (acc, ta) :: G) b with
          | Some tb => if ty_eqb tb ta then Some ta else None
          | None => None
          end
      | _, _ => None
      end
  end.

(** ** Evaluation *)

(** The strings of a list value. *)
Fixpoint strs_of (v : value) : option (list string) :=
  match v with
  | VNil => Some []
  | VCons (VStr s) t => match strs_of t with Some l => Some (s :: l) | None => None end
  | _ => None
  end.

Definition eval_unop (o : unop) (v : value) : option value :=
  match o, v with
  | ONot, VBool b => Some (VBool (negb b))
  | ONeg, VInt z => Some (VInt (- z))
  | OStrLen, VStr s => Some (VInt (Z.of_nat (String.length s)))
  | OCharLen, VStr s => Some (VInt (Z.of_nat (char_count s)))
  | OShow, VInt z => Some (VStr (show_int z))
  | OEscape, VStr s => Some (VStr (escape s))
  | OParseInt, VStr s => Some (VInt (parse_int s))
  | OChars, VStr s => Some (chars_val (list_ascii_of_string s))
  | OLower, VStr s => Some (VStr (lower s))
  | OUpper, VStr s => Some (VStr (upper s))
  | OSha256, VStr s => Some (VStr (sha256_hex s))
  | OJoin, v => match strs_of v with Some l => Some (VStr (String.concat "" l)) | None => None end
  | OFromByte, VInt z => Some (VStr (str_of_byte z))
  | ORev, v => rev_val v VNil
  | _, _ => None
  end.

Definition eval_binop (o : binop) (a b : value) : option value :=
  match o, a, b with
  | OAdd, VInt x, VInt y => Some (VInt (x + y))
  | OSub, VInt x, VInt y => Some (VInt (x - y))
  | OMul, VInt x, VInt y => Some (VInt (x * y))
  | ODiv, VInt x, VInt y => Some (VInt (x / y))
  | OMod, VInt x, VInt y => Some (VInt (x mod y))
  | OLt, VInt x, VInt y => Some (VBool (x <? y)%Z)
  | OLe, VInt x, VInt y => Some (VBool (x <=? y)%Z)
  | OEq, x, y => Some (VBool (value_eqb x y))
  | OAnd, VBool x, VBool y => Some (VBool (x && y))
  | OOr, VBool x, VBool y => Some (VBool (x || y))
  | OConcat, VStr x, VStr y => Some (VStr (String.append x y))
  | OPrefix, VStr x, VStr y => Some (VBool (String.prefix x y))
  | OHmac, VStr k, VStr m => Some (VStr (hmac_hex k m))
  | OPwHash, VStr p, VStr s => Some (VStr (password_hash_hex p s))
  | OSlice, VStr s, VPair (VInt i) (VInt n) => Some (VStr (str_slice s i n))
  | OByte, VStr s, VInt i => Some (VInt (str_byte s i))
  | OFind, VStr s, VPair (VStr sub) (VInt from) => Some (VInt (str_find s sub from))
  | OSplit, VStr s, VStr sep => Some (strs_val (str_splits s sep))
  | ORepeat, VStr s, VInt n => Some (VStr (str_repeat s n))
  | OSliceChars, VStr s, VPair (VInt i) (VInt n) => Some (VStr (str_slice_chars s i n))
  | _, _, _ => None
  end.

(** ** Evaluation within a budget

    [eval_b E e b] evaluates [e] as [eval] does, but pays for every step from
    the budget [b] before taking it, and gives up ([ROver]) as soon as a step
    costs more than is left. A step's cost is known before it runs, from the
    sizes of its operands, and bounds both its work and what it allocates: one
    unit for every expression node and fold iteration, plus, for arithmetic and
    string operations, a cost from the operands' machine words or bytes.
    [Cost.v] shows that it computes exactly what [eval] does whenever it does
    not give up, that every evaluation has one fixed cost, and that any budget
    at least that cost suffices. *)

Inductive res (A : Type) : Type :=
| ROk (a : A) (b : nat)   (* the result, and the budget left *)
| RStuck (b : nat)         (* [eval] gives [None]; the budget left *)
| ROver.                  (* the budget ran out *)
Arguments ROk {A} a b.
Arguments RStuck {A}.
Arguments ROver {A}.

(** Pays [c] from [b] and continues with what is left. *)
Definition spend {A} (c b : nat) (k : nat -> res A) : res A :=
  if Nat.leb c b then k (b - c) else ROver.

Definition rbind {A B} (r : res A) (k : A -> nat -> res B) : res B :=
  match r with
  | ROk a b => k a b
  | RStuck b => RStuck b
  | ROver => ROver
  end.

(** The machine words of an integer: [zwords_def] is the definition, and
    [zwords] computes it ([Bound.zwords_eq]) without [Z.log2], which would
    take time quadratic in the integer's length: an integer below [2^62] has
    one word, and a larger one is measured by shifting it, doubling the
    number of words tried and then bisecting. *)
Definition zwords_def (z : Z) : nat := S (Z.to_nat (Z.log2 (Z.abs z) + 1) / 64).

(* Constants, built once by the extracted code. *)
Definition z62 : Z := 4611686018427387904.
Definition n64 : N := 64%N.
Definition fuel64 : nat := 8 * 8.

(** Is [x] below [2^(64 k - 1)]? *)
Definition below (x k : N) : bool := N.eqb (N.shiftr x (N.sub (N.mul n64 k) 1)) 0.

(** The first of [k], [2 k], [4 k], ... that [x] is below. *)
Fixpoint wup (fuel : nat) (x k : N) : option N :=
  match fuel with
  | O => None
  | S f => if below x k then Some k else wup f x (N.mul 2 k)
  end.

(** The least [k] in [(lo, hi]] that [x] is below, when it is below [hi]
    and not below [lo]. *)
Fixpoint wbin (fuel : nat) (x lo hi : N) : option N :=
  match fuel with
  | O => None
  | S f =>
      if N.eqb (N.add lo 1) hi then Some hi
      else
        let mid := N.div (N.add lo hi) 2 in
        if below x mid then wbin f x lo mid else wbin f x mid hi
  end.

Definition zwords (z : Z) : nat :=
  if Z.ltb (Z.abs z) z62 then 1
  else
    let x := Z.to_N (Z.abs z) in
    match wup fuel64 x 1 with
    | Some hi => match wbin fuel64 x (N.div hi 2) hi with Some k => N.to_nat k | None => zwords_def z end
    | None => zwords_def z
    end.

(** Decimal printing of an integer of [w] words: about 19 digits per word, each
    found by a pass over the bits. *)
Definition k_show1 : nat := 10 * 10.
Definition k_show : nat := 10 * 10 * 13.

Definition show_cost (w : nat) : nat := if Nat.leb w 1 then k_show1 else k_show * w * w.

(** Parsing [n] digits: one multiply-add per digit, over the words read so far. *)
Definition k16 : nat := 4 * 4.
Definition parse_cost (n : nat) : nat := 3 * n + n * (n / k16 + 1).

(** Structural equality, paying one unit per node and the size of each integer
    or string compared. *)
Fixpoint veq_b (x y : value) (b : nat) {struct x} : res bool :=
  spend 1 b (fun b =>
  match x, y with
  | VUnit, VUnit => ROk true b
  | VBool p, VBool q => ROk (Bool.eqb p q) b
  | VInt p, VInt q => spend (zwords p) b (fun b => ROk (Z.eqb p q) b)
  | VStr s, VStr t => spend (String.length s) b (fun b => ROk (String.eqb s t) b)
  | VPair a1 a2, VPair c1 c2 =>
      rbind (veq_b a1 c1 b) (fun r b => if r then veq_b a2 c2 b else ROk false b)
  | VCons a1 a2, VCons c1 c2 =>
      rbind (veq_b a1 c1 b) (fun r b => if r then veq_b a2 c2 b else ROk false b)
  | VInl a, VInl c => veq_b a c b
  | VInr a, VInr c => veq_b a c b
  | VNil, VNil => ROk true b
  | _, _ => ROk false b
  end).

(** [strs_of], paying for each string as it goes (for [join]). *)
Fixpoint strs_of_b (v : value) (b : nat) : res (list string) :=
  spend 1 b (fun b =>
  match v with
  | VNil => ROk [] b
  | VCons (VStr s) t =>
      spend (String.length s) b (fun b => rbind (strs_of_b t b) (fun l b => ROk (s :: l) b))
  | _ => RStuck b
  end).

(** The byte-string operations and [rev]: what [eval] gives, paying the
    sizes of the operands and the result (each is at most linear in them,
    [ORepeat] in its result). *)
Fixpoint vbytes (v : value) : nat :=
  match v with
  | VUnit | VBool _ | VNil => 1
  | VInt z => S (zwords z)
  | VStr s => S (String.length s)
  | VPair a b | VCons a b => S (vbytes a + vbytes b)
  | VInl a | VInr a => S (vbytes a)
  end.
Definition opu (o : unop) (v : value) (b : nat) : res value :=
  match eval_unop o v with Some r => spend (vbytes v + vbytes r) b (fun b => ROk r b) | None => RStuck b end.
Definition opb (o : binop) (x y : value) (b : nat) : res value :=
  match eval_binop o x y with Some r => spend (vbytes x + vbytes y + vbytes r) b (fun b => ROk r b) | None => RStuck b end.

Definition unop_b (o : unop) (v : value) (b : nat) : res value :=
  match o, v with
  | ONot, VBool x => ROk (VBool (negb x)) b
  | ONeg, VInt z => spend (zwords z) b (fun b => ROk (VInt (- z)) b)
  | OStrLen, VStr s => ROk (VInt (Z.of_nat (String.length s))) b
  | OCharLen, VStr s => spend (String.length s) b (fun b => ROk (VInt (Z.of_nat (char_count s))) b)
  | OShow, VInt z => spend (show_cost (zwords z)) b (fun b => ROk (VStr (show_int z)) b)
  | OEscape, VStr s => spend (2 * String.length s) b (fun b => ROk (VStr (escape s)) b)
  | OParseInt, VStr s => spend (parse_cost (String.length s)) b (fun b => ROk (VInt (parse_int s)) b)
  | OChars, VStr s =>
      spend (10 * String.length s) b (fun b => ROk (chars_val (list_ascii_of_string s)) b)
  | OLower, VStr s => spend (2 * String.length s) b (fun b => ROk (VStr (lower s)) b)
  | OUpper, VStr s => spend (2 * String.length s) b (fun b => ROk (VStr (upper s)) b)
  | OJoin, v => rbind (strs_of_b v b) (fun l b => ROk (VStr (String.concat "" l)) b)
  | OSha256, _ => opu OSha256 v b
  | OFromByte, _ => opu OFromByte v b
  | ORev, _ => opu ORev v b
  | _, _ => RStuck b
  end.

Definition binop_b (o : binop) (x y : value) (b : nat) : res value :=
  match o, x, y with
  | OAdd, VInt p, VInt q => spend (zwords p + zwords q) b (fun b => ROk (VInt (p + q)) b)
  | OSub, VInt p, VInt q => spend (zwords p + zwords q) b (fun b => ROk (VInt (p - q)) b)
  | OMul, VInt p, VInt q =>
      spend (zwords p * zwords q + zwords p + zwords q) b (fun b => ROk (VInt (p * q)) b)
  | ODiv, VInt p, VInt q =>
      spend (zwords p * zwords q + zwords p + zwords q) b (fun b => ROk (VInt (p / q)) b)
  | OMod, VInt p, VInt q =>
      spend (zwords p * zwords q + zwords p + zwords q) b (fun b => ROk (VInt (p mod q)) b)
  | OLt, VInt p, VInt q => spend (zwords p + zwords q) b (fun b => ROk (VBool (p <? q)%Z) b)
  | OLe, VInt p, VInt q => spend (zwords p + zwords q) b (fun b => ROk (VBool (p <=? q)%Z) b)
  | OEq, x, y => rbind (veq_b x y b) (fun r b => ROk (VBool r) b)
  | OAnd, VBool p, VBool q => ROk (VBool (p && q)) b
  | OOr, VBool p, VBool q => ROk (VBool (p || q)) b
  | OConcat, VStr s, VStr t =>
      spend (String.length s + String.length t) b (fun b => ROk (VStr (String.append s t)) b)
  | OPrefix, VStr s, VStr t => spend (String.length s) b (fun b => ROk (VBool (String.prefix s t)) b)
  | OHmac, _, _ => opb OHmac x y b
  | OPwHash, _, _ => opb OPwHash x y b
  | OSlice, _, _ => opb OSlice x y b
  | OByte, _, _ => opb OByte x y b
  | OFind, _, _ => opb OFind x y b
  | OSplit, _, _ => opb OSplit x y b
  | ORepeat, _, _ => opb ORepeat x y b
  | OSliceChars, _, _ => opb OSliceChars x y b
  | _, _, _ => RStuck b
  end.

(** A right fold, paying one unit per element; [ev h acc] is the body. *)
Fixpoint fold_b (ev : value -> value -> nat -> res value) (vi v : value) (b : nat) : res value :=
  spend 1 b (fun b =>
  match v with
  | VNil => ROk vi b
  | VCons h t => rbind (fold_b ev vi t b) (ev h)
  | _ => RStuck b
  end).

Fixpoint eval_b (E : env) (e : expr) (b : nat) {struct e} : res value :=
  spend 1 b (fun b =>
  match e with
  | EVar x => match lookup E x with Some v => ROk v b | None => RStuck b end
  | EConst v _ => ROk v b
  | EUn o a => rbind (eval_b E a b) (unop_b o)
  | EBin o a c => rbind (eval_b E a b) (fun va b => rbind (eval_b E c b) (binop_b o va))
  | EPair a c => rbind (eval_b E a b) (fun va b => rbind (eval_b E c b) (fun vc b => ROk (VPair va vc) b))
  | EFst a => rbind (eval_b E a b) (fun v b => match v with VPair va _ => ROk va b | _ => RStuck b end)
  | ESnd a => rbind (eval_b E a b) (fun v b => match v with VPair _ vc => ROk vc b | _ => RStuck b end)
  | EInl _ a => rbind (eval_b E a b) (fun v b => ROk (VInl v) b)
  | EInr _ a => rbind (eval_b E a b) (fun v b => ROk (VInr v) b)
  | ECase a x l y r =>
      rbind (eval_b E a b) (fun v b =>
        match v with
        | VInl w => eval_b ((x, w) :: E) l b
        | VInr w => eval_b ((y, w) :: E) r b
        | _ => RStuck b
        end)
  | EIf c a d =>
      rbind (eval_b E c b) (fun v b =>
        match v with
        | VBool true => eval_b E a b
        | VBool false => eval_b E d b
        | _ => RStuck b
        end)
  | ELet x a c => rbind (eval_b E a b) (fun v b => eval_b ((x, v) :: E) c b)
  | ENil _ => ROk VNil b
  | ECons h tl => rbind (eval_b E h b) (fun vh b => rbind (eval_b E tl b) (fun vt b => ROk (VCons vh vt) b))
  | EFold l i x acc body =>
      rbind (eval_b E l b) (fun vl b =>
      rbind (eval_b E i b) (fun vi b =>
        fold_b (fun h va => eval_b ((x, h) :: (acc, va) :: E) body) vi vl b))
  end).

Fixpoint eval (E : env) (e : expr) : option value :=
  match e with
  | EVar x => lookup E x
  | EConst v _ => Some v
  | EUn o a => match eval E a with Some va => eval_unop o va | None => None end
  | EBin o a b =>
      match eval E a, eval E b with
      | Some va, Some vb => eval_binop o va vb
      | _, _ => None
      end
  | EPair a b =>
      match eval E a, eval E b with
      | Some va, Some vb => Some (VPair va vb)
      | _, _ => None
      end
  | EFst a => match eval E a with Some (VPair va _) => Some va | _ => None end
  | ESnd a => match eval E a with Some (VPair _ vb) => Some vb | _ => None end
  | EInl _ a => match eval E a with Some va => Some (VInl va) | None => None end
  | EInr _ a => match eval E a with Some va => Some (VInr va) | None => None end
  | ECase a x l y r =>
      match eval E a with
      | Some (VInl v) => eval ((x, v) :: E) l
      | Some (VInr v) => eval ((y, v) :: E) r
      | _ => None
      end
  | EIf c a b =>
      match eval E c with
      | Some (VBool true) => eval E a
      | Some (VBool false) => eval E b
      | _ => None
      end
  | ELet x a b => match eval E a with Some va => eval ((x, va) :: E) b | None => None end
  | ENil _ => Some VNil
  | ECons h tl =>
      match eval E h, eval E tl with
      | Some vh, Some vt => Some (VCons vh vt)
      | _, _ => None
      end
  | EFold l i x acc b =>
      match eval E l, eval E i with
      | Some vl, Some vi =>
          (fix go (v : value) : option value :=
             match v with
             | VNil => Some vi
             | VCons h t =>
                 match go t with
                 | Some va => eval ((x, h) :: (acc, va) :: E) b
                 | None => None
                 end
             | _ => None
             end) vl
      | _, _ => None
      end
  end.

(** ** Type soundness: well-typed expressions never get stuck. *)

Definition env_ok (G : ctx) (E : env) : Prop :=
  forall x t, lookup G x = Some t ->
    exists v, lookup E x = Some v /\ check_value v t = true.

Lemma env_ok_cons : forall G E x t v,
  env_ok G E -> check_value v t = true -> env_ok ((x, t) :: G) ((x, v) :: E).
Proof.
  unfold env_ok. simpl. intros G E x t v HE Hv y ty Hy.
  destruct (String.eqb y x); [inversion Hy; subst; eauto | eauto].
Qed.

Lemma strs_of_ok : forall v, check_value v (TList TStr) = true -> exists l, strs_of v = Some l.
Proof.
  induction v; simpl; intros H; try discriminate; eauto.
  apply andb_true_iff in H as [Hh Ht].
  destruct (canon_str v1 Hh) as [s ->].
  destruct (IHv2 Ht) as [l Hl]. simpl. rewrite Hl. eauto.
Qed.

Lemma unop_sound : forall o ta t v,
  unop_ty o ta = Some t -> check_value v ta = true ->
  exists r, eval_unop o v = Some r /\ check_value r t = true.
Proof.
  intros o ta t v Ht Hv.
  destruct o; simpl in Ht.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_bool v Hv) as [b ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_int v Hv) as [z ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_str v Hv) as [s ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_int v Hv) as [z ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_str v Hv) as [s ->]. eexists; split; reflexivity.
  - destruct ta as [| | | | | | ta]; try discriminate.
    destruct ta; try discriminate. inversion Ht; subst.
    destruct (strs_of_ok v Hv) as [l Hl]. simpl. rewrite Hl. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_str v Hv) as [s ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_str v Hv) as [s ->]. eexists; split; [reflexivity |].
    induction (list_ascii_of_string s) as [|c l IH]; [reflexivity |]. simpl. exact IH.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_str v Hv) as [s ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_str v Hv) as [s ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_str v Hv) as [s ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_str v Hv) as [s ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    destruct (canon_int v Hv) as [z ->]. eexists; split; reflexivity.
  - destruct ta; try discriminate. inversion Ht; subst.
    simpl. apply rev_val_ok; [exact Hv | reflexivity].
Qed.

Lemma binop_sound : forall o ta tb t a b,
  binop_ty o ta tb = Some t -> check_value a ta = true -> check_value b tb = true ->
  exists r, eval_binop o a b = Some r /\ check_value r t = true.
Proof.
  intros o ta tb t a b Ht Ha Hb.
  destruct o; simpl in Ht;
    try (destruct (ty_eqb ta tb); inversion Ht; subst;
         eexists; split; reflexivity);
    repeat match goal with
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x; simpl in H; try discriminate H
    end;
    inversion Ht; subst; clear Ht;
    repeat match goal with
    | H : check_value ?v TInt = true |- _ => destruct (canon_int v H) as [? ->]; clear H
    | H : check_value ?v TBool = true |- _ => destruct (canon_bool v H) as [? ->]; clear H
    | H : check_value ?v TStr = true |- _ => destruct (canon_str v H) as [? ->]; clear H
    | H : check_value ?v (TProd _ _) = true |- _ =>
        let x := fresh in let y := fresh in
        destruct (canon_prod _ _ _ H) as [x [y [-> [? ?]]]]; clear H
    end;
    eexists; (split; [reflexivity | first [reflexivity | apply strs_val_ok]]).
Qed.

(** Destructs the [match]es and [if]s in hypotheses of the form [_ = Some _]. *)
Ltac inv_opt :=
  repeat match goal with
  | H : Some _ = Some _ |- _ => inversion H; subst; clear H
  | H : None = Some _ |- _ => discriminate H
  | H : ty_eqb _ _ = true |- _ => apply ty_eqb_eq in H; subst
  | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?
  | H : (if ?c then _ else _) = Some _ |- _ => destruct c eqn:?
  end.

Theorem eval_sound : forall e G E t,
  typeof G e = Some t -> env_ok G E ->
  exists v, eval E e = Some v /\ check_value v t = true.
Proof.
  induction e; intros G E T HT HE; simpl in *; inv_opt.
  - (* EVar *) eauto.
  - (* EConst *) eauto.
  - (* EUn *)
    destruct (IHe _ _ _ Heqo0 HE) as [va [-> Hva]].
    eapply unop_sound; eauto.
  - (* EBin *)
    destruct (IHe1 _ _ _ Heqo0 HE) as [va [-> Hva]].
    destruct (IHe2 _ _ _ Heqo1 HE) as [vb [-> Hvb]].
    eapply binop_sound; eauto.
  - (* EPair *)
    destruct (IHe1 _ _ _ Heqo HE) as [va [-> Hva]].
    destruct (IHe2 _ _ _ Heqo0 HE) as [vb [-> Hvb]].
    eexists; split; [reflexivity | simpl; rewrite Hva, Hvb; reflexivity].
  - (* EFst *)
    destruct (IHe _ _ _ Heqo HE) as [va [-> Hva]].
    destruct (canon_prod _ _ _ Hva) as [x [y [-> [Hx Hy]]]]. eauto.
  - (* ESnd *)
    destruct (IHe _ _ _ Heqo HE) as [va [-> Hva]].
    destruct (canon_prod _ _ _ Hva) as [x [y [-> [Hx Hy]]]]. eauto.
  - (* EInl *)
    destruct (IHe _ _ _ Heqo HE) as [va [-> Hva]]. eauto.
  - (* EInr *)
    destruct (IHe _ _ _ Heqo HE) as [va [-> Hva]]. eauto.
  - (* ECase *)
    destruct (IHe1 _ _ _ Heqo HE) as [va [-> Hva]].
    destruct (canon_sum _ _ _ Hva) as [[v' [-> Hv']] | [v' [-> Hv']]].
    + eapply IHe2; eauto using env_ok_cons.
    + eapply IHe3; eauto using env_ok_cons.
  - (* EIf *)
    destruct (IHe1 _ _ _ Heqo HE) as [vc [-> Hvc]].
    destruct (canon_bool _ Hvc) as [[|] ->]; eauto.
  - (* ELet *)
    destruct (IHe1 _ _ _ Heqo HE) as [va [-> Hva]].
    eapply IHe2; eauto using env_ok_cons.
  - (* ENil *) eauto.
  - (* ECons *)
    destruct (IHe1 _ _ _ Heqo HE) as [vh [-> Hvh]].
    destruct (IHe2 _ _ _ Heqo0 HE) as [vt [-> Hvt]].
    eexists; split; [reflexivity | simpl; rewrite Hvh, Hvt; reflexivity].
  - (* EFold *)
    destruct (IHe1 _ _ _ Heqo HE) as [vl [-> Hvl]].
    destruct (IHe2 _ _ _ Heqo0 HE) as [vi [-> Hvi]].
    revert Hvl. induction vl; intros Hvl; simpl in Hvl; try discriminate.
    + eauto.
    + apply andb_true_iff in Hvl as [Hh Ht].
      destruct (IHvl2 Ht) as [va [Hgo Hva]].
      rewrite Hgo.
      eapply IHe3; eauto using env_ok_cons.
Qed.
