(** * A typed message protocol, with a proof that it round-trips.

    A program declares the messages a client may send and the ones it sends
    back, each with typed fields:

      from client set(x: int, y: int, z: int, kind: int).
      to client placed(x: int, y: int, z: int, kind: int).

    On the wire a message is its name, then each field after one space: an
    integer in canonical decimal ([-12], never [+12], [012] or [-0]), a
    boolean as [t] or [f], a string as its length in bytes, a colon, and the
    bytes ([5:alice]). Strings can contain anything, spaces included.

    Main results:
    - [decode_encode]: decoding an encoded message gives the same message
      back, for every well-typed message.
    - [encode_decode]: anything [decode] accepts is exactly the encoding of
      what it returns. So every message has exactly one spelling, and
      malformed text ([set 1 2 x 4], [set 01 2 3 4], a missing or extra
      field) is not a message at all.
    - [decode_typed]: decoded fields have the declared types. *)

From Stdlib Require Import ZArith String Ascii List Bool Lia Arith.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr.
Import ListNotations.

Definition L : string -> list ascii := list_ascii_of_string.

Lemma L_app : forall a b, L (String.append a b) = L a ++ L b.
Proof. induction a as [|c a IH]; intros b; simpl; [reflexivity | f_equal; apply IH]. Qed.

Lemma L_of : forall l, L (string_of_list_ascii l) = l.
Proof. apply list_ascii_of_string_of_list_ascii. Qed.

Lemma of_L : forall s, string_of_list_ascii (L s) = s.
Proof. apply string_of_list_ascii_of_string. Qed.

Lemma ceq_eq : forall a b, ceq a b = true -> a = b.
Proof.
  unfold ceq. intros a b H. apply byte_dec_bl in H.
  rewrite <- (ascii_of_byte_of_ascii a), <- (ascii_of_byte_of_ascii b), H. reflexivity.
Qed.

Lemma ceq_refl : forall a, ceq a a = true.
Proof.
  unfold ceq. intros a. destruct (Byte.eqb (byte_of_ascii a) (byte_of_ascii a)) eqn:E; auto.
  apply Byte.eqb_false in E. contradiction.
Qed.

Lemma ceq_false : forall a b, ceq a b = false -> a <> b.
Proof. intros a b H ->. rewrite ceq_refl in H. discriminate. Qed.

(** ** Encoding *)

Definition wire_ty (t : ty) : bool :=
  match t with TInt | TStr | TBool => true | _ => false end.

Definition enc_val (v : value) : string :=
  match v with
  | VInt z => show_int z
  | VBool b => if b then "t" else "f"
  | VStr s => String.append (show_int (Z.of_nat (String.length s))) (String.append ":" s)
  | _ => ""
  end.

Definition encode (name : string) (vs : list value) : string :=
  String.append name (String.concat "" (map (fun v => String.append " " (enc_val v)) vs)).

(** ** Decoding (over the characters, in one pass) *)

Definition digit_of_ref (c : ascii) : option nat :=
  let n := nat_of_ascii c in if Nat.leb 48 n && Nat.leb n 57 then Some (n - 48) else None.

(** Runs as a native character test ([runtime/test/platform_agrees.ml]
    checks it on all 256 characters). *)
Definition digit_of (c : ascii) : option nat := digit_of_ref c.

#[local] Arguments digit_of : simpl never.
#[local] Arguments ceq : simpl never.
#[local] Arguments digit_char : simpl never.

(** The longest run of digits at the front. *)
Fixpoint take_digits (l : list ascii) : list nat * list ascii :=
  match l with
  | c :: r =>
      match digit_of c with
      | Some d => let (ds, rest) := take_digits r in (d :: ds, rest)
      | None => ([], l)
      end
  | [] => ([], [])
  end.

Definition big_val_ref (bs : list nat) : Z := fold_left (fun a d => (10 * a + Z.of_nat d)%Z) bs 0%Z.

(** The same, in less than quadratic time for many digits ([Expr.big_value]). *)
Definition big_val (bs : list nat) : Z :=
  match skipn short_digits bs with
  | [] => big_val_ref bs
  | _ => big_value big_fuel z_ten (fold_left (fun acc d => Z.of_nat d :: acc) bs [])
  end.

Lemma big_val_eq : forall bs, big_val bs = big_val_ref bs.
Proof.
  intros bs. unfold big_val. destruct (skipn short_digits bs) as [|d0 r0]; [reflexivity |].
  rewrite big_value_eq. unfold z_ten.
  assert (G : forall l acc, big_value_ref 10 (fold_left (fun acc d => Z.of_nat d :: acc) l acc) =
                            fold_left (fun a d => (10 * a + Z.of_nat d)%Z) l (big_value_ref 10 acc)).
  { induction l as [|d l IH]; intros acc; [reflexivity |]. cbn [fold_left]. rewrite IH. f_equal.
    cbn [big_value_ref]. ring. }
  exact (G bs []).
Qed.

(** "0", or digits that do not start with 0. *)
Definition canon_bs (bs : list nat) : bool :=
  match bs with
  | [] => false
  | [0] => true
  | 0 :: _ => false
  | _ => true
  end.

Definition dec_nat (l : list ascii) : option (Z * list ascii) :=
  let (bs, rest) := take_digits l in if canon_bs bs then Some (big_val bs, rest) else None.

Definition dec_int (l : list ascii) : option (Z * list ascii) :=
  match l with
  | c :: r =>
      if ceq c "-"%char then
        match dec_nat r with
        | Some (z, rest) => if Z.eqb z 0 then None else Some ((- z)%Z, rest)
        | None => None
        end
      else dec_nat l
  | [] => None
  end.

(** A string's length, up to its colon, and what follows it: only when that
    has as many characters. A client writes the length, so it stays an
    integer until it is known to be small: a [nat] is a machine integer in
    the extracted code, and a number of more digits than the characters that
    follow is refused before it is even computed. [dec_len_eq]: this is
    [dec_len_ref]. *)
Definition dec_len (l : list ascii) : option (nat * list ascii) :=
  let (bs, after) := take_digits l in
  match after with
  | c :: rest =>
      if (ceq c ":"%char && canon_bs bs)%bool then
        let m := length rest in
        if Nat.leb (length bs) (S m) then
          let n := big_val bs in
          if Z.leb n (Z.of_nat m) then Some (Z.to_nat n, rest) else None
        else None
      else None
  | [] => None
  end.

Definition dec_len_ref (l : list ascii) : option (nat * list ascii) :=
  match dec_nat l with
  | Some (n, c :: rest) =>
      if ceq c ":"%char then
        if Nat.leb (Z.to_nat n) (length rest) then Some (Z.to_nat n, rest) else None
      else None
  | _ => None
  end.

Definition dec_val (t : ty) (l : list ascii) : option (value * list ascii) :=
  match t with
  | TInt => match dec_int l with Some (z, rest) => Some (VInt z, rest) | None => None end
  | TBool =>
      match l with
      | c :: r =>
          if ceq c "t"%char then Some (VBool true, r)
          else if ceq c "f"%char then Some (VBool false, r)
          else None
      | [] => None
      end
  | TStr =>
      match dec_len l with
      | Some (k, rest) => Some (VStr (string_of_list_ascii (firstn k rest)), skipn k rest)
      | None => None
      end
  | _ => None
  end.

Fixpoint dec_fields (ts : list ty) (l : list ascii) : option (list value) :=
  match ts with
  | [] => match l with [] => Some [] | _ => None end
  | t :: ts' =>
      match l with
      | c :: r =>
          if ceq c " "%char then
            match dec_val t r with
            | Some (v, rest) =>
                match dec_fields ts' rest with Some vs => Some (v :: vs) | None => None end
            | None => None
            end
          else None
      | [] => None
      end
  end.

Fixpoint take_name (l : list ascii) : list ascii * list ascii :=
  match l with
  | c :: r => if ceq c " "%char then ([], l) else let (n, rest) := take_name r in (c :: n, rest)
  | [] => ([], [])
  end.

(** [schemas] gives each message name its field types. *)
Definition decode (schemas : list (string * list ty)) (s : string) : option (string * list value) :=
  let (n, rest) := take_name (L s) in
  let name := string_of_list_ascii n in
  match lookup schemas name with
  | Some ts => match dec_fields ts rest with Some vs => Some (name, vs) | None => None end
  | None => None
  end.

(** ** Integers on the wire *)

Definition int_chars (z : Z) : list ascii :=
  match z with
  | Z0 => ["0"%char]
  | Zpos p => rev (map digit_char (pos_digits p))
  | Zneg p => "-"%char :: rev (map digit_char (pos_digits p))
  end.

Lemma digits_str_chars : forall ds acc,
  L (fold_left (fun acc d => String (digit_char d) acc) ds acc) = rev (map digit_char ds) ++ L acc.
Proof.
  induction ds as [|d ds IH]; intros acc; simpl; [reflexivity |].
  rewrite IH. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma show_int_chars : forall z, L (show_int z) = int_chars z.
Proof.
  intros z. rewrite show_int_eq. unfold show_int_ref, int_chars, digits_str.
  destruct z as [|p|p]; [reflexivity | |]; rewrite ?digits_str_chars; simpl;
    rewrite ?digits_str_chars; simpl; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma digit_of_char : forall d, d < 10 -> digit_of (digit_char d) = Some d.
Proof. intros d Hd. do 10 (destruct d as [|d]; [reflexivity |]). lia. Qed.

Lemma digit_of_some : forall c d, digit_of c = Some d -> d < 10 /\ digit_char d = c.
Proof.
  unfold digit_of, digit_of_ref. intros c d H.
  destruct (Nat.leb 48 (nat_of_ascii c) && Nat.leb (nat_of_ascii c) 57) eqn:E; try discriminate.
  injection H as <-. apply andb_true_iff in E as [E1 E2].
  apply Nat.leb_le in E1. apply Nat.leb_le in E2. split; [lia |].
  pose proof (ascii_nat_embedding c) as Hc.
  remember (nat_of_ascii c) as n eqn:Hn. rewrite <- Hc.
  assert (n = 48 \/ n = 49 \/ n = 50 \/ n = 51 \/ n = 52 \/ n = 53 \/ n = 54 \/ n = 55 \/ n = 56 \/ n = 57)
    as Hcases by lia.
  repeat destruct Hcases as [-> | Hcases]; try reflexivity. rewrite Hcases. reflexivity.
Qed.

(** What may follow a number: the end, or a character that is not a digit. *)
Definition stops (l : list ascii) : Prop :=
  match l with [] => True | c :: _ => digit_of c = None end.

Lemma take_digits_chars : forall ds rest, Forall (fun d => d < 10) ds -> stops rest ->
  take_digits (map digit_char ds ++ rest) = (ds, rest).
Proof.
  induction ds as [|d ds IH]; intros rest Hd Hs; simpl.
  - destruct rest as [|c r]; [reflexivity |]. simpl in Hs. simpl. rewrite Hs. reflexivity.
  - inversion Hd; subst. rewrite digit_of_char by assumption. rewrite IH; auto.
Qed.

Lemma take_digits_spec : forall l ds rest, take_digits l = (ds, rest) ->
  l = map digit_char ds ++ rest /\ Forall (fun d => d < 10) ds /\ stops rest.
Proof.
  induction l as [|c r IH]; intros ds rest H; simpl in H.
  - inversion H; subst. simpl. auto.
  - destruct (digit_of c) as [d|] eqn:Hc.
    + destruct (take_digits r) as [ds' rest'] eqn:Ht. inversion H; subst.
      destruct (IH ds' rest eq_refl) as [-> [Hf Hs]].
      destruct (digit_of_some c d Hc) as [Hd <-]. simpl. auto.
    + inversion H; subst. simpl. split; [reflexivity | split; [constructor | exact Hc]].
Qed.

Lemma big_val_rev : forall ds, big_val (rev ds) = lval (map Z.of_nat ds).
Proof.
  intros ds. rewrite big_val_eq. unfold big_val_ref. induction ds as [|d ds IH]; [reflexivity |].
  cbn [rev map lval]. rewrite fold_left_app. cbn [fold_left]. rewrite IH. lia.
Qed.

(** A canonical digit list ends in a nonzero digit, so reversed it starts
    with one. *)
Lemma canon_last : forall l, canon_d l -> exists r d, l = r ++ [d] /\ (0 < d)%Z.
Proof.
  intros l H. induction H as [d Hd | d r Hd Hr IH].
  - exists [], d. split; [reflexivity | lia].
  - destruct IH as [r' [d' [-> Hd']]]. exists (d :: r'), d'. split; [reflexivity | exact Hd'].
Qed.

Lemma canon_rev_head : forall ds, canon_d (map Z.of_nat ds) ->
  exists d bs, rev ds = d :: bs /\ 0 < d.
Proof.
  intros ds H. destruct (canon_last _ H) as [r [d [Hr Hd]]].
  destruct (rev ds) as [|x xs] eqn:E.
  - apply (f_equal (@rev nat)) in E. rewrite rev_involutive in E. subst ds. simpl in Hr.
    destruct r; discriminate.
  - exists x, xs. split; [reflexivity |].
    assert (Hds : ds = rev xs ++ [x]) by (rewrite <- (rev_involutive ds), E; reflexivity).
    rewrite Hds, map_app in Hr. simpl in Hr. apply app_inj_tail in Hr as [_ Hx]. lia.
Qed.

Lemma canon_digits_bound : forall ds, canon_d (map Z.of_nat ds) -> Forall (fun d => d < 10) ds.
Proof.
  intros ds H. pose proof (canon_d_digits _ H) as Hf.
  rewrite Forall_map in Hf. eapply Forall_impl; [| exact Hf]. simpl. intros d Hd. lia.
Qed.

Lemma dec_nat_pos : forall p rest, stops rest ->
  dec_nat (rev (map digit_char (pos_digits p)) ++ rest) = Some (Zpos p, rest).
Proof.
  intros p rest Hs. unfold dec_nat. destruct (pos_digits_ok p) as [C Lv].
  rewrite <- map_rev, take_digits_chars; [| | exact Hs].
  - destruct (canon_rev_head _ C) as [d [bs [Hr Hd]]]. rewrite Hr.
    destruct d as [|d]; [lia |]. simpl.
    f_equal. f_equal. rewrite <- Hr, big_val_rev. exact Lv.
  - apply Forall_rev. apply canon_digits_bound. exact C.
Qed.

Lemma dec_int_chars : forall z rest, stops rest -> dec_int (int_chars z ++ rest) = Some (z, rest).
Proof.
  intros z rest Hs. destruct z as [|p|p].
  - cbn [int_chars app dec_int].
    replace (ceq "0"%char "-"%char) with false by reflexivity.
    unfold dec_nat. change ("0"%char :: rest) with (map digit_char [0] ++ rest).
    rewrite take_digits_chars; [reflexivity | repeat constructor | exact Hs].
  - destruct (pos_digits_ok p) as [C _]. destruct (canon_rev_head _ C) as [d [bs [Hr Hd]]].
    cbn [int_chars]. rewrite <- map_rev, Hr. destruct d as [|d]; [lia |].
    assert (Hn : ceq (digit_char (S d)) "-"%char = false).
    { destruct (ceq (digit_char (S d)) "-") eqn:E; auto. apply ceq_eq in E.
      assert (Hdb : S d < 10).
      { pose proof (canon_digits_bound _ C) as Hb. apply Forall_rev in Hb. rewrite Hr in Hb.
        inversion Hb; auto. }
      pose proof (digit_of_char _ Hdb) as Hdo. rewrite E in Hdo. discriminate. }
    cbn [map app dec_int]. rewrite Hn.
    change (digit_char (S d) :: map digit_char bs ++ rest) with (map digit_char (S d :: bs) ++ rest).
    rewrite <- Hr, map_rev. apply dec_nat_pos. exact Hs.
  - cbn [int_chars app dec_int]. rewrite ?ceq_refl. rewrite dec_nat_pos by exact Hs. reflexivity.
Qed.

(** Canonical: whatever [dec_nat]/[dec_int] accept is the encoding of the
    number they return. *)
Lemma canon_of_bs : forall bs, bs <> [] -> Forall (fun d => d < 10) bs -> hd 0 bs <> 0 ->
  canon_d (map Z.of_nat (rev bs)).
Proof.
  intros bs Hne Hf Hh. destruct bs as [|b bs]; [contradiction |]. simpl in Hh.
  inversion Hf as [|b' bs' Hb Hbs]; subst. simpl. rewrite map_app. simpl.
  assert (Hgen : forall l, Forall (fun d => d < 10) l ->
            canon_d (map Z.of_nat (rev l) ++ [Z.of_nat b])).
  { intros l. induction l as [|x l IH] using rev_ind; intros Hl.
    - simpl. apply cd_one. lia.
    - rewrite rev_app_distr. simpl. apply Forall_app in Hl as [Hl Hx]. inversion Hx; subst.
      apply cd_cons; [lia | apply IH; auto]. }
  apply Hgen. exact Hbs.
Qed.

Lemma map_injective : forall {A B} (f : A -> B) l1 l2,
  (forall x y, f x = f y -> x = y) -> map f l1 = map f l2 -> l1 = l2.
Proof.
  intros A B f l1. induction l1 as [|x l1 IH]; intros [|y l2] Hf H; simpl in H; try discriminate; auto.
  injection H as Hxy Hl. f_equal; auto.
Qed.

Lemma dec_nat_canon : forall l z rest, dec_nat l = Some (z, rest) ->
  (0 <= z)%Z /\ l = int_chars z ++ rest.
Proof.
  unfold dec_nat. intros l z rest H.
  destruct (take_digits l) as [bs rest'] eqn:Ht.
  destruct (canon_bs bs) eqn:Hc; try discriminate. injection H as <- <-.
  destruct (take_digits_spec l bs rest' Ht) as [-> [Hf Hs]].
  destruct bs as [|b bs]; try discriminate.
  destruct b as [|b].
  - destruct bs; try discriminate. rewrite big_val_eq. unfold big_val_ref. simpl. split; [lia | reflexivity].
  - assert (C : canon_d (map Z.of_nat (rev (S b :: bs)))) by (apply canon_of_bs; auto; discriminate).
    pose proof (lval_pos _ C) as Hpos.
    assert (Hbv : big_val (S b :: bs) = lval (map Z.of_nat (rev (S b :: bs))))
      by (rewrite <- big_val_rev, rev_involutive; reflexivity).
    rewrite Hbv.
    remember (lval (map Z.of_nat (rev (S b :: bs)))) as v eqn:Hv.
    destruct v as [|p|p]; try lia. split; [lia |]. cbn [int_chars].
    destruct (pos_digits_ok p) as [C' L'].
    assert (E : map Z.of_nat (rev (S b :: bs)) = map Z.of_nat (pos_digits p)).
    { apply canon_d_unique; auto. lia. }
    assert (E' : rev (S b :: bs) = pos_digits p).
    { apply (map_injective Z.of_nat); [exact Nat2Z.inj | exact E]. }
    rewrite <- E', map_rev, rev_involutive. reflexivity.
Qed.

Lemma dec_int_canon : forall l z rest, dec_int l = Some (z, rest) -> l = int_chars z ++ rest.
Proof.
  unfold dec_int. intros l z rest H. destruct l as [|c r]; try discriminate.
  destruct (ceq c "-") eqn:E.
  - apply ceq_eq in E. subst c.
    destruct (dec_nat r) as [[z' rest']|] eqn:Hn; try discriminate.
    destruct (Z.eqb z' 0) eqn:Hz; try discriminate. injection H as <- <-.
    destruct (dec_nat_canon r z' rest' Hn) as [Hp ->]. apply Z.eqb_neq in Hz.
    destruct z' as [|p|p]; try lia. reflexivity.
  - apply dec_nat_canon in H as [_ H]. exact H.
Qed.

(** A canonical number has no more digits than its value, zero one more. *)
Lemma canon_len : forall bs, canon_bs bs = true -> Forall (fun d => d < 10) bs ->
  (Z.of_nat (length bs) <= big_val bs + 1)%Z.
Proof.
  intros bs Hc Hf. destruct bs as [|b bs]; [discriminate |]. destruct b as [|b].
  - destruct bs; [| discriminate]. rewrite big_val_eq. cbn. lia.
  - assert (C : canon_d (map Z.of_nat (rev (S b :: bs)))) by (apply canon_of_bs; auto; discriminate).
    assert (G : forall l, canon_d l -> (Z.of_nat (length l) <= lval l)%Z).
    { intros l H. induction H as [d Hd | d r Hd Hr IH]; [cbn; lia |].
      pose proof (lval_pos r Hr). cbn [length lval]. lia. }
    specialize (G _ C). rewrite length_map, length_rev in G.
    rewrite <- big_val_rev, rev_involutive in G. lia.
Qed.

Theorem dec_len_eq : forall l, dec_len l = dec_len_ref l.
Proof.
  intros l. unfold dec_len, dec_len_ref, dec_nat.
  destruct (take_digits l) as [bs rest] eqn:Ht. destruct (take_digits_spec l bs rest Ht) as [_ [Hf _]].
  destruct (canon_bs bs) eqn:Hc.
  - destruct rest as [|c r]; [reflexivity |]. rewrite andb_true_r. destruct (ceq c ":"); [| reflexivity]. cbv zeta.
    pose proof (canon_len bs Hc Hf) as Hl.
    destruct (Nat.leb_spec (length bs) (S (length r))) as [H1 | H1];
      destruct (Nat.leb_spec (Z.to_nat (big_val bs)) (length r)) as [H2 | H2]; try reflexivity;
      try (destruct (Z.leb_spec (big_val bs) (Z.of_nat (length r))) as [H3 | H3]; [| reflexivity]); try reflexivity; try lia.
    destruct (Z.leb_spec (big_val bs) (Z.of_nat (length r))) as [H3 | H3]; [reflexivity | lia].
  - destruct rest as [|c r]; [reflexivity |]. rewrite andb_false_r. reflexivity.
Qed.

(** ** One field *)

Definition fstop (l : list ascii) : Prop :=
  match l with [] => True | c :: _ => c = " "%char end.

Lemma fstop_stops : forall l, fstop l -> stops l.
Proof. intros [|c r] H; simpl in *; [exact I | subst; reflexivity]. Qed.

Lemma L_length : forall s, length (L s) = String.length s.
Proof. induction s as [|c s IH]; simpl; auto. Qed.

Lemma dec_val_enc : forall t v rest, check_value v t = true -> wire_ty t = true -> fstop rest ->
  dec_val t (L (enc_val v) ++ rest) = Some (v, rest).
Proof.
  intros t v rest Hv Hw Hs. destruct t; try discriminate; simpl in Hv.
  - destruct v; try discriminate. destruct b; simpl; reflexivity.
  - destruct (canon_int v Hv) as [z ->]. simpl. rewrite show_int_chars, dec_int_chars.
    + reflexivity.
    + apply fstop_stops, Hs.
  - destruct (canon_str v Hv) as [s ->]. cbn [dec_val]. rewrite dec_len_eq. unfold dec_len_ref. simpl.
    rewrite !L_app, show_int_chars. rewrite <- app_assoc.
    destruct (String.length s) as [|n] eqn:Hl; simpl.
    + destruct s; try discriminate. simpl. reflexivity.
    + rewrite dec_nat_pos by (simpl; reflexivity). simpl.
      rewrite SuccNat2Pos.id_succ.
      rewrite length_app, L_length, Hl.
      replace (Nat.leb (S n) (S n + length rest)) with true by (symmetry; apply Nat.leb_le; lia).
      rewrite <- Hl, <- L_length, firstn_app, Nat.sub_diag, firstn_all, skipn_app, Nat.sub_diag,
        skipn_all. simpl. rewrite app_nil_r, of_L. reflexivity.
Qed.

Lemma dec_val_canon : forall t l v rest, dec_val t l = Some (v, rest) ->
  l = L (enc_val v) ++ rest.
Proof.
  intros t l v rest H. destruct t; try discriminate; simpl in H.
  - destruct l as [|c r]; try discriminate.
    destruct (ceq c "t") eqn:Et; [| destruct (ceq c "f") eqn:Ef; try discriminate].
    + apply ceq_eq in Et. subst. injection H as <- <-. reflexivity.
    + apply ceq_eq in Ef. subst. injection H as <- <-. reflexivity.
  - destruct (dec_int l) as [[z r]|] eqn:E; try discriminate. injection H as <- <-.
    simpl. rewrite show_int_chars. apply dec_int_canon. exact E.
  - rewrite dec_len_eq in H. unfold dec_len_ref in H. destruct (dec_nat l) as [[n [|c r]]|] eqn:E; try discriminate.
    destruct (ceq c ":") eqn:Ec; try discriminate. apply ceq_eq in Ec. subst c.
    destruct (Nat.leb (Z.to_nat n) (length r)) eqn:Hle; try discriminate.
    injection H as <- <-. apply Nat.leb_le in Hle.
    destruct (dec_nat_canon _ _ _ E) as [Hn ->]. simpl.
    assert (Hlen : String.length (string_of_list_ascii (firstn (Z.to_nat n) r)) = Z.to_nat n).
    { rewrite <- L_length, L_of. apply firstn_length_le. exact Hle. }
    assert (Hc : L (String ":" (string_of_list_ascii (firstn (Z.to_nat n) r)))
                 = ":"%char :: firstn (Z.to_nat n) r).
    { unfold L. simpl. rewrite list_ascii_of_string_of_list_ascii. reflexivity. }
    rewrite !L_app, show_int_chars, Hlen, Z2Nat.id by exact Hn. rewrite Hc.
    rewrite <- app_assoc. simpl. f_equal. f_equal. symmetry. apply firstn_skipn.
Qed.

Lemma dec_val_typed : forall t l v rest, dec_val t l = Some (v, rest) -> check_value v t = true.
Proof.
  intros t l v rest H. destruct t; try discriminate; simpl in H.
  - destruct l as [|c r]; try discriminate.
    destruct (ceq c "t"); [| destruct (ceq c "f"); try discriminate]; injection H as <- <-; reflexivity.
  - destruct (dec_int l) as [[z r]|]; try discriminate. injection H as <- <-. reflexivity.
  - destruct (dec_len l) as [[k r]|]; try discriminate. injection H as <- <-. reflexivity.
Qed.

(** ** Whole messages *)

Definition fields_chars (vs : list value) : list ascii :=
  flat_map (fun v => " "%char :: L (enc_val v)) vs.

Lemma concat_cons2 : forall x y zs,
  String.concat "" (x :: y :: zs) = String.append x (String.concat "" (y :: zs)).
Proof. reflexivity. Qed.

Lemma concat_chars : forall vs,
  L (String.concat "" (map (fun v => String.append " " (enc_val v)) vs)) = fields_chars vs.
Proof.
  induction vs as [|v vs IH]; [reflexivity |].
  destruct vs as [|w ws].
  - simpl. rewrite app_nil_r. reflexivity.
  - cbn [map] in *. rewrite concat_cons2, L_app, IH. reflexivity.
Qed.

Lemma dec_fields_enc : forall ts vs, forallb wire_ty ts = true -> check_values vs ts = true ->
  dec_fields ts (fields_chars vs) = Some vs.
Proof.
  induction ts as [|t ts IH]; intros vs Hw Hv; destruct vs as [|v vs]; simpl in *; try discriminate.
  - reflexivity.
  - apply andb_true_iff in Hw as [Hw Hws]. apply andb_true_iff in Hv as [Hv Hvs].
    rewrite ?ceq_refl. rewrite dec_val_enc; auto.
    + rewrite IH; auto.
    + destruct vs as [|v' vs']; simpl; reflexivity.
Qed.

Lemma dec_fields_canon : forall ts l vs, dec_fields ts l = Some vs -> l = fields_chars vs.
Proof.
  induction ts as [|t ts IH]; intros l vs H; simpl in H.
  - destruct l; try discriminate. injection H as <-. reflexivity.
  - destruct l as [|c r]; try discriminate. destruct (ceq c " ") eqn:E; try discriminate.
    apply ceq_eq in E. subst c.
    destruct (dec_val t r) as [[v rest]|] eqn:Hv; try discriminate.
    destruct (dec_fields ts rest) as [vs'|] eqn:Hf; try discriminate. injection H as <-.
    simpl. rewrite (dec_val_canon _ _ _ _ Hv), (IH _ _ Hf). reflexivity.
Qed.

Lemma dec_fields_typed : forall ts l vs, dec_fields ts l = Some vs -> check_values vs ts = true.
Proof.
  induction ts as [|t ts IH]; intros l vs H; simpl in H.
  - destruct l; try discriminate. injection H as <-. reflexivity.
  - destruct l as [|c r]; try discriminate. destruct (ceq c " "); try discriminate.
    destruct (dec_val t r) as [[v rest]|] eqn:Hv; try discriminate.
    destruct (dec_fields ts rest) as [vs'|] eqn:Hf; try discriminate. injection H as <-.
    simpl. rewrite (dec_val_typed _ _ _ _ Hv). simpl. eapply IH; eauto.
Qed.

(** A message name has no spaces. *)
Definition name_ok (name : string) : bool := negb (existsb (fun c => ceq c " "%char) (L name)).

Lemma take_name_ok : forall n rest, negb (existsb (fun c => ceq c " "%char) n) = true -> fstop rest ->
  take_name (n ++ rest) = (n, rest).
Proof.
  induction n as [|c n IH]; intros rest Hn Hs; simpl in *.
  - destruct rest as [|c r]; [reflexivity |]. simpl in Hs. subst. rewrite ?ceq_refl. reflexivity.
  - destruct (ceq c " "); try discriminate. simpl in Hn. rewrite IH; auto.
Qed.

Lemma take_name_spec : forall l n rest, take_name l = (n, rest) -> l = n ++ rest.
Proof.
  induction l as [|c r IH]; intros n rest H; simpl in H.
  - inversion H; subst. reflexivity.
  - destruct (ceq c " ").
    + inversion H; subst. reflexivity.
    + destruct (take_name r) as [n' rest'] eqn:E. inversion H; subst. simpl. f_equal. exact (IH n' rest eq_refl).
Qed.

Lemma fields_fstop : forall vs, fstop (fields_chars vs).
Proof. intros [|v vs]; simpl; reflexivity. Qed.

Theorem decode_encode : forall schemas name ts vs,
  lookup schemas name = Some ts -> name_ok name = true ->
  forallb wire_ty ts = true -> check_values vs ts = true ->
  decode schemas (encode name vs) = Some (name, vs).
Proof.
  intros schemas name ts vs Hl Hn Hw Hv. unfold decode, encode.
  rewrite L_app, concat_chars, take_name_ok; [| exact Hn | apply fields_fstop].
  rewrite of_L, Hl, dec_fields_enc; auto.
Qed.

Theorem encode_decode : forall schemas s name vs,
  decode schemas s = Some (name, vs) -> encode name vs = s.
Proof.
  unfold decode, encode. intros schemas s name vs H.
  destruct (take_name (L s)) as [n rest] eqn:Ht.
  destruct (lookup schemas (string_of_list_ascii n)) as [ts|]; try discriminate.
  destruct (dec_fields ts rest) as [vs'|] eqn:Hf; try discriminate. injection H as <- <-.
  rewrite <- (of_L s), (take_name_spec _ _ _ Ht), (dec_fields_canon _ _ _ Hf).
  rewrite <- concat_chars, <- (of_L (String.append _ _)), L_app, !L_of. reflexivity.
Qed.

Theorem decode_typed : forall schemas s name vs,
  decode schemas s = Some (name, vs) ->
  exists ts, lookup schemas name = Some ts /\ check_values vs ts = true.
Proof.
  unfold decode. intros schemas s name vs H.
  destruct (take_name (L s)) as [n rest].
  destruct (lookup schemas (string_of_list_ascii n)) as [ts|] eqn:Hl; try discriminate.
  destruct (dec_fields ts rest) as [vs'|] eqn:Hf; try discriminate. injection H as <- <-.
  exists ts. split; [exact Hl | eapply dec_fields_typed; eauto].
Qed.
