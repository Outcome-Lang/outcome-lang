(** * Codec: a proved byte format for the runtime's files and worker messages

    Some data leaves the process: headless bundles, the Wasm cache, dev
    recordings, the admission manifest, and the messages a server exchanges
    with its remote tick workers. All of it is written and read here, so
    reading a file or a message runs only extracted code.

    - [cdtree] is a small tree: strings, integers, and tagged nodes.
    - [cd_enc] is its byte encoding. [cd_bytes] is the same bytes as one
      string, built from chunks ([cd_chunks]) without copying the strings a
      tree holds.
    - [cd_decode] reads a tree back through a [cd_reader]: the input's
      length, the byte at a position, and a run of bytes. It never builds a
      list of the input's characters, it is total, and every count and length
      it reads is checked against the input's length before it is used.
    - [cd_roundtrip]: decoding the bytes of a tree gives the tree back.
    - [X_to_cd] and [X_of_cd] convert the core's data (types, values, facts,
      programs, properties, schemas, events) to and from trees, each with
      [X_of_cd (X_to_cd x) = Some x].

    Format: a string is [s<len>:<bytes>], an integer [i<decimal>;], a node
    [n<tag>:<count>:] followed by its children. Numbers are canonical decimal
    ([Protocol.int_chars]). *)

From Stdlib Require Import ZArith String List Bool Ascii Lia.
From OC Require Import Types Expr Rules Props Json Platform Protocol.
Import ListNotations.
Local Open Scope list_scope.

(** ** Trees *)

Inductive cdtree : Type :=
| CdStr (s : string)
| CdInt (z : Z)
| CdNode (tag : Z) (kids : list cdtree).

Section CdInd.
  Variable P : cdtree -> Prop.
  Hypothesis HS : forall s, P (CdStr s).
  Hypothesis HI : forall z, P (CdInt z).
  Hypothesis HN : forall tag kids, Forall P kids -> P (CdNode tag kids).
  Fixpoint cdtree_ind' (t : cdtree) : P t :=
    match t with
    | CdStr s => HS s
    | CdInt z => HI z
    | CdNode tag kids =>
        HN tag kids
          ((fix go (l : list cdtree) : Forall P l :=
              match l with
              | [] => @Forall_nil _ P
              | k :: r => @Forall_cons _ P k r (cdtree_ind' k) (go r)
              end) kids)
    end.
End CdInd.

(** ** The byte encoding *)

Fixpoint cd_enc (t : cdtree) : list ascii :=
  match t with
  | CdStr s => "s"%char :: int_chars (Z.of_nat (String.length s)) ++ ":"%char :: list_ascii_of_string s
  | CdInt z => "i"%char :: int_chars z ++ [";"%char]
  | CdNode tag kids =>
      "n"%char :: int_chars tag ++ ":"%char :: int_chars (Z.of_nat (length kids)) ++ ":"%char ::
        (fix encs (l : list cdtree) : list ascii :=
           match l with [] => [] | k :: r => cd_enc k ++ encs r end) kids
  end.

Fixpoint cd_encs (l : list cdtree) : list ascii :=
  match l with [] => [] | k :: r => cd_enc k ++ cd_encs r end.

Lemma cd_enc_node : forall tag kids, cd_enc (CdNode tag kids) =
  "n"%char :: int_chars tag ++ ":"%char :: int_chars (Z.of_nat (length kids)) ++ ":"%char :: cd_encs kids.
Proof.
  intros tag kids.
  assert (H : forall l, (fix encs (l : list cdtree) : list ascii :=
            match l with [] => [] | k :: r => cd_enc k ++ encs r end) l = cd_encs l)
    by (induction l as [|k r IH]; simpl; [reflexivity | rewrite IH; reflexivity]).
  simpl. rewrite H. reflexivity.
Qed.

Lemma cd_enc_nonempty : forall t, 1 <= length (cd_enc t).
Proof. destruct t; simpl; lia. Qed.

Lemma length_encs_ge : forall kids, length kids <= length (cd_encs kids).
Proof.
  induction kids as [|k r IH]; simpl; [lia |].
  rewrite length_app. pose proof (cd_enc_nonempty k). lia.
Qed.

Lemma length_enc_in : forall k kids, In k kids -> length (cd_enc k) <= length (cd_encs kids).
Proof.
  intros k kids. induction kids as [|x r IH]; simpl; [contradiction |].
  intros [-> | H]; rewrite length_app; [lia | specialize (IH H); lia].
Qed.

Lemma length_las : forall s, length (list_ascii_of_string s) = String.length s.
Proof. induction s as [|c s IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma las_append : forall a b,
  list_ascii_of_string (String.append a b) = list_ascii_of_string a ++ list_ascii_of_string b.
Proof. induction a as [|c a IH]; intros b; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

(** ** Readers *)

(** What a decoder may ask of its input: its length, one byte, a run of
    bytes. [cd_string_reader] answers from a string. *)
Record cd_reader : Type := mk_cd_reader {
  cd_len : nat;
  cd_get : nat -> option ascii;
  cd_sub : nat -> nat -> option string
}.

(** [R] holds the bytes [l] from position [b]. *)
Definition cd_agrees (R : cd_reader) (b : nat) (l : list ascii) : Prop :=
  b + length l <= cd_len R /\
  (forall k, k < length l -> cd_get R (b + k) = nth_error l k) /\
  (forall k n, k + n <= length l ->
     cd_sub R (b + k) n = Some (string_of_list_ascii (firstn n (skipn k l)))).

Lemma agrees_app : forall R b x y, cd_agrees R b (x ++ y) ->
  cd_agrees R b x /\ cd_agrees R (b + length x) y.
Proof.
  intros R b x y [Hl [Hg Hs]]. rewrite length_app in Hl.
  split; split; [lia | | lia |]; split.
  - intros k Hk. rewrite Hg by (rewrite length_app; lia). rewrite nth_error_app1 by lia. reflexivity.
  - intros k n Hk. rewrite Hs by (rewrite length_app; lia). do 2 f_equal.
    rewrite skipn_app, firstn_app, length_skipn.
    replace (n - (length x - k)) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity.
  - intros k Hk. replace (b + length x + k) with (b + (length x + k)) by lia.
    rewrite Hg by (rewrite length_app; lia). rewrite nth_error_app2 by lia. f_equal. lia.
  - intros k n Hk. replace (b + length x + k) with (b + (length x + k)) by lia.
    rewrite Hs by (rewrite length_app; lia). do 2 f_equal.
    rewrite skipn_app, skipn_all2 by lia. simpl.
    replace (length x + k - length x) with k by lia. reflexivity.
Qed.

Lemma agrees_cons : forall R b c l, cd_agrees R b (c :: l) ->
  cd_get R b = Some c /\ cd_agrees R (S b) l.
Proof.
  intros R b c l H. change (c :: l) with ([c] ++ l) in H.
  apply agrees_app in H as [[_ [Hg _]] H2]. split.
  - specialize (Hg 0). rewrite Nat.add_0_r in Hg. apply Hg. simpl. lia.
  - replace (S b) with (b + length [c]) by (simpl; lia). exact H2.
Qed.

(** ** Numbers *)

Fixpoint rd_digits (R : cd_reader) (fuel i : nat) : list nat * nat :=
  match fuel with
  | O => ([], i)
  | S f =>
      match cd_get R i with
      | Some c =>
          match digit_of c with
          | Some d => let (ds, j) := rd_digits R f (S i) in (d :: ds, j)
          | None => ([], i)
          end
      | None => ([], i)
      end
  end.

Definition rd_nat (R : cd_reader) (fuel i : nat) : option (Z * nat) :=
  let (ds, j) := rd_digits R fuel i in if canon_bs ds then Some (big_val ds, j) else None.

Definition rd_int (R : cd_reader) (fuel i : nat) : option (Z * nat) :=
  match cd_get R i with
  | Some c =>
      if ceq c "-"%char then
        match rd_nat R fuel (S i) with
        | Some (z, j) => if Z.eqb z 0 then None else Some ((- z)%Z, j)
        | None => None
        end
      else rd_nat R fuel i
  | None => None
  end.

(** A count or a length: never more than the input has bytes, so it is a
    small number before it is turned into a [nat]. *)
Definition rd_count (R : cd_reader) (fuel i : nat) : option (nat * nat) :=
  match rd_int R fuel i with
  | Some (z, j) =>
      if (Z.leb 0 z && Z.leb z (Z.of_nat (cd_len R)))%bool then Some (Z.to_nat z, j) else None
  | None => None
  end.

Lemma rd_digits_ok : forall l R b fuel ds rest, cd_agrees R b l -> take_digits l = (ds, rest) ->
  rest <> [] -> length l < fuel -> rd_digits R fuel b = (ds, b + length ds).
Proof.
  induction l as [|c r IH]; intros R b fuel ds rest Ha Ht Hr Hf.
  - simpl in Ht. inversion Ht; subst. contradiction.
  - destruct fuel as [|f]; [simpl in Hf; lia |].
    apply agrees_cons in Ha as [Hc Ha]. simpl. rewrite Hc.
    simpl in Ht. destruct (digit_of c) as [d|] eqn:Hd.
    + destruct (take_digits r) as [ds' rest'] eqn:E. inversion Ht; subst.
      rewrite (IH R (S b) f ds' rest Ha eq_refl Hr) by (simpl in Hf; lia).
      simpl. f_equal. lia.
    + inversion Ht; subst. simpl. f_equal. lia.
Qed.

Lemma dec_nat_rest : forall l z rest, dec_nat l = Some (z, rest) ->
  exists ds, take_digits l = (ds, rest) /\ canon_bs ds = true /\ big_val ds = z /\
    length l = length ds + length rest.
Proof.
  unfold dec_nat. intros l z rest H.
  destruct (take_digits l) as [ds rest0] eqn:E. destruct (canon_bs ds) eqn:C; [| discriminate].
  injection H as <- <-. exists ds. repeat split; auto.
  destruct (take_digits_spec l ds rest0 E) as [-> _]. rewrite length_app, length_map. reflexivity.
Qed.

Lemma rd_nat_ok : forall l R b fuel z rest, cd_agrees R b l -> dec_nat l = Some (z, rest) ->
  rest <> [] -> length l < fuel -> rd_nat R fuel b = Some (z, b + (length l - length rest)).
Proof.
  intros l R b fuel z rest Ha H Hr Hf.
  destruct (dec_nat_rest l z rest H) as [ds [E [C [V L]]]].
  unfold rd_nat. rewrite (rd_digits_ok l R b fuel ds rest Ha E Hr Hf), C, V.
  f_equal. f_equal. lia.
Qed.

Lemma rd_int_ok : forall l R b fuel z rest, cd_agrees R b l -> dec_int l = Some (z, rest) ->
  rest <> [] -> length l < fuel -> rd_int R fuel b = Some (z, b + (length l - length rest)).
Proof.
  intros [|c r] R b fuel z rest Ha H Hr Hf; [discriminate |].
  pose proof Ha as Ha0. apply agrees_cons in Ha as [Hc Ha']. unfold rd_int. rewrite Hc.
  simpl in H. destruct (ceq c "-"%char) eqn:Hm.
  - destruct (dec_nat r) as [[z' rest']|] eqn:D; [| discriminate].
    destruct (Z.eqb z' 0) eqn:Z0; [discriminate |]. injection H as <- <-.
    rewrite (rd_nat_ok r R (S b) fuel z' rest' Ha' D Hr) by (simpl in Hf; lia). rewrite Z0.
    destruct (dec_nat_rest r z' rest' D) as [ds [_ [_ [_ Hlen]]]]. f_equal. f_equal. cbn [length]. lia.
  - exact (rd_nat_ok (c :: r) R b fuel z rest Ha0 H Hr Hf).
Qed.

Lemma digit_of_colon : digit_of ":"%char = None.
Proof. reflexivity. Qed.

Lemma digit_of_semi : digit_of ";"%char = None.
Proof. reflexivity. Qed.

Lemma rd_int_chars : forall R b z c r fuel, digit_of c = None ->
  cd_agrees R b (int_chars z ++ c :: r) -> length (int_chars z ++ c :: r) < fuel ->
  rd_int R fuel b = Some (z, b + length (int_chars z)).
Proof.
  intros R b z c r fuel Hd Ha Hf.
  pose proof (dec_int_chars z (c :: r) Hd) as D.
  rewrite (rd_int_ok _ R b fuel z (c :: r) Ha D) by (discriminate || lia).
  f_equal. f_equal. rewrite length_app. simpl. lia.
Qed.

Lemma rd_count_ok : forall R b n c r fuel, digit_of c = None ->
  cd_agrees R b (int_chars (Z.of_nat n) ++ c :: r) ->
  length (int_chars (Z.of_nat n) ++ c :: r) < fuel -> n <= cd_len R ->
  rd_count R fuel b = Some (n, b + length (int_chars (Z.of_nat n))).
Proof.
  intros R b n c r fuel Hd Ha Hf Hn. unfold rd_count.
  rewrite (rd_int_chars R b (Z.of_nat n) c r fuel Hd Ha Hf).
  replace (Z.leb 0 (Z.of_nat n)) with true by (symmetry; apply Z.leb_le; lia).
  replace (Z.leb (Z.of_nat n) (Z.of_nat (cd_len R))) with true by (symmetry; apply Z.leb_le; lia).
  simpl. rewrite Nat2Z.id. reflexivity.
Qed.

(** ** The decoder *)

Definition cd_expect (R : cd_reader) (i : nat) (c : ascii) : bool :=
  match cd_get R i with Some d => ceq d c | None => false end.

(** [m] children with [d], in order; the loop keeps them reversed. *)
Fixpoint dec_kids (d : nat -> option (cdtree * nat)) (m p : nat) (acc : list cdtree)
    : option (list cdtree * nat) :=
  match m with
  | O => Some (rev_append acc [], p)
  | S m' =>
      match d p with
      | Some (t, p') => dec_kids d m' p' (t :: acc)
      | None => None
      end
  end.

(** [fuel] bounds the depth; each child it reads consumes at least a byte,
    so the work is at most linear in the input. *)
Fixpoint cd_dec (R : cd_reader) (fuel i : nat) {struct fuel} : option (cdtree * nat) :=
  match fuel with
  | O => None
  | S f =>
      match cd_get R i with
      | None => None
      | Some c =>
          if ceq c "s"%char then
            match rd_count R f (S i) with
            | Some (k, j) =>
                if cd_expect R j ":"%char then
                  match cd_sub R (S j) k with
                  | Some s => Some (CdStr s, S j + k)
                  | None => None
                  end
                else None
            | None => None
            end
          else if ceq c "i"%char then
            match rd_int R f (S i) with
            | Some (z, j) => if cd_expect R j ";"%char then Some (CdInt z, S j) else None
            | None => None
            end
          else if ceq c "n"%char then
            match rd_int R f (S i) with
            | Some (tag, j) =>
                if cd_expect R j ":"%char then
                  match rd_count R f (S j) with
                  | Some (m, j2) =>
                      if cd_expect R j2 ":"%char then
                        match dec_kids (cd_dec R f) m (S j2) [] with
                        | Some (ks, p) => Some (CdNode tag ks, p)
                        | None => None
                        end
                      else None
                  | None => None
                  end
                else None
            | None => None
            end
          else None
      end
  end.

(** The whole input is one tree. *)
Definition cd_decode (R : cd_reader) : option cdtree :=
  match cd_dec R (S (cd_len R)) 0 with
  | Some (t, j) => if Nat.eqb j (cd_len R) then Some t else None
  | None => None
  end.

Lemma dec_kids_ok : forall R d kids acc p,
  (forall k, In k kids -> forall q, cd_agrees R q (cd_enc k) -> d q = Some (k, q + length (cd_enc k))) ->
  cd_agrees R p (cd_encs kids) ->
  dec_kids d (length kids) p acc = Some (rev_append acc kids, p + length (cd_encs kids)).
Proof.
  intros R d kids. induction kids as [|k r IH]; intros acc p Hd Ha; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - simpl in Ha. apply agrees_app in Ha as [Hk Hr].
    rewrite (Hd k (or_introl eq_refl) p Hk).
    rewrite (IH (k :: acc) (p + length (cd_enc k))); [| intros x Hx; apply Hd; right; exact Hx | exact Hr].
    simpl. f_equal. f_equal. rewrite length_app. lia.
Qed.

Lemma ceq_s : ceq "s"%char "s"%char = true. Proof. reflexivity. Qed.
Lemma ceq_is : ceq "i"%char "s"%char = false. Proof. reflexivity. Qed.
Lemma ceq_i : ceq "i"%char "i"%char = true. Proof. reflexivity. Qed.
Lemma ceq_ns : ceq "n"%char "s"%char = false. Proof. reflexivity. Qed.
Lemma ceq_ni : ceq "n"%char "i"%char = false. Proof. reflexivity. Qed.
Lemma ceq_n : ceq "n"%char "n"%char = true. Proof. reflexivity. Qed.
Lemma ceq_colon : ceq ":"%char ":"%char = true. Proof. reflexivity. Qed.
Lemma ceq_semi : ceq ";"%char ";"%char = true. Proof. reflexivity. Qed.

Lemma expect_ok : forall R b c l, cd_agrees R b (c :: l) -> ceq c c = true -> cd_expect R b c = true.
Proof. intros R b c l Ha Hc. apply agrees_cons in Ha as [Hg _]. unfold cd_expect. rewrite Hg. exact Hc. Qed.

Lemma len_str : forall s, length (cd_enc (CdStr s)) =
  2 + length (int_chars (Z.of_nat (String.length s))) + String.length s.
Proof. intros s. cbn [cd_enc length]. rewrite length_app. cbn [length]. rewrite length_las. lia. Qed.

Lemma len_int : forall z, length (cd_enc (CdInt z)) = 2 + length (int_chars z).
Proof. intros z. cbn [cd_enc length]. rewrite length_app. cbn [length]. lia. Qed.

Lemma len_node : forall tag kids, length (cd_enc (CdNode tag kids)) =
  3 + length (int_chars tag) + length (int_chars (Z.of_nat (length kids))) + length (cd_encs kids).
Proof.
  intros tag kids. rewrite cd_enc_node. cbn [length]. rewrite length_app. cbn [length].
  rewrite length_app. cbn [length]. lia.
Qed.

Lemma agrees_len : forall R b l, cd_agrees R b l -> b + length l <= cd_len R.
Proof. intros R b l [H _]. exact H. Qed.

Lemma cd_dec_enc : forall t R b fuel, cd_agrees R b (cd_enc t) -> length (cd_enc t) < fuel ->
  cd_dec R fuel b = Some (t, b + length (cd_enc t)).
Proof.
  induction t as [s | z | tag kids IH] using cdtree_ind'; intros R b fuel Ha Hf;
    destruct fuel as [|f]; try lia.
  - (* a string *)
    pose proof (len_str s) as LS. pose proof (agrees_len _ _ _ Ha) as Hlen.
    pose proof (length_las s) as LB.
    cbn [cd_enc] in Ha. apply agrees_cons in Ha as [Hc Ha]. cbn [cd_dec]. rewrite Hc, ceq_s.
    rewrite (rd_count_ok R (S b) (String.length s) ":"%char (list_ascii_of_string s) f digit_of_colon Ha)
      by (try rewrite length_app; cbn [length]; lia).
    apply agrees_app in Ha as [_ Ha]. rewrite (expect_ok _ _ _ _ Ha ceq_colon).
    apply agrees_cons in Ha as [_ Hs]. destruct Hs as [_ [_ Hsub]].
    specialize (Hsub 0 (length (list_ascii_of_string s))).
    rewrite Nat.add_0_r, skipn_O, firstn_all, string_of_list_ascii_of_string, LB in Hsub.
    rewrite Hsub by lia. f_equal. f_equal. lia.
  - (* an integer *)
    pose proof (len_int z) as LI.
    cbn [cd_enc] in Ha. apply agrees_cons in Ha as [Hc Ha]. cbn [cd_dec]. rewrite Hc, ceq_is, ceq_i.
    rewrite (rd_int_chars R (S b) z ";"%char [] f digit_of_semi Ha)
      by (rewrite length_app; cbn [length]; lia).
    apply agrees_app in Ha as [_ Ha]. rewrite (expect_ok _ _ _ _ Ha ceq_semi).
    f_equal. f_equal. lia.
  - (* a node *)
    pose proof (len_node tag kids) as LN. pose proof (agrees_len _ _ _ Ha) as Hlen.
    pose proof (length_encs_ge kids) as Hk.
    rewrite cd_enc_node in Ha.
    apply agrees_cons in Ha as [Hc Ha]. cbn [cd_dec]. rewrite Hc, ceq_ns, ceq_ni, ceq_n.
    rewrite (rd_int_chars R (S b) tag ":"%char _ f digit_of_colon Ha)
      by (rewrite length_app; cbn [length]; rewrite length_app; cbn [length]; lia).
    apply agrees_app in Ha as [_ Ha]. rewrite (expect_ok _ _ _ _ Ha ceq_colon).
    apply agrees_cons in Ha as [_ Ha].
    rewrite (rd_count_ok R _ (length kids) ":"%char _ f digit_of_colon Ha)
      by (try rewrite length_app; cbn [length]; lia).
    apply agrees_app in Ha as [_ Ha]. rewrite (expect_ok _ _ _ _ Ha ceq_colon).
    apply agrees_cons in Ha as [_ Ha].
    rewrite (dec_kids_ok R (cd_dec R f) kids [] _).
    + cbn [rev_append]. f_equal. f_equal. lia.
    + intros k Hin q Hq. rewrite Forall_forall in IH. apply IH; [exact Hin | exact Hq |].
      pose proof (length_enc_in k kids Hin). lia.
    + exact Ha.
Qed.

Theorem cd_decode_enc : forall t R, cd_len R = length (cd_enc t) -> cd_agrees R 0 (cd_enc t) ->
  cd_decode R = Some t.
Proof.
  intros t R Hl Ha. unfold cd_decode. rewrite (cd_dec_enc t R 0 _ Ha) by lia.
  simpl. rewrite Hl, Nat.eqb_refl. reflexivity.
Qed.

(** ** Strings in and out *)

(** One byte and a run of bytes of a string. Extraction realizes both with
    OCaml's bounds-checked [String.get] and [String.sub] (Extract.v); the
    [_ref] copies keep these definitions for the agreement test. *)
Definition cd_str_at (i : nat) (s : string) : option ascii := String.get i s.
Definition cd_str_sub (i n : nat) (s : string) : string := substring i n s.

(** The same over the characters, for the agreement test of the realizations
    (proved equal below: [cd_str_at_ref_eq], [cd_str_sub_ref_eq]). *)
Definition cd_str_at_ref (i : nat) (s : string) : option ascii := nth_error (list_ascii_of_string s) i.
Definition cd_str_sub_ref (i n : nat) (s : string) : string :=
  string_of_list_ascii (firstn n (skipn i (list_ascii_of_string s))).

Definition cd_string_reader (s : string) : cd_reader :=
  mk_cd_reader (String.length s) (fun i => cd_str_at i s)
    (fun i n => if Nat.leb (i + n) (String.length s) then Some (cd_str_sub i n s) else None).

Lemma get_las : forall s i, String.get i s = nth_error (list_ascii_of_string s) i.
Proof. induction s as [|c s IH]; intros [|i]; simpl; auto. Qed.

Lemma substring_las : forall s i n,
  substring i n s = string_of_list_ascii (firstn n (skipn i (list_ascii_of_string s))).
Proof.
  induction s as [|c s IH]; intros [|i] [|n]; simpl; rewrite ?IH; simpl; reflexivity.
Qed.

Lemma cd_str_at_ref_eq : forall i s, cd_str_at i s = cd_str_at_ref i s.
Proof. intros i s. apply get_las. Qed.

Lemma cd_str_sub_ref_eq : forall i n s, cd_str_sub i n s = cd_str_sub_ref i n s.
Proof. intros i n s. apply substring_las. Qed.

Lemma string_reader_agrees : forall s, cd_agrees (cd_string_reader s) 0 (list_ascii_of_string s).
Proof.
  intros s. unfold cd_agrees, cd_string_reader. simpl. rewrite length_las. split; [lia | split].
  - intros k _. unfold cd_str_at. apply get_las.
  - intros k n Hk. replace (Nat.leb (k + n) (String.length s)) with true by (symmetry; apply Nat.leb_le; lia).
    unfold cd_str_sub. rewrite substring_las. reflexivity.
Qed.

(** The bytes of a tree, as the strings to write one after another. *)
Fixpoint cd_chunks (t : cdtree) (acc : list string) : list string :=
  match t with
  | CdStr s => String.append "s" (String.append (show_int (Z.of_nat (String.length s))) ":") :: s :: acc
  | CdInt z => String.append "i" (String.append (show_int z) ";") :: acc
  | CdNode tag kids =>
      String.append "n" (String.append (show_int tag)
        (String.append ":" (String.append (show_int (Z.of_nat (length kids))) ":"))) ::
        (fix go (l : list cdtree) : list string :=
           match l with [] => acc | k :: r => cd_chunks k (go r) end) kids
  end.

Definition flat (l : list string) : list ascii := concat (map list_ascii_of_string l).

Lemma flat_cons : forall x l, flat (x :: l) = list_ascii_of_string x ++ flat l.
Proof. reflexivity. Qed.

Lemma las_show : forall z, list_ascii_of_string (show_int z) = int_chars z.
Proof. exact show_int_chars. Qed.

Lemma cd_chunks_enc : forall t acc, flat (cd_chunks t acc) = cd_enc t ++ flat acc.
Proof.
  induction t as [s | z | tag kids IH] using cdtree_ind'; intros acc.
  - cbn [cd_chunks cd_enc]. rewrite !flat_cons, !las_append, las_show.
    cbn [list_ascii_of_string app]. repeat (rewrite <- app_assoc || rewrite <- app_comm_cons). reflexivity.
  - cbn [cd_chunks cd_enc]. rewrite !flat_cons, !las_append, las_show.
    cbn [list_ascii_of_string app]. repeat (rewrite <- app_assoc || rewrite <- app_comm_cons). reflexivity.
  - assert (G : forall l, Forall (fun t => forall acc, flat (cd_chunks t acc) = cd_enc t ++ flat acc) l ->
      flat ((fix go (l : list cdtree) : list string :=
               match l with [] => acc | k :: r => cd_chunks k (go r) end) l) = cd_encs l ++ flat acc).
    { induction l as [|k r IHl]; intros Hl; [reflexivity |]. inversion Hl as [|x y Hx Hr]; subst.
      cbn [cd_encs]. rewrite <- app_assoc, <- (IHl Hr). apply Hx. }
    rewrite cd_enc_node. cbn [cd_chunks]. rewrite flat_cons, (G kids IH), !las_append, !las_show.
    cbn [list_ascii_of_string app]. repeat (rewrite <- app_assoc || rewrite <- app_comm_cons). reflexivity.
Qed.

Lemma las_concat : forall l, list_ascii_of_string (String.concat "" l) = flat l.
Proof.
  unfold flat. induction l as [|x r IH]; [reflexivity |].
  destruct r as [|y r]; simpl.
  - rewrite app_nil_r. reflexivity.
  - rewrite las_append. simpl in IH. rewrite IH. reflexivity.
Qed.

Definition cd_bytes (t : cdtree) : string := String.concat "" (cd_chunks t []).

Lemma cd_bytes_enc : forall t, list_ascii_of_string (cd_bytes t) = cd_enc t.
Proof. intros t. unfold cd_bytes. rewrite las_concat, cd_chunks_enc. apply app_nil_r. Qed.

(** What is written is read back. *)
Theorem cd_roundtrip : forall t, cd_decode (cd_string_reader (cd_bytes t)) = Some t.
Proof.
  intros t. apply cd_decode_enc.
  - simpl. rewrite <- length_las, cd_bytes_enc. reflexivity.
  - rewrite <- cd_bytes_enc. apply string_reader_agrees.
Qed.

(** ** Typed trees *)

Definition t_bool (b : bool) : cdtree := CdInt (if b then 1 else 0)%Z.
Definition o_bool (t : cdtree) : option bool :=
  match t with
  | CdInt z => if Z.eqb z 1 then Some true else if Z.eqb z 0 then Some false else None
  | _ => None
  end.
Lemma bool_cd : forall b, o_bool (t_bool b) = Some b.
Proof. destruct b; reflexivity. Qed.

Definition o_str (t : cdtree) : option string := match t with CdStr s => Some s | _ => None end.
Definition o_int (t : cdtree) : option Z := match t with CdInt z => Some z | _ => None end.

Definition t_nat (n : nat) : cdtree := CdInt (Z.of_nat n).
Definition o_nat (t : cdtree) : option nat :=
  match t with CdInt z => if Z.leb 0 z then Some (Z.to_nat z) else None | _ => None end.
Lemma nat_cd : forall n, o_nat (t_nat n) = Some n.
Proof.
  intros n. unfold o_nat, t_nat. replace (Z.leb 0 (Z.of_nat n)) with true by (symmetry; apply Z.leb_le; lia).
  rewrite Nat2Z.id. reflexivity.
Qed.

Definition t_list {A} (f : A -> cdtree) (l : list A) : cdtree := CdNode 0 (map f l).

Fixpoint o_all {A} (g : cdtree -> option A) (l : list cdtree) (acc : list A) : option (list A) :=
  match l with
  | [] => Some (rev_append acc [])
  | t :: r => match g t with Some x => o_all g r (x :: acc) | None => None end
  end.

Definition o_list {A} (g : cdtree -> option A) (t : cdtree) : option (list A) :=
  match t with CdNode tag ks => if Z.eqb tag 0 then o_all g ks [] else None | _ => None end.

Lemma o_all_ok : forall A (f : A -> cdtree) g l acc, (forall x, In x l -> g (f x) = Some x) ->
  o_all g (map f l) acc = Some (rev_append acc l).
Proof.
  intros A f g l. induction l as [|x r IH]; intros acc H; simpl; [reflexivity |].
  rewrite (H x (or_introl eq_refl)). apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma list_cd : forall A (f : A -> cdtree) g l, (forall x, In x l -> g (f x) = Some x) ->
  o_list g (t_list f l) = Some l.
Proof. intros A f g l H. unfold o_list, t_list. simpl. apply (o_all_ok A f g l []). exact H. Qed.

Lemma list_cd_all : forall A (f : A -> cdtree) g l, (forall x, g (f x) = Some x) ->
  o_list g (t_list f l) = Some l.
Proof. intros A f g l H. apply list_cd. intros x _. apply H. Qed.

Definition t_pair {A B} (f : A -> cdtree) (g : B -> cdtree) (p : A * B) : cdtree :=
  CdNode 0 [f (fst p); g (snd p)].
Definition o_pair {A B} (f : cdtree -> option A) (g : cdtree -> option B) (t : cdtree) : option (A * B) :=
  match t with
  | CdNode tag [a; b] =>
      if Z.eqb tag 0 then match f a, g b with Some x, Some y => Some (x, y) | _, _ => None end else None
  | _ => None
  end.
Lemma pair_cd : forall A B (f : A -> cdtree) (g : B -> cdtree) f' g' p,
  f' (f (fst p)) = Some (fst p) -> g' (g (snd p)) = Some (snd p) -> o_pair f' g' (t_pair f g p) = Some p.
Proof. intros A B f g f' g' [x y] Hf Hg. simpl in *. rewrite Hf, Hg. reflexivity. Qed.

Definition t_opt {A} (f : A -> cdtree) (o : option A) : cdtree :=
  match o with None => CdNode 0 [] | Some x => CdNode 1 [f x] end.
Definition o_opt {A} (g : cdtree -> option A) (t : cdtree) : option (option A) :=
  match t with
  | CdNode tag [] => if Z.eqb tag 0 then Some None else None
  | CdNode tag [a] => if Z.eqb tag 1 then match g a with Some x => Some (Some x) | None => None end else None
  | _ => None
  end.
Lemma opt_cd : forall A (f : A -> cdtree) g o, (forall x, g (f x) = Some x) -> o_opt g (t_opt f o) = Some o.
Proof. intros A f g [x|] H; simpl; [rewrite H |]; reflexivity. Qed.

(** One of a fixed list of constants, by its position. *)
Definition enum_of {A} (all : list A) (t : cdtree) : option A :=
  match t with
  | CdInt z => if (Z.leb 0 z && Z.ltb z (Z.of_nat (length all)))%bool then nth_error all (Z.to_nat z) else None
  | _ => None
  end.

(* Kept folded by [simpl], so the lemmas about them apply by rewriting. *)
#[local] Arguments enum_of {A} all t : simpl never.
#[local] Arguments o_list {A} g t : simpl never.
#[local] Arguments t_list {A} f l : simpl never.
#[local] Arguments o_pair {A B} f g t : simpl never.
#[local] Arguments t_pair {A B} f g p : simpl never.
#[local] Arguments o_opt {A} g t : simpl never.
#[local] Arguments t_opt {A} f o : simpl never.
#[local] Arguments o_nat t : simpl never.
#[local] Arguments t_nat n : simpl never.

(** ** Types and values *)

Fixpoint ty_to_cd (t : ty) : cdtree :=
  match t with
  | TUnit => CdNode 0 []
  | TBool => CdNode 1 []
  | TInt => CdNode 2 []
  | TStr => CdNode 3 []
  | TProd a b => CdNode 4 [ty_to_cd a; ty_to_cd b]
  | TSum a b => CdNode 5 [ty_to_cd a; ty_to_cd b]
  | TList a => CdNode 6 [ty_to_cd a]
  end.

Fixpoint ty_of_cd (t : cdtree) : option ty :=
  match t with
  | CdNode tag [] =>
      if Z.eqb tag 0 then Some TUnit else if Z.eqb tag 1 then Some TBool
      else if Z.eqb tag 2 then Some TInt else if Z.eqb tag 3 then Some TStr else None
  | CdNode tag [a] =>
      if Z.eqb tag 6 then match ty_of_cd a with Some x => Some (TList x) | None => None end else None
  | CdNode tag [a; b] =>
      if Z.eqb tag 4 then match ty_of_cd a, ty_of_cd b with Some x, Some y => Some (TProd x y) | _, _ => None end
      else if Z.eqb tag 5 then match ty_of_cd a, ty_of_cd b with Some x, Some y => Some (TSum x y) | _, _ => None end
      else None
  | _ => None
  end.

Lemma ty_cd : forall t, ty_of_cd (ty_to_cd t) = Some t.
Proof. induction t; simpl; rewrite ?IHt1, ?IHt2, ?IHt; reflexivity. Qed.

Fixpoint value_to_cd (v : value) : cdtree :=
  match v with
  | VUnit => CdNode 0 []
  | VBool b => CdNode 1 [t_bool b]
  | VInt z => CdInt z
  | VStr s => CdStr s
  | VPair a b => CdNode 4 [value_to_cd a; value_to_cd b]
  | VInl a => CdNode 5 [value_to_cd a]
  | VInr a => CdNode 6 [value_to_cd a]
  | VNil => CdNode 7 []
  | VCons h t => CdNode 8 [value_to_cd h; value_to_cd t]
  end.

Fixpoint value_of_cd (t : cdtree) : option value :=
  match t with
  | CdInt z => Some (VInt z)
  | CdStr s => Some (VStr s)
  | CdNode tag [] => if Z.eqb tag 0 then Some VUnit else if Z.eqb tag 7 then Some VNil else None
  | CdNode tag [a] =>
      if Z.eqb tag 1 then match o_bool a with Some b => Some (VBool b) | None => None end
      else if Z.eqb tag 5 then match value_of_cd a with Some x => Some (VInl x) | None => None end
      else if Z.eqb tag 6 then match value_of_cd a with Some x => Some (VInr x) | None => None end
      else None
  | CdNode tag [a; b] =>
      if Z.eqb tag 4 then match value_of_cd a, value_of_cd b with Some x, Some y => Some (VPair x y) | _, _ => None end
      else if Z.eqb tag 8 then match value_of_cd a, value_of_cd b with Some x, Some y => Some (VCons x y) | _, _ => None end
      else None
  | _ => None
  end.

Lemma value_cd : forall v, value_of_cd (value_to_cd v) = Some v.
Proof.
  induction v; simpl; rewrite ?IHv1, ?IHv2, ?IHv; try reflexivity.
  destruct b; reflexivity.
Qed.

Definition tys_to_cd (l : list ty) : cdtree := t_list ty_to_cd l.
Definition tys_of_cd (t : cdtree) : option (list ty) := o_list ty_of_cd t.
Lemma tys_cd : forall l, tys_of_cd (tys_to_cd l) = Some l.
Proof. intros l. apply list_cd_all, ty_cd. Qed.
#[local] Arguments tys_of_cd t : simpl never.
#[local] Arguments tys_to_cd _ : simpl never.

Definition schemas_to_cd (l : list (list ty)) : cdtree := t_list tys_to_cd l.
Definition schemas_of_cd (t : cdtree) : option (list (list ty)) := o_list tys_of_cd t.
Lemma schemas_cd : forall l, schemas_of_cd (schemas_to_cd l) = Some l.
Proof. intros l. apply list_cd_all, tys_cd. Qed.
#[local] Arguments schemas_of_cd t : simpl never.
#[local] Arguments schemas_to_cd _ : simpl never.

Definition fact_to_cd (f : fact) : cdtree := t_pair CdStr (t_list value_to_cd) f.
Definition fact_of_cd (t : cdtree) : option fact := o_pair o_str (o_list value_of_cd) t.
Lemma fact_cd : forall f, fact_of_cd (fact_to_cd f) = Some f.
Proof. intros f. apply pair_cd; [reflexivity | apply list_cd_all, value_cd]. Qed.
#[local] Arguments fact_of_cd t : simpl never.
#[local] Arguments fact_to_cd _ : simpl never.

Definition db_to_cd (d : db) : cdtree := t_list fact_to_cd d.
Definition db_of_cd (t : cdtree) : option db := o_list fact_of_cd t.
Lemma db_cd : forall d, db_of_cd (db_to_cd d) = Some d.
Proof. intros d. apply list_cd_all, fact_cd. Qed.
#[local] Arguments db_of_cd t : simpl never.
#[local] Arguments db_to_cd _ : simpl never.

(** ** Expressions and programs *)

Definition unops : list unop :=
  [ONot; ONeg; OStrLen; OShow; OEscape; OJoin; OParseInt; OChars; OLower; OUpper; OSha256; OCharLen; OFromByte; ORev].
Definition unop_code (o : unop) : Z :=
  match o with
  | ONot => 0 | ONeg => 1 | OStrLen => 2 | OShow => 3 | OEscape => 4 | OJoin => 5 | OParseInt => 6
  | OChars => 7 | OLower => 8 | OUpper => 9 | OSha256 => 10 | OCharLen => 11 | OFromByte => 12 | ORev => 13
  end.
Lemma unop_cd : forall o, enum_of unops (CdInt (unop_code o)) = Some o.
Proof. destruct o; reflexivity. Qed.

Definition binops : list binop :=
  [OAdd; OSub; OMul; ODiv; OMod; OLt; OLe; OEq; OAnd; OOr; OConcat; OPrefix; OHmac; OPwHash;
   OSlice; OByte; OFind; OSplit; ORepeat; OSliceChars].
Definition binop_code (o : binop) : Z :=
  match o with
  | OAdd => 0 | OSub => 1 | OMul => 2 | ODiv => 3 | OMod => 4 | OLt => 5 | OLe => 6 | OEq => 7
  | OAnd => 8 | OOr => 9 | OConcat => 10 | OPrefix => 11 | OHmac => 12 | OPwHash => 13
  | OSlice => 14 | OByte => 15 | OFind => 16 | OSplit => 17 | ORepeat => 18 | OSliceChars => 19
  end.
Lemma binop_cd : forall o, enum_of binops (CdInt (binop_code o)) = Some o.
Proof. destruct o; reflexivity. Qed.

Fixpoint expr_to_cd (e : expr) : cdtree :=
  match e with
  | EVar x => CdNode 0 [CdStr x]
  | EConst v t => CdNode 1 [value_to_cd v; ty_to_cd t]
  | EUn o a => CdNode 2 [CdInt (unop_code o); expr_to_cd a]
  | EBin o a b => CdNode 3 [CdInt (binop_code o); expr_to_cd a; expr_to_cd b]
  | EPair a b => CdNode 4 [expr_to_cd a; expr_to_cd b]
  | EFst a => CdNode 5 [expr_to_cd a]
  | ESnd a => CdNode 6 [expr_to_cd a]
  | EInl t a => CdNode 7 [ty_to_cd t; expr_to_cd a]
  | EInr t a => CdNode 8 [ty_to_cd t; expr_to_cd a]
  | ECase a x l y r => CdNode 9 [expr_to_cd a; CdStr x; expr_to_cd l; CdStr y; expr_to_cd r]
  | EIf c a b => CdNode 10 [expr_to_cd c; expr_to_cd a; expr_to_cd b]
  | ELet x a b => CdNode 11 [CdStr x; expr_to_cd a; expr_to_cd b]
  | ENil t => CdNode 12 [ty_to_cd t]
  | ECons h t => CdNode 13 [expr_to_cd h; expr_to_cd t]
  | EFold l i x acc b => CdNode 14 [expr_to_cd l; expr_to_cd i; CdStr x; CdStr acc; expr_to_cd b]
  end.

Fixpoint expr_of_cd (t : cdtree) : option expr :=
  match t with
  | CdNode tag [k1] =>
      if Z.eqb tag 0 then match o_str k1 with Some x => Some (EVar x) | None => None end
      else if Z.eqb tag 5 then match expr_of_cd k1 with Some a => Some (EFst a) | None => None end
      else if Z.eqb tag 6 then match expr_of_cd k1 with Some a => Some (ESnd a) | None => None end
      else if Z.eqb tag 12 then match ty_of_cd k1 with Some u => Some (ENil u) | None => None end
      else None
  | CdNode tag [k1; k2] =>
      if Z.eqb tag 1 then
        match value_of_cd k1, ty_of_cd k2 with Some v, Some u => Some (EConst v u) | _, _ => None end
      else if Z.eqb tag 2 then
        match enum_of unops k1, expr_of_cd k2 with Some o, Some a => Some (EUn o a) | _, _ => None end
      else if Z.eqb tag 4 then
        match expr_of_cd k1, expr_of_cd k2 with Some a, Some b => Some (EPair a b) | _, _ => None end
      else if Z.eqb tag 7 then
        match ty_of_cd k1, expr_of_cd k2 with Some u, Some a => Some (EInl u a) | _, _ => None end
      else if Z.eqb tag 8 then
        match ty_of_cd k1, expr_of_cd k2 with Some u, Some a => Some (EInr u a) | _, _ => None end
      else if Z.eqb tag 13 then
        match expr_of_cd k1, expr_of_cd k2 with Some a, Some b => Some (ECons a b) | _, _ => None end
      else None
  | CdNode tag [k1; k2; k3] =>
      if Z.eqb tag 3 then
        match enum_of binops k1, expr_of_cd k2, expr_of_cd k3 with
        | Some o, Some a, Some b => Some (EBin o a b) | _, _, _ => None end
      else if Z.eqb tag 10 then
        match expr_of_cd k1, expr_of_cd k2, expr_of_cd k3 with
        | Some c, Some a, Some b => Some (EIf c a b) | _, _, _ => None end
      else if Z.eqb tag 11 then
        match o_str k1, expr_of_cd k2, expr_of_cd k3 with
        | Some x, Some a, Some b => Some (ELet x a b) | _, _, _ => None end
      else None
  | CdNode tag [k1; k2; k3; k4; k5] =>
      if Z.eqb tag 9 then
        match expr_of_cd k1, o_str k2, expr_of_cd k3, o_str k4, expr_of_cd k5 with
        | Some a, Some x, Some l, Some y, Some r => Some (ECase a x l y r) | _, _, _, _, _ => None end
      else if Z.eqb tag 14 then
        match expr_of_cd k1, expr_of_cd k2, o_str k3, o_str k4, expr_of_cd k5 with
        | Some l, Some i, Some x, Some acc, Some b => Some (EFold l i x acc b) | _, _, _, _, _ => None end
      else None
  | _ => None
  end.

Lemma expr_cd : forall e, expr_of_cd (expr_to_cd e) = Some e.
Proof.
  induction e; simpl;
    rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3, ?value_cd, ?ty_cd, ?unop_cd, ?binop_cd; reflexivity.
Qed.

Definition exprs_to_cd (l : list expr) : cdtree := t_list expr_to_cd l.
Definition exprs_of_cd (t : cdtree) : option (list expr) := o_list expr_of_cd t.
#[local] Arguments exprs_of_cd t : simpl never.
#[local] Arguments exprs_to_cd _ : simpl never.

Definition pat_to_cd (p : pat) : cdtree :=
  match p with
  | PVar x => CdNode 0 [CdStr x]
  | PWild => CdNode 1 []
  | PConst v => CdNode 2 [value_to_cd v]
  end.
Definition pat_of_cd (t : cdtree) : option pat :=
  match t with
  | CdNode tag [] => if Z.eqb tag 1 then Some PWild else None
  | CdNode tag [k] =>
      if Z.eqb tag 0 then match o_str k with Some x => Some (PVar x) | None => None end
      else if Z.eqb tag 2 then match value_of_cd k with Some v => Some (PConst v) | None => None end
      else None
  | _ => None
  end.
Lemma pat_cd : forall p, pat_of_cd (pat_to_cd p) = Some p.
Proof. destruct p; simpl; rewrite ?value_cd; reflexivity. Qed.
#[local] Arguments pat_of_cd t : simpl never.
#[local] Arguments pat_to_cd _ : simpl never.

Definition literal_to_cd (l : literal) : cdtree :=
  match l with
  | LPos r ps => CdNode 0 [CdStr r; t_list pat_to_cd ps]
  | LNeg r ps => CdNode 1 [CdStr r; t_list pat_to_cd ps]
  | LBind x e => CdNode 2 [CdStr x; expr_to_cd e]
  | LGuard e => CdNode 3 [expr_to_cd e]
  | LIn x e => CdNode 4 [CdStr x; expr_to_cd e]
  end.
Definition literal_of_cd (t : cdtree) : option literal :=
  match t with
  | CdNode tag [k] => if Z.eqb tag 3 then match expr_of_cd k with Some e => Some (LGuard e) | None => None end else None
  | CdNode tag [k1; k2] =>
      if Z.eqb tag 0 then match o_str k1, o_list pat_of_cd k2 with Some r, Some ps => Some (LPos r ps) | _, _ => None end
      else if Z.eqb tag 1 then match o_str k1, o_list pat_of_cd k2 with Some r, Some ps => Some (LNeg r ps) | _, _ => None end
      else if Z.eqb tag 2 then match o_str k1, expr_of_cd k2 with Some x, Some e => Some (LBind x e) | _, _ => None end
      else if Z.eqb tag 4 then match o_str k1, expr_of_cd k2 with Some x, Some e => Some (LIn x e) | _, _ => None end
      else None
  | _ => None
  end.
Lemma literal_cd : forall l, literal_of_cd (literal_to_cd l) = Some l.
Proof.
  destruct l; simpl; rewrite ?expr_cd; try reflexivity;
    rewrite (list_cd_all _ pat_to_cd pat_of_cd ps pat_cd); reflexivity.
Qed.
#[local] Arguments literal_of_cd t : simpl never.
#[local] Arguments literal_to_cd _ : simpl never.

Definition when_to_cd (w : when) : cdtree := CdInt (match w with Now => 0 | Next => 1 end)%Z.
Definition when_of_cd (t : cdtree) : option when := enum_of [Now; Next] t.
Lemma when_cd : forall w, when_of_cd (when_to_cd w) = Some w.
Proof. destruct w; reflexivity. Qed.
#[local] Arguments when_of_cd t : simpl never.
#[local] Arguments when_to_cd _ : simpl never.

Definition rule_to_cd (r : rule) : cdtree :=
  CdNode 0 [CdStr (head r); t_list expr_to_cd (head_args r); when_to_cd (rwhen r);
            t_list literal_to_cd (body r); t_opt expr_to_cd (ragg r)].
Definition rule_of_cd (t : cdtree) : option rule :=
  match t with
  | CdNode tag [a; b; c; d; e] =>
      if Z.eqb tag 0 then
        match o_str a, o_list expr_of_cd b, when_of_cd c, o_list literal_of_cd d, o_opt expr_of_cd e with
        | Some h, Some args, Some w, Some bd, Some ag => Some (mkRuleA h args w bd ag)
        | _, _, _, _, _ => None
        end
      else None
  | _ => None
  end.
Lemma rule_cd : forall r, rule_of_cd (rule_to_cd r) = Some r.
Proof.
  intros [h args w bd ag]. unfold rule_to_cd, rule_of_cd. cbn [head head_args rwhen body ragg].
  rewrite (list_cd_all _ expr_to_cd expr_of_cd args expr_cd), when_cd,
    (list_cd_all _ literal_to_cd literal_of_cd bd literal_cd), (opt_cd _ expr_to_cd expr_of_cd ag expr_cd).
  reflexivity.
Qed.

Definition rules_to_cd (l : list rule) : cdtree := t_list rule_to_cd l.
Definition rules_of_cd (t : cdtree) : option (list rule) := o_list rule_of_cd t.
Lemma rules_cd : forall l, rules_of_cd (rules_to_cd l) = Some l.
Proof. intros l. apply list_cd_all, rule_cd. Qed.
#[local] Arguments rules_of_cd t : simpl never.
#[local] Arguments rules_to_cd _ : simpl never.

Definition role_to_cd (r : role) : cdtree :=
  CdInt (match r with Input => 0 | State => 1 | Derived => 2 | Output => 3 end)%Z.
Definition role_of_cd (t : cdtree) : option role := enum_of [Input; State; Derived; Output] t.
Lemma role_cd : forall r, role_of_cd (role_to_cd r) = Some r.
Proof. destruct r; reflexivity. Qed.
#[local] Arguments role_of_cd t : simpl never.
#[local] Arguments role_to_cd _ : simpl never.

Definition reldecl_to_cd (d : reldecl) : cdtree :=
  CdNode 0 [CdStr (rname d); tys_to_cd (rcols d); role_to_cd (rrole d)].
Definition reldecl_of_cd (t : cdtree) : option reldecl :=
  match t with
  | CdNode tag [a; b; c] =>
      if Z.eqb tag 0 then
        match o_str a, tys_of_cd b, role_of_cd c with
        | Some n, Some ts, Some r => Some (mkDecl n ts r) | _, _, _ => None end
      else None
  | _ => None
  end.
Lemma reldecl_cd : forall d, reldecl_of_cd (reldecl_to_cd d) = Some d.
Proof. intros [n ts r]. unfold reldecl_to_cd, reldecl_of_cd. simpl. rewrite tys_cd, role_cd. reflexivity. Qed.
#[local] Arguments reldecl_of_cd t : simpl never.
#[local] Arguments reldecl_to_cd _ : simpl never.

Definition prog_to_cd (p : prog) : cdtree :=
  CdNode 0 [t_list reldecl_to_cd (decls p); t_list rules_to_cd (strata p); rules_to_cd (next_rules p)].
Definition prog_of_cd (t : cdtree) : option prog :=
  match t with
  | CdNode tag [a; b; c] =>
      if Z.eqb tag 0 then
        match o_list reldecl_of_cd a, o_list rules_of_cd b, rules_of_cd c with
        | Some ds, Some ss, Some ns => Some (mkProg ds ss ns) | _, _, _ => None end
      else None
  | _ => None
  end.
Theorem prog_cd : forall p, prog_of_cd (prog_to_cd p) = Some p.
Proof.
  intros [ds ss ns]. unfold prog_to_cd, prog_of_cd. cbn [decls strata next_rules].
  rewrite (list_cd_all _ reldecl_to_cd reldecl_of_cd ds reldecl_cd),
    (list_cd_all _ rules_to_cd rules_of_cd ss rules_cd), rules_cd.
  reflexivity.
Qed.

(** ** Properties *)

Fixpoint pf_to_cd (f : pf) : cdtree :=
  match f with
  | PfGuard e => CdNode 0 [expr_to_cd e]
  | PfAtom r ps => CdNode 1 [CdStr r; t_list pat_to_cd ps]
  | PfAnd a b => CdNode 2 [pf_to_cd a; pf_to_cd b]
  | PfOr a b => CdNode 3 [pf_to_cd a; pf_to_cd b]
  end.
Fixpoint pf_of_cd (t : cdtree) : option pf :=
  match t with
  | CdNode tag [k] => if Z.eqb tag 0 then match expr_of_cd k with Some e => Some (PfGuard e) | None => None end else None
  | CdNode tag [k1; k2] =>
      if Z.eqb tag 1 then match o_str k1, o_list pat_of_cd k2 with Some r, Some ps => Some (PfAtom r ps) | _, _ => None end
      else if Z.eqb tag 2 then match pf_of_cd k1, pf_of_cd k2 with Some a, Some b => Some (PfAnd a b) | _, _ => None end
      else if Z.eqb tag 3 then match pf_of_cd k1, pf_of_cd k2 with Some a, Some b => Some (PfOr a b) | _, _ => None end
      else None
  | _ => None
  end.
Lemma pf_cd : forall f, pf_of_cd (pf_to_cd f) = Some f.
Proof.
  induction f; simpl; rewrite ?expr_cd, ?IHf1, ?IHf2; try reflexivity.
  rewrite (list_cd_all _ pat_to_cd pat_of_cd ps pat_cd). reflexivity.
Qed.

Definition prop_to_cd (p : prop) : cdtree := CdNode 0 [t_list CdStr (pvars p); pf_to_cd (pbody p)].
Definition prop_of_cd (t : cdtree) : option prop :=
  match t with
  | CdNode tag [a; b] =>
      if Z.eqb tag 0 then match o_list o_str a, pf_of_cd b with Some vs, Some f => Some (mkProp vs f) | _, _ => None end
      else None
  | _ => None
  end.
Lemma prop_cd : forall p, prop_of_cd (prop_to_cd p) = Some p.
Proof.
  intros [vs f]. unfold prop_to_cd, prop_of_cd. cbn [pvars pbody].
  rewrite (list_cd_all _ CdStr o_str vs (fun _ => eq_refl)), pf_cd. reflexivity.
Qed.
#[local] Arguments prop_of_cd t : simpl never.
#[local] Arguments prop_to_cd _ : simpl never.

Definition props_to_cd (I : props) : cdtree := t_list (t_pair CdStr prop_to_cd) I.
Definition props_of_cd (t : cdtree) : option props := o_list (o_pair o_str prop_of_cd) t.
Theorem props_cd : forall I, props_of_cd (props_to_cd I) = Some I.
Proof. intros I. apply list_cd_all. intros x. apply pair_cd; [reflexivity | apply prop_cd]. Qed.
#[local] Arguments props_of_cd t : simpl never.
#[local] Arguments props_to_cd _ : simpl never.

(** ** Schemas and events *)

Definition jstep_to_cd (s : jstep) : cdtree :=
  match s with JKey k => CdNode 0 [CdStr k] | JIdx i => CdNode 1 [t_nat i] | JParse => CdNode 2 [] end.
Definition jstep_of_cd (t : cdtree) : option jstep :=
  match t with
  | CdNode tag [] => if Z.eqb tag 2 then Some JParse else None
  | CdNode tag [k] =>
      if Z.eqb tag 0 then match o_str k with Some s => Some (JKey s) | None => None end
      else if Z.eqb tag 1 then match o_nat k with Some i => Some (JIdx i) | None => None end
      else None
  | _ => None
  end.
Lemma jstep_cd : forall s, jstep_of_cd (jstep_to_cd s) = Some s.
Proof. destruct s; simpl; rewrite ?nat_cd; reflexivity. Qed.
#[local] Arguments jstep_of_cd t : simpl never.
#[local] Arguments jstep_to_cd _ : simpl never.

Definition jpath_to_cd (p : jpath) : cdtree := t_list jstep_to_cd p.
Definition jpath_of_cd (t : cdtree) : option jpath := o_list jstep_of_cd t.
Lemma jpath_cd : forall p, jpath_of_cd (jpath_to_cd p) = Some p.
Proof. intros p. apply list_cd_all, jstep_cd. Qed.
#[local] Arguments jpath_of_cd t : simpl never.
#[local] Arguments jpath_to_cd _ : simpl never.

Definition jshape_to_cd (s : jshape) : cdtree :=
  match s with
  | JScalar t => CdNode 0 [ty_to_cd t]
  | JList parts => CdNode 1 [t_list (t_pair jpath_to_cd ty_to_cd) parts]
  end.
Definition jshape_of_cd (t : cdtree) : option jshape :=
  match t with
  | CdNode tag [k] =>
      if Z.eqb tag 0 then match ty_of_cd k with Some u => Some (JScalar u) | None => None end
      else if Z.eqb tag 1 then
        match o_list (o_pair jpath_of_cd ty_of_cd) k with Some ps => Some (JList ps) | None => None end
      else None
  | _ => None
  end.
Lemma jshape_cd : forall s, jshape_of_cd (jshape_to_cd s) = Some s.
Proof.
  destruct s; simpl; rewrite ?ty_cd; try reflexivity.
  rewrite (list_cd_all _ (t_pair jpath_to_cd ty_to_cd) (o_pair jpath_of_cd ty_of_cd) parts).
  - reflexivity.
  - intros x. apply pair_cd; [apply jpath_cd | apply ty_cd].
Qed.
#[local] Arguments jshape_of_cd t : simpl never.
#[local] Arguments jshape_to_cd _ : simpl never.

Definition named_tys_to_cd (l : list (string * list ty)) : cdtree := t_list (t_pair CdStr tys_to_cd) l.
Definition named_tys_of_cd (t : cdtree) : option (list (string * list ty)) := o_list (o_pair o_str tys_of_cd) t.
Lemma named_tys_cd : forall l, named_tys_of_cd (named_tys_to_cd l) = Some l.
Proof. intros l. apply list_cd_all. intros x. apply pair_cd; [reflexivity | apply tys_cd]. Qed.
#[local] Arguments named_tys_of_cd t : simpl never.
#[local] Arguments named_tys_to_cd _ : simpl never.

Definition json_spec_to_cd (j : string * (string * list (jpath * jshape))) : cdtree :=
  t_pair CdStr (t_pair CdStr (t_list (t_pair jpath_to_cd jshape_to_cd))) j.
Definition json_spec_of_cd (t : cdtree) : option (string * (string * list (jpath * jshape))) :=
  o_pair o_str (o_pair o_str (o_list (o_pair jpath_of_cd jshape_of_cd))) t.
Lemma json_spec_cd : forall j, json_spec_of_cd (json_spec_to_cd j) = Some j.
Proof.
  intros j. apply pair_cd; [reflexivity |]. apply pair_cd; [reflexivity |].
  apply list_cd_all. intros x. apply pair_cd; [apply jpath_cd | apply jshape_cd].
Qed.
#[local] Arguments json_spec_of_cd t : simpl never.
#[local] Arguments json_spec_to_cd _ : simpl never.

Definition schema_to_cd (s : schema) : cdtree :=
  CdNode 0 [named_tys_to_cd (msgs s); named_tys_to_cd (exts s); props_to_cd (contract s);
            t_list json_spec_to_cd (jsons s)].
Definition schema_of_cd (t : cdtree) : option schema :=
  match t with
  | CdNode tag [a; b; c; d] =>
      if Z.eqb tag 0 then
        match named_tys_of_cd a, named_tys_of_cd b, props_of_cd c, o_list json_spec_of_cd d with
        | Some m, Some e, Some k, Some j => Some {| msgs := m; exts := e; contract := k; jsons := j |}
        | _, _, _, _ => None
        end
      else None
  | _ => None
  end.
Theorem schema_cd : forall s, schema_of_cd (schema_to_cd s) = Some s.
Proof.
  intros [m e k j]. unfold schema_to_cd, schema_of_cd. cbn [msgs exts contract jsons].
  rewrite !named_tys_cd, props_cd, (list_cd_all _ json_spec_to_cd json_spec_of_cd j json_spec_cd).
  reflexivity.
Qed.

Definition hdrs_to_cd (h : list (string * string)) : cdtree := t_list (t_pair CdStr CdStr) h.
Definition hdrs_of_cd (t : cdtree) : option (list (string * string)) := o_list (o_pair o_str o_str) t.
Lemma hdrs_cd : forall h, hdrs_of_cd (hdrs_to_cd h) = Some h.
Proof. intros h. apply list_cd_all. intros x. apply pair_cd; reflexivity. Qed.
#[local] Arguments hdrs_of_cd t : simpl never.
#[local] Arguments hdrs_to_cd _ : simpl never.

Definition event_to_cd (e : event) : cdtree :=
  match e with
  | EvHttp rid tm meth target ctype bdy hdrs rnd =>
      CdNode 0 [CdInt rid; CdInt tm; CdStr meth; CdStr target; CdStr ctype; CdStr bdy; hdrs_to_cd hdrs; CdStr rnd]
  | EvBoot rid tm => CdNode 1 [CdInt rid; CdInt tm]
  | EvClock rid tm => CdNode 2 [CdInt rid; CdInt tm]
  | EvWsOpen rid tm conn => CdNode 3 [CdInt rid; CdInt tm; CdInt conn]
  | EvWsMsg rid tm conn text => CdNode 4 [CdInt rid; CdInt tm; CdInt conn; CdStr text]
  | EvWsClose rid tm conn => CdNode 5 [CdInt rid; CdInt tm; CdInt conn]
  | EvExtern rid tm text => CdNode 6 [CdInt rid; CdInt tm; CdStr text]
  end.
Definition event_of_cd (t : cdtree) : option event :=
  match t with
  | CdNode tag [a; b; c; d; e; f; g; h] =>
      if Z.eqb tag 0 then
        match o_int a, o_int b, o_str c, o_str d, o_str e, o_str f, hdrs_of_cd g, o_str h with
        | Some rid, Some tm, Some meth, Some target, Some ctype, Some bdy, Some hdrs, Some rnd =>
            Some (EvHttp rid tm meth target ctype bdy hdrs rnd)
        | _, _, _, _, _, _, _, _ => None
        end
      else None
  | CdNode tag [a; b] =>
      match o_int a, o_int b with
      | Some rid, Some tm =>
          if Z.eqb tag 1 then Some (EvBoot rid tm) else if Z.eqb tag 2 then Some (EvClock rid tm) else None
      | _, _ => None
      end
  | CdNode tag [a; b; c] =>
      if Z.eqb tag 3 then
        match o_int a, o_int b, o_int c with Some rid, Some tm, Some conn => Some (EvWsOpen rid tm conn) | _, _, _ => None end
      else if Z.eqb tag 5 then
        match o_int a, o_int b, o_int c with Some rid, Some tm, Some conn => Some (EvWsClose rid tm conn) | _, _, _ => None end
      else if Z.eqb tag 6 then
        match o_int a, o_int b, o_str c with Some rid, Some tm, Some text => Some (EvExtern rid tm text) | _, _, _ => None end
      else None
  | CdNode tag [a; b; c; d] =>
      if Z.eqb tag 4 then
        match o_int a, o_int b, o_int c, o_str d with
        | Some rid, Some tm, Some conn, Some text => Some (EvWsMsg rid tm conn text) | _, _, _, _ => None end
      else None
  | _ => None
  end.
Theorem event_cd : forall e, event_of_cd (event_to_cd e) = Some e.
Proof. destruct e; simpl; rewrite ?hdrs_cd; reflexivity. Qed.
