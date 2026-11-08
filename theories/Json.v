(** * JSON replies, decoded into typed fields.

    A [to net] contract can say what its reply holds:

      to net answer(question: str) post "https://..." ... reply json(text: str, tokens: int).

    and a reply with a 2xx status whose body is a JSON object with those
    fields, of those types, comes to the program as one more input fact,
    [answer_data(rid, ..., text, tokens)] ([Platform.ext_facts]). This file
    is the decoder: a JSON parser over the body's characters ([jparse], into
    a [json] tree) and the reading of the declared fields from the object
    ([json_get]).

    Main results:
    - [json_get_typed]: the values have the declared types.
    - [json_get_spec]: [json_get] gives exactly the declared fields' values
      of the object the body parses to: each field appears in it once (a
      field given twice is no reply data at all), and its JSON value is of
      the field's type (an int field takes an integer literal: [3], [-0],
      not [3.0] or [3e0]).
    - [json_get_enc]: the canonical encoding of any typed record
      ([json_enc]: no spaces; in strings, the quote, the backslash and
      control characters escaped) decodes to that record.

    The parser follows RFC 8259: whitespace between tokens, every escape
    ([\uXXXX] with surrogate pairs, as UTF-8; a lone surrogate is refused),
    no control characters in strings, numbers with fractions and exponents,
    and nesting. The platform keeps a decoded string only if it is UTF-8
    ([Platform.text_ok]). [runtime/test/json_agrees.ml] checks the extracted
    decoder against Python's [json] module on random documents. *)

From Stdlib Require Import ZArith String Ascii List Bool Lia Arith.
From OC Require Import Types Expr Protocol.
Import ListNotations.

Inductive json : Type :=
| JNull
| JBool (b : bool)
| JNum (z : option Z) (* [Some z] for an integer literal; [None] for one with a fraction or exponent *)
| JStr (s : string)
| JArr (l : list json)
| JObj (l : list (string * json)).

(** ** Characters *)

Definition is_ws (c : ascii) : bool :=
  ceq c " "%char || ceq c (ascii_of_nat 9) || ceq c (ascii_of_nat 10) || ceq c (ascii_of_nat 13).

Fixpoint ws (l : list ascii) : list ascii :=
  match l with c :: r => if is_ws c then ws r else l | [] => [] end.

(** Code points are [Z]s: a hex escape's value is up to 65535. *)
Local Open Scope Z_scope.

Definition code (c : ascii) : Z := Z.of_nat (nat_of_ascii c).

Definition hexv (c : ascii) : option Z :=
  let n := code c in
  if (48 <=? n) && (n <=? 57) then Some (n - 48)
  else if (97 <=? n) && (n <=? 102) then Some (n - 87)
  else if (65 <=? n) && (n <=? 70) then Some (n - 55)
  else None.

Definition hex4 (a b c d : ascii) : option Z :=
  match hexv a, hexv b, hexv c, hexv d with
  | Some w, Some x, Some y, Some z => Some (4096 * w + 256 * x + 16 * y + z)
  | _, _, _, _ => None
  end.

Definition byte (z : Z) : ascii := ascii_of_nat (Z.to_nat z).

(** A code point as UTF-8 bytes. *)
Definition utf8_of (cp : Z) : list ascii :=
  if cp <? 128 then [byte cp]
  else if cp <? 2048 then [byte (192 + cp / 64); byte (128 + cp mod 64)]
  else if cp <? 65536 then [byte (224 + cp / 4096); byte (128 + (cp / 64) mod 64); byte (128 + cp mod 64)]
  else [byte (240 + cp / 262144); byte (128 + (cp / 4096) mod 64); byte (128 + (cp / 64) mod 64); byte (128 + cp mod 64)].

Definition simple_esc (c : ascii) : option ascii :=
  if ceq c """" then Some """"%char
  else if ceq c "\" then Some "\"%char
  else if ceq c "/" then Some "/"%char
  else if ceq c "b" then Some (ascii_of_nat 8)
  else if ceq c "f" then Some (ascii_of_nat 12)
  else if ceq c "n" then Some (ascii_of_nat 10)
  else if ceq c "r" then Some (ascii_of_nat 13)
  else if ceq c "t" then Some (ascii_of_nat 9)
  else None.

Definition cons_all (p : list ascii) (o : option (list ascii * list ascii)) : option (list ascii * list ascii) :=
  match o with Some (s, r) => Some (p ++ s, r) | None => None end.

Definition high (cp : Z) : bool := (55296 <=? cp) && (cp <=? 56319).
Definition low (cp : Z) : bool := (56320 <=? cp) && (cp <=? 57343).

Local Close Scope Z_scope.

(** A string's characters after its opening quote: its bytes, and what
    follows the closing quote. *)
Fixpoint pstr (l : list ascii) : option (list ascii * list ascii) :=
  match l with
  | [] => None
  | c :: r =>
      if ceq c """" then Some ([], r)
      else if ceq c "\" then
        match r with
        | e :: r1 =>
            match simple_esc e with
            | Some b => cons_all [b] (pstr r1)
            | None =>
                if ceq e "u" then
                  match r1 with
                  | h1 :: h2 :: h3 :: h4 :: r2 =>
                      match hex4 h1 h2 h3 h4 with
                      | Some cp =>
                          if high cp then
                            match r2 with
                            | b1 :: b2 :: k1 :: k2 :: k3 :: k4 :: r3 =>
                                if ceq b1 "\" && ceq b2 "u" then
                                  match hex4 k1 k2 k3 k4 with
                                  | Some lo =>
                                      if low lo then cons_all (utf8_of (65536 + (cp - 55296) * 1024 + (lo - 56320))%Z) (pstr r3)
                                      else None
                                  | None => None
                                  end
                                else None
                            | _ => None
                            end
                          else if low cp then None
                          else cons_all (utf8_of cp) (pstr r2)
                      | None => None
                      end
                  | _ => None
                  end
                else None
            end
        | [] => None
        end
      else if Nat.ltb (nat_of_ascii c) 32 then None
      else cons_all [c] (pstr r)
  end.

(** ** Numbers *)

(** The integer part: an optional minus sign, then 0 or digits that do not
    start with 0 ([Protocol.dec_nat]); minus 0 is 0. *)
Definition int_part (l : list ascii) : option (Z * list ascii) :=
  match l with
  | c :: r =>
      if ceq c "-" then match dec_nat r with Some (z, rest) => Some ((- z)%Z, rest) | None => None end
      else dec_nat l
  | [] => None
  end.

Definition digits1 (l : list ascii) : option (list ascii) :=
  let (ds, rest) := take_digits l in match ds with [] => None | _ => Some rest end.

(** A fraction and an exponent, if any; [true] if there were neither. *)
Definition frac_exp (l : list ascii) : option (bool * list ascii) :=
  let after_frac :=
    match l with
    | c :: r => if ceq c "." then match digits1 r with Some r' => Some (false, r') | None => None end else Some (true, l)
    | [] => Some (true, l)
    end
  in
  match after_frac with
  | Some (isint, l2) =>
      match l2 with
      | c :: r =>
          if ceq c "e" || ceq c "E" then
            let r' := match r with s :: r2 => if ceq s "+" || ceq s "-" then r2 else r | [] => r end in
            match digits1 r' with Some r3 => Some (false, r3) | None => None end
          else Some (isint, l2)
      | [] => Some (isint, l2)
      end
  | None => None
  end.

Definition pnum (l : list ascii) : option (json * list ascii) :=
  match int_part l with
  | Some (z, r) =>
      match frac_exp r with
      | Some (true, r') => Some (JNum (Some z), r')
      | Some (false, r') => Some (JNum None, r')
      | None => None
      end
  | None => None
  end.

Fixpoint lit (w l : list ascii) : option (list ascii) :=
  match w, l with
  | [], _ => Some l
  | a :: w', c :: l' => if ceq a c then lit w' l' else None
  | _ :: _, [] => None
  end.

(** ** Values

    [n] bounds the depth of the parse: each call takes one from it, and each
    consumes at least one character, so the length of the text is enough. *)
Definition opens (c : ascii) : bool :=
  ceq c "{" || ceq c "[" || ceq c """" || ceq c "t" || ceq c "f" || ceq c "n".

Fixpoint pv (n : nat) (l : list ascii) {struct n} : option (json * list ascii) :=
  match n with
  | O => None
  | S n =>
      match ws l with
      | c :: r =>
          if opens c then
            if ceq c "{" then
              match ws r with
              | d :: r' => if ceq d "}" then Some (JObj [], r') else pmem n (d :: r') []
              | [] => None
              end
            else if ceq c "[" then
              match ws r with
              | d :: r' => if ceq d "]" then Some (JArr [], r') else pel n (d :: r') []
              | [] => None
              end
            else if ceq c """" then
              match pstr r with Some (s, r') => Some (JStr (string_of_list_ascii s), r') | None => None end
            else if ceq c "t" then
              match lit ["r"; "u"; "e"]%char r with Some r' => Some (JBool true, r') | None => None end
            else if ceq c "f" then
              match lit ["a"; "l"; "s"; "e"]%char r with Some r' => Some (JBool false, r') | None => None end
            else
              match lit ["u"; "l"; "l"]%char r with Some r' => Some (JNull, r') | None => None end
          else pnum (c :: r)
      | [] => None
      end
  end
with pel (n : nat) (l : list ascii) (acc : list json) {struct n} : option (json * list ascii) :=
  match n with
  | O => None
  | S n =>
      match pv n l with
      | Some (v, r) =>
          match ws r with
          | c :: r' =>
              if ceq c "," then pel n r' (v :: acc)
              else if ceq c "]" then Some (JArr (rev (v :: acc)), r')
              else None
          | [] => None
          end
      | None => None
      end
  end
with pmem (n : nat) (l : list ascii) (acc : list (string * json)) {struct n} : option (json * list ascii) :=
  match n with
  | O => None
  | S n =>
      match ws l with
      | c :: r =>
          if ceq c """" then
            match pstr r with
            | Some (k, r1) =>
                match ws r1 with
                | d :: r2 =>
                    if ceq d ":" then
                      match pv n r2 with
                      | Some (v, r3) =>
                          match ws r3 with
                          | e :: r4 =>
                              if ceq e "," then pmem n r4 ((string_of_list_ascii k, v) :: acc)
                              else if ceq e "}" then Some (JObj (rev ((string_of_list_ascii k, v) :: acc)), r4)
                              else None
                          | [] => None
                          end
                      | None => None
                      end
                    else None
                | [] => None
                end
            | None => None
            end
          else None
      | [] => None
      end
  end.

Definition jparse (s : string) : option json :=
  let l := L s in
  match pv (S (length l)) l with
  | Some (j, r) => match ws r with [] => Some j | _ => None end
  | None => None
  end.

(** ** Reading the declared fields *)

Definition jval (t : ty) (j : json) : option value :=
  match t, j with
  | TInt, JNum (Some z) => Some (VInt z)
  | TStr, JStr s => Some (VStr s)
  | TBool, JBool b => Some (VBool b)
  | _, _ => None
  end.

Definition named (f : string) (kvs : list (string * json)) : list (string * json) :=
  filter (fun kv => String.eqb (fst kv) f) kvs.

Fixpoint json_fields (fs : list (string * ty)) (kvs : list (string * json)) : option (list value) :=
  match fs with
  | [] => Some []
  | (f, t) :: fs' =>
      match named f kvs with
      | [(_, j)] =>
          match jval t j, json_fields fs' kvs with
          | Some v, Some vs => Some (v :: vs)
          | _, _ => None
          end
      | _ => None
      end
  end.

Definition json_get (fs : list (string * ty)) (s : string) : option (list value) :=
  match jparse s with Some (JObj kvs) => json_fields fs kvs | _ => None end.

(** ** Reading fields by path

    A declared field names where its value is in the body: a path of object
    keys and array indices, [choices[0].message.content]. A plain field [f]
    is the path [[JKey f]]. A key is followed only when the object has it
    exactly once (as [named] asks of a flat field), an index only when the
    array is that long.

    What a path finds is read at the field's shape: a scalar of the declared
    type ([JScalar t], by [jval]: an object or array where a scalar is
    declared gives nothing, as a wrong type does), or an array ([JList
    parts]): a list, one element per element of the array, each read by the
    parts, paths into the element with scalar types. One part gives the
    element's value itself (the path [[]], or any path into it); several
    give a right-nested tuple, as [(a, b, c)] is [(a, (b, c))]. Every
    element must read, or the field gives nothing. *)
Inductive jstep : Type :=
| JKey (k : string)
| JIdx (i : nat)
| JParse. (* the value is a string holding JSON (a tool call's arguments): parse it and go on *)

Definition jpath := list jstep.

Inductive jshape : Type :=
| JScalar (t : ty)
| JList (parts : list (jpath * ty)).

Fixpoint jget (p : jpath) (j : json) : option json :=
  match p with
  | [] => Some j
  | JKey k :: p' =>
      match j with
      | JObj kvs => match named k kvs with [(_, j')] => jget p' j' | _ => None end
      | _ => None
      end
  | JIdx i :: p' =>
      match j with
      | JArr l => match nth_error l i with Some j' => jget p' j' | None => None end
      | _ => None
      end
  | JParse :: p' =>
      match j with
      | JStr s => match jparse s with Some j' => jget p' j' | None => None end
      | _ => None
      end
  end.

(** The type and the value of a tuple of parts: one part is the part itself. *)
Fixpoint tuple_ty (ts : list ty) : ty :=
  match ts with [] => TUnit | [t] => t | t :: r => TProd t (tuple_ty r) end.

Fixpoint tuple_val (vs : list value) : value :=
  match vs with [] => VUnit | [v] => v | v :: r => VPair v (tuple_val r) end.

Definition shape_ty (sh : jshape) : ty :=
  match sh with JScalar t => t | JList parts => TList (tuple_ty (map snd parts)) end.

(** The parts of one element, each at its path, of its type. *)
Fixpoint parts_val (parts : list (jpath * ty)) (e : json) : option (list value) :=
  match parts with
  | [] => Some []
  | (p, t) :: r =>
      match jget p e with
      | Some j' =>
          match jval t j', parts_val r e with
          | Some v, Some vs => Some (v :: vs)
          | _, _ => None
          end
      | None => None
      end
  end.

Fixpoint elems_val (parts : list (jpath * ty)) (l : list json) : option (list value) :=
  match l with
  | [] => Some []
  | e :: r =>
      match parts_val parts e, elems_val parts r with
      | Some vs, Some ws => Some (tuple_val vs :: ws)
      | _, _ => None
      end
  end.

Fixpoint list_val (vs : list value) : value :=
  match vs with [] => VNil | v :: r => VCons v (list_val r) end.

Definition shape_val (sh : jshape) (j : json) : option value :=
  match sh with
  | JScalar t => jval t j
  | JList parts =>
      match j with
      | JArr l => match elems_val parts l with Some vs => Some (list_val vs) | None => None end
      | _ => None
      end
  end.

Fixpoint json_paths (fs : list (jpath * jshape)) (j : json) : option (list value) :=
  match fs with
  | [] => Some []
  | (p, sh) :: fs' =>
      match jget p j with
      | Some j' =>
          match shape_val sh j', json_paths fs' j with
          | Some v, Some vs => Some (v :: vs)
          | _, _ => None
          end
      | None => None
      end
  end.

(** The body must still be an object; the paths start from it. *)
Definition json_get_at (fs : list (jpath * jshape)) (s : string) : option (list value) :=
  match jparse s with Some (JObj kvs) => json_paths fs (JObj kvs) | _ => None end.

Definition flat_field (ft : string * ty) : jpath * jshape := ([JKey (fst ft)], JScalar (snd ft)).

Definition field_ty (f : jpath * jshape) : ty := shape_ty (snd f).

(** ** What the decoder gives *)

Lemma jval_typed : forall t j v, jval t j = Some v -> check_value v t = true.
Proof.
  intros t j v H. destruct t; destruct j as [| b | [z|] | s | l | l]; simpl in H; try discriminate;
    injection H as <-; reflexivity.
Qed.

Lemma json_fields_typed : forall fs kvs vs, json_fields fs kvs = Some vs -> check_values vs (map snd fs) = true.
Proof.
  induction fs as [| [f t] fs IH]; intros kvs vs H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct (named f kvs) as [| [k j] [|]]; try discriminate.
    destruct (jval t j) as [v|] eqn:Ev; try discriminate.
    destruct (json_fields fs kvs) as [vs'|] eqn:Ef; try discriminate.
    injection H as <-. simpl. rewrite (jval_typed _ _ _ Ev), (IH _ _ Ef). reflexivity.
Qed.

Theorem json_get_typed : forall fs s vs, json_get fs s = Some vs -> check_values vs (map snd fs) = true.
Proof.
  unfold json_get. intros fs s vs H.
  destruct (jparse s) as [[| | | | | kvs]|]; try discriminate. eapply json_fields_typed; eauto.
Qed.

Lemma parts_val_typed : forall parts e vs, parts_val parts e = Some vs -> check_values vs (map snd parts) = true.
Proof.
  induction parts as [| [p t] parts IH]; intros e vs H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct (jget p e) as [j'|]; try discriminate.
    destruct (jval t j') as [v|] eqn:Ev; try discriminate.
    destruct (parts_val parts e) as [vs'|] eqn:Ef; try discriminate.
    injection H as <-. simpl. rewrite (jval_typed _ _ _ Ev), (IH _ _ Ef). reflexivity.
Qed.

Lemma tuple_val_typed : forall vs ts, check_values vs ts = true -> check_value (tuple_val vs) (tuple_ty ts) = true.
Proof.
  induction vs as [| v r IH]; intros ts H; destruct ts as [| t ts']; simpl in H; try discriminate.
  - reflexivity.
  - apply andb_true_iff in H as [Hv Hr].
    destruct r as [| v2 r2]; destruct ts' as [| t2 ts2]; simpl in Hr; try discriminate.
    + exact Hv.
    + cbn [tuple_val tuple_ty check_value]. rewrite Hv. apply (IH (t2 :: ts2)). exact Hr.
Qed.

Lemma elems_val_typed : forall parts l vs, elems_val parts l = Some vs ->
  Forall (fun v => check_value v (tuple_ty (map snd parts)) = true) vs.
Proof.
  induction l as [| e r IH]; intros vs H; simpl in H.
  - injection H as <-. constructor.
  - destruct (parts_val parts e) as [ps|] eqn:Ep; try discriminate.
    destruct (elems_val parts r) as [ws|] eqn:Er; try discriminate.
    injection H as <-. constructor; [| apply IH; reflexivity].
    apply tuple_val_typed. eapply parts_val_typed. exact Ep.
Qed.

Lemma list_val_typed : forall t vs, Forall (fun v => check_value v t = true) vs -> check_value (list_val vs) (TList t) = true.
Proof.
  intros t vs H. induction H as [| v vs Hv _ IH]; [reflexivity |].
  cbn [list_val check_value]. rewrite Hv. exact IH.
Qed.

Lemma shape_val_typed : forall sh j v, shape_val sh j = Some v -> check_value v (shape_ty sh) = true.
Proof.
  intros [t | parts] j v H; simpl in H.
  - eapply jval_typed. exact H.
  - destruct j as [| | | | l |]; try discriminate.
    destruct (elems_val parts l) as [vs|] eqn:E; try discriminate.
    injection H as <-. simpl. apply list_val_typed. eapply elems_val_typed. exact E.
Qed.

Lemma json_paths_typed : forall fs j vs, json_paths fs j = Some vs -> check_values vs (map field_ty fs) = true.
Proof.
  induction fs as [| [p sh] fs IH]; intros j vs H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct (jget p j) as [j'|]; try discriminate.
    destruct (shape_val sh j') as [v|] eqn:Ev; try discriminate.
    destruct (json_paths fs j) as [vs'|] eqn:Ef; try discriminate.
    injection H as <-. simpl. unfold field_ty at 1. simpl. rewrite (shape_val_typed _ _ _ Ev), (IH _ _ Ef). reflexivity.
Qed.

Theorem json_get_at_typed : forall fs s vs, json_get_at fs s = Some vs -> check_values vs (map field_ty fs) = true.
Proof.
  unfold json_get_at. intros fs s vs H.
  destruct (jparse s) as [[| | | | | kvs]|]; try discriminate. eapply json_paths_typed; eauto.
Qed.

(** What each value is: the body parses to an object, and each field's value
    is what its path finds in it, read at the declared shape. *)
Theorem json_get_at_spec : forall fs s vs, json_get_at fs s = Some vs ->
  exists kvs, jparse s = Some (JObj kvs) /\
    Forall2 (fun ps v => exists j, jget (fst ps) (JObj kvs) = Some j /\ shape_val (snd ps) j = Some v) fs vs.
Proof.
  unfold json_get_at. intros fs s vs H.
  destruct (jparse s) as [[| | | | | kvs]|]; try discriminate. exists kvs. split; [reflexivity |].
  revert vs H. induction fs as [| [p sh] fs IH]; intros vs H; simpl in H.
  - injection H as <-. constructor.
  - destruct (jget p (JObj kvs)) as [j|] eqn:Eg; try discriminate.
    destruct (shape_val sh j) as [v|] eqn:Ev; try discriminate.
    destruct (json_paths fs (JObj kvs)) as [vs'|] eqn:Ef; try discriminate.
    injection H as <-. constructor; [| apply IH; reflexivity].
    exists j. simpl. split; [exact Eg | exact Ev].
Qed.

(** A list field, element by element: the array's elements, each read by the
    parts into a tuple, in order. *)
Theorem shape_list_spec : forall parts j v, shape_val (JList parts) j = Some v ->
  exists l vs, j = JArr l /\ v = list_val vs /\
    Forall2 (fun e w => exists ps, parts_val parts e = Some ps /\ w = tuple_val ps) l vs.
Proof.
  intros parts j v H. simpl in H. destruct j as [| | | | l |]; try discriminate.
  destruct (elems_val parts l) as [vs|] eqn:E; try discriminate. injection H as <-.
  exists l, vs. split; [reflexivity | split; [reflexivity |]].
  revert vs E. induction l as [| e r IH]; intros vs E; simpl in E.
  - injection E as <-. constructor.
  - destruct (parts_val parts e) as [ps|] eqn:Ep; try discriminate.
    destruct (elems_val parts r) as [ws|] eqn:Er; try discriminate.
    injection E as <-. constructor; [exists ps; split; [exact Ep | reflexivity] | apply IH; reflexivity].
Qed.

(** Plain fields read by path are the flat decoder: so everything proved of
    [json_get] (the canonical encoding decodes, [json_get_enc]) holds of
    [json_get_at] on flat fields. *)
Lemma json_paths_flat : forall fs kvs, json_paths (map flat_field fs) (JObj kvs) = json_fields fs kvs.
Proof.
  induction fs as [| [f t] fs IH]; intros kvs; simpl; [reflexivity |].
  unfold flat_field at 1. simpl. destruct (named f kvs) as [| [k j] [|]]; try reflexivity.
  rewrite IH. reflexivity.
Qed.

Theorem json_get_at_flat : forall fs s, json_get_at (map flat_field fs) s = json_get fs s.
Proof.
  unfold json_get_at, json_get. intros fs s.
  destruct (jparse s) as [[| | | | | kvs]|]; try reflexivity. apply json_paths_flat.
Qed.

Theorem json_get_spec : forall fs s vs, json_get fs s = Some vs ->
  exists kvs, jparse s = Some (JObj kvs) /\
    Forall2 (fun ft v => exists j, named (fst ft) kvs = [(fst ft, j)] /\ jval (snd ft) j = Some v) fs vs.
Proof.
  unfold json_get. intros fs s vs H.
  destruct (jparse s) as [[| | | | | kvs]|]; try discriminate. exists kvs. split; [reflexivity |].
  revert vs H. induction fs as [| [f t] fs IH]; intros vs H; simpl in H.
  - injection H as <-. constructor.
  - destruct (named f kvs) as [| [k j] [|]] eqn:En; try discriminate.
    destruct (jval t j) as [v|] eqn:Ev; try discriminate.
    destruct (json_fields fs kvs) as [vs'|] eqn:Ef; try discriminate.
    injection H as <-. constructor; [| apply IH; reflexivity].
    exists j. simpl. split; [| exact Ev].
    assert (Hk : In (k, j) (named f kvs)) by (rewrite En; left; reflexivity).
    unfold named in Hk. apply filter_In in Hk as [_ Hk]. simpl in Hk. apply String.eqb_eq in Hk.
    subst k. exact En.
Qed.

(** ** The canonical encoding, and that it decodes *)

Definition hexd (d : nat) : ascii := ascii_of_nat (if Nat.ltb d 10 then 48 + d else 87 + d).

Definition esc_char (c : ascii) : list ascii :=
  if ceq c """" then ["\"; """"]%char
  else if ceq c "\" then ["\"; "\"]%char
  else if Nat.ltb (nat_of_ascii c) 32 then
    ["\"; "u"; "0"; "0"; hexd (nat_of_ascii c / 16); hexd (nat_of_ascii c mod 16)]%char
  else [c].

Definition str_chars (s : string) : list ascii := """"%char :: flat_map esc_char (L s) ++ [""""%char].

Definition val_chars (v : value) : list ascii :=
  match v with
  | VInt z => int_chars z
  | VBool b => if b then L "true" else L "false"
  | VStr s => str_chars s
  | _ => L "null"
  end.

Fixpoint mem_chars (fs : list string) (vs : list value) : list ascii :=
  match fs, vs with
  | [f], [v] => str_chars f ++ ":"%char :: val_chars v
  | f :: fs', v :: vs' => str_chars f ++ ":"%char :: val_chars v ++ ","%char :: mem_chars fs' vs'
  | _, _ => []
  end.

Definition json_enc (fs : list (string * ty)) (vs : list value) : string :=
  string_of_list_ascii ("{"%char :: mem_chars (map fst fs) vs ++ ["}"%char]).

Definition jv (v : value) : json :=
  match v with VInt z => JNum (Some z) | VBool b => JBool b | VStr s => JStr s | _ => JNull end.

Lemma ceq_iff : forall a b, ceq a b = true <-> a = b.
Proof. intros a b. split; [apply ceq_eq | intros ->; apply ceq_refl]. Qed.

Lemma hex_ctrl : forall n, n < 32 ->
  hex4 "0" "0" (hexd (n / 16)) (hexd (n mod 16)) = Some (Z.of_nat n).
Proof. intros n Hn. do 32 (destruct n as [|n]; [reflexivity |]). lia. Qed.

Lemma pstr_esc : forall s rest, pstr (flat_map esc_char s ++ """"%char :: rest) = Some (s, rest).
Proof.
  induction s as [| c s IH]; intros rest; [reflexivity |].
  cbn [flat_map]. rewrite <- app_assoc. unfold esc_char.
  destruct (ceq c """") eqn:E1; [apply ceq_eq in E1; subst c; cbn [app]; simpl pstr; rewrite IH; reflexivity |].
  destruct (ceq c "\") eqn:E2; [apply ceq_eq in E2; subst c; cbn [app]; simpl pstr; rewrite IH; reflexivity |].
  destruct (Nat.ltb (nat_of_ascii c) 32) eqn:E3.
  - apply Nat.ltb_lt in E3. cbn [app pstr].
    replace (ceq "\" """") with false by reflexivity. replace (ceq "\" "\") with true by reflexivity.
    replace (simple_esc "u") with (@None ascii) by reflexivity. replace (ceq "u" "u") with true by reflexivity.
    rewrite (hex_ctrl _ E3).
    replace (high (Z.of_nat (nat_of_ascii c))) with false
      by (unfold high; symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    replace (low (Z.of_nat (nat_of_ascii c))) with false
      by (unfold low; symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    rewrite IH. unfold utf8_of, cons_all.
    replace ((Z.of_nat (nat_of_ascii c) <? 128)%Z) with true by (symmetry; apply Z.ltb_lt; lia).
    unfold byte. rewrite Nat2Z.id, ascii_nat_embedding. reflexivity.
  - cbn [app pstr]. rewrite E1, E2, E3, IH. reflexivity.
Qed.

Lemma pstr_str : forall s rest, pstr (flat_map esc_char (L s) ++ """"%char :: rest) = Some (L s, rest).
Proof. intros. apply pstr_esc. Qed.

(** What follows a value in the encoding: a comma or the closing brace. *)
Definition next_char (c : ascii) : Prop := c = ","%char \/ c = "}"%char.

Lemma ws_next : forall c r, next_char c -> ws (c :: r) = c :: r.
Proof. intros c r [-> | ->]; reflexivity. Qed.

Lemma digit_plain : forall d, d < 10 -> is_ws (digit_char d) = false /\ opens (digit_char d) = false.
Proof. intros d Hd. do 10 (destruct d as [|d]; [split; reflexivity |]). lia. Qed.

Lemma frac_exp_next : forall c r, next_char c -> frac_exp (c :: r) = Some (true, c :: r).
Proof. intros c r [-> | ->]; reflexivity. Qed.

Lemma stops_next : forall c r, next_char c -> stops (c :: r).
Proof. intros c r [-> | ->]; reflexivity. Qed.

Lemma int_part_dec : forall l z rest, dec_int l = Some (z, rest) -> int_part l = Some (z, rest).
Proof.
  intros [| c r] z rest H; [discriminate |]. unfold dec_int in H. unfold int_part.
  destruct (ceq c "-"); [| exact H].
  destruct (dec_nat r) as [[z' rest']|]; [| discriminate].
  destruct (Z.eqb z' 0); [discriminate | exact H].
Qed.

Lemma pnum_int : forall z c r, next_char c -> pnum (int_chars z ++ c :: r) = Some (JNum (Some z), c :: r).
Proof.
  intros z c r Hc. unfold pnum.
  rewrite (int_part_dec _ z (c :: r)) by (apply dec_int_chars, stops_next, Hc).
  rewrite frac_exp_next by exact Hc. reflexivity.
Qed.

(** The first character of an integer: a minus sign or a digit. *)
Lemma int_chars_head : forall z, exists c r, int_chars z = c :: r /\ is_ws c = false /\ opens c = false.
Proof.
  intros [|p|p].
  - exists "0"%char, []. repeat split; reflexivity.
  - destruct (pos_digits_ok p) as [C _]. destruct (canon_rev_head _ C) as [d [bs [Hr _]]].
    assert (Hd : d < 10).
    { pose proof (canon_digits_bound _ C) as Hb. apply Forall_rev in Hb. rewrite Hr in Hb. inversion Hb; auto. }
    exists (digit_char d), (map digit_char bs). cbn [int_chars]. rewrite <- map_rev, Hr. split; [reflexivity |].
    exact (digit_plain d Hd).
  - exists "-"%char, (rev (map digit_char (pos_digits p))). repeat split; reflexivity.
Qed.

Lemma pv_val : forall n t v c r, check_value v t = true -> wire_ty t = true -> next_char c ->
  pv (S n) (val_chars v ++ c :: r) = Some (jv v, c :: r).
Proof.
  intros n t v c r Hv Hw Hc. destruct t; try discriminate.
  - destruct v; try discriminate. destruct b; destruct Hc as [-> | ->]; reflexivity.
  - destruct v as [| | z | | | | | |]; try discriminate. cbn [val_chars jv].
    destruct (int_chars_head z) as [c0 [r0 [Hz [Hws Hop]]]].
    cbn [pv]. rewrite Hz. cbn [app ws]. rewrite Hws, Hop. change (c0 :: r0 ++ c :: r) with ((c0 :: r0) ++ c :: r). rewrite <- Hz. apply pnum_int. exact Hc.
  - destruct v as [| | | s | | | | |]; try discriminate. cbn [val_chars jv]. unfold str_chars.
    rewrite <- app_comm_cons, <- app_assoc. cbn [app].
    cbn [pv ws]. replace (is_ws """") with false by reflexivity.
    replace (opens """") with true by reflexivity.
    replace (ceq """" "{") with false by reflexivity. replace (ceq """" "[") with false by reflexivity.
    replace (ceq """" """") with true by reflexivity.
    rewrite pstr_str, of_L. reflexivity.
Qed.

Fixpoint wire_all (fs : list (string * ty)) : bool :=
  match fs with [] => true | (_, t) :: fs' => wire_ty t && wire_all fs' end.

Lemma str_chars_head : forall s, exists r, str_chars s = """"%char :: r.
Proof. intros s. eexists. reflexivity. Qed.

Lemma mem_chars_head : forall fs vs, fs <> [] -> length fs = length vs -> exists r, mem_chars fs vs = """"%char :: r.
Proof.
  intros [| f [| f' fs]] [| v [| v' vs]] Hne Hl; try (simpl in Hl; discriminate); try (exfalso; apply Hne; reflexivity);
    eexists; reflexivity.
Qed.

(** One step of [pmem], leaving the next call folded. *)
Lemma pmem_step : forall n l acc, pmem (S n) l acc =
  match ws l with
  | c :: r =>
      if ceq c """" then
        match pstr r with
        | Some (k, r1) =>
            match ws r1 with
            | d :: r2 =>
                if ceq d ":" then
                  match pv n r2 with
                  | Some (v, r3) =>
                      match ws r3 with
                      | e :: r4 =>
                          if ceq e "," then pmem n r4 ((string_of_list_ascii k, v) :: acc)
                          else if ceq e "}" then Some (JObj (rev ((string_of_list_ascii k, v) :: acc)), r4)
                          else None
                      | [] => None
                      end
                  | None => None
                  end
                else None
            | [] => None
            end
        | None => None
        end
      else None
  | [] => None
  end.
Proof. reflexivity. Qed.

Lemma pmem_mem : forall fs vs n acc, length (map fst fs) = length vs -> fs <> [] ->
  check_values vs (map snd fs) = true -> wire_all fs = true -> length fs <= n ->
  pmem (S n) (mem_chars (map fst fs) vs ++ ["}"%char]) acc
  = Some (JObj (rev acc ++ combine (map fst fs) (map jv vs)), []).
Proof.
  induction fs as [| [f t] fs IH]; intros vs n acc Hl Hne Hv Hw Hn; [contradiction |].
  destruct vs as [| v vs]; [discriminate |].
  simpl in Hv, Hw. apply andb_true_iff in Hv as [Hv Hvs]. apply andb_true_iff in Hw as [Hwt Hws].
  injection Hl as Hl. simpl in Hn. destruct n as [|n]; [lia |].
  destruct fs as [| [f' t'] fs'].
  - destruct vs; [| discriminate]. cbn [map mem_chars]. unfold str_chars.
    cbn [app]. rewrite <- !app_assoc. cbn [app]. cbn [pmem ws].
    replace (is_ws """") with false by reflexivity. replace (ceq """" """") with true by reflexivity.
    rewrite pstr_str. cbn [ws]. replace (is_ws ":") with false by reflexivity.
    replace (ceq ":" ":") with true by reflexivity.
    rewrite (pv_val n t v "}"%char [] Hv Hwt (or_intror eq_refl)). cbn [ws].
    replace (is_ws "}") with false by reflexivity. replace (ceq "}" ",") with false by reflexivity.
    replace (ceq "}" "}") with true by reflexivity. rewrite of_L. reflexivity.
  - destruct vs as [| v' vs']; [discriminate |].
    change (map fst ((f, t) :: (f', t') :: fs')) with (f :: map fst ((f', t') :: fs')).
    change (map jv (v :: v' :: vs')) with (jv v :: map jv (v' :: vs')).
    remember ((f', t') :: fs') as fs eqn:Efs. remember (v' :: vs') as vs eqn:Evs.
    assert (Hm : mem_chars (f :: map fst fs) (v :: vs) = str_chars f ++ ":"%char :: val_chars v ++ ","%char :: mem_chars (map fst fs) vs)
      by (subst; reflexivity).
    rewrite Hm. unfold str_chars. cbn [app]. rewrite <- !app_assoc. cbn [app]. rewrite pmem_step. cbn [ws].
    replace (is_ws """") with false by reflexivity. replace (ceq """" """") with true by reflexivity.
    rewrite pstr_str. cbn [ws]. replace (is_ws ":") with false by reflexivity.
    replace (ceq ":" ":") with true by reflexivity.
    rewrite <- app_assoc. cbn [app].
    rewrite (pv_val n t v ","%char _ Hv Hwt (or_introl eq_refl)). cbn [ws].
    replace (is_ws ",") with false by reflexivity. replace (ceq "," ",") with true by reflexivity.
    assert (Hne' : fs <> []) by (subst; discriminate).
    rewrite (IH vs n); [| exact Hl | exact Hne' | exact Hvs | exact Hws | lia].
    rewrite of_L. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma named_absent : forall f kvs, ~ In f (map fst kvs) -> named f kvs = [].
Proof.
  induction kvs as [| [k x] kvs IH]; intros Hn; [reflexivity |]. unfold named in *. cbn [filter fst].
  destruct (String.eqb k f) eqn:E.
  - apply String.eqb_eq in E. subst k. exfalso. apply Hn. left. reflexivity.
  - apply IH. intros H. apply Hn. right. exact H.
Qed.

Lemma named_unique : forall f j kvs, NoDup (map fst kvs) -> In (f, j) kvs -> named f kvs = [(f, j)].
Proof.
  induction kvs as [| [k x] kvs IH]; intros Hd Hin; [contradiction |].
  simpl in Hd. inversion Hd as [| ? ? Hk Hd']; subst.
  destruct Hin as [E | Hin].
  - injection E as -> ->. unfold named. cbn [filter fst]. rewrite String.eqb_refl. f_equal.
    apply named_absent. exact Hk.
  - unfold named. cbn [filter fst]. destruct (String.eqb k f) eqn:E.
    + apply String.eqb_eq in E. subst k. exfalso. apply Hk. apply in_map_iff. exists (f, j). auto.
    + apply IH; assumption.
Qed.

Lemma map_fst_combine : forall {A B} (a : list A) (b : list B), length a = length b -> map fst (combine a b) = a.
Proof. induction a as [| x a IH]; intros [| y b] H; simpl in *; try discriminate; [reflexivity | f_equal; apply IH; lia]. Qed.

Lemma jval_jv : forall t v, check_value v t = true -> wire_ty t = true -> jval t (jv v) = Some v.
Proof. intros t v Hv Hw. destruct t; try discriminate; destruct v; try discriminate; reflexivity. Qed.

Lemma json_fields_combine : forall fs vs kvs, NoDup (map fst kvs) ->
  (forall f v, In (f, v) (combine (map fst fs) vs) -> In (f, jv v) kvs) ->
  length fs = length vs -> check_values vs (map snd fs) = true -> wire_all fs = true ->
  json_fields fs kvs = Some vs.
Proof.
  induction fs as [| [f t] fs IH]; intros vs kvs Hd Hin Hl Hv Hw.
  - destruct vs; [reflexivity | discriminate].
  - destruct vs as [| v vs]; [discriminate |].
    simpl in Hv, Hw. apply andb_true_iff in Hv as [Hv Hvs]. apply andb_true_iff in Hw as [Hwt Hws].
    cbn [json_fields]. rewrite (named_unique f (jv v) kvs Hd (Hin f v (or_introl eq_refl))).
    rewrite jval_jv by assumption.
    rewrite (IH vs kvs Hd); [reflexivity | | simpl in Hl; lia | exact Hvs | exact Hws].
    intros f' v' H. apply Hin. right. exact H.
Qed.

Lemma in_combine_jv : forall (ks : list string) vs f v, In (f, v) (combine ks vs) -> In (f, jv v) (combine ks (map jv vs)).
Proof.
  induction ks as [| k ks IH]; intros [| x vs] f v H; simpl in *; try contradiction.
  destruct H as [E | H]; [injection E as -> ->; left; reflexivity | right; apply IH; exact H].
Qed.

Lemma mem_chars_length : forall fs vs, length fs = length vs -> length fs <= length (mem_chars fs vs).
Proof.
  induction fs as [| f fs IH]; intros [| v vs] H; simpl in H; try discriminate; [simpl; lia |].
  destruct fs as [| f' fs'].
  - destruct vs; [| discriminate]. simpl. unfold str_chars. simpl. lia.
  - destruct vs as [| v' vs']; [discriminate |].
    change (mem_chars (f :: f' :: fs') (v :: v' :: vs'))
      with (str_chars f ++ ":"%char :: val_chars v ++ ","%char :: mem_chars (f' :: fs') (v' :: vs')).
    assert (IH' := IH (v' :: vs') ltac:(simpl in *; lia)).
    rewrite length_app. cbn [length]. rewrite length_app. cbn [length] in *. lia.
Qed.

Theorem json_get_enc : forall fs vs, NoDup (map fst fs) -> check_values vs (map snd fs) = true ->
  wire_all fs = true -> json_get fs (json_enc fs vs) = Some vs.
Proof.
  intros fs vs Hd Hv Hw.
  assert (Hl : length fs = length vs).
  { clear Hd Hw. revert vs Hv. induction fs as [| [f t] fs IH]; intros [| v vs] Hv; simpl in *; try discriminate;
      [reflexivity | apply andb_true_iff in Hv as [_ Hv]; f_equal; apply IH; exact Hv]. }
  unfold json_get, jparse, json_enc. rewrite L_of.
  destruct fs as [| ft fs'] eqn:Efs.
  - destruct vs; [| discriminate]. reflexivity.
  - rewrite <- Efs in *.
    assert (Hne : fs <> []) by (subst; discriminate).
    assert (Hlm : length (map fst fs) = length vs) by (rewrite length_map; exact Hl).
    destruct (mem_chars_head (map fst fs) vs) as [r Hr]; [subst; discriminate | exact Hlm |].
    assert (Hlen : length fs <= length (mem_chars (map fst fs) vs))
      by (rewrite <- (length_map fst fs); apply mem_chars_length; exact Hlm).
    remember (length ("{"%char :: mem_chars (map fst fs) vs ++ ["}"%char])) as len eqn:Elen.
    cbn [pv ws]. replace (is_ws "{") with false by reflexivity. replace (opens "{") with true by reflexivity.
    replace (ceq "{" "{") with true by reflexivity.
    rewrite Hr. cbn [app ws]. replace (is_ws """") with false by reflexivity.
    replace (ceq """" "}") with false by reflexivity.
    destruct len as [| len]; [discriminate |].
    change (""""%char :: r ++ ["}"%char]) with ((""""%char :: r) ++ ["}"%char]). rewrite <- Hr.
    rewrite pmem_mem; [| exact Hlm | exact Hne | exact Hv | exact Hw | simpl in Elen; rewrite length_app in Elen; simpl in Elen; lia].
    cbn -[json_fields combine map]. apply json_fields_combine; auto.
    + rewrite map_fst_combine by (rewrite !length_map; exact Hl). exact Hd.
    + intros f v H. apply in_combine_jv. exact H.
Qed.
