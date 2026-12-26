(** * ShowKey: a scan filtered by [s == show(x)] as a keyed lookup

    A rule body such as

      [segment(rid, 1, s), edge(x, y), s == show(x)]

    reads every [edge] fact, prints its first column and compares strings:
    one [show] and one string comparison per fact, per request. Only one
    integer can print as [s]: [parse_int s] ([parse_show]: [parse_int]
    inverts [show_int]), and only when [s] is that integer's canonical
    decimal form ("01" prints from no integer, so nothing matches it). The
    pass [key_body] rewrites

      [R(x, ps), g]     with [g] the guard [s == show(x)] or [show(x) == s],
                        [x] not bound before, [s] not bound by [R]'s
                        patterns

    to

      [x = parse_int(s), g, R(x, ps)]

    so that the atom is reached with its first argument bound: the
    interpreter's first-key index ([Rules.ix_rels]) and the generated code's
    binary search ([GirGen]) then read only the facts with that key.

    - [key_body_ok]: the rewritten body has the same solutions, as lists
      (same environments, same order), from any environment whose domain is
      within the variables bound so far.
    - [key_in], [key_prog]: the rewritten rule binds a value, which a rule
      that reads its own stratum may not do ([Rules.strat_ok_rule]), so
      such a rule is rewritten only if it created values already; a rule
      the pass does not change stays the same value.
    - [key_tick]: [tick] of the rewritten program is [tick] of the program,
      for every program, state and input (no well-formedness needed).
    - [key_prog_checked] keeps the rewritten program only when the pass
      changed a rule and the result is well-formed ([wf_prog]), so a
      well-formed program stays well-formed ([key_checked_wf]);
      [key_checked_tick] is [key_tick] for it. The elaborator hands on
      this program (runtime/lang/elab.ml). *)

From Stdlib Require Import ZArith String Ascii List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety.
Import ListNotations.

(** ** [parse_int] inverts [show_int] *)

Lemma digit_char_code : forall d, d < 10 -> nat_of_ascii (digit_char d) = 48 + d.
Proof. intros d H. do 10 (destruct d as [|d]; [reflexivity |]). lia. Qed.

Lemma digit_char_not_minus : forall d, Ascii.eqb (digit_char d) "-"%char = false.
Proof. intros d. do 9 (destruct d as [|d]; [reflexivity |]). reflexivity. Qed.

Lemma parse_digits_app : forall l1 l2 acc,
  Forall (fun c => 48 <= nat_of_ascii c <= 57) l1 ->
  parse_digits (l1 ++ l2) acc = parse_digits l2 (parse_digits l1 acc).
Proof.
  induction l1 as [|c l1 IH]; intros l2 acc F; [reflexivity |].
  inversion F as [|? ? Hc Hr]; subst. cbn [app parse_digits].
  destruct (Nat.leb 48 (nat_of_ascii c) && Nat.leb (nat_of_ascii c) 57) eqn:E.
  - apply IH, Hr.
  - exfalso. apply andb_false_iff in E. destruct E as [E | E]; apply Nat.leb_gt in E; lia.
Qed.

(** The value of little-endian digits. *)
Fixpoint dval (ds : list nat) : Z :=
  match ds with [] => 0%Z | d :: r => (Z.of_nat d + 10 * dval r)%Z end.

Lemma dval_lval : forall ds, dval ds = lval (map Z.of_nat ds).
Proof. induction ds as [|d ds IH]; [reflexivity |]. cbn [dval map lval]. rewrite IH. reflexivity. Qed.

Lemma digit_chars_digits : forall ds, Forall (fun d => d < 10) ds ->
  Forall (fun c => 48 <= nat_of_ascii c <= 57) (rev (map digit_char ds)).
Proof.
  intros ds F. apply Forall_forall. intros c Hc. apply in_rev in Hc. apply in_map_iff in Hc as [d [<- Hd]].
  rewrite Forall_forall in F. rewrite (digit_char_code d (F d Hd)). specialize (F d Hd). lia.
Qed.

Lemma parse_rev_digits : forall ds, Forall (fun d => d < 10) ds ->
  parse_digits (rev (map digit_char ds)) 0 = dval ds.
Proof.
  induction ds as [|d ds IH]; intros F; [reflexivity |].
  inversion F as [|? ? Hd Hr]; subst. cbn [map rev].
  rewrite parse_digits_app by (apply digit_chars_digits, Hr).
  rewrite (IH Hr). cbn [parse_digits]. rewrite (digit_char_code d Hd).
  assert (T : (Nat.leb 48 (48 + d) && Nat.leb (48 + d) 57) = true)
    by (apply andb_true_iff; split; apply Nat.leb_le; lia).
  rewrite T. unfold z_ten. cbn [dval]. replace (48 + d - 48) with d by lia. lia.
Qed.

Lemma fold_digits_list : forall ds acc,
  list_ascii_of_string (fold_left (fun acc d => String (digit_char d) acc) ds acc) =
  rev (map digit_char ds) ++ list_ascii_of_string acc.
Proof.
  induction ds as [|d ds IH]; intros acc; [reflexivity |].
  cbn [fold_left map rev]. rewrite IH. cbn [list_ascii_of_string]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma digits_str_list : forall ds, list_ascii_of_string (digits_str ds) = rev (map digit_char ds).
Proof. intros ds. unfold digits_str. rewrite fold_digits_list. cbn [list_ascii_of_string]. apply app_nil_r. Qed.

Lemma pos_digits_small : forall p, Forall (fun d => d < 10) (pos_digits p).
Proof.
  intros p. destruct (pos_digits_ok p) as [C _]. apply canon_d_digits in C.
  apply Forall_forall. intros d Hd. rewrite Forall_forall in C.
  specialize (C (Z.of_nat d) (in_map Z.of_nat _ _ Hd)). lia.
Qed.

Lemma parse_digits_str : forall p, parse_digits (list_ascii_of_string (digits_str (pos_digits p))) 0 = Zpos p.
Proof.
  intros p. rewrite digits_str_list, (parse_rev_digits _ (pos_digits_small p)), dval_lval.
  exact (proj2 (pos_digits_ok p)).
Qed.

Lemma parse_int_plain : forall s,
  Forall (fun c => Ascii.eqb c "-"%char = false) (list_ascii_of_string s) ->
  parse_int s = parse_digits (list_ascii_of_string s) 0.
Proof.
  intros s F. rewrite parse_int_eq. unfold parse_int_ref. destruct (list_ascii_of_string s) as [|c l]; [reflexivity |].
  inversion F as [|? ? Hc _]; subst. rewrite Hc. reflexivity.
Qed.

Theorem parse_show : forall z, parse_int (show_int z) = z.
Proof.
  intros z. rewrite show_int_eq. destruct z as [| p | p]; cbn [show_int_ref].
  - reflexivity.
  - rewrite parse_int_plain; [apply parse_digits_str |].
    rewrite digits_str_list. apply Forall_forall. intros c Hc. apply in_rev in Hc.
    apply in_map_iff in Hc as [d [<- _]]. apply digit_char_not_minus.
  - rewrite parse_int_eq. unfold parse_int_ref. cbn [list_ascii_of_string]. rewrite Ascii.eqb_refl, parse_digits_str. reflexivity.
Qed.

(** ** The guard *)

Definition as_var (e : expr) : option string := match e with EVar s => Some s | _ => None end.

Definition as_show (e : expr) : option string :=
  match e with EUn OShow (EVar y) => Some y | _ => None end.

(** [g] is [s == show(x)] or [show(x) == s]: [Some s]. *)
Definition show_guard (x : string) (g : expr) : option string :=
  match g with
  | EBin OEq a b =>
      match as_var a, as_show b with
      | Some s, Some y => if String.eqb y x then Some s else None
      | _, _ =>
          match as_show a, as_var b with
          | Some y, Some s => if String.eqb y x then Some s else None
          | _, _ => None
          end
      end
  | _ => None
  end.

Lemma as_var_inv : forall e s, as_var e = Some s -> e = EVar s.
Proof. intros e s H. destruct e; try discriminate. injection H as <-. reflexivity. Qed.

Lemma as_show_inv : forall e y, as_show e = Some y -> e = EUn OShow (EVar y).
Proof.
  intros e y H. destruct e as [| | o a | | | | | | | | | | | |]; try discriminate.
  destruct o; try discriminate. destruct a; try discriminate. injection H as <-. reflexivity.
Qed.

(** A guard passes. *)
Definition holds (o : option value) : bool := match o with Some (VBool true) => true | _ => false end.

Lemma value_eqb_same : forall v, value_eqb v v = true.
Proof. intros v. unfold value_eqb. destruct (value_eq_dec v v); congruence. Qed.

Lemma eval_eq : forall a b, eval_binop OEq a b = Some (VBool (value_eqb a b)).
Proof. intros a b. destruct a; destruct b; reflexivity. Qed.

Lemma holds_eq : forall a b, holds (eval_binop OEq a b) = true <-> a = b.
Proof.
  intros a b. rewrite eval_eq. cbn [holds]. split.
  - intros H. apply value_eqb_eq. destruct (value_eqb a b); [reflexivity | discriminate].
  - intros ->. rewrite value_eqb_same. reflexivity.
Qed.

Lemma show_guard_holds : forall x g s E, show_guard x g = Some s ->
  holds (eval E g) = true <-> exists w, lookup E x = Some (VInt w) /\ lookup E s = Some (VStr (show_int w)).
Proof.
  intros x g s E H. unfold show_guard in H.
  destruct g as [| | | o a b | | | | | | | | | | |]; try discriminate.
  destruct o; try discriminate.
  assert (Sh : forall v, (exists u, eval_unop OShow v = Some u) -> exists w, v = VInt w).
  { intros v [u Hu]. destruct v; try discriminate. eauto. }
  destruct (as_var a) as [s1|] eqn:Va; [destruct (as_show b) as [y|] eqn:Sb |].
  - (* s == show(x) *)
    destruct (String.eqb y x) eqn:Ey; [| discriminate]. apply String.eqb_eq in Ey. subst y. injection H as ->.
    apply as_var_inv in Va. apply as_show_inv in Sb. subst a b. cbn [eval].
    destruct (lookup E s) as [vs|]; destruct (lookup E x) as [vx|].
    + destruct (eval_unop OShow vx) as [u|] eqn:Eu.
      * destruct (Sh vx (ex_intro _ u Eu)) as [w ->]. cbn [eval_unop] in Eu. injection Eu as <-.
        rewrite holds_eq. split.
        -- intros ->. exists w. auto.
        -- intros [w' [Hx Hs]]. injection Hx as <-. injection Hs as ->. reflexivity.
      * split; [discriminate |]. intros [w [Hx _]]. injection Hx as ->. discriminate.
    + split; [discriminate |]. intros [w [Hx _]]. discriminate.
    + split; [discriminate |]. intros [w [_ Hs]]. discriminate.
    + split; [discriminate |]. intros [w [_ Hs]]. discriminate.
  - (* [a] a variable, [b] not a show: the second form needs [a] a show *)
    destruct (as_show a) as [y|] eqn:Sa; [| discriminate].
    apply as_var_inv in Va. apply as_show_inv in Sa. congruence.
  - destruct (as_show a) as [y|] eqn:Sa; [| discriminate].
    destruct (as_var b) as [s1|] eqn:Vb; [| discriminate].
    destruct (String.eqb y x) eqn:Ey; [| discriminate]. apply String.eqb_eq in Ey. subst y. injection H as ->.
    apply as_show_inv in Sa. apply as_var_inv in Vb. subst a b. cbn [eval].
    destruct (lookup E x) as [vx|]; destruct (lookup E s) as [vs|].
    + destruct (eval_unop OShow vx) as [u|] eqn:Eu.
      * destruct (Sh vx (ex_intro _ u Eu)) as [w ->]. cbn [eval_unop] in Eu. injection Eu as <-.
        rewrite holds_eq. split.
        -- intros <-. exists w. auto.
        -- intros [w' [Hx Hs]]. injection Hx as <-. injection Hs as ->. reflexivity.
      * split; [discriminate |]. intros [w [Hx _]]. injection Hx as ->. discriminate.
    + destruct (eval_unop OShow vx); split; try discriminate; intros [w [_ Hs]]; discriminate.
    + split; [discriminate |]. intros [w [Hx _]]. discriminate.
    + split; [discriminate |]. intros [w [Hx _]]. discriminate.
Qed.

(** ** The pass on a body *)

Definition smem (x : string) (l : list string) : bool := existsb (String.eqb x) l.

Lemma smem_false : forall x l, smem x l = false -> ~ In x l.
Proof.
  intros x l H Hin. assert (T : smem x l = true).
  { apply existsb_exists. exists x. split; [exact Hin | apply String.eqb_refl]. }
  congruence.
Qed.

(** The variables a literal binds. *)
Definition lit_binds (l : literal) : list string :=
  match l with
  | LPos _ ps => pat_vars ps
  | LBind x _ | LIn x _ => [x]
  | _ => []
  end.

(** The body starts with an atom scanned for a printed key: the relation,
    the key's variable, the atom's other patterns, the guard, the string's
    variable, and the rest. [B]: the variables bound before. *)
Definition key_pat (B : list string) (ls : list literal)
    : option (rel * string * list pat * expr * string * list literal) :=
  match ls with
  | LPos r (PVar x :: ps) :: LGuard g :: rest =>
      match show_guard x g with
      | Some s =>
          if negb (smem x B) && negb (String.eqb s x) && negb (smem s (pat_vars ps))
          then Some (r, x, ps, g, s, rest) else None
      | None => None
      end
  | _ => None
  end.

Fixpoint key_body (n : nat) (B : list string) (ls : list literal) : list literal :=
  match n with
  | O => ls
  | S n' =>
      match key_pat B ls with
      | Some (r, x, ps, g, s, rest) =>
          LBind x (EUn OParseInt (EVar s)) :: LGuard g :: LPos r (PVar x :: ps)
            :: key_body n' (x :: pat_vars ps ++ B) rest
      | None =>
          match ls with
          | [] => []
          | l :: ls' => l :: key_body n' (lit_binds l ++ B) ls'
          end
      end
  end.

Lemma key_pat_inv : forall B ls r x ps g s rest, key_pat B ls = Some (r, x, ps, g, s, rest) ->
  ls = LPos r (PVar x :: ps) :: LGuard g :: rest /\ show_guard x g = Some s /\
  ~ In x B /\ s <> x /\ ~ In s (pat_vars ps).
Proof.
  intros B ls r x ps g s rest H. unfold key_pat in H.
  destruct ls as [|l ls]; [discriminate |].
  destruct l as [r0 ps0 | | | |]; try discriminate.
  destruct ps0 as [|p0 ps0]; [discriminate |].
  destruct p0 as [x0 | |]; try discriminate.
  destruct ls as [|l1 ls]; [discriminate |].
  destruct l1 as [| | | g0 |]; try discriminate.
  destruct (show_guard x0 g0) as [s0|] eqn:G; [| discriminate].
  destruct (negb (smem x0 B) && negb (String.eqb s0 x0) && negb (smem s0 (pat_vars ps0))) eqn:C; [| discriminate].
  injection H as <- <- <- <- <- <-.
  apply andb_true_iff in C as [C C3]. apply andb_true_iff in C as [C1 C2].
  apply negb_true_iff in C1, C2, C3.
  split; [reflexivity |]. split; [exact G |]. split; [apply smem_false, C1 |].
  split; [apply String.eqb_neq, C2 | apply smem_false, C3].
Qed.

(** ** Environments and patterns *)

(** Every variable of [E] is among [B]. *)
Definition dom_in (E : env) (B : list string) : Prop := forall y, lookup E y <> None -> In y B.

Lemma lookup_cons_ne : forall (E : env) x v y, y <> x -> lookup ((x, v) :: E) y = lookup E y.
Proof. intros E x v y N. cbn [lookup]. apply String.eqb_neq in N. rewrite N. reflexivity. Qed.

Lemma lookup_cons_eq : forall (E : env) x v, lookup ((x, v) :: E) x = Some v.
Proof. intros E x v. cbn [lookup]. rewrite String.eqb_refl. reflexivity. Qed.

Lemma dom_in_cons : forall E B x v, dom_in E B -> dom_in ((x, v) :: E) (x :: B).
Proof.
  intros E B x v D y Hy. destruct (string_dec y x) as [-> | N]; [left; reflexivity |].
  right. apply D. rewrite lookup_cons_ne in Hy by exact N. exact Hy.
Qed.

Lemma mp_dom : forall ps vs E E', match_pats E ps vs = Some E' ->
  forall y, lookup E' y <> None -> lookup E y <> None \/ In y (pat_vars ps).
Proof.
  induction ps as [|p ps IH]; intros vs E E' H y Hy; destruct vs as [|v vs]; cbn [match_pats] in H; try discriminate.
  - injection H as <-. left. exact Hy.
  - destruct p as [x | | c]; cbn [pat_vars].
    + destruct (lookup E x) as [v'|] eqn:Lx.
      * destruct (value_eqb v' v); [| discriminate].
        destruct (IH _ _ _ H y Hy) as [A | A]; [left; exact A | right; right; exact A].
      * destruct (IH _ _ _ H y Hy) as [A | A]; [| right; right; exact A].
        destruct (string_dec y x) as [-> | N]; [right; left; reflexivity |].
        left. rewrite lookup_cons_ne in A by exact N. exact A.
    + exact (IH _ _ _ H y Hy).
    + destruct (value_eqb c v); [| discriminate]. exact (IH _ _ _ H y Hy).
Qed.

Lemma mp_keep : forall ps vs E E', match_pats E ps vs = Some E' ->
  forall y, ~ In y (pat_vars ps) -> lookup E' y = lookup E y.
Proof.
  induction ps as [|p ps IH]; intros vs E E' H y Hy; destruct vs as [|v vs]; cbn [match_pats] in H; try discriminate.
  - injection H as <-. reflexivity.
  - destruct p as [x | | c]; cbn [pat_vars] in Hy.
    + destruct (lookup E x) as [v'|] eqn:Lx.
      * destruct (value_eqb v' v); [| discriminate]. apply (IH _ _ _ H). intros A. apply Hy. right. exact A.
      * rewrite (IH _ _ _ H) by (intros A; apply Hy; right; exact A).
        apply lookup_cons_ne. intros ->. apply Hy. left. reflexivity.
    + exact (IH _ _ _ H y Hy).
    + destruct (value_eqb c v); [| discriminate]. exact (IH _ _ _ H y Hy).
Qed.

(** A binding survives the patterns. *)
Lemma mp_bound : forall ps vs E E', match_pats E ps vs = Some E' ->
  forall y v, lookup E y = Some v -> lookup E' y = Some v.
Proof.
  induction ps as [|p ps IH]; intros vs E E' H y w Hy; destruct vs as [|v vs]; cbn [match_pats] in H; try discriminate.
  - injection H as <-. exact Hy.
  - destruct p as [x | | c].
    + destruct (lookup E x) as [v'|] eqn:Lx.
      * destruct (value_eqb v' v); [| discriminate]. exact (IH _ _ _ H y w Hy).
      * apply (IH _ _ _ H). rewrite lookup_cons_ne; [exact Hy |]. intros ->. congruence.
    + exact (IH _ _ _ H y w Hy).
    + destruct (value_eqb c v); [| discriminate]. exact (IH _ _ _ H y w Hy).
Qed.

Lemma dom_in_pats : forall ps vs E E' B, dom_in E B -> match_pats E ps vs = Some E' ->
  dom_in E' (pat_vars ps ++ B).
Proof.
  intros ps vs E E' B D H y Hy. apply in_or_app.
  destruct (mp_dom _ _ _ _ H y Hy) as [A | A]; [right; apply D, A | left; exact A].
Qed.

(** ** One step of [eval_body], by literal *)

Lemma pos_step : forall d r ps ls E, eval_body d (LPos r ps :: ls) E =
  flat_map (fun f =>
    if String.eqb (fst f) r then
      match match_pats E ps (snd f) with Some E' => eval_body d ls E' | None => [] end
    else []) d.
Proof. reflexivity. Qed.

Lemma bind_step : forall d x e ls E, eval_body d (LBind x e :: ls) E =
  match eval E e with Some v => eval_body d ls ((x, v) :: E) | None => [] end.
Proof. reflexivity. Qed.

Lemma guard_step : forall d e ls E, eval_body d (LGuard e :: ls) E =
  if holds (eval E e) then eval_body d ls E else [].
Proof. intros d e ls E. cbn [eval_body]. destruct (eval E e) as [[| [|] | | | | | | |]|]; reflexivity. Qed.

Lemma flat_map_nil_all : forall {A B} (f : A -> list B) l, (forall a, In a l -> f a = []) -> flat_map f l = [].
Proof.
  intros A B f l H. induction l as [|a l IH]; [reflexivity |].
  cbn [flat_map]. rewrite (H a (or_introl eq_refl)), IH; [reflexivity |].
  intros b Hb. apply H. right. exact Hb.
Qed.

(** A scanned fact that passes the guard has the integer that prints as
    the string in its first column. *)
Lemma scan_guard : forall x ps g s E v vs E', show_guard x g = Some s -> s <> x -> ~ In s (pat_vars ps) ->
  match_pats ((x, v) :: E) ps vs = Some E' -> holds (eval E' g) = true ->
  exists w, v = VInt w /\ lookup E s = Some (VStr (show_int w)).
Proof.
  intros x ps g s E v vs E' G Ns Nps M H.
  apply (show_guard_holds x g s E' G) in H as [w [Hx Hs]].
  rewrite (mp_bound _ _ _ _ M x v (lookup_cons_eq E x v)) in Hx. injection Hx as ->.
  rewrite (mp_keep _ _ _ _ M s Nps), lookup_cons_ne in Hs by exact Ns.
  exists w. auto.
Qed.

(** The scan gives nothing when the string is not a printed integer. *)
Lemma scan_nil : forall d r x ps g s rest E, show_guard x g = Some s -> s <> x -> ~ In s (pat_vars ps) ->
  lookup E x = None -> (forall w, lookup E s <> Some (VStr (show_int w))) ->
  eval_body d (LPos r (PVar x :: ps) :: LGuard g :: rest) E = [].
Proof.
  intros d r x ps g s rest E G Ns Nps Lx No. rewrite pos_step. apply flat_map_nil_all. intros f _.
  destruct (String.eqb (fst f) r); [| reflexivity].
  destruct (snd f) as [|v vs]; cbn [match_pats]; [reflexivity |]. rewrite Lx.
  destruct (match_pats ((x, v) :: E) ps vs) as [E'|] eqn:M; [| reflexivity].
  rewrite guard_step. destruct (holds (eval E' g)) eqn:H; [| reflexivity].
  destruct (scan_guard _ _ _ _ _ _ _ _ G Ns Nps M H) as [w [_ Hs]]. exfalso. exact (No w Hs).
Qed.

Theorem key_body_ok : forall d n B ls E, dom_in E B ->
  eval_body d (key_body n B ls) E = eval_body d ls E.
Proof.
  intros d. induction n as [|n IH]; intros B ls E D; [reflexivity |].
  cbn [key_body]. destruct (key_pat B ls) as [[[[[[r x] ps] g] s] rest]|] eqn:K.
  - apply key_pat_inv in K as [-> [G [Nx [Ns Nps]]]].
    assert (Lx : lookup E x = None).
    { destruct (lookup E x) eqn:L; [| reflexivity]. exfalso. apply Nx, D. congruence. }
    rewrite bind_step. cbn [eval].
    destruct (lookup E s) as [vs|] eqn:Ls.
    2: { symmetry. apply (scan_nil d r x ps g s rest E G Ns Nps Lx). intros w. rewrite Ls. discriminate. }
    destruct vs as [| | | str | | | | |];
      try (cbn [eval_unop]; symmetry; apply (scan_nil d r x ps g s rest E G Ns Nps Lx); intros w; rewrite Ls; discriminate).
    cbn [eval_unop]. set (z := parse_int str). set (E1 := (x, VInt z) :: E).
    assert (L1x : lookup E1 x = Some (VInt z)) by apply lookup_cons_eq.
    assert (L1s : lookup E1 s = Some (VStr str)) by (unfold E1; rewrite lookup_cons_ne by exact Ns; exact Ls).
    rewrite guard_step. destruct (holds (eval E1 g)) eqn:H1.
    + apply (show_guard_holds x g s E1 G) in H1 as [w [Hx Hs]].
      rewrite L1x in Hx. injection Hx as <-. rewrite L1s in Hs. injection Hs as Hstr.
      rewrite !pos_step. apply flat_map_ext. intros f.
      destruct (String.eqb (fst f) r); [| reflexivity].
      destruct (snd f) as [|v vs]; cbn [match_pats]; [reflexivity |]. rewrite L1x, Lx.
      destruct (value_eqb (VInt z) v) eqn:Ev.
      * apply value_eqb_eq in Ev. subst v. fold E1.
        destruct (match_pats E1 ps vs) as [E'|] eqn:M; [| reflexivity].
        rewrite guard_step.
        assert (H2 : holds (eval E' g) = true).
        { apply (show_guard_holds x g s E' G). exists z. split.
          - exact (mp_bound _ _ _ _ M x _ L1x).
          - rewrite (mp_keep _ _ _ _ M s Nps), L1s, Hstr. reflexivity. }
        rewrite H2. apply IH. intros y Hy.
        destruct (mp_dom _ _ _ _ M y Hy) as [A | A].
        -- destruct (string_dec y x) as [-> | N]; [left; reflexivity |].
           right. apply in_or_app. right. apply D. unfold E1 in A. rewrite lookup_cons_ne in A by exact N. exact A.
        -- right. apply in_or_app. left. exact A.
      * destruct (match_pats ((x, v) :: E) ps vs) as [E'|] eqn:M; [| reflexivity].
        rewrite guard_step. destruct (holds (eval E' g)) eqn:H2; [| reflexivity].
        destruct (scan_guard _ _ _ _ _ _ _ _ G Ns Nps M H2) as [w [-> Hs]].
        rewrite Ls in Hs. injection Hs as Hs.
        assert (Ez : z = w) by (unfold z; rewrite Hs; apply parse_show).
        subst w. rewrite value_eqb_same in Ev. discriminate.
    + symmetry. apply (scan_nil d r x ps g s rest E G Ns Nps Lx). intros w Hw.
      rewrite Ls in Hw. injection Hw as Hw.
      assert (T : holds (eval E1 g) = true).
      { apply (show_guard_holds x g s E1 G). exists z. split; [exact L1x |].
        rewrite L1s. unfold z. rewrite Hw, parse_show. reflexivity. }
      congruence.
  - destruct ls as [|l ls]; [reflexivity |].
    destruct l as [r ps | r ps | x e | e | x e]; cbn [lit_binds].
    + rewrite !pos_step. apply flat_map_ext. intros f.
      destruct (String.eqb (fst f) r); [| reflexivity].
      destruct (match_pats E ps (snd f)) as [E'|] eqn:M; [| reflexivity].
      apply IH. exact (dom_in_pats _ _ _ _ _ D M).
    + cbn [eval_body]. destruct (existsb (matches E r ps) d); [reflexivity |]. apply IH. exact D.
    + rewrite !bind_step. destruct (eval E e) as [v|]; [| reflexivity]. apply IH. apply dom_in_cons, D.
    + rewrite !guard_step. destruct (holds (eval E e)); [| reflexivity]. apply IH. exact D.
    + cbn [eval_body]. destruct (eval E e) as [v|]; [| reflexivity].
      apply flat_map_ext. intros u. apply IH. apply dom_in_cons, D.
Qed.

(** ** Rules and programs *)

(** Does the pass change the body? *)
Fixpoint key_any (n : nat) (B : list string) (ls : list literal) : bool :=
  match n with
  | O => false
  | S n' =>
      match key_pat B ls with
      | Some _ => true
      | None => match ls with [] => false | l :: ls' => key_any n' (lit_binds l ++ B) ls' end
      end
  end.

Definition key_rule (r : rule) : rule :=
  mkRuleA (head r) (head_args r) (rwhen r) (key_body (length (body r)) [] (body r)) (ragg r).

Definition key_hit (r : rule) : bool := key_any (length (body r)) [] (body r).

Definition reads_any (hs : list rel) (r : rule) : bool :=
  existsb (fun l => match l with LPos x _ => mem x hs | _ => false end) (body r).

(** A rule of a stratum defining [hs]. The rewritten rule binds a value,
    and a rule that creates values may not read its own stratum
    ([Rules.strat_ok_rule]): a rule that reads it is rewritten only if it
    created values already. A rule the pass does not change is returned
    as it is (the same value, not a copy). *)
Definition key_in (hs : list rel) (r : rule) : rule :=
  if key_hit r && (generative r || negb (reads_any hs r)) then key_rule r else r.

Definition key_prog (p : prog) : prog :=
  mkProg (decls p) (map (fun s => map (key_in (heads s)) s) (strata p)) (map (key_in []) (next_rules p)).

Definition key_hits (p : prog) : bool :=
  existsb (existsb key_hit) (strata p) || existsb key_hit (next_rules p).

(** The rewritten program when the pass changes a rule and the result is
    well-formed, else the program itself. *)
Definition key_prog_checked (p : prog) : prog :=
  if key_hits p then (let p' := key_prog p in if wf_prog p' then p' else p) else p.

Lemma dom_in_nil : dom_in [] [].
Proof. intros y Hy. exfalso. apply Hy. reflexivity. Qed.

Lemma key_sols : forall d r E, In E (sols d (key_rule r)) <-> In E (sols d r).
Proof.
  intros d r E. rewrite !sols_iff. cbn [body key_rule]. rewrite (key_body_ok d _ [] (body r) [] dom_in_nil). tauto.
Qed.

Lemma key_rule_of : forall sl r, rule_of sl (key_rule r) = rule_of sl r.
Proof. reflexivity. Qed.

Lemma key_rule_out : forall src r f, In f (rule_out src (key_rule r)) <-> In f (rule_out src r).
Proof.
  intros src r f. rewrite !rule_out_iff, !apply_rule_of, key_rule_of. apply rule_of_ext.
  intros E. apply key_sols.
Qed.

Lemma key_norm : forall src r, norm (rule_out src (key_rule r)) = norm (rule_out src r).
Proof.
  intros src r. destruct (norm_spec (rule_out src (key_rule r))) as [I1 S1].
  destruct (norm_spec (rule_out src r)) as [I2 S2].
  apply fsorted_unique; [exact S1 | exact S2 |]. intros f. rewrite I1, I2. apply key_rule_out.
Qed.

(** The relations a body reads are those it read. *)
Lemma key_body_reads : forall (q : literal -> bool),
  (forall x e, q (LBind x e) = false) -> (forall e, q (LGuard e) = false) ->
  forall n B ls, existsb q (key_body n B ls) = existsb q ls.
Proof.
  intros q Qb Qg. induction n as [|n IH]; intros B ls; [reflexivity |].
  cbn [key_body]. destruct (key_pat B ls) as [[[[[[r x] ps] g] s] rest]|] eqn:K.
  - apply key_pat_inv in K as [-> _]. cbn [existsb]. rewrite Qb, Qg, IH. cbn [orb]. reflexivity.
  - destruct ls as [|l ls]; [reflexivity |]. cbn [existsb]. rewrite IH. reflexivity.
Qed.

(** A choice, rule by rule, between the rule and the rewritten rule. *)
Definition keyish (f : rule -> rule) : Prop := forall r, f r = r \/ f r = key_rule r.

Lemma key_in_keyish : forall hs, keyish (key_in hs).
Proof. intros hs r. unfold key_in. destruct (key_hit r && (generative r || negb (reads_any hs r))); auto. Qed.

Section Keyish.
  Variable f : rule -> rule.
  Hypothesis Hf : keyish f.

  Lemma kf_norm : forall src r, norm (rule_out src (f r)) = norm (rule_out src r).
  Proof. intros src r. destruct (Hf r) as [-> | ->]; [reflexivity | apply key_norm]. Qed.

  Lemma kf_apply_all : forall src rs acc, apply_all src (map f rs) acc = apply_all src rs acc.
  Proof.
    intros src rs acc. unfold apply_all. generalize (acc, false).
    induction rs as [|r rs IH]; intros st; [reflexivity |].
    cbn [map fold_left]. destruct st as [l ch]. rewrite kf_norm. apply IH.
  Qed.

  Lemma kf_heads : forall rs, heads (map f rs) = heads rs.
  Proof.
    intros rs. unfold heads. rewrite map_map. apply map_ext. intros r.
    destruct (Hf r) as [-> | ->]; reflexivity.
  Qed.

  Lemma kf_reads_own : forall rs, reads_own (map f rs) = reads_own rs.
  Proof.
    intros rs. unfold reads_own. rewrite kf_heads. generalize (heads rs). intros hs.
    induction rs as [|r rs IH]; [reflexivity |].
    cbn [map existsb]. rewrite IH. f_equal.
    destruct (Hf r) as [-> | ->]; [reflexivity |]. cbn [body key_rule].
    apply key_body_reads; reflexivity.
  Qed.

  Lemma kf_saturate_ref : forall fuel rs d, saturate_ref fuel (map f rs) d = saturate_ref fuel rs d.
  Proof.
    induction fuel as [|n IH]; intros rs d; [reflexivity |].
    cbn [saturate_ref]. rewrite kf_apply_all, kf_reads_own.
    destruct (apply_all d rs d) as [d' ch]. destruct (negb (reads_own rs)); [reflexivity |].
    destruct ch; [apply IH | reflexivity].
  Qed.
End Keyish.

Lemma key_run_strata : forall fuel ss d,
  run_strata fuel (map (fun s => map (key_in (heads s)) s) ss) d = run_strata fuel ss d.
Proof.
  intros fuel ss. induction ss as [|s ss IH]; intros d; [reflexivity |].
  cbn [map run_strata]. rewrite !saturate_eq, (kf_saturate_ref _ (key_in_keyish (heads s))).
  destruct (saturate_ref fuel s d) as [d'|]; [apply IH | reflexivity].
Qed.

(** The rewritten program computes the same ticks. *)
Theorem key_tick : forall fuel p st inp, tick fuel (key_prog p) st inp = tick fuel p st inp.
Proof.
  intros fuel p st inp. rewrite !tick_eq. cbn [strata decls next_rules key_prog].
  rewrite key_run_strata. destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|]; [| reflexivity].
  cbv zeta. rewrite (kf_apply_all _ (key_in_keyish [])). reflexivity.
Qed.

Theorem key_checked_tick : forall fuel p st inp, tick fuel (key_prog_checked p) st inp = tick fuel p st inp.
Proof.
  intros fuel p st inp. unfold key_prog_checked. destruct (key_hits p); [| reflexivity].
  cbv zeta. destruct (wf_prog (key_prog p)); [apply key_tick | reflexivity].
Qed.

Theorem key_checked_wf : forall p, wf_prog p = true -> wf_prog (key_prog_checked p) = true.
Proof.
  intros p H. unfold key_prog_checked. destruct (key_hits p); [| exact H].
  cbv zeta. destruct (wf_prog (key_prog p)) eqn:W; [exact W | exact H].
Qed.

Theorem key_checked_decls : forall p, decls (key_prog_checked p) = decls p.
Proof.
  intros p. unfold key_prog_checked. destruct (key_hits p); [| reflexivity].
  cbv zeta. destruct (wf_prog (key_prog p)); reflexivity.
Qed.

Print Assumptions parse_show.
Print Assumptions key_body_ok.
Print Assumptions key_tick.
Print Assumptions key_checked_tick.
Print Assumptions key_checked_wf.
