(** * Equality indexes for the Wasm step, as a program rewrite (#117)

    The generated code looks an atom up by binary search only on its first
    column ([GirGen.sel0]); an atom whose first column is not known when it
    is reached, but another is, scans its whole table (join-good: one
    customer's purchases, [purchase(o, c, p)] with [c] known, scans every
    purchase).

    [ix_prog] rewrites the program: for such an atom on a state relation [r]
    with flat columns that the program never changes ([ix_static]; with
    [ix_prog_by true], any), known column [c], it declares a derived relation
    [!r.c] (a name no program declares: the lexer has no ['!'] in names)
    holding [r]'s rows with column [c] moved first, computed by one rule
    [!r.c(x_c, x_0, ...) :- r(x_0, ..., x_n)] in a stratum of its own before
    every other, and reads the atom from it with its patterns permuted the
    same way ([ixperm]). The moved column is known, so the atom binds the
    same variables in the same order, and the code's first-column search
    finds its rows. On the skipping code ([GirSkipW.genw]) each index is a
    cached stratum head, rebuilt only on ticks after [r] changed.

    [tick_ix_prog]: the rewritten program's tick, on the inputs without
    facts of the new relations ([ix_strip]), is the program's tick. [genwx]
    is [genw] on the rewritten program; [genwx_tick_spec] and
    [genwx_load_spec] restate [GirSkipW]'s theorems for it. *)

From Stdlib Require Import ZArith String Ascii List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Incr Gir GirGen GirProof GirCarried GirSkip GirSkipW.
Import ListNotations.

(** ** The rewrite *)

(** The new relations' names start with ['!']. *)
Definition ixname (x : rel) : bool :=
  match x with String c _ => Ascii.eqb c "!"%char | EmptyString => false end.

(** Inputs without facts of the new relations. *)
Definition ix_strip (i : db) : db := filter (fun f => negb (ixname (fst f))) i.

(** An index: relation [ixs_r], its column [ixs_c] first, its column types [ixs_ts],
    the new relation's name [ixs_x]. *)
Record ixspec : Type := mk_ixspec { ixs_r : rel; ixs_c : nat; ixs_ts : list ty; ixs_x : rel }.

Definition ixs_n (sp : ixspec) : nat := length (ixs_ts sp).

(** Element [c] moved to the front. *)
Definition ixperm {A} (c : nat) (l : list A) : list A :=
  match nth_error l c with Some a => a :: (firstn c l ++ skipn (S c) l) | None => l end.

Definition ix_vars (n : nat) : list string :=
  map (fun j => String "x"%char (show_int (Z.of_nat j))) (seq 0 n).

(** The index's rule and declaration. *)
Definition ix_rule (sp : ixspec) : rule :=
  mkRule (ixs_x sp) (map EVar (ixperm (ixs_c sp) (ix_vars (ixs_n sp)))) Now [LPos (ixs_r sp) (map PVar (ix_vars (ixs_n sp)))].

Definition ix_decl (sp : ixspec) : reldecl := mkDecl (ixs_x sp) (ixperm (ixs_c sp) (ixs_ts sp)) Derived.

(** A pattern whose value is known before its atom is matched, with the
    variables [bv] bound. *)
Definition ixknown (bv : list string) (p : pat) : bool :=
  match p with PConst _ => true | PVar x => mem x bv | PWild => false end.

Fixpoint ix_first_known (bv : list string) (i : nat) (ps : list pat) : option nat :=
  match ps with
  | [] => None
  | p :: ps' => if ixknown bv p then Some i else ix_first_known bv (S i) ps'
  end.

(** The first known column, when the first is not. *)
Definition ix_col (bv : list string) (ps : list pat) : option nat :=
  match ps with
  | p0 :: ps' => if ixknown bv p0 then None else ix_first_known bv 1 ps'
  | [] => None
  end.

Definition ix_lookup (S : list ixspec) (r : rel) (c n : nat) : option ixspec :=
  find (fun sp => String.eqb (ixs_r sp) r && Nat.eqb (ixs_c sp) c && Nat.eqb (ixs_n sp) n) S.

(** An atom, read through an index when there is one for it. *)
Definition ix_atom (S : list ixspec) (bv : list string) (r : rel) (ps : list pat) : rel * list pat :=
  match ix_col bv ps with
  | Some c => match ix_lookup S r c (length ps) with Some sp => (ixs_x sp, ixperm c ps) | None => (r, ps) end
  | None => (r, ps)
  end.

Fixpoint ix_body (S : list ixspec) (bv : list string) (ls : list literal) : list literal :=
  match ls with
  | [] => []
  | LPos r ps :: ls' => let (x, qs) := ix_atom S bv r ps in LPos x qs :: ix_body S (pat_vars ps ++ bv) ls'
  | LNeg r ps :: ls' => let (x, qs) := ix_atom S bv r ps in LNeg x qs :: ix_body S bv ls'
  | LBind x e :: ls' => LBind x e :: ix_body S (x :: bv) ls'
  | LGuard e :: ls' => LGuard e :: ix_body S bv ls'
  | LIn x e :: ls' => LIn x e :: ix_body S (x :: bv) ls'
  end.

Definition ix_rr (S : list ixspec) (r : rule) : rule :=
  mkRuleA (head r) (head_args r) (rwhen r) (ix_body S [] (body r)) (ragg r).

(** The program with the indexes [S]: their strata first. *)
Definition ix_with (S : list ixspec) (p : prog) : prog :=
  mkProg (decls p ++ map ix_decl S)
         (map (fun sp => [ix_rule sp]) S ++ map (map (ix_rr S)) (strata p))
         (map (ix_rr S) (next_rules p)).

(** ** Which indexes *)

Definition ix_name (r : rel) (c : nat) : rel :=
  String "!"%char (String.append r (String "."%char (show_int (Z.of_nat c)))).

(** A relation the program never changes: each of its next rules copies it
    ([keep]). Its index is built once after a load; an index on a relation
    that changes is rebuilt on every tick after a change (O(rows log
    rows)), which [ix_specs_by true] allows. *)
Definition ix_static (p : prog) (r : rel) : bool :=
  forallb (fun rl => negb (String.eqb (head rl) r) ||
                     match copy_of rl with Some (x, _) => String.eqb x r | None => false end) (next_rules p).

(** A state relation with flat columns (so its index is a cached head),
    that [ok] admits. *)
Definition ix_cand (D : list reldecl) (ok : rel -> bool) (r : rel) : option (list ty) :=
  match find_decl D r with
  | Some d => if role_eqb (rrole d) State && forallb flat_ty (rcols d) && ok r then Some (rcols d) else None
  | None => None
  end.

Definition ix_atom_spec (D : list reldecl) (ok : rel -> bool) (bv : list string) (r : rel) (ps : list pat) : list ixspec :=
  match ix_col bv ps, ix_cand D ok r with
  | Some c, Some ts => if Nat.eqb (length ps) (length ts) then [mk_ixspec r c ts (ix_name r c)] else []
  | _, _ => []
  end.

Fixpoint ix_body_specs (D : list reldecl) (ok : rel -> bool) (bv : list string) (ls : list literal) : list ixspec :=
  match ls with
  | [] => []
  | LPos r ps :: ls' => ix_atom_spec D ok bv r ps ++ ix_body_specs D ok (pat_vars ps ++ bv) ls'
  | LNeg r ps :: ls' => ix_atom_spec D ok bv r ps ++ ix_body_specs D ok bv ls'
  | LBind x _ :: ls' => ix_body_specs D ok (x :: bv) ls'
  | LGuard _ :: ls' => ix_body_specs D ok bv ls'
  | LIn x _ :: ls' => ix_body_specs D ok (x :: bv) ls'
  end.

Fixpoint ix_dedup_specs (l : list ixspec) : list ixspec :=
  match l with
  | [] => []
  | sp :: l' => let r := ix_dedup_specs l' in if existsb (fun q => String.eqb (ixs_x q) (ixs_x sp)) r then r else sp :: r
  end.

(** The indexes the program's atoms ask for: on relations it never
    changes, or ([all]) on any flat state relation. *)
Definition ix_specs_by (all : bool) (p : prog) : list ixspec :=
  ix_dedup_specs (flat_map (fun r => ix_body_specs (decls p) (fun x => all || ix_static p x) [] (body r))
                           (concat (strata p) ++ next_rules p)).

(** No declared relation, rule head or relation a rule reads is named like
    an index. *)
Definition ix_hyg (p : prog) : bool :=
  forallb (fun d => negb (ixname (rname d))) (decls p) &&
  forallb (fun r => negb (ixname (head r)) && forallb (fun y => negb (ixname y)) (body_rels (body r)))
          (concat (strata p) ++ next_rules p).

(** What the proof needs of the indexes (checked). *)
Definition ix_spec_ok_b (S : list ixspec) (p : prog) : bool :=
  ix_hyg p && distinct (map ixs_x S) &&
  forallb (fun sp => ixname (ixs_x sp) && negb (ixname (ixs_r sp)) && distinct (ix_vars (ixs_n sp)) &&
                     forallb (fun r => negb (String.eqb (head r) (ixs_r sp))) (concat (strata p))) S.

Definition ix_sel_by (all : bool) (p : prog) : list ixspec :=
  let S := ix_specs_by all p in if ix_spec_ok_b S p then S else [].

Definition ix_prog_by (all : bool) (p : prog) : prog := ix_with (ix_sel_by all p) p.

(** The rewrite the server and the skip path use: indexes on relations the
    program never changes. *)
Definition ix_prog (p : prog) : prog := ix_prog_by false p.

(** ** Lists *)

Lemma ixperm_mid : forall {A} (l1 l2 : list A) a, ixperm (length l1) (l1 ++ a :: l2) = a :: l1 ++ l2.
Proof.
  intros A l1 l2 a. unfold ixperm. rewrite nth_error_app2 by lia. rewrite PeanoNat.Nat.sub_diag. cbn [nth_error].
  rewrite firstn_app, PeanoNat.Nat.sub_diag, firstn_all. cbn [firstn]. rewrite app_nil_r.
  f_equal. f_equal. rewrite skipn_app. replace (S (length l1) - length l1) with 1 by lia.
  rewrite skipn_all2 by lia. reflexivity.
Qed.

Lemma ixperm_map : forall {A B} (f : A -> B) c l, ixperm c (map f l) = map f (ixperm c l).
Proof.
  intros A B f c l. unfold ixperm. rewrite nth_error_map. destruct (nth_error l c); [| reflexivity].
  cbn [option_map map]. rewrite map_app, firstn_map, skipn_map. reflexivity.
Qed.

Lemma ixperm_length : forall {A} c (l : list A), length (ixperm c l) = length l.
Proof.
  intros A c l. unfold ixperm. destruct (nth_error l c) as [a|] eqn:E; [| reflexivity].
  destruct (nth_error_split l c E) as [l1 [l2 [-> L]]]. subst c.
  pose proof (ixperm_mid l1 l2 a) as P. unfold ixperm in P. rewrite nth_error_app2, PeanoNat.Nat.sub_diag in P by lia.
  cbn [nth_error] in P. rewrite P. cbn. rewrite !length_app. cbn. lia.
Qed.

Lemma ix_vars_length : forall n, length (ix_vars n) = n.
Proof. intros n. unfold ix_vars. rewrite length_map, length_seq. reflexivity. Qed.

Lemma ix_nodup_map_inj : forall {A B} (f : A -> B) l a b, NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  intros A B f l. induction l as [|x l IH]; intros a b N Ha Hb E; [contradiction |].
  cbn in N. inversion N as [|y ys Nx N' Hy]; subst.
  destruct Ha as [<- | Ha]; destruct Hb as [<- | Hb]; auto.
  - exfalso. apply Nx. rewrite E. apply in_map, Hb.
  - exfalso. apply Nx. rewrite <- E. apply in_map, Ha.
Qed.

Lemma ix_distinct_nodup : forall xs, distinct xs = true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; intros H; [constructor |]. cbn in H.
  apply andb_true_iff in H as [H1 H2]. constructor; [| exact (IH H2)].
  intros Hin. apply negb_true_iff in H1. rewrite (proj2 (existsb_eqb_in x xs) Hin) in H1. discriminate.
Qed.

Lemma ix_find_decl_app : forall D1 D2 x,
  find_decl (D1 ++ D2) x = match find_decl D1 x with Some d => Some d | None => find_decl D2 x end.
Proof.
  induction D1 as [|d D1 IH]; intros D2 x; [reflexivity |]. cbn. destruct (String.eqb (rname d) x); [reflexivity | apply IH].
Qed.

Lemma ix_find_decl_name : forall D x d, find_decl D x = Some d -> rname d = x /\ In d D.
Proof.
  induction D as [|e D IH]; intros x d H; [discriminate |]. cbn in H.
  destruct (String.eqb (rname e) x) eqn:E.
  - injection H as <-. apply String.eqb_eq in E. split; [exact E | left; reflexivity].
  - destruct (IH x d H) as [N I]. split; [exact N | right; exact I].
Qed.

(** ** Matching patterns *)

Lemma ixmp_len : forall ps ws E E', match_pats E ps ws = Some E' -> length ps = length ws.
Proof.
  induction ps as [|p ps IH]; intros [|w ws] E E' H; cbn in H; try discriminate; [reflexivity |].
  cbn. f_equal. destruct p as [x| |c].
  - destruct (lookup E x); [destruct (value_eqb v w); [exact (IH _ _ _ H) | discriminate] | exact (IH _ _ _ H)].
  - exact (IH _ _ _ H).
  - destruct (value_eqb c w); [exact (IH _ _ _ H) | discriminate].
Qed.

Lemma ixmp_ext : forall ps ws E E' x v, match_pats E ps ws = Some E' -> lookup E x = Some v -> lookup E' x = Some v.
Proof.
  induction ps as [|p ps IH]; intros [|w ws] E E' x v H Hx; cbn in H; try discriminate.
  - injection H as <-. exact Hx.
  - destruct p as [y| |c].
    + destruct (lookup E y) as [u|] eqn:Ey.
      * destruct (value_eqb u w); [exact (IH _ _ _ _ _ H Hx) | discriminate].
      * apply (IH _ _ _ _ _ H). cbn. destruct (String.eqb x y) eqn:Exy; [| exact Hx].
        apply String.eqb_eq in Exy. subst. congruence.
    + exact (IH _ _ _ _ _ H Hx).
    + destruct (value_eqb c w); [exact (IH _ _ _ _ _ H Hx) | discriminate].
Qed.

Lemma ixmp_keep : forall ps ws E E' x, match_pats E ps ws = Some E' -> lookup E x <> None -> lookup E' x <> None.
Proof.
  intros ps ws E E' x H Hx. destruct (lookup E x) as [v|] eqn:E1; [| congruence].
  rewrite (ixmp_ext _ _ _ _ _ _ H E1). discriminate.
Qed.

Lemma ixmp_bound : forall ps ws E E' x, match_pats E ps ws = Some E' -> In x (pat_vars ps) -> lookup E' x <> None.
Proof.
  induction ps as [|p ps IH]; intros [|w ws] E E' x H Hx; cbn in H; try discriminate; [contradiction |].
  destruct p as [y| |c]; cbn [pat_vars] in Hx.
  - destruct (lookup E y) as [u|] eqn:Ey.
    + destruct (value_eqb u w); [| discriminate]. destruct Hx as [<- | Hx]; [| exact (IH _ _ _ _ H Hx)].
      apply (ixmp_keep _ _ _ _ _ H). congruence.
    + destruct Hx as [<- | Hx]; [| exact (IH _ _ _ _ H Hx)].
      apply (ixmp_keep _ _ _ _ _ H). cbn. rewrite String.eqb_refl. discriminate.
  - exact (IH _ _ _ _ H Hx).
  - destruct (value_eqb c w); [exact (IH _ _ _ _ H Hx) | discriminate].
Qed.

Lemma ixmp_app : forall p1 w1 p2 w2 E, length p1 = length w1 ->
  match_pats E (p1 ++ p2) (w1 ++ w2) = match match_pats E p1 w1 with Some E1 => match_pats E1 p2 w2 | None => None end.
Proof.
  induction p1 as [|p p1 IH]; intros [|w w1] p2 w2 E L; cbn in L |- *; try discriminate; [reflexivity |].
  injection L as L. destruct p as [x| |c].
  - destruct (lookup E x); [destruct (value_eqb v w); [apply IH; exact L | reflexivity] | apply IH; exact L].
  - apply IH; exact L.
  - destruct (value_eqb c w); [apply IH; exact L | reflexivity].
Qed.

(** A known pattern, at run time. *)
Definition ixknown_in (E : env) (p : pat) : Prop :=
  match p with PConst _ => True | PVar x => lookup E x <> None | PWild => False end.

(** A known pattern moved first binds nothing: the same match. *)
Lemma ixmp_perm : forall E ps ws c a, length ps = length ws -> nth_error ps c = Some a -> ixknown_in E a ->
  match_pats E (ixperm c ps) (ixperm c ws) = match_pats E ps ws.
Proof.
  intros E ps ws c a L Ha K.
  assert (Hc : c < length ws) by (rewrite <- L; apply nth_error_Some; congruence).
  destruct (nth_error ws c) as [b|] eqn:Hb; [| apply nth_error_None in Hb; lia].
  destruct (nth_error_split ps c Ha) as [p1 [p2 [-> L1]]].
  destruct (nth_error_split ws c Hb) as [w1 [w2 [-> L2]]].
  subst c. rewrite ixperm_mid. rewrite <- L2. rewrite ixperm_mid.
  rewrite (ixmp_app p1 w1 (a :: p2) (b :: w2) E) by congruence.
  assert (Hm : match_pats E (a :: p1 ++ p2) (b :: w1 ++ w2) =
               match match_pats E p1 w1 with Some E1 => match_pats E1 (a :: p2) (b :: w2) | None => None end).
  { destruct a as [x| |k]; cbn [ixknown_in] in K; [| contradiction |]; cbn [match_pats].
    - destruct (lookup E x) as [v|] eqn:Ex; [| congruence].
      rewrite (ixmp_app p1 w1 p2 w2 E) by congruence.
      destruct (match_pats E p1 w1) as [E1|] eqn:H1; [| destruct (value_eqb v b); reflexivity].
      rewrite (ixmp_ext _ _ _ _ _ _ H1 Ex). destruct (value_eqb v b); reflexivity.
    - rewrite (ixmp_app p1 w1 p2 w2 E) by congruence.
      destruct (match_pats E p1 w1); destruct (value_eqb k b); reflexivity. }
  exact Hm.
Qed.

Lemma ixmp_vars : forall xs ws E, distinct xs = true -> (forall x, In x xs -> lookup E x = None) -> length ws = length xs ->
  exists E', match_pats E (map PVar xs) ws = Some E' /\ map (lookup E') xs = map Some ws.
Proof.
  induction xs as [|x xs IH]; intros [|w ws] E D N L; cbn in L; try discriminate.
  - exists E. auto.
  - injection L as L. cbn in D. apply andb_true_iff in D as [D1 D2].
    cbn [map match_pats]. rewrite (N x (or_introl eq_refl)).
    destruct (IH ws ((x, w) :: E) D2) as [E' [H M]]; [| exact L |].
    + intros y Hy. cbn. destruct (String.eqb y x) eqn:Eyx.
      * apply String.eqb_eq in Eyx. subst. apply negb_true_iff in D1.
        rewrite (proj2 (existsb_eqb_in x xs) Hy) in D1. discriminate.
      * apply N. right. exact Hy.
    + exists E'. split; [exact H |]. cbn. rewrite M. f_equal.
      apply (ixmp_ext _ _ _ _ _ _ H). cbn. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma ix_eval_exprs_vars : forall E l, eval_exprs E (map EVar l) = all_some (map (lookup E) l).
Proof.
  intros E l. induction l as [|x l IH]; [reflexivity |]. cbn [map eval_exprs all_some eval]. rewrite IH.
  destruct (lookup E x); [| reflexivity]. destruct (all_some (map (lookup E) l)); reflexivity.
Qed.

Lemma ix_all_some_map_some : forall {A} (l : list A), all_some (map Some l) = Some l.
Proof. intros A l. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

(** ** The databases the two programs see

    Same facts of every relation not named like an index; an index's facts
    are its relation's rows of its arity, permuted. *)
Definition ix_fact (S : list ixspec) (d : db) (X : rel) (vs : list value) : Prop :=
  exists sp ws, In sp S /\ ixs_x sp = X /\ In (ixs_r sp, ws) d /\ length ws = ixs_n sp /\ vs = ixperm (ixs_c sp) ws.

Definition ix_xrel (S : list ixspec) (d' d : db) : Prop :=
  (forall f, ixname (fst f) = false -> (In f d' <-> In f d)) /\
  (forall X vs, ixname X = true -> (In (X, vs) d' <-> ix_fact S d X vs)).

(** What the indexes satisfy ([ix_spec_ok_b]). *)
Definition ix_specs_ok (S : list ixspec) : Prop :=
  NoDup (map ixs_x S) /\ forall sp, In sp S -> ixname (ixs_x sp) = true /\ ixname (ixs_r sp) = false /\ distinct (ix_vars (ixs_n sp)) = true.

Lemma ix_lookup_some : forall S r c n sp, ix_lookup S r c n = Some sp -> In sp S /\ ixs_r sp = r /\ ixs_c sp = c /\ ixs_n sp = n.
Proof.
  intros S r c n sp H. unfold ix_lookup in H. apply find_some in H as [Hin H].
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply String.eqb_eq in H1. apply PeanoNat.Nat.eqb_eq in H2. apply PeanoNat.Nat.eqb_eq in H3. auto.
Qed.

Lemma ix_first_known_some : forall bv ps i c, ix_first_known bv i ps = Some c ->
  i <= c /\ exists a, nth_error ps (c - i) = Some a /\ ixknown bv a = true.
Proof.
  intros bv ps. induction ps as [|p ps IH]; intros i c H; cbn in H; [discriminate |].
  destruct (ixknown bv p) eqn:K.
  - injection H as <-. split; [lia |]. exists p. rewrite PeanoNat.Nat.sub_diag. auto.
  - destruct (IH (S i) c H) as [L [a [Ha Ka]]]. split; [lia |]. exists a.
    replace (c - i) with (S (c - S i)) by lia. cbn. auto.
Qed.

Lemma ix_col_some : forall bv ps c, ix_col bv ps = Some c -> exists a, nth_error ps c = Some a /\ ixknown bv a = true.
Proof.
  intros bv ps c H. unfold ix_col in H. destruct ps as [|p ps]; [discriminate |].
  destruct (ixknown bv p); [discriminate |]. destruct (ix_first_known_some bv ps 1 c H) as [L [a [Ha Ka]]].
  exists a. replace c with (S (c - 1)) by lia. cbn. auto.
Qed.

Lemma ix_atom_cases : forall S bv r ps,
  ix_atom S bv r ps = (r, ps) \/
  exists sp a, ix_atom S bv r ps = (ixs_x sp, ixperm (ixs_c sp) ps) /\ In sp S /\ ixs_r sp = r /\ ixs_n sp = length ps /\
    nth_error ps (ixs_c sp) = Some a /\ ixknown bv a = true.
Proof.
  intros S bv r ps. unfold ix_atom. destruct (ix_col bv ps) as [c|] eqn:Hc; [| auto].
  destruct (ix_lookup S r c (length ps)) as [sp|] eqn:Hf; [| auto]. right.
  destruct (ix_lookup_some _ _ _ _ _ Hf) as [Hin [Hr [Hsc Hn]]]. subst c.
  destruct (ix_col_some _ _ _ Hc) as [a [Ha Ka]]. exists sp, a. repeat split; auto.
Qed.

Lemma ixknown_ok : forall bv E a, (forall x, In x bv -> lookup E x <> None) -> ixknown bv a = true -> ixknown_in E a.
Proof.
  intros bv E a H K. destruct a as [x| |c]; cbn in K |- *; auto; [| discriminate].
  apply H. apply mem_iff. exact K.
Qed.

(** The facts a rewritten atom reads, and the original's. *)
Lemma ix_atom_iff : forall S d' d sp a ps E0 (P : env -> fact -> Prop),
  ix_xrel S d' d -> ix_specs_ok S -> In sp S -> ixs_n sp = length ps -> nth_error ps (ixs_c sp) = Some a -> ixknown_in E0 a ->
  ((exists f, In f d' /\ fst f = ixs_x sp /\ exists E1, match_pats E0 (ixperm (ixs_c sp) ps) (snd f) = Some E1 /\ P E1 f) <->
   (exists f, In f d /\ fst f = ixs_r sp /\ exists E1, match_pats E0 ps (snd f) = Some E1 /\ P E1 (ixs_x sp, ixperm (ixs_c sp) (snd f)))).
Proof.
  intros S d' d sp a ps E0 P [_ Hx] [Nd Hs] Hin Hn Ha K. destruct (Hs sp Hin) as [Ix [Ir _]]. split.
  - intros [[X vs] [Hf [HX [E1 [Hm HP]]]]]. cbn in HX. subst X. cbn [snd] in Hm.
    destruct (proj1 (Hx (ixs_x sp) vs Ix) Hf) as [sp' [ws [Hin' [Hx' [Hw [Lw ->]]]]]].
    assert (E : sp' = sp) by exact (ix_nodup_map_inj ixs_x S sp' sp Nd Hin' Hin Hx'). subst sp'.
    rewrite (ixmp_perm E0 ps ws (ixs_c sp) a) in Hm by (auto; congruence).
    exists (ixs_r sp, ws). split; [exact Hw |]. split; [reflexivity |]. exists E1. auto.
  - intros [[R ws] [Hf [HR [E1 [Hm HP]]]]]. cbn in HR, Hm, HP. subst R.
    assert (Lw : length ws = ixs_n sp) by (rewrite Hn; symmetry; exact (ixmp_len _ _ _ _ Hm)).
    exists (ixs_x sp, ixperm (ixs_c sp) ws). split.
    + apply (proj2 (Hx (ixs_x sp) _ Ix)). exists sp, ws. auto.
    + split; [reflexivity |]. exists E1. split; [| exact HP]. cbn [snd].
      rewrite (ixmp_perm E0 ps ws (ixs_c sp) a) by (auto; congruence). exact Hm.
Qed.

(** A literal's matching facts, for a relation not named like an index. *)
Lemma ix_plain_iff : forall S d' d r, ix_xrel S d' d -> ixname r = false -> forall (P : fact -> Prop),
  (exists f, In f d' /\ fst f = r /\ P f) <-> (exists f, In f d /\ fst f = r /\ P f).
Proof.
  intros S d' d r [Hp _] Ir P. split; intros [f [Hf [Hr HP]]]; exists f; (split; [| auto]); subst r;
    [apply (proj1 (Hp f Ir)) | apply (proj2 (Hp f Ir))]; exact Hf.
Qed.

Lemma ix_in_lit_pos : forall d r ps (k : env -> list env) E0 E,
  In E (flat_map (fun f => if String.eqb (fst f) r then match match_pats E0 ps (snd f) with Some E' => k E' | None => [] end else []) d) <->
  exists f, In f d /\ fst f = r /\ exists E1, match_pats E0 ps (snd f) = Some E1 /\ In E (k E1).
Proof.
  intros d r ps k E0 E. rewrite in_flat_map. split.
  - intros [f [Hf HE]]. destruct (String.eqb (fst f) r) eqn:Er; [| contradiction].
    apply String.eqb_eq in Er. destruct (match_pats E0 ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
    exists f. eauto.
  - intros [f [Hf [Er [E1 [Hm HE]]]]]. exists f. split; [exact Hf |]. rewrite Er, String.eqb_refl, Hm. exact HE.
Qed.

Lemma ix_existsb_matches : forall d E0 r ps,
  existsb (matches E0 r ps) d = true <-> exists f, In f d /\ fst f = r /\ exists E1, match_pats E0 ps (snd f) = Some E1 /\ True.
Proof.
  intros d E0 r ps. rewrite existsb_exists. unfold matches. split.
  - intros [f [Hf H]]. apply andb_true_iff in H as [H1 H2]. apply String.eqb_eq in H1.
    destruct (match_pats E0 ps (snd f)) as [E1|] eqn:Hm; [| discriminate]. exists f. split; [exact Hf |]. split; [exact H1 |]. exists E1. split; [exact Hm | exact I].
  - intros [f [Hf [Hr [E1 [Hm _]]]]]. exists f. split; [exact Hf |]. rewrite Hr, String.eqb_refl, Hm. reflexivity.
Qed.

Lemma ix_bool_iff : forall a b : bool, (a = true <-> b = true) -> a = b.
Proof. intros [] [] H; try reflexivity; [symmetry |]; apply H; reflexivity. Qed.

(** ** A rewritten body has the same solutions *)
Theorem ix_body_iff : forall S d' d, ix_xrel S d' d -> ix_specs_ok S ->
  forall ls bv E0, Forall (fun y => ixname y = false) (body_rels ls) -> (forall x, In x bv -> lookup E0 x <> None) ->
  forall E, In E (eval_body d' (ix_body S bv ls) E0) <-> In E (eval_body d ls E0).
Proof.
  intros S d' d Hrel Hok. induction ls as [|l ls IH]; intros bv E0 Hb Hbv E; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [body_rels] in Hb.
  - inversion Hb as [|y ys Ir Hb']; subst. cbn [ix_body].
    assert (Hk : forall E1 ws, match_pats E0 ps ws = Some E1 ->
                   (In E (eval_body d' (ix_body S (pat_vars ps ++ bv) ls) E1) <-> In E (eval_body d ls E1))).
    { intros E1 ws Hm. apply IH; [exact Hb' |]. intros x Hx. apply in_app_iff in Hx as [Hx | Hx].
      - exact (ixmp_bound _ _ _ _ _ Hm Hx).
      - exact (ixmp_keep _ _ _ _ _ Hm (Hbv x Hx)). }
    destruct (ix_atom_cases S bv r ps) as [Ha | [sp [a [Ha [Hin [Hr [Hn [Hna Ka]]]]]]]]; rewrite Ha; cbn [eval_body];
      rewrite !ix_in_lit_pos.
    + rewrite (ix_plain_iff S d' d r Hrel Ir (fun f => exists E1, match_pats E0 ps (snd f) = Some E1 /\
                 In E (eval_body d' (ix_body S (pat_vars ps ++ bv) ls) E1))).
      split; intros [f [Hf [Hr [E1 [Hm HE]]]]]; exists f; (split; [exact Hf |]); (split; [exact Hr |]);
        exists E1; (split; [exact Hm |]); apply (Hk E1 (snd f) Hm); exact HE.
    + rewrite (ix_atom_iff S d' d sp a ps E0 (fun E1 _ => In E (eval_body d' (ix_body S (pat_vars ps ++ bv) ls) E1)) Hrel Hok Hin Hn Hna
                (ixknown_ok bv E0 a Hbv Ka)).
      subst r. split; intros [f [Hf [Hr [E1 [Hm HE]]]]]; exists f; (split; [exact Hf |]); (split; [exact Hr |]);
        exists E1; (split; [exact Hm |]); apply (Hk E1 (snd f) Hm); exact HE.
  - inversion Hb as [|y ys Ir Hb']; subst. cbn [ix_body].
    assert (Hx : existsb (matches E0 (fst (ix_atom S bv r ps)) (snd (ix_atom S bv r ps))) d' = existsb (matches E0 r ps) d).
    { apply ix_bool_iff. rewrite !ix_existsb_matches.
      destruct (ix_atom_cases S bv r ps) as [Ha | [sp [a [Ha [Hin [Hr [Hn [Hna Ka]]]]]]]]; rewrite Ha; cbn [fst snd].
      - exact (ix_plain_iff S d' d r Hrel Ir (fun f => exists E1, match_pats E0 ps (snd f) = Some E1 /\ True)).
      - subst r. exact (ix_atom_iff S d' d sp a ps E0 (fun _ _ => True) Hrel Hok Hin Hn Hna (ixknown_ok bv E0 a Hbv Ka)). }
    destruct (ix_atom S bv r ps) as [x qs] eqn:Ha. cbn [fst snd] in Hx. cbn [eval_body]. rewrite Hx.
    destruct (existsb (matches E0 r ps) d); [reflexivity |]. exact (IH bv E0 Hb' Hbv E).
  - cbn [ix_body eval_body]. destruct (eval E0 e) as [v|]; [| reflexivity].
    apply IH; [exact Hb |]. intros y Hy. cbn. destruct (String.eqb y x) eqn:Eyx; [discriminate |].
    destruct Hy as [<- | Hy]; [rewrite String.eqb_refl in Eyx; discriminate | exact (Hbv y Hy)].
  - cbn [ix_body eval_body]. destruct (eval E0 e) as [[]|]; try reflexivity. destruct b; [exact (IH bv E0 Hb Hbv E) | reflexivity].
  - cbn [ix_body eval_body]. destruct (eval E0 e) as [v|]; [| reflexivity]. rewrite !in_flat_map.
    assert (Hbw : forall w y, In y (x :: bv) -> lookup ((x, w) :: E0) y <> None).
    { intros w y Hy. cbn. destruct (String.eqb y x) eqn:Eyx; [discriminate |].
      destruct Hy as [<- | Hy]; [rewrite String.eqb_refl in Eyx; discriminate | exact (Hbv y Hy)]. }
    split; intros [w [Hw HE]]; exists w; (split; [exact Hw |]).
    + exact (proj1 (IH (x :: bv) ((x, w) :: E0) Hb (Hbw w) E) HE).
    + exact (proj2 (IH (x :: bv) ((x, w) :: E0) Hb (Hbw w) E) HE).
Qed.

(** A rewritten rule derives the same facts. *)
Lemma ix_rule_iff : forall S d' d r f, ix_xrel S d' d -> ix_specs_ok S ->
  Forall (fun y => ixname y = false) (body_rels (body r)) ->
  In f (apply_rule d' (ix_rr S r)) <-> In f (apply_rule d r).
Proof.
  intros S d' d r f Hrel Hok Hb. rewrite !apply_rule_of.
  change (rule_of (sols d' (ix_rr S r)) (ix_rr S r)) with (rule_of (sols d' (ix_rr S r)) r).
  apply rule_of_ext. intros E. rewrite !sols_iff. cbn [body ix_rr].
  apply (ix_body_iff S d' d Hrel Hok (body r) [] [] Hb). intros x [].
Qed.

(** What an index's rule derives. *)
Lemma ix_rule_out : forall sp d f, distinct (ix_vars (ixs_n sp)) = true ->
  In f (apply_rule d (ix_rule sp)) <-> exists ws, In (ixs_r sp, ws) d /\ length ws = ixs_n sp /\ f = (ixs_x sp, ixperm (ixs_c sp) ws).
Proof.
  intros sp d f D. rewrite apply_rule_of. unfold rule_of, plain_of, ix_rule, mkRule. cbn [ragg head_args head body].
  rewrite in_flat_map. set (xs := ix_vars (ixs_n sp)).
  assert (Lx : length xs = ixs_n sp) by apply ix_vars_length.
  split.
  - intros [E [HE Hf]]. apply sols_iff in HE. cbn [body eval_body] in HE.
    apply ix_in_lit_pos in HE as [[R ws] [Hw [HR [E1 [Hm HE]]]]]. cbn in HR, Hm, HE. subst R.
    destruct HE as [<- | []].
    assert (Lw : length ws = length xs) by (rewrite <- (length_map PVar xs); symmetry; exact (ixmp_len _ _ _ _ Hm)).
    destruct (ixmp_vars xs ws [] D (fun _ _ => eq_refl) Lw) as [E2 [Hm2 M]]. rewrite Hm in Hm2. injection Hm2 as <-.
    rewrite ix_eval_exprs_vars, <- ixperm_map, M, ixperm_map, ix_all_some_map_some in Hf.
    destruct Hf as [<- | []]. exists ws. split; [exact Hw |]. split; [congruence | reflexivity].
  - intros [ws [Hw [Lw ->]]].
    destruct (ixmp_vars xs ws [] D (fun _ _ => eq_refl) ltac:(congruence)) as [E1 [Hm M]].
    exists E1. split.
    + apply sols_iff. cbn [body eval_body]. apply ix_in_lit_pos. exists (ixs_r sp, ws). split; [exact Hw |].
      split; [reflexivity |]. exists E1. split; [exact Hm | left; reflexivity].
    + rewrite ix_eval_exprs_vars, <- ixperm_map, M, ixperm_map, ix_all_some_map_some.
      left. reflexivity.
Qed.

(** ** Strata *)

Lemma ix_apply_all_ch : forall src rs acc, StronglySorted flt acc ->
  (snd (apply_all src rs acc) = true <-> exists x, In x (flat_map (apply_rule src) rs) /\ ~ In x acc).
Proof.
  intros src rs acc S. destruct (apply_all_spec src rs acc) as [I [F [So [_ G]]]]. split.
  - intros Hch.
    destruct (existsb (fun x => if in_dec fact_eq_dec x acc then false else true) (flat_map (apply_rule src) rs)) eqn:Ex.
    + apply existsb_exists in Ex as [x [Hx Hn]]. destruct (in_dec fact_eq_dec x acc); [discriminate |]. eauto.
    + exfalso.
      assert (H : forall x, In x (flat_map (apply_rule src) rs) -> In x acc).
      { intros x Hx. destruct (in_dec fact_eq_dec x acc) as [Hin | Hn]; [exact Hin |].
        assert (C : existsb (fun x => if in_dec fact_eq_dec x acc then false else true) (flat_map (apply_rule src) rs) = true).
        { apply existsb_exists. exists x. split; [exact Hx |]. destruct (in_dec fact_eq_dec x acc); [contradiction | reflexivity]. }
        congruence. }
      assert (E : fst (apply_all src rs acc) = acc).
      { apply fsorted_unique; [exact (So S) | exact S |]. intros x. rewrite I. split; [| auto].
        intros [Hx | Hx]; [exact Hx |]. apply H. exact Hx. }
      specialize (G Hch). rewrite E in G. lia.
  - intros [x [Hx Hn]]. destruct (snd (apply_all src rs acc)) eqn:E; [reflexivity |].
    exfalso. apply Hn. exact (F eq_refl x Hx).
Qed.

(** Rules that derive no index-named relation and none of the indexed
    relations, and read no index-named relation. *)
Definition ix_rules_ok (S : list ixspec) (rs : list rule) : Prop :=
  Forall (fun r => ixname (head r) = false /\ Forall (fun y => ixname y = false) (body_rels (body r)) /\
                   forall sp, In sp S -> head r <> ixs_r sp) rs.

Lemma ix_outs_iff : forall S d' d rs x, ix_xrel S d' d -> ix_specs_ok S ->
  Forall (fun r => Forall (fun y => ixname y = false) (body_rels (body r))) rs ->
  In x (flat_map (apply_rule d') (map (ix_rr S) rs)) <-> In x (flat_map (apply_rule d) rs).
Proof.
  intros S d' d rs x Hrel Hok Hb. rewrite Forall_forall in Hb. rewrite !in_flat_map. split.
  - intros [r' [Hr' Hx]]. apply in_map_iff in Hr' as [r [<- Hr]]. exists r. split; [exact Hr |].
    exact (proj1 (ix_rule_iff S d' d r x Hrel Hok (Hb r Hr)) Hx).
  - intros [r [Hr Hx]]. exists (ix_rr S r). split; [apply in_map, Hr |].
    exact (proj2 (ix_rule_iff S d' d r x Hrel Hok (Hb r Hr)) Hx).
Qed.

Lemma ix_outs_head : forall d rs x, In x (flat_map (apply_rule d) rs) -> exists r, In r rs /\ fst x = head r.
Proof.
  intros d rs x H. apply in_flat_map in H as [r [Hr Hx]]. exists r. split; [exact Hr | exact (apply_rule_head _ _ _ Hx)].
Qed.

Lemma ix_rules_ok_bodies : forall S rs, ix_rules_ok S rs -> Forall (fun r => Forall (fun y => ixname y = false) (body_rels (body r))) rs.
Proof. intros S rs H. eapply Forall_impl; [| exact H]. intros r [_ [B _]]. exact B. Qed.

(** One round of a stratum, rewritten and not. *)
Lemma ix_apply_all : forall S rs d' d, ix_xrel S d' d -> ix_specs_ok S -> ix_rules_ok S rs ->
  StronglySorted flt d' -> StronglySorted flt d ->
  ix_xrel S (fst (apply_all d' (map (ix_rr S) rs) d')) (fst (apply_all d rs d)) /\
  snd (apply_all d' (map (ix_rr S) rs) d') = snd (apply_all d rs d).
Proof.
  intros S rs d' d Hrel Hok Hrs S' Sd.
  pose proof (ix_rules_ok_bodies S rs Hrs) as Hb.
  destruct (apply_all_spec d' (map (ix_rr S) rs) d') as [I' _].
  destruct (apply_all_spec d rs d) as [I _].
  assert (O : forall x, In x (flat_map (apply_rule d') (map (ix_rr S) rs)) <-> In x (flat_map (apply_rule d) rs))
    by (intros x; exact (ix_outs_iff S d' d rs x Hrel Hok Hb)).
  assert (Hh : forall x, In x (flat_map (apply_rule d) rs) -> ixname (fst x) = false /\ forall sp, In sp S -> fst x <> ixs_r sp).
  { intros x Hx. destruct (ix_outs_head _ _ _ Hx) as [r [Hr ->]]. unfold ix_rules_ok in Hrs. rewrite Forall_forall in Hrs.
    destruct (Hrs r Hr) as [A [_ C]]. auto. }
  pose proof Hrel as [P X].
  split; [split |].
  - intros f If. rewrite I', I, (P f If), (O f). reflexivity.
  - intros Xn vs Ix. rewrite I'. split.
    + intros [H | H].
      * destruct (proj1 (X Xn vs Ix) H) as [sp [ws [Hin [Hx [Hw R]]]]]. exists sp, ws.
        split; [exact Hin |]. split; [exact Hx |]. split; [apply I; left; exact Hw | exact R].
      * exfalso. apply O in H. destruct (Hh _ H) as [A _]. cbn in A. congruence.
    + intros [sp [ws [Hin [Hx [Hw R]]]]]. left. apply (proj2 (X Xn vs Ix)). exists sp, ws.
      split; [exact Hin |]. split; [exact Hx |]. split; [| exact R].
      apply I in Hw as [Hw | Hw]; [exact Hw |]. exfalso. destruct (Hh _ Hw) as [_ B]. exact (B sp Hin eq_refl).
  - apply ix_bool_iff. rewrite (ix_apply_all_ch _ _ _ S'), (ix_apply_all_ch _ _ _ Sd). split.
    + intros [x [Hx Hn]]. apply O in Hx. exists x. split; [exact Hx |]. intros Hd. apply Hn.
      apply (proj2 (P x (proj1 (Hh x Hx)))). exact Hd.
    + intros [x [Hx Hn]]. exists x. split; [apply O; exact Hx |]. intros Hd. apply Hn.
      apply (proj1 (P x (proj1 (Hh x Hx)))). exact Hd.
Qed.

Definition ix_lit_reads (hs : list rel) (l : literal) : bool :=
  match l with LPos x _ | LNeg x _ => mem x hs | _ => false end.

Lemma ix_lit_reads_ix : forall S hs ls bv, (forall sp, In sp S -> mem (ixs_r sp) hs = false /\ mem (ixs_x sp) hs = false) ->
  existsb (ix_lit_reads hs) (ix_body S bv ls) = existsb (ix_lit_reads hs) ls.
Proof.
  intros S hs ls. induction ls as [|l ls IH]; intros bv Hm; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [ix_body].
  - destruct (ix_atom_cases S bv r ps) as [Ha | [sp [a [Ha [Hin [Hr _]]]]]]; rewrite Ha; cbn [existsb ix_lit_reads];
      rewrite (IH _ Hm); [reflexivity |].
    subst r. destruct (Hm sp Hin) as [A B]. rewrite A, B. reflexivity.
  - destruct (ix_atom_cases S bv r ps) as [Ha | [sp [a [Ha [Hin [Hr _]]]]]]; rewrite Ha; cbn [existsb ix_lit_reads];
      rewrite (IH _ Hm); [reflexivity |].
    subst r. destruct (Hm sp Hin) as [A B]. rewrite A, B. reflexivity.
  - cbn [existsb ix_lit_reads]. rewrite (IH _ Hm). reflexivity.
  - cbn [existsb ix_lit_reads]. rewrite (IH _ Hm). reflexivity.
  - cbn [existsb ix_lit_reads]. rewrite (IH _ Hm). reflexivity.
Qed.

Lemma existsb_ix_rules : forall S hs rs, (forall sp, In sp S -> mem (ixs_r sp) hs = false /\ mem (ixs_x sp) hs = false) ->
  existsb (fun r => existsb (ix_lit_reads hs) (body r)) (map (ix_rr S) rs) = existsb (fun r => existsb (ix_lit_reads hs) (body r)) rs.
Proof.
  intros S hs rs Hm. induction rs as [|r rs IH]; [reflexivity |]. cbn [map existsb].
  rewrite IH. cbn [body ix_rr]. rewrite (ix_lit_reads_ix S hs (body r) [] Hm). reflexivity.
Qed.

Lemma ix_reads_own : forall S rs, ix_specs_ok S -> ix_rules_ok S rs -> reads_own (map (ix_rr S) rs) = reads_own rs.
Proof.
  intros S rs Hok Hrs. unfold reads_own.
  assert (Hh : heads (map (ix_rr S) rs) = heads rs) by (unfold heads; rewrite map_map; reflexivity).
  rewrite Hh.
  assert (Hm : forall sp, In sp S -> mem (ixs_r sp) (heads rs) = false /\ mem (ixs_x sp) (heads rs) = false).
  { intros sp Hin. unfold ix_rules_ok in Hrs. rewrite Forall_forall in Hrs. split.
    - destruct (mem (ixs_r sp) (heads rs)) eqn:E; [| reflexivity]. apply mem_iff in E. unfold heads in E.
      apply in_map_iff in E as [r [Hr Hin']]. destruct (Hrs r Hin') as [_ [_ C]]. exfalso. exact (C sp Hin Hr).
    - destruct (mem (ixs_x sp) (heads rs)) eqn:E; [| reflexivity]. apply mem_iff in E. unfold heads in E.
      apply in_map_iff in E as [r [Hr Hin']]. destruct (Hrs r Hin') as [A _]. destruct Hok as [_ Hs].
      destruct (Hs sp Hin) as [B _]. congruence. }
  exact (existsb_ix_rules S (heads rs) rs Hm).
Qed.

Lemma ix_saturate : forall fuel S rs d' d, ix_xrel S d' d -> ix_specs_ok S -> ix_rules_ok S rs ->
  StronglySorted flt d' -> StronglySorted flt d ->
  match saturate_ref fuel (map (ix_rr S) rs) d', saturate_ref fuel rs d with
  | Some a, Some b => ix_xrel S a b /\ StronglySorted flt a /\ StronglySorted flt b
  | None, None => True
  | _, _ => False
  end.
Proof.
  induction fuel as [|n IH]; intros S rs d' d Hrel Hok Hrs S' Sd; [exact I |].
  cbn [saturate_ref]. rewrite (ix_reads_own S rs Hok Hrs).
  destruct (ix_apply_all S rs d' d Hrel Hok Hrs S' Sd) as [R C].
  pose proof (proj1 (proj2 (proj2 (apply_all_spec d' (map (ix_rr S) rs) d'))) S') as So'.
  pose proof (proj1 (proj2 (proj2 (apply_all_spec d rs d))) Sd) as So.
  destruct (apply_all d' (map (ix_rr S) rs) d') as [l' ch']. destruct (apply_all d rs d) as [l ch].
  cbn [fst snd] in R, C, So', So. subst ch'.
  destruct (negb (reads_own rs)); [auto |]. destruct ch; [apply IH; auto | auto].
Qed.

Lemma ix_run_strata : forall fuel S ss d' d, ix_xrel S d' d -> ix_specs_ok S -> Forall (ix_rules_ok S) ss ->
  StronglySorted flt d' -> StronglySorted flt d ->
  match run_strata fuel (map (map (ix_rr S)) ss) d', run_strata fuel ss d with
  | Some a, Some b => ix_xrel S a b /\ StronglySorted flt a /\ StronglySorted flt b
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros fuel S ss. induction ss as [|rs ss IH]; intros d' d Hrel Hok Hss S' Sd; cbn [map run_strata]; [auto |].
  rewrite !saturate_eq. inversion Hss as [|x y Hrs Hss']; subst.
  pose proof (ix_saturate fuel S rs d' d Hrel Hok Hrs S' Sd) as H.
  destruct (saturate_ref fuel (map (ix_rr S) rs) d') as [a|]; destruct (saturate_ref fuel rs d) as [b|];
    try contradiction; [| exact I].
  destruct H as [R [Sa Sb]]. apply IH; auto.
Qed.

Lemma ix_run_strata_app : forall fuel s1 s2 d,
  run_strata fuel (s1 ++ s2) d = match run_strata fuel s1 d with Some d1 => run_strata fuel s2 d1 | None => None end.
Proof.
  intros fuel s1. induction s1 as [|s s1 IH]; intros s2 d; cbn [app run_strata]; [reflexivity |].
  destruct (saturate fuel s d); [apply IH | reflexivity].
Qed.

Lemma ix_fact_snoc : forall S0 sp d X vs,
  ix_fact (S0 ++ [sp]) d X vs <-> ix_fact S0 d X vs \/
    (ixs_x sp = X /\ exists ws, In (ixs_r sp, ws) d /\ length ws = ixs_n sp /\ vs = ixperm (ixs_c sp) ws).
Proof.
  intros S0 sp d X vs. unfold ix_fact. split.
  - intros [q [ws [Hin [Hx [Hw [L R]]]]]]. apply in_app_iff in Hin as [Hin | [<- | []]].
    + left. exists q, ws. auto.
    + right. split; [exact Hx |]. exists ws. auto.
  - intros [[q [ws [Hin [Hx [Hw [L R]]]]]] | [Hx [ws [Hw [L R]]]]].
    + exists q, ws. split; [apply in_app_iff; left; exact Hin | auto].
    + exists sp, ws. split; [apply in_app_iff; right; left; reflexivity | auto].
Qed.

(** The index strata, from a database without index facts. *)
Lemma ix_index_strata : forall fuel S1 S0 d' d, 0 < fuel -> ix_specs_ok (S0 ++ S1) -> ix_xrel S0 d' d ->
  StronglySorted flt d' ->
  exists d1, run_strata fuel (map (fun sp => [ix_rule sp]) S1) d' = Some d1 /\ ix_xrel (S0 ++ S1) d1 d /\ StronglySorted flt d1.
Proof.
  intros fuel S1. induction S1 as [|sp S1 IH]; intros S0 d' d Hf Hok Hrel S'.
  - exists d'. rewrite app_nil_r. auto.
  - assert (Hsp : ixname (ixs_x sp) = true /\ ixname (ixs_r sp) = false /\ distinct (ix_vars (ixs_n sp)) = true).
    { destruct Hok as [_ Hs]. apply Hs. apply in_app_iff. right. left. reflexivity. }
    destruct Hsp as [Ix [Ir Dv]].
    cbn [map run_strata]. rewrite saturate_eq. destruct fuel as [|n]; [lia |]. cbn [saturate_ref].
    assert (Hro : reads_own [ix_rule sp] = false).
    { unfold reads_own, heads, mem. cbn. destruct (String.eqb (ixs_r sp) (ixs_x sp)) eqn:E; [| reflexivity].
      apply String.eqb_eq in E. rewrite E in Ir. congruence. }
    rewrite Hro. cbn [negb].
    destruct (apply_all_spec d' [ix_rule sp] d') as [I [_ [So _]]].
    destruct (apply_all d' [ix_rule sp] d') as [d1 ch]. cbn [fst] in I, So. cbn [negb].
    assert (Hout : forall x, In x (flat_map (apply_rule d') [ix_rule sp]) <->
                   exists ws, In (ixs_r sp, ws) d' /\ length ws = ixs_n sp /\ x = (ixs_x sp, ixperm (ixs_c sp) ws)).
    { intros x. cbn [flat_map]. rewrite app_nil_r. exact (ix_rule_out sp d' x Dv). }
    pose proof Hrel as [P X].
    assert (R1 : ix_xrel (S0 ++ [sp]) d1 d).
    { split.
      - intros f If. rewrite I, Hout. split.
        + intros [H | [ws [_ [_ ->]]]]; [exact (proj1 (P f If) H) | cbn in If; congruence].
        + intros H. left. exact (proj2 (P f If) H).
      - intros Xn vs IX. rewrite I, Hout, ix_fact_snoc, (X Xn vs IX). split.
        + intros [H | [ws [Hw [L E]]]]; [left; exact H | right]. injection E as -> ->. split; [reflexivity |].
          exists ws. split; [exact (proj1 (P (ixs_r sp, ws) Ir) Hw) | auto].
        + intros [H | [<- [ws [Hw [L ->]]]]]; [left; exact H | right]. exists ws.
          split; [exact (proj2 (P (ixs_r sp, ws) Ir) Hw) | auto]. }
    destruct (IH (S0 ++ [sp]) d1 d ltac:(lia) ltac:(rewrite <- app_assoc; exact Hok) R1 (So S')) as [d2 [E2 [R2 S2]]].
    exists d2. rewrite <- app_assoc in R2. auto.
Qed.

(** ** The tick *)

Lemma ix_spec_ok_spec : forall S p, ix_spec_ok_b S p = true ->
  ix_specs_ok S /\ (forall d, In d (decls p) -> ixname (rname d) = false) /\
  Forall (ix_rules_ok S) (strata p) /\
  Forall (fun r => Forall (fun y => ixname y = false) (body_rels (body r))) (next_rules p).
Proof.
  intros S p H. unfold ix_spec_ok_b, ix_hyg in H.
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H H2]. apply andb_true_iff in H as [H0 H1].
  rewrite forallb_forall in H0, H1, H3.
  assert (Hr : forall r, In r (concat (strata p) ++ next_rules p) -> ixname (head r) = false /\
                 Forall (fun y => ixname y = false) (body_rels (body r))).
  { intros r Hr. apply H1 in Hr. apply andb_true_iff in Hr as [A B]. apply negb_true_iff in A.
    split; [exact A |]. apply Forall_forall. intros y Hy. rewrite forallb_forall in B. apply negb_true_iff, B, Hy. }
  split; [| split; [| split]].
  - split; [exact (ix_distinct_nodup _ H2) |]. intros sp Hin. specialize (H3 sp Hin).
    apply andb_true_iff in H3 as [H3 _]. apply andb_true_iff in H3 as [H3 C]. apply andb_true_iff in H3 as [A B].
    apply negb_true_iff in B. auto.
  - intros d Hd. apply negb_true_iff, H0, Hd.
  - apply Forall_forall. intros rs Hrs. apply Forall_forall. intros r Hr0.
    assert (Hin : In r (concat (strata p))) by (apply in_concat; exists rs; auto).
    destruct (Hr r ltac:(apply in_app_iff; left; exact Hin)) as [A B]. split; [exact A |]. split; [exact B |].
    intros sp Hsp E. specialize (H3 sp Hsp). apply andb_true_iff in H3 as [_ H3]. rewrite forallb_forall in H3.
    specialize (H3 r Hin). rewrite E, String.eqb_refl in H3. discriminate.
  - apply Forall_forall. intros r Hr0. exact (proj2 (Hr r ltac:(apply in_app_iff; right; exact Hr0))).
Qed.

Lemma find_decl_ix : forall D S x, (forall d, In d D -> ixname (rname d) = false) -> (forall sp, In sp S -> ixname (ixs_x sp) = true) ->
  find_decl (D ++ map ix_decl S) x =
  if ixname x then match find_decl (map ix_decl S) x with Some d => Some d | None => None end else find_decl D x.
Proof.
  intros D S x HD HS. rewrite ix_find_decl_app. destruct (find_decl D x) as [d|] eqn:E.
  - destruct (ix_find_decl_name D x d E) as [N I]. subst x. rewrite (HD d I). reflexivity.
  - destruct (ixname x) eqn:Ix; [destruct (find_decl (map ix_decl S) x); reflexivity |].
    destruct (find_decl (map ix_decl S) x) as [d|] eqn:E2; [| reflexivity].
    destruct (ix_find_decl_name _ x d E2) as [N I]. apply in_map_iff in I as [sp [<- Hsp]].
    cbn in N. subst x. rewrite (HS sp Hsp) in Ix. discriminate.
Qed.

Lemma has_role_ix : forall D S f, (forall d, In d D -> ixname (rname d) = false) -> (forall sp, In sp S -> ixname (ixs_x sp) = true) ->
  has_role (D ++ map ix_decl S) Output f = if ixname (fst f) then false else has_role D Output f.
Proof.
  intros D S f HD HS. unfold has_role. rewrite (find_decl_ix D S (fst f) HD HS).
  destruct (ixname (fst f)); [| reflexivity].
  destruct (find_decl (map ix_decl S) (fst f)) as [d|] eqn:E; [| reflexivity].
  destruct (ix_find_decl_name _ _ d E) as [_ I]. apply in_map_iff in I as [sp [<- _]]. reflexivity.
Qed.

Theorem tick_ix_with : forall fuel S p s i, 0 < fuel -> ix_spec_ok_b S p = true ->
  StronglySorted flt s -> (forall f, In f s -> ixname (fst f) = false) ->
  tick fuel (ix_with S p) s (ix_strip i) = tick fuel p s i.
Proof.
  intros fuel S p s i Hf Hok Ss Hs.
  destruct (ix_spec_ok_spec S p Hok) as [HS [HD [Hst Hnx]]].
  assert (HSx : forall sp, In sp S -> ixname (ixs_x sp) = true) by (intros sp Hsp; apply (proj2 HS sp Hsp)).
  rewrite !tick_eq. cbn [ix_with strata decls next_rules]. rewrite ix_run_strata_app.
  set (d0' := add_facts (ix_strip i) s). set (d0 := add_facts i s).
  assert (Ha : forall x fs d, In x (add_facts fs d) <-> In x fs \/ In x d).
  { intros x fs d. split; [apply in_add_facts | intros [H | H]; [apply add_facts_in | apply add_facts_keep]; exact H]. }
  assert (R0 : ix_xrel [] d0' d0).
  { split.
    - intros f If. unfold d0', d0. rewrite !Ha. unfold ix_strip. rewrite filter_In, If. cbn [negb]. tauto.
    - intros X vs IX. unfold d0'. rewrite Ha. unfold ix_strip. rewrite filter_In. cbn [fst]. rewrite IX. cbn [negb].
      split; [| intros [sp [ws [[] _]]]]. intros [[_ C] | H]; [discriminate |]. specialize (Hs _ H). cbn in Hs. congruence. }
  assert (S0' : StronglySorted flt d0') by (apply add_facts_sorted; exact Ss).
  assert (S0 : StronglySorted flt d0) by (apply add_facts_sorted; exact Ss).
  destruct (ix_index_strata fuel S [] d0' d0 Hf HS R0 S0') as [d1 [E1 [R1 S1]]].
  rewrite E1.
  pose proof (ix_run_strata fuel S (strata p) d1 d0 R1 HS Hst S1 S0) as H.
  destruct (run_strata fuel (map (map (ix_rr S)) (strata p)) d1) as [a|];
    destruct (run_strata fuel (strata p) d0) as [b|]; try contradiction; [| reflexivity].
  destruct H as [R [Sa Sb]]. f_equal. f_equal.
  - apply fsorted_unique.
    + apply (proj1 (proj2 (proj2 (apply_all_spec a _ [])))). constructor.
    + apply (proj1 (proj2 (proj2 (apply_all_spec b _ [])))). constructor.
    + intros x. rewrite (proj1 (apply_all_spec a _ [])), (proj1 (apply_all_spec b _ [])).
      rewrite (ix_outs_iff S a b (next_rules p) x R HS Hnx). reflexivity.
  - rewrite !outputs_eq. apply fsorted_unique; [apply sorted_filter; exact Sa | apply sorted_filter; exact Sb |].
    intros f. rewrite !filter_In, (has_role_ix (decls p) S f HD HSx).
    destruct (ixname (fst f)) eqn:If.
    + split; intros [_ C]; [discriminate |]. unfold has_role in C.
      destruct (find_decl (decls p) (fst f)) as [dd|] eqn:E; [| discriminate].
      destruct (ix_find_decl_name _ _ dd E) as [N I]. rewrite <- N in If. rewrite (HD dd I) in If. discriminate.
    + destruct R as [P _]. rewrite (P f If). reflexivity.
Qed.

Lemma ix_hyg_decls : forall p, ix_hyg p = true -> forall d, In d (decls p) -> ixname (rname d) = false.
Proof.
  intros p H d Hd. unfold ix_hyg in H. apply andb_true_iff in H as [H _]. rewrite forallb_forall in H.
  apply negb_true_iff, H, Hd.
Qed.

Lemma ix_sel_ok : forall all p, ix_hyg p = true -> ix_spec_ok_b (ix_sel_by all p) p = true.
Proof.
  intros all p H. unfold ix_sel_by. destruct (ix_spec_ok_b (ix_specs_by all p) p) eqn:E; [exact E |].
  unfold ix_spec_ok_b. rewrite H. reflexivity.
Qed.

(** The headline: the rewritten program's tick is the program's. *)
Theorem tick_ix_prog_by : forall all fuel p s i, 0 < fuel -> ix_hyg p = true ->
  StronglySorted flt s -> (forall f, In f s -> ixname (fst f) = false) ->
  tick fuel (ix_prog_by all p) s (ix_strip i) = tick fuel p s i.
Proof. intros all fuel p s i Hf Hh Ss Hs. apply tick_ix_with; auto. apply ix_sel_ok, Hh. Qed.

(** ** The skipping code of the rewritten program *)

Definition genwx_by (all : bool) (fuel : nat) (p : prog) : option gcodec := if ix_hyg p then genw fuel (ix_prog_by all p) else None.

(** The carried tables' column types, for the host. *)
Definition genwx_sts_by (all : bool) (p : prog) : option (list (list ty)) := genw_sts (ix_prog_by all p).

Lemma states_ix : forall all p x, ix_hyg p = true -> (In x (states_of (ix_prog_by all p)) <-> In x (states_of p)).
Proof.
  intros all p x Hh. pose proof (ix_hyg_decls p Hh) as HD.
  assert (HS : forall sp, In sp (ix_sel_by all p) -> ixname (ixs_x sp) = true).
  { intros sp Hsp. destruct (ix_spec_ok_spec _ p (ix_sel_ok all p Hh)) as [[_ Hs] _]. apply (Hs sp Hsp). }
  unfold states_of, ix_prog_by, ix_with. cbn [decls]. rewrite !filter_In, !rsort_in, map_app, in_app_iff.
  unfold grole_of. rewrite (find_decl_ix (decls p) (ix_sel_by all p) x HD HS).
  destruct (ixname x) eqn:Ix.
  - split.
    + intros [_ C]. destruct (find_decl (map ix_decl (ix_sel_by all p)) x) as [d|] eqn:E; [| discriminate].
      destruct (ix_find_decl_name _ _ d E) as [_ I]. apply in_map_iff in I as [sp [<- _]]. discriminate.
    + intros [Hx C]. apply in_map_iff in Hx as [d [<- Hd]]. rewrite (HD d Hd) in Ix. discriminate.
  - split.
    + intros [[Hx | Hx] C]; [split; [exact Hx | exact C] |]. exfalso.
      apply in_map_iff in Hx as [d [<- Hd]]. apply in_map_iff in Hd as [sp [<- Hsp]]. cbn in Ix.
      rewrite (HS sp Hsp) in Ix. discriminate.
    + intros [Hx C]. split; [left; exact Hx | exact C].
Qed.

Lemma states_ix_name : forall all p x, ix_hyg p = true -> In x (states_of (ix_prog_by all p)) -> ixname x = false.
Proof.
  intros all p x Hh Hx. apply (states_ix all p x Hh) in Hx. unfold states_of in Hx. apply filter_In in Hx as [Hx _].
  apply rsort_in, in_map_iff in Hx as [d [<- Hd]]. exact (ix_hyg_decls p Hh d Hd).
Qed.

Lemma genw_fuel_pos : forall fuel p g, genw fuel p = Some g -> 0 < fuel.
Proof.
  intros fuel p g H. unfold genw in H.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:E;
    [| discriminate].
  apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [_ E]. apply PeanoNat.Nat.ltb_lt. exact E.
Qed.

Theorem genwx_by_load_spec : forall all fuel p g s t,
  genwx_by all fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepw fuel (ix_prog_by all p) t s.
Proof.
  intros all fuel p g s t Hg Ss Hsr Hl. unfold genwx_by in Hg. destruct (ix_hyg p) eqn:Hh; [| discriminate].
  apply (genw_load_spec fuel (ix_prog_by all p) g s t Hg Ss); [| exact Hl].
  intros f Hf. apply (proj2 (states_ix all p (fst f) Hh)). exact (Hsr f Hf).
Qed.

(** A tick of [genwx]'s code on the inputs without index facts: the
    program's tick on the inputs. *)
Theorem genwx_by_tick_spec : forall all fuel p g t s inputs t' adds dels outs,
  genwx_by all fuel p = Some g -> crepw fuel (ix_prog_by all p) t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepw fuel (ix_prog_by all p) t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros all fuel p g t s inputs t' adds dels outs Hg Hc Hr. unfold genwx_by in Hg. destruct (ix_hyg p) eqn:Hh; [| discriminate].
  destruct (genw_tick_spec fuel (ix_prog_by all p) g t s (ix_strip inputs) t' adds dels outs Hg Hc Hr) as [s' [Ht Rest]].
  exists s'. split; [| exact Rest].
  rewrite <- (tick_ix_prog_by all fuel p s inputs (genw_fuel_pos _ _ _ Hg) Hh (crepw_sorted _ _ _ _ Hc)); [exact Ht |].
  intros f Hf. destruct Hc as [_ [[_ [_ [Hsr _]]] _]]. exact (states_ix_name all p (fst f) Hh (Hsr f Hf)).
Qed.

(** The default: indexes on relations the program never changes. *)
Definition genwx (fuel : nat) (p : prog) : option gcodec := genwx_by false fuel p.
Definition genwx_sts (p : prog) : option (list (list ty)) := genwx_sts_by false p.

(** The headline: the rewritten program's tick is the program's. *)
Theorem tick_ix_prog : forall fuel p s i, 0 < fuel -> ix_hyg p = true ->
  StronglySorted flt s -> (forall f, In f s -> ixname (fst f) = false) ->
  tick fuel (ix_prog p) s (ix_strip i) = tick fuel p s i.
Proof. intros. apply tick_ix_prog_by; assumption. Qed.

Theorem genwx_load_spec : forall fuel p g s t,
  genwx fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepw fuel (ix_prog p) t s.
Proof. intros fuel p. exact (genwx_by_load_spec false fuel p). Qed.

(** A tick of [genwx]'s code on the inputs without index facts: the
    program's tick on the inputs. *)
Theorem genwx_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  genwx fuel p = Some g -> crepw fuel (ix_prog p) t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepw fuel (ix_prog p) t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof. intros fuel p. exact (genwx_by_tick_spec false fuel p). Qed.
