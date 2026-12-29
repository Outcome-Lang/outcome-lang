(** * Re-using proofs: obligations, slices, and a sound proof cache.

    Every whole-program check ([props_ok], [next_ok], [derived_keys_ok],
    [state_keys_ok], [answers_ok]) is a conjunction of small proofs: one per
    rule and property, per pair of rules writing a key, per [answers]. Each
    of those reads only part of the program: the declarations, properties
    and keys of the relations its rules mention, and the rules a closure
    might use. Here each one becomes an [oblig]ation that carries exactly
    that slice, and we prove that checking the slice gives the same answer
    as checking against the whole program ([*_agree], [*_ob_ok]).

    So an obligation's result depends only on its own contents, and a
    compiler can remember the obligations it has proved (within one compile,
    and from one compile to the next, keyed by a hash of the obligation).
    The cached checks ([*_c]) take that memory as an oracle and are proved to
    imply the original checks, assuming only that the oracle never says an
    obligation holds when it does not ([cache_ok]). The main theorems are
    unchanged: they still take [props_ok p I = true] and so on.

    Two gaps between [cache_ok] and what the compiler does:
    - The decision procedure's step budget. Here [Props.refute_fuel] is one
      constant, so [ob_ok] is a fixed function. The extracted code reads it
      from a mutable budget instead ([Ol_budget.fuel ()], see
      [extraction/Extract.v]), which [ol --check-budget N] sets, and which the
      compiler varies within a compile (for inferred lemmas) and which can
      differ between compiles. So a remembered [true] may have been computed
      at another budget than the one [ob_ok] names: the compiler's cache
      satisfies "the obligation holds at some budget", not [cache_ok] as
      stated. This is harmless: [ob_ok] at any budget is sound (every
      soundness lemma, [refute_sound] first, holds for all fuel), so what a
      cached [true] promises is still true. Stating it in Rocq would need
      [refute_fuel] as a parameter of the checks, which lives in [Props.v].
    - The file. Between compiles the cache is read back from
      [.ol-cache/FILE.proofs] with no integrity check: it is trusted like
      the compiler itself, and anyone who can write it can make the compiler
      accept an obligation that does not hold. Delete the directory (or use
      [ol check --fresh]) to check everything again.

    Artifact certificate verification uses only the UNCACHED checkers. Its
    extracted refutation mode checks supplied evidence and can change which
    searches succeed; the extensional equalities here unfold the ordinary
    RFSearch definition and are not asserted for that stateful routing mode.
    Refutation soundness covers every mode and every proposed proof. *)

From Stdlib Require Import ZArith String List Bool Lia Arith.
From OC Require Import Types Expr Rules Safety Semantics Props Outcomes Protocol Platform Temporal Static Answers.
Import ListNotations.
Open Scope list_scope.

(** ** The checker reads its typing environment only by applying it

    Two environments that agree on every atom give the same results. (This
    is extensionality for the functions that take one, proved without the
    axiom of functional extensionality.) *)

Definition aenv_eq (G G' : aenv) : Prop := forall a, G a = G' a.

Lemma existsb_ext' : forall {A} (f g : A -> bool) l, (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros A f g l H. induction l as [|x l IH]; simpl; [reflexivity |]. rewrite H, IH. reflexivity. Qed.

Lemma is_int_ext : forall G G' t, aenv_eq G G' -> is_int G t = is_int G' t.
Proof. intros G G' t H. unfold is_int. destruct t; try reflexivity. rewrite H. reflexivity. Qed.

Lemma is_str_ext : forall G G' t, aenv_eq G G' -> is_str G t = is_str G' t.
Proof. intros G G' t H. unfold is_str. destruct t; try reflexivity. rewrite H. reflexivity. Qed.

Lemma lit_str_cons_ext : forall G G' l, aenv_eq G G' -> lit_str_cons G l = lit_str_cons G' l.
Proof.
  intros G G' l H. destruct l as [t|t]; try reflexivity.
  destruct t as [| | | o a b | | |]; try reflexivity.
  destruct o; try reflexivity. cbn [lit_str_cons].
  destruct (tm_eq_dec b (TC (VStr ""))); [rewrite (is_str_ext G G' a H); reflexivity |].
  destruct (tm_eq_dec a (TC (VStr ""))); [rewrite (is_str_ext G G' b H); reflexivity | reflexivity].
Qed.

Lemma expand_ext : forall G G' l, aenv_eq G G' -> expand G l = expand G' l.
Proof.
  intros G G' l H. destruct l as [t|t]; [reflexivity |].
  destruct t as [a|c|o a|o a b|c a b|a b|x e a]; try reflexivity.
  destruct o; try reflexivity. cbn [expand].
  rewrite (is_int_ext G G' a H), (is_int_ext G G' b H). reflexivity.
Qed.

Lemma expand_any_ext : forall G G' l, aenv_eq G G' -> expand_any G l = expand_any G' l.
Proof. intros G G' l H. unfold expand_any. rewrite (expand_ext G G' l H). reflexivity. Qed.

Lemma cls_cons_ext : forall G G' c, aenv_eq G G' -> cls_cons G c = cls_cons G' c.
Proof.
  intros G G' c H. destruct c as [|t0 ts]; [reflexivity |]. cbn [cls_cons].
  rewrite (existsb_ext' (is_int G) (is_int G')) by (intros; apply is_int_ext; exact H). reflexivity.
Qed.

Lemma fm_contra_ext : forall G G' cls lits, aenv_eq G G' -> fm_contra G cls lits = fm_contra G' cls lits.
Proof.
  intros G G' cls lits H. unfold fm_contra, lia_polys.
  rewrite (flat_map_ext (lit_str_cons G) (lit_str_cons G')) by (intros; apply lit_str_cons_ext; exact H).
  rewrite (flat_map_ext (cls_cons G) (cls_cons G')) by (intros; apply cls_cons_ext; exact H).
  reflexivity.
Qed.

Lemma theory0_ext : forall G G' lits, aenv_eq G G' -> theory0 G lits = theory0 G' lits.
Proof. intros G G' lits H. unfold theory0. cbv zeta. rewrite (fm_contra_ext G G' _ _ H). reflexivity. Qed.

Lemma theory_ext : forall G G' lits, aenv_eq G G' -> theory G lits = theory G' lits.
Proof. intros G G' lits H. unfold theory. rewrite !(theory0_ext G G' _ H). reflexivity. Qed.

Lemma theory_full_ext : forall G G' lits, aenv_eq G G' -> theory_full G lits = theory_full G' lits.
Proof. intros G G' lits H. unfold theory_full. rewrite (theory_ext G G' _ H). reflexivity. Qed.

Lemma prune_ext : forall G G' lits h, aenv_eq G G' -> prune G lits h = prune G' lits h.
Proof.
  intros G G' lits h H. induction h as [| | l | a IHa b IHb | a IHa b IHb]; cbn [prune]; try reflexivity.
  - rewrite (theory_ext G G' _ H). reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.

Lemma refute_go_ext : forall fuel budget G G' lits todo, aenv_eq G G' ->
  refute_go fuel budget G lits todo = refute_go fuel budget G' lits todo.
Proof.
  intros fuel. induction fuel as [|n IH]; intros budget G G' lits todo H; [reflexivity |].
  destruct budget as [|k]; [reflexivity |].
  cbn [refute_go]. destruct todo as [|h rest]; [rewrite (theory_full_ext G G' _ H); reflexivity |].
  destruct h as [| | l | a b | a b].
  - apply IH; exact H.
  - reflexivity.
  - rewrite (expand_any_ext G G' l H). destruct (expand_any G' l); apply IH; exact H.
  - apply IH; exact H.
  - destruct (existsb (fun x => negb (is_or x)) rest); [apply IH; exact H |].
    rewrite (theory_ext G G' _ H). destruct (theory G' lits); [reflexivity |].
    rewrite (new_bounds_ext G G' lits (HO a b :: rest) H).
    destruct (new_bounds G' lits (HO a b :: rest)) as [| bl bs]; [| apply IH; exact H].
    rewrite (map_ext (prune G lits) (prune G' lits)) by (intros; apply prune_ext; exact H).
    destruct (existsb is_hf _); [reflexivity |].
    destruct (existsb (fun x => negb (is_or x)) _); [apply IH; exact H |].
    destruct (split_comp lits _) as [[[cl ct] rt]|].
    { rewrite (IH k G G' cl ct H). destruct (refute_go n k G' cl ct) as [[w|] k']; [| reflexivity].
      rewrite (IH k' G G' lits rt H). reflexivity. }
    destruct (pick_small _) as [|h' rest']; [reflexivity |].
    destruct h' as [| | l | a' b' | a' b']; try reflexivity.
    rewrite (IH k G G' lits (a' :: rest') H).
    destruct (refute_go n k G' lits (a' :: rest')) as [[w|] k']; [reflexivity |].
    apply IH; exact H.
Qed.

Lemma refute_ext : forall fuel G G' lits todo, aenv_eq G G' ->
  refute fuel G lits todo = refute fuel G' lits todo.
Proof. intros. unfold refute, refutation_mode_for. rewrite (refute_go_ext _ _ G G' _ _ H). reflexivity. Qed.

(** ** Agreement: two programs that say the same about some relations *)

Definition cols_agree (S : list rel) (D D' : list reldecl) : Prop :=
  forall r, In r S -> cols D r = cols D' r.
Definition props_agree (S : list rel) (I I' : props) : Prop :=
  forall r, In r S -> props_of I r = props_of I' r.
Definition keys_agree (S : list rel) (K K' : list (rel * list nat)) : Prop :=
  forall r, In r S -> known_keys K r = known_keys K' r.

(** The relations a body mentions (read or negated), and the ones it reads. *)
Definition lit_rels (ls : list literal) : list rel :=
  flat_map (fun l => match l with LPos r _ | LNeg r _ => [r] | _ => [] end) ls.

Definition reads (ls : list literal) : list rel := map fst (insts ls).

Lemma reads_lit_rels : forall ls r, In r (reads ls) -> In r (lit_rels ls).
Proof.
  unfold reads. induction ls as [|l ls IH]; intros r H; [contradiction |].
  destruct l as [x ps|x ps|x e|e | x e]; simpl in *; auto.
  destruct H as [<- | H]; auto.
Qed.

Lemma check_body_agree : forall D D' G ls, cols_agree (lit_rels ls) D D' ->
  check_body D G ls = check_body D' G ls.
Proof.
  intros D D' G ls. revert G. induction ls as [|l ls IH]; intros G HD; [reflexivity |].
  assert (HD' : cols_agree (lit_rels ls) D D').
  { intros r Hr. apply HD. destruct l; simpl; auto. }
  destruct l as [r ps|r ps|x e|e | x e]; cbn [check_body].
  - rewrite (HD r) by (simpl; auto). destruct (cols D' r); [| reflexivity].
    destruct (check_pats G ps l); [apply IH; exact HD' | reflexivity].
  - rewrite (HD r) by (simpl; auto). destruct (cols D' r); [| reflexivity].
    destruct (check_neg_pats G ps l); [apply IH; exact HD' | reflexivity].
  - destruct (lookup G x); [reflexivity |]. destruct (typeof G e); [apply IH; exact HD' | reflexivity].
  - destruct (typeof G e) as [[]|]; try reflexivity. apply IH; exact HD'.
  - destruct (lookup G x); [reflexivity |].
    destruct (typeof G e) as [[| | | | ? ? | ? ? | t]|]; try reflexivity. apply IH; exact HD'.
Qed.

Lemma body_hyps_agree : forall I I' j ls, props_agree (reads ls) I I' -> body_hyps I j ls = body_hyps I' j ls.
Proof.
  intros I I' j ls. revert j. induction ls as [|l ls IH]; intros j HI; [reflexivity |].
  assert (HI' : props_agree (reads ls) I I').
  { intros r Hr. apply HI. unfold reads in *. destruct l; simpl; auto. }
  destruct l as [r ps|r ps|x e|e | x e]; cbn [body_hyps].
  - unfold inst_hyps. rewrite (HI r) by (unfold reads; simpl; auto). rewrite (IH (S j) HI'). reflexivity.
  - apply IH; exact HI'.
  - destruct (tr rule_map e); rewrite (IH j HI'); reflexivity.
  - rewrite (IH j HI'). reflexivity.
  - rewrite (IH j HI'). reflexivity.
Qed.

Lemma body_hyps_n_agree : forall mkv compact I I' j ls, props_agree (reads ls) I I' ->
  body_hyps_n mkv compact I j ls = body_hyps_n mkv compact I' j ls.
Proof.
  intros mkv compact I I' j ls. revert j. induction ls as [|l ls IH]; intros j HI; [reflexivity |].
  assert (HI' : props_agree (reads ls) I I').
  { intros r Hr. apply HI. unfold reads in *. destruct l; simpl; auto. }
  destruct l as [r ps|r ps|x e|e | x e]; cbn [body_hyps_n].
  - unfold inst_hyps_n. rewrite (HI r) by (unfold reads; simpl; auto). rewrite (IH (S j) HI'). reflexivity.
  - apply IH; exact HI'.
  - destruct (key_term mkv compact e); rewrite (IH j HI'); reflexivity.
  - destruct (key_detail compact e); rewrite (IH j HI'); reflexivity.
  - destruct (negb compact); rewrite (IH j HI'); reflexivity.
Qed.

Lemma rule_aenv_agree : forall D D' G is h, cols_agree (h :: map fst is) D D' ->
  aenv_eq (rule_aenv D G is h) (rule_aenv D' G is h).
Proof.
  intros D D' G is h HD a. destruct a as [x|j i|i|x|k]; cbn [rule_aenv]; try reflexivity.
  - destruct (nth_error is j) as [[r ps]|] eqn:E; [| reflexivity].
    rewrite (HD r); [reflexivity |]. right. apply nth_error_In in E. apply in_map_iff. exists (r, ps). auto.
  - rewrite (HD h); [reflexivity | left; reflexivity].
Qed.

Theorem prove_prop_agree : forall D D' I I' r G pr,
  cols_agree (head r :: reads (body r)) D D' -> props_agree (reads (body r)) I I' ->
  prove_prop D I r G pr = prove_prop D' I' r G pr.
Proof.
  intros D D' I I' r G pr HD HI. unfold prove_prop.
  rewrite (body_hyps_agree I I' 0 (body r) HI).
  apply refute_ext. apply rule_aenv_agree. exact HD.
Qed.

(** ** Keys: the facts two rules read, and their closures *)

Lemma flat_map_ext_in : forall {A B} (f g : A -> list B) l,
  (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof.
  intros A B f g l H. induction l as [|x l IH]; simpl; [reflexivity |].
  rewrite H by (left; reflexivity). rewrite IH by (intros y Hy; apply H; right; exact Hy). reflexivity.
Qed.

Lemma flat_map_filter : forall {A B} (f : A -> list B) (p : A -> bool) l,
  (forall x, In x l -> p x = false -> f x = []) -> flat_map f (filter p l) = flat_map f l.
Proof.
  intros A B f p l H. induction l as [|x l IH]; [reflexivity |].
  assert (IH' : flat_map f (filter p l) = flat_map f l) by (apply IH; intros y Hy; apply H; right; exact Hy).
  cbn [filter]. destruct (p x) eqn:E; cbn [flat_map]; rewrite IH'; [reflexivity |].
  rewrite (H x (or_introl eq_refl) E). reflexivity.
Qed.

Lemma in_numbered_from_in : forall {A} (l : list A) j x, In (j, x) (numbered_from l) -> In x l.
Proof. intros A l j x H. apply numbered_from_nth in H. apply nth_error_In in H. exact H. Qed.

Lemma key_hyps_agree : forall K K' all, keys_agree (map fst all) K K' -> key_hyps K all = key_hyps K' all.
Proof.
  intros K K' all HK. unfold key_hyps. apply flat_map_ext_in.
  intros [[a [ra psa]] [b [rb psb]]] Hin.
  apply pairs_of_in in Hin as [Ha _]. apply in_numbered_from_in in Ha.
  rewrite (HK ra); [reflexivity |]. apply in_map_iff. exists (ra, psa). auto.
Qed.

Definition memr (S : list rel) (r : rel) : bool := existsb (String.eqb r) S.

Lemma memr_In : forall S r, memr S r = true <-> In r S.
Proof.
  intros S r. unfold memr. rewrite existsb_exists. split.
  - intros [x [Hx E]]. apply String.eqb_eq in E. subst. exact Hx.
  - intros H. exists r. split; [exact H | apply String.eqb_refl].
Qed.

(** The rules a closure may use: ones whose first literal reads one of [S]. *)
Definition restrict_defs (S : list rel) (defs : list rule) : list rule :=
  filter (fun rq => match ragg rq, body rq with None, LPos s _ :: _ => memr S s | _, _ => false end) defs.

Lemma closures_restrict : forall S defs all, (forall r, In r (map fst all) -> In r S) ->
  closures (restrict_defs S defs) all = closures defs all.
Proof.
  intros S defs all HS. unfold closures. apply flat_map_ext_in.
  intros [j [r ps]] Hin. cbv beta iota. unfold restrict_defs. apply flat_map_filter.
  intros rq _ Hp. unfold closure_entry, closure_of.
  destruct (ragg rq); [reflexivity |]. destruct (body rq) as [|l rest]; [reflexivity |].
  destruct l as [s ps'|s ps'|x e|e | x e]; try reflexivity.
  destruct (guards_of rest); [| reflexivity].
  destruct (String.eqb s r) eqn:E; [| reflexivity].
  apply String.eqb_eq in E. subst s. exfalso.
  assert (Hr : In r S).
  { apply HS. apply in_numbered_from_in in Hin. apply in_map_iff. exists (r, ps). auto. }
  apply memr_In in Hr. congruence.
Qed.

Lemma pair_aenv_agree : forall D D' G1 G2 all h h2, cols_agree (h :: map fst all) D D' ->
  aenv_eq (pair_aenv D G1 G2 all h h2) (pair_aenv D' G1 G2 all h h2).
Proof.
  intros D D' G1 G2 all h h2 HD a. destruct a as [x|j i|i|x|k]; cbn [pair_aenv]; try reflexivity.
  - destruct (Nat.eqb j h2).
    + rewrite (HD h); [reflexivity | left; reflexivity].
    + destruct (nth_error all j) as [[r ps]|] eqn:E; [| reflexivity].
      rewrite (HD r); [reflexivity |]. right. apply nth_error_In in E. apply in_map_iff. exists (r, ps). auto.
  - rewrite (HD h); [reflexivity | left; reflexivity].
Qed.

Theorem key_pair_pass_agree : forall compact D D' I I' K K' defs defs' ks r1 r2,
  let all := insts (body r1) ++ insts (body r2) in
  cols_agree (head r1 :: lit_rels (body r1) ++ lit_rels (body r2)) D D' ->
  props_agree (map fst all) I I' -> keys_agree (map fst all) K K' ->
  closures defs all = closures defs' all ->
  key_pair_pass compact D I K defs ks r1 r2 = key_pair_pass compact D' I' K' defs' ks r1 r2.
Proof.
  intros compact D D' I I' K K' defs defs' ks r1 r2 all HD HI HK HC. unfold key_pair_pass.
  rewrite (check_body_agree D D' [] (body r1)) by (intros r Hr; apply HD; right; apply in_or_app; auto).
  rewrite (check_body_agree D D' [] (body r2)) by (intros r Hr; apply HD; right; apply in_or_app; auto).
  rewrite (HD (head r1)) by (left; reflexivity).
  destruct (check_body D' [] (body r1)) as [G1|]; [| reflexivity].
  destruct (check_body D' [] (body r2)) as [G2|]; [| reflexivity].
  destruct (cols D' (head r1)) as [ts|]; [| reflexivity].
  fold all. rewrite HC.
  rewrite (body_hyps_n_agree AV compact I I' 0 (body r1)).
  2: { intros r Hr. apply HI. unfold all. rewrite map_app. apply in_or_app. left. exact Hr. }
  rewrite (body_hyps_n_agree AW compact I I' (length (insts (body r1))) (body r2)).
  2: { intros r Hr. apply HI. unfold all. rewrite map_app. apply in_or_app. right. exact Hr. }
  rewrite (key_hyps_agree K K' all HK).
  apply refute_ext. apply pair_aenv_agree.
  intros r [<- | Hr]; [apply HD; left; reflexivity |].
  apply HD. right. unfold all in Hr. rewrite map_app in Hr. apply in_app_or in Hr as [Hr | Hr];
    apply in_or_app; [left | right]; apply reads_lit_rels; exact Hr.
Qed.

Theorem key_pair0_agree : forall D D' I I' K K' defs defs' ks r1 r2,
  let all := insts (body r1) ++ insts (body r2) in
  cols_agree (head r1 :: lit_rels (body r1) ++ lit_rels (body r2)) D D' ->
  props_agree (map fst all) I I' -> keys_agree (map fst all) K K' ->
  closures defs all = closures defs' all ->
  key_pair0 D I K defs ks r1 r2 = key_pair0 D' I' K' defs' ks r1 r2.
Proof.
  intros D D' I I' K K' defs defs' ks r1 r2 all HD HI HK HC. unfold key_pair0.
  cbv beta zeta. pose proof (fun c => key_pair_pass_agree c D D' I I' K K' defs defs' ks r1 r2 HD HI HK HC) as H.
  destruct (uses_deep_lets r1 || uses_deep_lets r2); [rewrite (H true), (H false)|apply H]; reflexivity.
Qed.

(** ** Answers: the request's relation, and the target rules *)

Definition targeted (targets : list (rel * nat)) (ra : rule) : bool :=
  existsb (fun t => String.eqb (fst t) (head ra)) targets.

Lemma fires_restrict : forall src kr targets rs Qs,
  fires src kr targets (filter (targeted targets) rs) Qs = fires src kr targets rs Qs.
Proof.
  intros src kr targets rs. induction rs as [|ra rs IH]; intros Qs; [reflexivity |].
  cbn [filter]. destruct (targeted targets ra) eqn:E.
  - cbn [fires]. destruct (find (fun t => String.eqb (fst t) (head ra)) targets) as [[x ko]|]; [| apply IH].
    destruct (fire src kr ko ra Qs) as [[cs Qs1]|]; [| apply IH]. rewrite IH. reflexivity.
  - assert (Hf : find (fun t => String.eqb (fst t) (head ra)) targets = None).
    { destruct (find (fun t => String.eqb (fst t) (head ra)) targets) as [t|] eqn:F; [| reflexivity].
      apply find_some in F as [Ht Ft]. unfold targeted in E.
      assert (existsb (fun t => String.eqb (fst t) (head ra)) targets = true)
        by (apply existsb_exists; exists t; auto).
      congruence. }
    rewrite IH. cbn [fires]. rewrite Hf. reflexivity.
Qed.

(** The relations an answers check reads: the request's, and those the
    target rules name (their facts' columns are the witnesses'). *)
Definition ans_rels (src : rel) (targets : list (rel * nat)) (defs : list rule) : list rel :=
  src :: flat_map (fun r => lit_rels (body r)) (filter (targeted targets) defs).

Theorem answer_ok_agree : forall D D' I I' src kr targets defs,
  cols_agree (ans_rels src targets defs) D D' -> props_of I src = props_of I' src ->
  answer_ok D I src kr targets defs = answer_ok D' I' src kr targets (filter (targeted targets) defs).
Proof.
  intros D D' I I' src kr targets defs HD HI. unfold answer_ok.
  rewrite (HD src (or_introl eq_refl)), HI, fires_restrict.
  destruct (cols D' src) as [ts|]; [| reflexivity].
  destruct (fires src kr targets defs []) as [fs Qs] eqn:Hf.
  rewrite (map_ext_in (fun q : query => cols D (fst q)) (fun q : query => cols D' (fst q)) Qs); [reflexivity |].
  intros q Hq. apply HD. right.
  destruct (fires_rels _ _ _ _ _ _ _ Hf q Hq) as [[] | [ra [l [Hra [[t [Ht Htr]] [Hl Hrl]]]]]].
  apply in_flat_map. exists ra. split.
  - apply filter_In. split; [exact Hra |]. unfold targeted. apply existsb_exists. exists t.
    split; [exact Ht | apply String.eqb_eq; exact Htr].
  - unfold lit_rels. apply in_flat_map. exists l. split; [exact Hl |].
    destruct l as [x ps | x ps | y e | e | y e]; simpl in Hrl; try discriminate; injection Hrl as ->; left; reflexivity.
Qed.

(** ** Slices *)

Definition restrict_D (S : list rel) (D : list reldecl) : list reldecl := filter (fun d => memr S (rname d)) D.
Definition restrict_I (S : list rel) (I : props) : props := filter (fun p => memr S (fst p)) I.
Definition restrict_K (S : list rel) (K : list (rel * list nat)) : list (rel * list nat) :=
  filter (fun k => memr S (fst k)) K.

Lemma find_decl_restrict : forall S D r, In r S -> find_decl (restrict_D S D) r = find_decl D r.
Proof.
  intros S D r Hr. induction D as [|d D IH]; [reflexivity |]. unfold restrict_D in *. cbn [filter find_decl].
  destruct (memr S (rname d)) eqn:E; cbn [find_decl].
  - destruct (String.eqb (rname d) r); [reflexivity | exact IH].
  - destruct (String.eqb (rname d) r) eqn:E2; [| exact IH].
    apply String.eqb_eq in E2. subst r. apply memr_In in Hr. congruence.
Qed.

Lemma cols_restrict : forall S D, cols_agree S (restrict_D S D) D.
Proof. intros S D r Hr. unfold cols. rewrite find_decl_restrict by exact Hr. reflexivity. Qed.

Lemma filter_restrict_eq : forall {A} (key : A -> rel) S (l : list A) r, In r S ->
  filter (fun x => String.eqb (key x) r) (filter (fun x => memr S (key x)) l)
  = filter (fun x => String.eqb (key x) r) l.
Proof.
  intros A key S l r Hr. induction l as [|x l IH]; [reflexivity |]. cbn [filter].
  destruct (memr S (key x)) eqn:E; cbn [filter].
  - rewrite IH. reflexivity.
  - destruct (String.eqb (key x) r) eqn:E2; [| exact IH].
    apply String.eqb_eq in E2. rewrite E2 in E. apply memr_In in Hr. congruence.
Qed.

Lemma props_restrict : forall S I, props_agree S (restrict_I S I) I.
Proof.
  intros S I r Hr. unfold props_of, restrict_I. f_equal.
  exact (filter_restrict_eq (fun p : rel * prop => fst p) S I r Hr).
Qed.

Lemma keys_restrict : forall S K, keys_agree S (restrict_K S K) K.
Proof.
  intros S K r Hr. unfold known_keys, restrict_K. f_equal.
  exact (filter_restrict_eq (fun k : rel * list nat => fst k) S K r Hr).
Qed.

(** ** Obligations *)

Inductive oblig : Type :=
| OProp (D : list reldecl) (I : props) (r : rule) (pr : prop)
| OPair (D : list reldecl) (I : props) (K : list (rel * list nat)) (defs : list rule) (ks : list nat) (r1 r2 : rule)
| OAns (D : list reldecl) (I : props) (src : rel) (kr : nat) (targets : list (rel * nat)) (defs : list rule).

Definition ob_ok (o : oblig) : bool :=
  match o with
  | OProp D Ip r pr =>
      match check_body D [] (body r) with
      | Some G => match prove_prop D Ip r G pr with None => true | Some _ => false end
      | None => false
      end
  | OPair D Ip K defs ks r1 r2 => match key_pair D Ip K defs ks r1 r2 with None => true | Some _ => false end
  | OAns D Ip src kr targets defs => answer_ok D Ip src kr targets defs
  end.

(** The obligation for rule [r] keeping property [pr], with its slice. *)
Definition prop_ob (D : list reldecl) (I : props) (r : rule) (pr : prop) : oblig :=
  OProp (restrict_D (head r :: lit_rels (body r)) D) (restrict_I (reads (body r)) I) r pr.

Definition pair_ob (D : list reldecl) (I : props) (K : list (rel * list nat)) (defs : list rule)
    (ks : list nat) (r1 r2 : rule) : oblig :=
  let S := reads (body r1) ++ reads (body r2) in
  (* only the rules the check uses (Static.closure_rules): the obligation,
     and so its key in the cache, stays small with many rules *)
  OPair (restrict_D (head r1 :: lit_rels (body r1) ++ lit_rels (body r2)) D) (restrict_I S I) (restrict_K S K)
        (restrict_defs S (closure_rules (body r1) (body r2) defs)) ks r1 r2.

Definition ans_ob (D : list reldecl) (I : props) (src : rel) (kr : nat) (targets : list (rel * nat))
    (defs : list rule) : oblig :=
  OAns (restrict_D (ans_rels src targets defs) D) (restrict_I [src] I) src kr targets (filter (targeted targets) defs).

Theorem prop_ob_ok : forall D I r pr,
  ob_ok (prop_ob D I r pr) =
  match check_body D [] (body r) with
  | Some G => match prove_prop D I r G pr with None => true | Some _ => false end
  | None => false
  end.
Proof.
  intros D I r pr. unfold prop_ob. cbn [ob_ok].
  rewrite (check_body_agree _ D [] (body r))
    by (intros x Hx; apply cols_restrict; right; exact Hx).
  destruct (check_body D [] (body r)) as [G|]; [| reflexivity].
  rewrite (prove_prop_agree _ D _ I r G pr); [reflexivity | |].
  - intros x Hx. apply cols_restrict. destruct Hx as [<- | Hx]; [left; reflexivity | right; apply reads_lit_rels; exact Hx].
  - apply props_restrict.
Qed.

Lemma filter_idem : forall {A} (f : A -> bool) l, filter f (filter f l) = filter f l.
Proof.
  intros A f l. induction l as [|x l IH]; [reflexivity |]. cbn [filter].
  destruct (f x) eqn:E; cbn [filter]; rewrite ?E, IH; reflexivity.
Qed.

Lemma filter_comm : forall {A} (f g : A -> bool) l, filter f (filter g l) = filter g (filter f l).
Proof.
  intros A f g l. induction l as [|x l IH]; [reflexivity |]. cbn [filter].
  destruct (g x) eqn:Eg; destruct (f x) eqn:Ef; cbn [filter]; rewrite ?Eg, ?Ef, IH; reflexivity.
Qed.

(** A pair's slice keeps only the rules its closures may use: those writing
    a relation one of the two rules negates ([closure_rules]) whose first
    literal reads what the two rules read ([restrict_defs]). So a change to
    any other rule leaves the obligation, and its cache entry, as it was. *)
Lemma closure_rules_restrict : forall b1 b2 S defs,
  closure_rules b1 b2 (restrict_defs S (closure_rules b1 b2 defs)) = restrict_defs S (closure_rules b1 b2 defs).
Proof.
  intros b1 b2 S defs. unfold restrict_defs, closure_rules. rewrite filter_comm. f_equal. apply filter_idem.
Qed.

Theorem key_pair_agree : forall D D' I I' K K' defs defs' ks r1 r2,
  let all := insts (body r1) ++ insts (body r2) in
  cols_agree (head r1 :: lit_rels (body r1) ++ lit_rels (body r2)) D D' ->
  props_agree (map fst all) I I' -> keys_agree (map fst all) K K' ->
  closures (closure_rules (body r1) (body r2) defs) all = closures (closure_rules (body r1) (body r2) defs') all ->
  key_pair D I K defs ks r1 r2 = key_pair D' I' K' defs' ks r1 r2.
Proof. intros. unfold key_pair. apply key_pair0_agree; assumption. Qed.

Theorem pair_ob_ok : forall D I K defs ks r1 r2,
  ob_ok (pair_ob D I K defs ks r1 r2) = match key_pair D I K defs ks r1 r2 with None => true | Some _ => false end.
Proof.
  intros D I K defs ks r1 r2. unfold pair_ob. cbn [ob_ok].
  assert (Hall : map fst (insts (body r1) ++ insts (body r2)) = reads (body r1) ++ reads (body r2))
    by (unfold reads; apply map_app).
  rewrite (key_pair_agree _ D _ I _ K _ defs ks r1 r2); [reflexivity | | | |].
  - apply cols_restrict.
  - rewrite Hall. apply props_restrict.
  - rewrite Hall. apply keys_restrict.
  - unfold closure_rules, restrict_defs. rewrite filter_comm, filter_idem.
    fold (restrict_defs (reads (body r1) ++ reads (body r2))
            (filter (fun rq => existsb (String.eqb (head rq)) (neg_rels (body r1) ++ neg_rels (body r2))) defs)).
    apply closures_restrict. rewrite Hall. auto.
Qed.

Theorem ans_ob_ok : forall D I src kr targets defs,
  ob_ok (ans_ob D I src kr targets defs) = answer_ok D I src kr targets defs.
Proof.
  intros D I src kr targets defs. unfold ans_ob. cbn [ob_ok].
  rewrite <- (answer_ok_agree D _ I _ src kr targets defs); [reflexivity | |].
  - intros r Hr. symmetry. apply cols_restrict. exact Hr.
  - symmetry. apply props_restrict. left. reflexivity.
Qed.

(** ** The cache

    [c o = Some b] says obligation [o] is known to come out [b]; [None],
    that it must be checked. The only assumption about a cache is that it
    never claims an obligation holds when it does not. *)

Definition cache := oblig -> option bool.

Definition cache_ok (c : cache) : Prop := forall o, c o = Some true -> ob_ok o = true.

Definition cached (c : cache) (o : oblig) : bool := match c o with Some b => b | None => ob_ok o end.

Lemma cached_ok : forall c o, cache_ok c -> cached c o = true -> ob_ok o = true.
Proof. intros c o Hc H. unfold cached in H. destruct (c o) as [b|] eqn:E; [| exact H]. subst b. apply Hc, E. Qed.

(** The empty cache checks everything. *)
Definition no_cache : cache := fun _ => None.
Lemma no_cache_ok : cache_ok no_cache.
Proof. intros o H. discriminate. Qed.

(** ** Cached checks, each implying the original *)

Definition props_ok_c (c : cache) (p : prog) (I : props) : bool :=
  forallb (prop_wf (decls p)) I
  && forallb (fun r =>
       match check_body (decls p) [] (body r) with
       | Some _ =>
           (* an aggregate's sum or count is not a cached obligation: Props.alt_ok *)
           forallb (fun pr => cached c (prop_ob (decls p) I r pr) || alt_ok (decls p) I r pr) (props_of I (head r))
       | None => false
       end) (concat (strata p) ++ next_rules p).

Lemma prop_obs_sound0 : forall c D I r prs, cache_ok c ->
  match check_body D [] (body r) with
  | Some _ => forallb (fun pr => cached c (prop_ob D I r pr)) prs
  | None => false
  end = true ->
  match check_body D [] (body r) with
  | Some G => forallb (fun pr => match prove_prop D I r G pr with None => true | Some _ => false end) prs
  | None => false
  end = true.
Proof.
  intros c D I r prs Hc H. destruct (check_body D [] (body r)) as [G|] eqn:E; [| discriminate].
  rewrite forallb_forall in *. intros pr Hpr. specialize (H pr Hpr).
  apply (cached_ok c _ Hc) in H. rewrite prop_ob_ok, E in H. exact H.
Qed.

Lemma prop_obs_sound : forall c D I r prs, cache_ok c ->
  match check_body D [] (body r) with
  | Some _ => forallb (fun pr => cached c (prop_ob D I r pr) || alt_ok D I r pr) prs
  | None => false
  end = true ->
  match check_body D [] (body r) with
  | Some G => forallb (fun pr => match prove_prop D I r G pr with None => true | Some _ => alt_ok D I r pr end) prs
  | None => false
  end = true.
Proof.
  intros c D I r prs Hc H. destruct (check_body D [] (body r)) as [G|] eqn:E; [| discriminate].
  rewrite forallb_forall in *. intros pr Hpr. specialize (H pr Hpr).
  apply orb_true_iff in H as [H | H].
  - apply (cached_ok c _ Hc) in H. rewrite prop_ob_ok, E in H.
    destruct (prove_prop D I r G pr); [discriminate | reflexivity].
  - destruct (prove_prop D I r G pr); [exact H | reflexivity].
Qed.

Theorem props_ok_c_sound : forall c p I, cache_ok c -> props_ok_c c p I = true -> props_ok p I = true.
Proof.
  intros c p I Hc H. unfold props_ok_c in H. apply andb_true_iff in H as [Hwf Hr].
  unfold props_ok. rewrite Hwf. simpl. rewrite forallb_forall in *. intros r Hin.
  unfold rule_props_ok. exact (prop_obs_sound c _ I r _ Hc (Hr r Hin)).
Qed.

Definition next_ok_c (c : cache) (p : prog) (I N : props) : bool :=
  forallb (next_wf (decls p)) N
  && forallb (fun r =>
       match check_body (decls p) [] (body r) with
       | Some _ => forallb (fun pr => cached c (prop_ob (decls p) I r pr)) (props_of N (head r))
       | None => false
       end) (next_rules p).

Theorem next_ok_c_sound : forall c p I N, cache_ok c -> next_ok_c c p I N = true -> next_ok p I N = true.
Proof.
  intros c p I N Hc H. unfold next_ok_c in H. apply andb_true_iff in H as [Hwf Hr].
  unfold next_ok. rewrite Hwf. simpl. rewrite forallb_forall in *. intros r Hin.
  exact (prop_obs_sound0 c _ I r _ Hc (Hr r Hin)).
Qed.

Definition key_rules_ok_c (c : cache) (D : list reldecl) (I : props) (K : list (rel * list nat))
    (defs : list rule) (R : rel) (ks : list nat) (rs : list rule) : bool :=
  let writers := filter (fun r => String.eqb (head r) R) rs in
  agg_key_ok R ks rs
  || (forallb (fun r => match ragg r with None => true | Some _ => false end) writers
      && bucket_pairs_ok ks (fun r1 r2 =>
           negb (String.eqb (head r1) R && String.eqb (head r2) R)
           || (match ragg r1, ragg r2 with None, None => true | _, _ => false end
               && (const_clash ks r1 r2 || cached c (pair_ob D I K defs ks r1 r2)))) writers).

(** Only the pairs of rules writing [R] are looked at (not every pair of
    the program's rules, most of which write something else). *)
Theorem key_rules_ok_c_sound : forall c D I K defs R ks rs, cache_ok c ->
  key_rules_ok_c c D I K defs R ks rs = true -> key_rules_ok D I K defs R ks rs = true.
Proof.
  intros c D I K defs R ks rs Hc H. unfold key_rules_ok_c in H. unfold key_rules_ok.
  apply orb_true_iff in H as [H | H]; [rewrite H; reflexivity |].
  apply orb_true_iff. right. unfold key_rules_pairs_ok.
  apply andb_true_iff in H as [Hagg Hb]. rewrite Hagg. simpl.
  eapply bucket_pairs_ok_mono; [| exact Hb]. intros r1 r2 H'. unfold key_pair_ok.
  apply orb_true_iff in H' as [H' | H']; [rewrite H'; reflexivity |].
  apply orb_true_iff. right. apply andb_true_iff in H' as [Ha H']. rewrite Ha. simpl.
  apply orb_true_iff in H' as [H' | H']; [rewrite H'; reflexivity |].
  apply (cached_ok c _ Hc) in H'. rewrite pair_ob_ok in H'. rewrite H'. apply orb_true_r.
Qed.

Fixpoint derived_keys_ok_c (c : cache) (p : prog) (I : props) (K0 Kd : list (rel * list nat)) : bool :=
  match Kd with
  | [] => true
  | (R, ks) :: rest =>
      match role_of (decls p) R with Some Derived | Some Output => true | _ => false end
      && (key_rules_ok_c c (decls p) I K0 (concat (strata p)) R ks (concat (strata p))
          || key_rules_ok_c c (decls p) I K0 (concat (strata p)) R ks (unfolded p))
      && derived_keys_ok_c c p I (K0 ++ [(R, ks)]) rest
  end.

Theorem derived_keys_ok_c_sound : forall c p I K0 Kd, cache_ok c ->
  derived_keys_ok_c c p I K0 Kd = true -> derived_keys_ok p I K0 Kd = true.
Proof.
  intros c p I K0 Kd Hc. revert K0. induction Kd as [|[R ks] Kd IH]; intros K0 H; [reflexivity |].
  cbn [derived_keys_ok_c] in H. cbn [derived_keys_ok].
  apply andb_true_iff in H as [H Hrest]. apply andb_true_iff in H as [Hrole Hk].
  rewrite Hrole, (IH _ Hrest). apply orb_true_iff in Hk as [Hk | Hk];
    rewrite (key_rules_ok_c_sound c _ _ _ _ _ _ _ Hc Hk); [reflexivity | rewrite orb_true_r; reflexivity].
Qed.

Definition state_keys_ok_c (c : cache) (p : prog) (I : props) (K Ks : list (rel * list nat)) : bool :=
  forallb (fun rk =>
    match role_of (decls p) (fst rk) with Some State => true | _ => false end
    && key_rules_ok_c c (decls p) I K (concat (strata p)) (fst rk) (snd rk) (next_rules p)) Ks.

Theorem state_keys_ok_c_sound : forall c p I K Ks, cache_ok c ->
  state_keys_ok_c c p I K Ks = true -> state_keys_ok p I K Ks = true.
Proof.
  intros c p I K Ks Hc H. unfold state_keys_ok_c in H. unfold state_keys_ok.
  rewrite forallb_forall in *. intros rk Hin. specialize (H rk Hin).
  apply andb_true_iff in H as [Hrole Hk]. rewrite Hrole. simpl.
  exact (key_rules_ok_c_sound c _ _ _ _ _ _ _ Hc Hk).
Qed.

Definition answers_ok_c (c : cache) (p : prog) (I : props) (A : list (rel * nat * list (rel * nat))) : bool :=
  forallb (fun a => match a with (src, kr, targets) => cached c (ans_ob (decls p) I src kr targets (concat (strata p))) end) A.

Theorem answers_ok_c_sound : forall c p I A, cache_ok c -> answers_ok_c c p I A = true -> answers_ok p I A = true.
Proof.
  intros c p I A Hc H. unfold answers_ok_c in H. unfold answers_ok.
  rewrite forallb_forall in *. intros [[src kr] targets] Hin. specialize (H _ Hin).
  apply (cached_ok c _ Hc) in H. rewrite ans_ob_ok in H. exact H.
Qed.
