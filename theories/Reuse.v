(** * Reuse: the answer to a request, under another request's id

    A page is mostly a function of the state: two requests for it that
    differ in their id alone get the same answer, up to the id. [reuse_ren] swaps
    two ids in the columns [RC] that hold them. When the program only passes
    ids along ([idok]: a rule that has one joins on it and puts it in such a
    column, and neither computes with it, compares it with anything else nor
    stores it), a tick commutes with [reuse_ren]. Rules that do more (a new row
    named by the request that adds it) are allowed when they cannot fire on
    this request ([reuse_dead]: some atom of theirs has no fact, [N] being
    relations that stay empty; [thin]: nor does a negated atom of such a
    relation matter). The two requests may also differ in the input
    relations [U] that only reuse_dead rules read (the time, random bytes).

    [tick_reuse]: if a tick left the state as it was, then the tick of the
    same inputs under another id leaves it too, and its outputs are the
    first one's with the ids swapped. So a server that kept the outputs may
    answer without a tick, until the state changes. Where the ids are,
    which relations stay empty and which inputs do not matter are hints
    that no theorem trusts:
    [reuse_prog_ok] and [reuse_req_ok] check them. *)
From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Static GirGen GirIndex Demand.
Import ListNotations.

(** ** Swapping two ids *)

Definition sw (a b : Z) (v : value) : value :=
  match v with VInt z => if Z.eqb z a then VInt b else if Z.eqb z b then VInt a else v | _ => v end.

Lemma sw_sw : forall a b v, sw a b (sw a b v) = v.
Proof.
  intros a b v. destruct v; try reflexivity. cbn. destruct (Z.eqb_spec z a) as [-> | N1]; cbn.
  - destruct (Z.eqb_spec b a) as [-> |]; [reflexivity |]. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec z b) as [-> | N2]; cbn; [rewrite Z.eqb_refl; reflexivity |].
    apply Z.eqb_neq in N1, N2. rewrite N1, N2. reflexivity.
Qed.

(** The columns that hold ids. *)
Definition rc (RC : list (rel * nat)) (x : rel) (j : nat) : bool :=
  existsb (fun c => String.eqb (fst c) x && Nat.eqb (snd c) j) RC.

Fixpoint ren_vs (RC : list (rel * nat)) (a b : Z) (x : rel) (j : nat) (vs : list value) : list value :=
  match vs with [] => [] | v :: vs' => (if rc RC x j then sw a b v else v) :: ren_vs RC a b x (S j) vs' end.

Definition reuse_ren (RC : list (rel * nat)) (a b : Z) (f : fact) : fact := (fst f, ren_vs RC a b (fst f) 0 (snd f)).

Lemma ren_vs_inv : forall RC a b x vs j, ren_vs RC a b x j (ren_vs RC a b x j vs) = vs.
Proof.
  intros RC a b x. induction vs as [|v vs IH]; intros j; cbn [ren_vs]; [reflexivity |]. rewrite IH.
  destruct (rc RC x j); [rewrite sw_sw |]; reflexivity.
Qed.

Lemma ren_inv : forall RC a b f, reuse_ren RC a b (reuse_ren RC a b f) = f.
Proof. intros RC a b [x vs]. unfold reuse_ren. cbn [fst snd]. rewrite ren_vs_inv. reflexivity. Qed.

Lemma ren_vs_none : forall RC a b x, (forall j, rc RC x j = false) -> forall vs j, ren_vs RC a b x j vs = vs.
Proof. intros RC a b x H. induction vs as [|v vs IH]; intros j; cbn [ren_vs]; [reflexivity |]. rewrite H, IH. reflexivity. Qed.

Lemma ren_vs_app : forall RC a b x us vs j, ren_vs RC a b x j (us ++ vs) = ren_vs RC a b x j us ++ ren_vs RC a b x (j + length us) vs.
Proof.
  intros RC a b x. induction us as [|u us IH]; intros vs j; cbn [ren_vs app length]; [rewrite Nat.add_0_r; reflexivity |].
  rewrite IH. replace (S j + length us) with (j + S (length us)) by lia. reflexivity.
Qed.

(** ** Rules that only pass ids along *)

Fixpoint pat_ids (RC : list (rel * nat)) (x : rel) (j : nat) (ps : list pat) : list string :=
  match ps with
  | [] => []
  | p :: ps' => match p with PVar v => if rc RC x j then [v] else [] | _ => [] end ++ pat_ids RC x (S j) ps'
  end.

Definition rule_ids (RC : list (rel * nat)) (r : rule) : list string :=
  flat_map (fun l => match latom l with Some (x, ps) => pat_ids RC x 0 ps | None => [] end) (body r).

Fixpoint pats_ok (RC : list (rel * nat)) (I : list string) (x : rel) (j : nat) (ps : list pat) : bool :=
  match ps with
  | [] => true
  | p :: ps' => match p with PVar v => Bool.eqb (rc RC x j) (mem v I) | PWild => true | PConst _ => negb (rc RC x j) end &&
                pats_ok RC I x (S j) ps'
  end.

Definition plain (I : list string) (x : string) : bool := negb (mem x I).

Definition lit_idok (RC : list (rel * nat)) (U : list rel) (I : list string) (l : literal) : bool :=
  match l with
  | LPos x ps | LNeg x ps => negb (mem x U) && pats_ok RC I x 0 ps
  | LBind x e | LIn x e => plain I x && names_ok (plain I) e
  | LGuard e => names_ok (plain I) e
  end.

Fixpoint head_idok (RC : list (rel * nat)) (I : list string) (x : rel) (j : nat) (es : list expr) : bool :=
  match es with
  | [] => true
  | e :: es' => (if rc RC x j then match e with EVar v => mem v I | _ => false end else names_ok (plain I) e) &&
                head_idok RC I x (S j) es'
  end.

Definition idok (RC : list (rel * nat)) (U : list rel) (r : rule) : bool :=
  let I := rule_ids RC r in
  forallb (lit_idok RC U I) (body r) && head_idok RC I (head r) 0 (head_args r) &&
  match ragg r with Some e => names_ok (plain I) e && negb (rc RC (head r) (length (head_args r))) | None => true end.

(** An environment and the same with the ids swapped. *)
Definition envr (I : list string) (a b : Z) (s s' : env) : Prop :=
  forall x, lookup s' x = option_map (fun v => if mem x I then sw a b v else v) (lookup s x).

Lemma envr_sym : forall I a b s s', envr I a b s s' -> envr I a b s' s.
Proof.
  intros I a b s s' H x. rewrite (H x). destruct (lookup s x) as [v|]; [| reflexivity]. cbn. f_equal.
  destruct (mem x I); [rewrite sw_sw |]; reflexivity.
Qed.

Lemma envr_ex : forall I a b (s : env), exists s', envr I a b s s'.
Proof.
  intros I a b. induction s as [|[y w] s [s' IH]]; [exists []; intros x; reflexivity |].
  exists ((y, if mem y I then sw a b w else w) :: s'). intros x. cbn [lookup].
  destruct (String.eqb x y) eqn:E; [apply String.eqb_eq in E; subst y; reflexivity | exact (IH x)].
Qed.

Lemma envr_eval : forall I a b s s' e, envr I a b s s' -> names_ok (plain I) e = true -> eval s' e = eval s e.
Proof.
  intros I a b s s' e H Hn. apply (eval_agree_on (plain I)); [| exact Hn]. intros y Hy. rewrite (H y).
  unfold plain in Hy. apply negb_true_iff in Hy. rewrite Hy. destruct (lookup s y); reflexivity.
Qed.

Lemma pats_ren : forall RC I a b s s' x, envr I a b s s' -> forall ps vs j, pats_ok RC I x j ps = true ->
  Forall2 (pmatch s) ps vs -> Forall2 (pmatch s') ps (ren_vs RC a b x j vs).
Proof.
  intros RC I a b s s' x He. induction ps as [|p ps IH]; intros vs j Hok Hm; inversion Hm as [|q v qs vs' Hp Hr]; subst;
    cbn [ren_vs]; constructor.
  - cbn [pats_ok] in Hok. apply andb_true_iff in Hok as [Hp1 _]. destruct p as [y| |c]; cbn [pmatch] in *.
    + apply eqb_prop in Hp1. rewrite (He y), Hp. cbn. rewrite <- Hp1. reflexivity.
    + exact Logic.I.
    + apply negb_true_iff in Hp1. rewrite Hp1. exact Hp.
  - cbn [pats_ok] in Hok. apply andb_true_iff in Hok as [_ Hok]. exact (IH vs' (S j) Hok Hr).
Qed.

(** The same facts with the ids swapped, but for those of [U]. *)
Definition dbr (RC : list (rel * nat)) (U : list rel) (a b : Z) (d d' : db) : Prop :=
  forall f, ~ In (fst f) U -> (In f d' <-> In (reuse_ren RC a b f) d).

Lemma dbr_sym : forall RC U a b d d', dbr RC U a b d d' -> dbr RC U a b d' d.
Proof. intros RC U a b d d' H f Hf. rewrite (H (reuse_ren RC a b f) Hf), ren_inv. reflexivity. Qed.

Lemma lit_ren : forall RC U I a b d d' s s' l, dbr RC U a b d d' -> envr I a b s s' -> lit_idok RC U I l = true ->
  holds (in_db d) s l -> holds (in_db d') s' l.
Proof.
  intros RC U I a b d d' s s' l Hd He Hok H.
  destruct l as [x ps | x ps | x e | e | x e]; cbn [lit_idok holds] in *.
  - apply andb_true_iff in Hok as [Hu Hok]. apply negb_true_iff in Hu. rewrite <- not_true_iff_false, mem_iff in Hu.
    destruct H as [vs [Hv Hm]]. exists (ren_vs RC a b x 0 vs). split; [| exact (pats_ren _ _ _ _ _ _ _ He _ _ _ Hok Hm)].
    apply (Hd (x, _) Hu). unfold reuse_ren. cbn [fst snd]. rewrite ren_vs_inv. exact Hv.
  - apply andb_true_iff in Hok as [Hu Hok]. apply negb_true_iff in Hu. rewrite <- not_true_iff_false, mem_iff in Hu.
    intros [vs [Hv Hm]]. apply H. exists (ren_vs RC a b x 0 vs). split; [exact (proj1 (Hd (x, vs) Hu) Hv) |].
    exact (pats_ren _ _ _ _ _ _ _ (envr_sym _ _ _ _ _ He) _ _ _ Hok Hm).
  - apply andb_true_iff in Hok as [Hx Hn]. destruct H as [v [Hv Hl]]. exists v.
    split; [rewrite (envr_eval I a b s s' e He Hn); exact Hv |]. rewrite (He x), Hl. unfold plain in Hx.
    apply negb_true_iff in Hx. rewrite Hx. reflexivity.
  - rewrite (envr_eval I a b s s' e He Hok). exact H.
  - apply andb_true_iff in Hok as [Hx Hn]. destruct H as [l [v [Hv [Hin Hl]]]]. exists l, v.
    split; [rewrite (envr_eval I a b s s' e He Hn); exact Hv |]. split; [exact Hin |]. rewrite (He x), Hl. unfold plain in Hx.
    apply negb_true_iff in Hx. rewrite Hx. reflexivity.
Qed.

Lemma head_ren : forall RC I a b s s' x, envr I a b s s' -> forall es j us, head_idok RC I x j es = true ->
  eval_exprs s es = Some us -> eval_exprs s' es = Some (ren_vs RC a b x j us).
Proof.
  intros RC I a b s s' x He. induction es as [|e es IH]; intros j us Hok H; cbn [eval_exprs head_idok] in *.
  - injection H as <-. reflexivity.
  - apply andb_true_iff in Hok as [H1 H2]. destruct (eval s e) as [v|] eqn:Ev; [| discriminate].
    destruct (eval_exprs s es) as [ws|] eqn:Es; [| discriminate]. injection H as <-. rewrite (IH (S j) ws H2 eq_refl).
    cbn [ren_vs]. destruct (rc RC x j).
    + destruct e; try discriminate. cbn [eval] in *. rewrite (He x0), Ev. cbn. rewrite H1. reflexivity.
    + rewrite (envr_eval I a b s s' e He H1), Ev. reflexivity.
Qed.

Lemma eval_exprs_len : forall s es us, eval_exprs s es = Some us -> length us = length es.
Proof.
  intros s. induction es as [|e es IH]; intros us H; cbn in H; [injection H as <-; reflexivity |].
  destruct (eval s e); [| discriminate]. destruct (eval_exprs s es) as [ws|]; [| discriminate]. injection H as <-.
  cbn. rewrite (IH ws eq_refl). reflexivity.
Qed.

Lemma consequence_ren1 : forall RC U a b d d' r f, dbr RC U a b d d' -> idok RC U r = true ->
  consequence (in_db d) r f -> consequence (in_db d') r (reuse_ren RC a b f).
Proof.
  intros RC U a b d d' r f Hd Hok H. unfold idok in Hok. set (I := rule_ids RC r) in *.
  apply andb_true_iff in Hok as [Hok Ha]. apply andb_true_iff in Hok as [Hb Hh]. rewrite forallb_forall in Hb.
  assert (B : forall d1 d2, dbr RC U a b d1 d2 -> forall s s', envr I a b s s' ->
                Forall (holds (in_db d1) s) (body r) -> Forall (holds (in_db d2) s') (body r)).
  { intros d1 d2 H12 s s' He HF. rewrite Forall_forall in *. intros l Hl.
    exact (lit_ren RC U I a b d1 d2 s s' l H12 He (Hb l Hl) (HF l Hl)). }
  unfold consequence in *. destruct (ragg r) as [e|].
  - apply andb_true_iff in Ha as [Hn Hc]. apply negb_true_iff in Hc.
    assert (G : forall d1 d2, dbr RC U a b d1 d2 -> forall k v, agg_group (in_db d1) r e k v ->
                  agg_group (in_db d2) r e (ren_vs RC a b (head r) 0 k) v).
    { intros d1 d2 H12 k v [s [HF [Hk Hv]]]. destruct (envr_ex I a b s) as [s' He]. exists s'.
      split; [exact (B d1 d2 H12 s s' He HF) |]. split; [exact (head_ren RC I a b s s' _ He _ _ _ Hh Hk) |].
      rewrite (envr_eval I a b s s' e He Hn). exact Hv. }
    destruct H as [k [l [[v Hv] [Hs [Hm ->]]]]]. exists (ren_vs RC a b (head r) 0 k), l.
    split; [exists v; exact (G d d' Hd k v Hv) |]. split; [exact Hs |]. split.
    + intros w. rewrite (Hm w). split; [exact (G d d' Hd k w) |]. intros Hw.
      pose proof (G d' d (dbr_sym _ _ _ _ _ _ Hd) _ _ Hw) as Q. rewrite ren_vs_inv in Q. exact Q.
    + unfold reuse_ren. cbn [fst snd]. rewrite ren_vs_app. f_equal. f_equal. cbn [ren_vs Nat.add].
      destruct Hv as [s [_ [Hk _]]]. rewrite (eval_exprs_len _ _ _ Hk), Hc. reflexivity.
  - destruct H as [s [us [HF [Hu ->]]]]. destruct (envr_ex I a b s) as [s' He].
    exists s', (ren_vs RC a b (head r) 0 us). split; [exact (B d d' Hd s s' He HF) |].
    split; [exact (head_ren RC I a b s s' _ He _ _ _ Hh Hu) | reflexivity].
Qed.

(** ** Rules that cannot fire *)

Fixpoint cmatch (ps : list pat) (vs : list value) : bool :=
  match ps, vs with
  | [], [] => true
  | p :: ps', v :: vs' => match p with PConst c => value_eqb c v | _ => true end && cmatch ps' vs'
  | _, _ => false
  end.

Fixpoint noconst (RC : list (rel * nat)) (x : rel) (j : nat) (ps : list pat) : bool :=
  match ps with [] => true | p :: ps' => match p with PConst _ => negb (rc RC x j) | _ => true end && noconst RC x (S j) ps' end.

Definition dead_lit (D : list reldecl) (RC : list (rel * nat)) (U N : list rel) (i : db) (l : literal) : bool :=
  match l with
  | LPos x ps => mem x N ||
      match grole_of D x with
      | Some Input => negb (mem x U) && noconst RC x 0 ps && forallb (fun f => negb (String.eqb (fst f) x && cmatch ps (snd f))) i
      | _ => false end
  | _ => false
  end.

Definition reuse_dead (D : list reldecl) (RC : list (rel * nat)) (U N : list rel) (i : db) (r : rule) : bool :=
  existsb (dead_lit D RC U N i) (body r).

(** Without the negated atoms that hold because their relation is empty. *)
Definition vac (N : list rel) (l : literal) : bool := match l with LNeg x _ => mem x N | _ => false end.

Definition thin (N : list rel) (r : rule) : rule :=
  {| head := head r; head_args := head_args r; ragg := ragg r; body := filter (fun l => negb (vac N l)) (body r); rwhen := rwhen r |}.

Lemma cmatch_pm : forall s ps vs, Forall2 (pmatch s) ps vs -> cmatch ps vs = true.
Proof.
  intros s ps vs H. induction H as [|p v ps vs Hp _ IH]; [reflexivity |]. cbn. rewrite IH, andb_true_r.
  destruct p; try reflexivity. cbn in Hp. subst. apply value_eqb_refl.
Qed.

Lemma cmatch_ren : forall RC a b x ps vs j, noconst RC x j ps = true -> cmatch ps (ren_vs RC a b x j vs) = cmatch ps vs.
Proof.
  intros RC a b x. induction ps as [|p ps IH]; intros [|v vs] j H; cbn [cmatch ren_vs noconst] in *; try reflexivity.
  apply andb_true_iff in H as [H1 H2]. rewrite (IH vs (S j) H2). destruct p; try reflexivity.
  apply negb_true_iff in H1. rewrite H1. reflexivity.
Qed.

(** What stays empty, and the input facts, during a tick on [i]. *)
Definition emp (D : list reldecl) (N : list rel) (i d : db) : Prop :=
  forall f, In f d -> ~ In (fst f) N /\ (grole_of D (fst f) = Some Input -> In f i).

Lemma consequence_body : forall P r f, consequence P r f -> exists s, Forall (holds P s) (body r).
Proof.
  intros P r f H. unfold consequence in H. destruct (ragg r).
  - destruct H as [k [l [[v [s [H _]]] _]]]. eauto.
  - destruct H as [s [vs [H _]]]. eauto.
Qed.

Lemma dead_no : forall D RC U N i d r f, emp D N i d -> reuse_dead D RC U N i r = true -> ~ consequence (in_db d) r f.
Proof.
  intros D RC U N i d r f He Hr H. apply consequence_body in H as [s H]. unfold reuse_dead in Hr.
  apply existsb_exists in Hr as [l [Hl Hr]]. rewrite Forall_forall in H. specialize (H l Hl).
  destruct l as [x ps | | | |]; try discriminate. cbn [holds dead_lit] in *. destruct H as [vs [Hv Hm]].
  destruct (He _ Hv) as [N1 N2]. cbn [fst] in *. apply orb_true_iff in Hr as [Hr | Hr]; [apply mem_iff in Hr; exact (N1 Hr) |].
  destruct (grole_of D x) as [[]|]; try discriminate. apply andb_true_iff in Hr as [_ Hr]. rewrite forallb_forall in Hr.
  specialize (Hr _ (N2 eq_refl)). cbn [fst snd] in Hr. rewrite String.eqb_refl, (cmatch_pm s ps vs Hm) in Hr. discriminate.
Qed.

Lemma dead_ren : forall D RC U N a b i i' r, (forall f, ~ In (fst f) U -> In f i' -> In (reuse_ren RC a b f) i) -> reuse_dead D RC U N i r = true -> reuse_dead D RC U N i' r = true.
Proof.
  intros D RC U N a b i i' r Hi H. unfold reuse_dead in *. apply existsb_exists in H as [l [Hl H]]. apply existsb_exists. exists l.
  split; [exact Hl |]. destruct l as [x ps | | | |]; try discriminate. cbn [dead_lit] in *.
  destruct (mem x N); [reflexivity |]. cbn [orb] in *. destruct (grole_of D x) as [[]|]; try discriminate.
  apply andb_true_iff in H as [H H2]. apply andb_true_iff in H as [Hu H1]. rewrite Hu, H1. cbn [andb]. rewrite forallb_forall in *.
  apply negb_true_iff in Hu. rewrite <- not_true_iff_false, mem_iff in Hu. intros [y vs] Hf. cbn [fst snd].
  destruct (String.eqb y x) eqn:E; [| reflexivity]. apply String.eqb_eq in E. subst y.
  specialize (H2 _ (Hi (x, vs) Hu Hf)). unfold reuse_ren in H2. cbn [fst snd] in H2. rewrite String.eqb_refl in H2.
  rewrite (cmatch_ren RC a b x ps vs 0 H1) in H2. exact H2.
Qed.

Lemma thin_body : forall D N i d s r, emp D N i d ->
  (Forall (holds (in_db d) s) (body r) <-> Forall (holds (in_db d) s) (body (thin N r))).
Proof.
  intros D N i d s r E. cbn [thin body]. rewrite !Forall_forall. split; intros H l Hl.
  - apply filter_In in Hl as [Hl _]. exact (H l Hl).
  - destruct (vac N l) eqn:V; [| apply H; apply filter_In; rewrite V; auto].
    destruct l as [| x ps | | |]; try discriminate. cbn in V. apply mem_iff in V. cbn [holds]. intros [vs [Hv _]].
    exact (proj1 (E _ Hv) V).
Qed.

Lemma thin_iff : forall D N i d r f, emp D N i d -> (consequence (in_db d) r f <-> consequence (in_db d) (thin N r) f).
Proof.
  intros D N i d r f E. unfold consequence. cbn [thin ragg]. destruct (ragg r) as [e|].
  - assert (G : forall k v, agg_group (in_db d) r e k v <-> agg_group (in_db d) (thin N r) e k v).
    { intros k v. unfold agg_group. split; intros [s [H Q]]; exists s; (split; [apply (thin_body D N i d s r E); exact H | exact Q]). }
    unfold agg_consequence. split; intros [k [l [[v Hv] [Hs [Hm Hf]]]]]; exists k, l;
      (split; [exists v; apply G; exact Hv |]); (split; [exact Hs |]); (split; [| exact Hf]); intros w; rewrite (Hm w);
      [| symmetry]; apply G.
  - unfold plain_consequence. split; intros [s [vs [H Q]]]; exists s, vs; (split; [apply (thin_body D N i d s r E); exact H | exact Q]).
Qed.

(** ** The checks *)

(** Once per program. *)
Definition reuse_prog_ok (p : prog) (RC : list (rel * nat)) : bool :=
  wf_prog p && forallb (fun c => match grole_of (decls p) (fst c) with Some State => false | _ => true end) RC.

Definition rule_reuse (D : list reldecl) (RC : list (rel * nat)) (U N : list rel) (i : db) (r : rule) : bool :=
  reuse_dead D RC U N i r || idok RC U (thin N r).

(** Per kind of request: every rule passes ids along or cannot fire, those
    that derive a relation of [N] cannot, and only such ones read [U]. *)
Definition reuse_req_ok (p : prog) (RC : list (rel * nat)) (U N : list rel) (i : db) : bool :=
  forallb (fun x => match grole_of (decls p) x with Some Derived | Some Output => true | _ => false end) N &&
  forallb (fun x => match grole_of (decls p) x with Some Input => true | _ => false end) U &&
  forallb (rule_reuse (decls p) RC U N i) (concat (strata p) ++ next_rules p) &&
  forallb (fun r => negb (mem (head r) N) || reuse_dead (decls p) RC U N i r) (concat (strata p)).

(** Two requests alike: the inputs outside [U] are the same, ids swapped. *)
Definition reuse_outside (U : list rel) (i : db) : db := filter (fun f => negb (mem (fst f) U)) i.

Section Run.
  Variables (p : prog) (RC : list (rel * nat)) (U N : list rel) (a b : Z) (i i' : db).
  Hypothesis Hw : wf_prog p = true.
  Hypothesis Hi : dbr RC U a b i i'.
  Hypothesis HU : forall x, In x U -> grole_of (decls p) x = Some Input.
  (* every rule passes ids along or is reuse_dead; one that derives a relation of [N] is reuse_dead *)
  Hypothesis Hall : forall r, In r (concat (strata p) ++ next_rules p) -> idok RC U (thin N r) = true \/ reuse_dead (decls p) RC U N i r = true.
  Hypothesis HN : forall r, In r (concat (strata p)) -> In (head r) N -> reuse_dead (decls p) RC U N i r = true.

  Let D := decls p.

  Lemma reuse_dead' : forall r, reuse_dead D RC U N i r = true -> reuse_dead D RC U N i' r = true.
  Proof. intros r. apply (dead_ren D RC U N a b i i' r). intros f Hu Hf. exact (proj1 (Hi f Hu) Hf). Qed.

  Lemma cons_iff : forall r d d' f, In r (concat (strata p) ++ next_rules p) -> dbr RC U a b d d' ->
    emp D N i d -> emp D N i' d' -> (consequence (in_db d') r f <-> consequence (in_db d) r (reuse_ren RC a b f)).
  Proof.
    intros r d d' f Hr Hd E E'. destruct (Hall r Hr) as [H | H].
    - split; intros Hc.
      + apply (thin_iff D N i d _ _ E). apply (thin_iff D N i' d' _ _ E') in Hc.
        exact (consequence_ren1 RC U a b d' d _ f (dbr_sym _ _ _ _ _ _ Hd) H Hc).
      + apply (thin_iff D N i' d' _ _ E'). apply (thin_iff D N i d _ _ E) in Hc.
        pose proof (consequence_ren1 RC U a b d d' _ _ Hd H Hc) as Q. rewrite ren_inv in Q. exact Q.
    - split; intros Hc; exfalso; [exact (dead_no D RC U N i' d' r f E' (reuse_dead' r H) Hc) | exact (dead_no D RC U N i d r _ E H Hc)].
  Qed.

  Lemma head_out : forall r, In r (concat (strata p)) -> ~ In (head r) U.
  Proof.
    intros r Hr Hx. apply HU in Hx.
    destruct (strata_head_role p (head r) Hw (proj2 (in_heads_concat _ _) (ex_intro _ r (conj Hr eq_refl)))) as [R | R]; congruence.
  Qed.

  (** A round adds nothing to [N], and no input facts. *)
  Lemma emp_step : forall (j d : db) s, (forall r, In r s -> In r (concat (strata p))) -> rules_ok D s ->
    (forall r, reuse_dead D RC U N i r = true -> reuse_dead D RC U N j r = true) -> emp D N j d ->
    emp D N j (fst (apply_all d s d)).
  Proof.
    intros j d s Hs Hr Hj E f Hf. apply (apply_all_spec d s d) in Hf as [Hf | Hf]; [exact (E f Hf) |].
    apply (flat_apply_iff D s d f Hr) in Hf as [r [Hin Hc]]. rewrite (consequence_head _ _ _ Hc). split.
    - intros Hx. exact (dead_no D RC U N j d r f E (Hj r (HN r (Hs r Hin) Hx)) Hc).
    - intros Hx. exfalso. assert (Q : In (head r) (flat_map heads (strata p))) by (apply in_heads_concat; eauto).
      destruct (strata_head_role p (head r) Hw Q) as [R | R]; unfold D in Hx; congruence.
  Qed.

  Lemma reuse_sat : forall s, (forall r, In r s -> In r (concat (strata p))) -> rules_ok D s ->
    forall n d d', dbr RC U a b d d' -> emp D N i d -> emp D N i' d' -> StronglySorted flt d -> StronglySorted flt d' ->
    match saturate_ref n s d, saturate_ref n s d' with
    | Some x, Some y => dbr RC U a b x y /\ emp D N i x /\ emp D N i' y /\ StronglySorted flt x /\ StronglySorted flt y
    | None, None => True
    | _, _ => False
    end.
  Proof.
    intros s Hs Hr. induction n as [|n IH]; intros d d' Hd E E' Sd Sd'; [exact I |]. cbn [saturate_ref].
    assert (O : forall x, In x (flat_map (apply_rule d') s) <-> In (reuse_ren RC a b x) (flat_map (apply_rule d) s)).
    { intros x. rewrite (flat_apply_iff D s d' x Hr), (flat_apply_iff D s d _ Hr).
      split; intros [r [Hin Hc]]; exists r; (split; [exact Hin |]);
        apply (cons_iff r d d' x (in_or_app _ _ _ (or_introl (Hs r Hin))) Hd E E'); exact Hc. }
    destruct (apply_all_spec d s d) as [Iff [_ [So _]]]. destruct (apply_all_spec d' s d') as [Iff' [_ [So' _]]].
    assert (C : snd (apply_all d s d) = snd (apply_all d' s d')).
    { apply ix_bool_iff. rewrite (ix_apply_all_ch _ _ _ Sd), (ix_apply_all_ch _ _ _ Sd'). assert (Hh : forall e x, In x (flat_map (apply_rule e) s) -> ~ In (fst x) U).
      { intros e x Hx. apply (flat_apply_iff D s e x Hr) in Hx as [r [Hin Hc]]. rewrite (consequence_head _ _ _ Hc).
        exact (head_out r (Hs r Hin)). }
      split; intros [x [Hin Hn]]; exists (reuse_ren RC a b x); pose proof (Hh _ _ Hin) as Hx.
      - split; [apply O; rewrite ren_inv; exact Hin |]. intros H. apply Hn. apply (Hd (reuse_ren RC a b x) Hx) in H. rewrite ren_inv in H. exact H.
      - split; [apply O; exact Hin |]. intros H. apply Hn. apply (Hd _ Hx). exact H. }
    assert (R : dbr RC U a b (fst (apply_all d s d)) (fst (apply_all d' s d'))).
    { intros f Hf. rewrite Iff, Iff', (O f), (Hd f Hf). reflexivity. }
    pose proof (emp_step i d s Hs Hr (fun _ H => H) E) as E1. pose proof (emp_step i' d' s Hs Hr reuse_dead' E') as E1'.
    specialize (So Sd). specialize (So' Sd').
    destruct (apply_all d s d) as [l ch]. destruct (apply_all d' s d') as [l' ch']. cbn [fst snd] in *. subst ch'.
    destruct (negb (reads_own s)); [auto |]. destruct ch; [apply IH; assumption | auto].
  Qed.

  Lemma reuse_run : forall n ss, (forall s, In s ss -> forall r, In r s -> In r (concat (strata p))) -> Forall (rules_ok D) ss ->
    forall d d', dbr RC U a b d d' -> emp D N i d -> emp D N i' d' -> StronglySorted flt d -> StronglySorted flt d' ->
    match run_strata n ss d, run_strata n ss d' with
    | Some x, Some y => dbr RC U a b x y /\ emp D N i x /\ emp D N i' y /\ StronglySorted flt x /\ StronglySorted flt y
    | None, None => True
    | _, _ => False
    end.
  Proof.
    intros n. induction ss as [|s ss IH]; intros Hs Hr d d' Hd E E' Sd Sd'; cbn [run_strata]; [auto |].
    inversion Hr as [|q qs Hr1 Hr2]; subst. rewrite !saturate_eq.
    pose proof (reuse_sat s (Hs s (or_introl eq_refl)) Hr1 n d d' Hd E E' Sd Sd') as Q.
    destruct (saturate_ref n s d) as [x|]; destruct (saturate_ref n s d') as [y|]; try contradiction; [| exact I].
    destruct Q as [Hd1 [E1 [E1' [S1 S1']]]].
    exact (IH (fun t Ht => Hs t (or_intror Ht)) Hr2 x y Hd1 E1 E1' S1 S1').
  Qed.
End Run.

Lemma next_head_state : forall p r, wf_prog p = true -> In r (next_rules p) -> grole_of (decls p) (head r) = Some State.
Proof.
  intros p r Hw Hr. unfold wf_prog in Hw. repeat rewrite andb_true_iff in Hw. destruct Hw as [[[_ H1] H2] _].
  rewrite forallb_forall in H1, H2. specialize (H1 r Hr). specialize (H2 r Hr). unfold check_rule in H1. unfold grole_of.
  destruct (find_decl (decls p) (head r)) as [dd|]; [| discriminate].
  destruct (check_body (decls p) [] (body r)) as [G|]; [| discriminate]. apply andb_true_iff in H1 as [H1 _].
  destruct (rwhen r); [discriminate |]. cbn [option_map]. destruct (rrole dd); try discriminate; reflexivity.
Qed.

(** The kept outputs, ids swapped. *)
Definition reuse_outs (RC : list (rel * nat)) (a b : Z) (o : db) : db := norm (map (reuse_ren RC a b) o).

Theorem tick_reuse : forall fuel p RC U N a b s i i' o,
  reuse_prog_ok p RC = true -> reuse_req_ok p RC U N i = true ->
  StronglySorted flt s -> only_role p State s -> only_role p Input i -> only_role p Input i' ->
  reuse_outside U i' = map (reuse_ren RC a b) (reuse_outside U i) ->
  tick fuel p s i = Some (s, o) -> tick fuel p s i' = Some (s, reuse_outs RC a b o).
Proof.
  intros fuel p RC U N a b s i i' o Hp Hq Ss Hs Hin Hin' Ei H.
  unfold reuse_prog_ok in Hp. apply andb_true_iff in Hp as [Hw HRC]. rewrite forallb_forall in HRC.
  unfold reuse_req_ok in Hq. apply andb_true_iff in Hq as [Hq HN]. apply andb_true_iff in Hq as [Hq Hrs].
  apply andb_true_iff in Hq as [HNr HUr]. rewrite forallb_forall in HNr, HUr, Hrs, HN.
  assert (HU : forall x, In x U -> grole_of (decls p) x = Some Input).
  { intros x Hx. specialize (HUr x Hx). destruct (grole_of (decls p) x) as [[]|]; try discriminate. reflexivity. }
  assert (Hall : forall r, In r (concat (strata p) ++ next_rules p) -> idok RC U (thin N r) = true \/ reuse_dead (decls p) RC U N i r = true).
  { intros r Hr. specialize (Hrs r Hr). unfold rule_reuse in Hrs. apply orb_true_iff in Hrs. tauto. }
  assert (HN' : forall r, In r (concat (strata p)) -> In (head r) N -> reuse_dead (decls p) RC U N i r = true).
  { intros r Hr Hx. specialize (HN r Hr). apply mem_iff in Hx. rewrite Hx in HN. exact HN. }
  assert (Hout : forall j f, ~ In (fst f) U -> (In f (reuse_outside U j) <-> In f j)).
  { intros j f Hf. unfold reuse_outside. rewrite filter_In, negb_true_iff, <- not_true_iff_false, mem_iff. tauto. }
  assert (Hii : dbr RC U a b i i').
  { intros f Hf. rewrite <- (Hout i' f Hf), <- (Hout i (reuse_ren RC a b f) Hf), Ei, in_map_iff.
    split; [intros [g [<- Hg]]; rewrite ren_inv; exact Hg |].
    intros Hg. exists (reuse_ren RC a b f). rewrite ren_inv. auto. }
  assert (Hst : forall x, grole_of (decls p) x = Some State -> forall j, rc RC x j = false).
  { intros x Hx j. destruct (rc RC x j) eqn:E; [| reflexivity]. exfalso. unfold rc in E. apply existsb_exists in E as [c [Hc E]].
    apply andb_true_iff in E as [E _]. specialize (HRC c Hc). destruct c as [y k]. cbn [fst] in E, HRC.
    apply String.eqb_eq in E. subst y. rewrite Hx in HRC. discriminate. }
  assert (Rst : forall f, grole_of (decls p) (fst f) = Some State -> reuse_ren RC a b f = f).
  { intros [x vs] Hx. unfold reuse_ren. cbn [fst snd] in *. rewrite (ren_vs_none RC a b x (Hst x Hx)). reflexivity. }
  assert (HNin : forall x, In x N -> grole_of (decls p) x <> Some Input /\ grole_of (decls p) x <> Some State).
  { intros x Hx. specialize (HNr x Hx). destruct (grole_of (decls p) x) as [[]|]; try discriminate; split; discriminate. }
  destruct (wf_rules p Hw) as [Hr Hrn].
  assert (Ha : forall x fs d, In x (add_facts fs d) <-> In x fs \/ In x d).
  { intros x fs d. split; [apply in_add_facts | intros [Q | Q]; [apply add_facts_in | apply add_facts_keep]; exact Q]. }
  assert (E0 : forall j, only_role p Input j -> emp (decls p) N j (add_facts j s)).
  { intros j Hj f Hf. apply Ha in Hf as [Hf | Hf].
    - split; [| auto]. intros Hx. exact (proj1 (HNin _ Hx) (Hj f Hf)).
    - split; [intros Hx; exact (proj2 (HNin _ Hx) (Hs f Hf)) |]. rewrite (Hs f Hf). discriminate. }
  assert (R0 : dbr RC U a b (add_facts i s) (add_facts i' s)).
  { intros f Hf. rewrite !Ha, (Hii f Hf). split; (intros [Q | Q]; [left; exact Q | right]).
    - rewrite (Rst f (Hs f Q)). exact Q.
    - pose proof (Hs _ Q) as T. change (fst (reuse_ren RC a b f)) with (fst f) in T. rewrite (Rst f T) in Q. exact Q. }
  rewrite tick_eq in H |- *.
  pose proof (reuse_run p RC U N a b i i' Hw Hii HU Hall HN' fuel (strata p)
                (fun t Ht r Hrin => proj2 (in_concat _ _) (ex_intro _ t (conj Ht Hrin))) Hr _ _ R0 (E0 i Hin) (E0 i' Hin')
                (add_facts_sorted _ _ Ss) (add_facts_sorted _ _ Ss)) as Q.
  destruct (run_strata fuel (strata p) (add_facts i s)) as [d|]; [| discriminate].
  destruct (run_strata fuel (strata p) (add_facts i' s)) as [d'|]; [| contradiction].
  destruct Q as [Hd [E [E' [Sd Sd']]]]. cbv zeta in *. injection H as Es Eo. f_equal. f_equal.
  - rewrite <- Es. apply fsorted_unique.
    + apply (proj1 (proj2 (proj2 (apply_all_spec d' _ [])))). constructor.
    + apply (proj1 (proj2 (proj2 (apply_all_spec d _ [])))). constructor.
    + intros x. rewrite (proj1 (apply_all_spec d' _ [])), (proj1 (apply_all_spec d _ [])).
      rewrite (flat_apply_iff _ _ d' x Hrn), (flat_apply_iff _ _ d x Hrn).
      assert (T : forall r, In r (next_rules p) -> (consequence (in_db d') r x <-> consequence (in_db d) r x)).
      { intros r Hrin. rewrite (cons_iff p RC U N a b i i' Hii Hall r d d' x (in_or_app _ _ _ (or_intror Hrin)) Hd E E').
        destruct (string_dec (fst x) (head r)) as [Eh | Nh].
        - rewrite (Rst x); [reflexivity |]. rewrite Eh. exact (next_head_state p r Hw Hrin).
        - split; intros Hc; exfalso; apply Nh; apply consequence_head in Hc; exact Hc. }
      split; (intros [[] | [r [Hrin Hc]]]; right; exists r; (split; [exact Hrin | apply (T r Hrin); exact Hc])).
  - rewrite <- Eo, !outputs_eq. unfold reuse_outs. apply fsorted_unique; [apply sorted_filter; exact Sd' | apply (proj2 (norm_spec _)) |].
    assert (Oo : forall f d0, In f (filter (has_role (decls p) Output) d0) -> ~ In (fst f) U).
    { intros f d0 Hf Hx. apply filter_In in Hf as [_ Hf]. apply HU in Hx. revert Hf Hx. unfold has_role, grole_of.
      destruct (find_decl (decls p) (fst f)) as [dd|]; [| discriminate]. cbn [option_map]. destruct (rrole dd); discriminate. }
    intros f. rewrite (proj1 (norm_spec _) f), in_map_iff. split.
    + intros Hf. pose proof (Oo _ _ Hf) as Hu. apply filter_In in Hf as [Hf Ho]. apply (Hd f Hu) in Hf.
      exists (reuse_ren RC a b f). rewrite ren_inv. split; [reflexivity |]. apply filter_In. split; [exact Hf | exact Ho].
    + intros [g [<- Hg]]. pose proof (Oo _ _ Hg) as Hu. apply filter_In in Hg as [Hg Ho]. apply filter_In.
      split; [| exact Ho]. apply (Hd (reuse_ren RC a b g) Hu). rewrite ren_inv. exact Hg.
Qed.

(** A kind of request is checked once: the same request under another id
    passes too. *)
Theorem reuse_req_ok_ren : forall p RC U N a b i i',
  reuse_outside U i' = map (reuse_ren RC a b) (reuse_outside U i) ->
  reuse_req_ok p RC U N i = true -> reuse_req_ok p RC U N i' = true.
Proof.
  intros p RC U N a b i i' Ei H. unfold reuse_req_ok in *.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3]. rewrite H. cbn [andb].
  assert (Dd : forall r, reuse_dead (decls p) RC U N i r = true -> reuse_dead (decls p) RC U N i' r = true).
  { intros r. apply (dead_ren (decls p) RC U N a b i i' r). intros f Hu Hf.
    assert (Q : In f (reuse_outside U i')).
    { unfold reuse_outside. apply filter_In. split; [exact Hf |]. apply negb_true_iff. rewrite <- not_true_iff_false, mem_iff. exact Hu. }
    rewrite Ei in Q. apply in_map_iff in Q as [g [<- Hg]]. rewrite ren_inv. unfold reuse_outside in Hg. apply filter_In in Hg. tauto. }
  rewrite forallb_forall in H3, H4. apply andb_true_iff. split; apply forallb_forall; intros r Hr.
  - specialize (H3 r Hr). unfold rule_reuse in *. apply orb_true_iff in H3 as [Q | Q]; [rewrite (Dd r Q); reflexivity |].
    rewrite Q. apply orb_true_r.
  - specialize (H4 r Hr). apply orb_true_iff in H4 as [Q | Q]; [rewrite Q; reflexivity |]. rewrite (Dd r Q). apply orb_true_r.
Qed.

Print Assumptions tick_reuse.
Print Assumptions reuse_req_ok_ren.
