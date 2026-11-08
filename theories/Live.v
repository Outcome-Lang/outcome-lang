(** * Liveness: what must eventually happen, proved at compile time.

    [eventually R(xs), conds => Q1(..) | Q2(..) by D] says: whenever the
    state has a fact [R(xs)] meeting [conds], one of the goal facts is made
    no later than the first tick of the trigger event ([tick] by default, or
    the one named by [on], e.g. [clock]) whose time is at least [D]. A goal
    is a fact of a tick (a view, an output, an input) or of the next state.

    It rests on two obligations about one tick, each shown by a certificate
    the compiler finds and the checker here verifies ([lcheck]):

    - persistence: in a tick from a state with [R(xs)], either [R(xs)] is
      in the next state or a goal fact is made;
    - deadline: in such a tick whose time is at least [D], a goal fact is
      made.

    A certificate is a proof by cases about the tick's facts: split on a
    condition, or on whether a fact exists; derive a fact by a rule whose
    body holds (the tick's facts are closed under its rules, and the next
    state holds every consequence of the next rules); use the properties of
    a known fact. Main results: [lcheck_sound] (one tick) and
    [eventually_met] (a run of ticks).

    What is assumed. [eventually_met] is about a run in which every tick
    succeeds ([run]; a tick that runs out of fuel, or that the runtime rolls
    back, is not in it), and it assumes the run contains an event at or past
    the deadline whose inputs hold the trigger fact ([lv_trig], e.g.
    [clock(rid)]). What is guaranteed: a goal is met at that tick at the
    latest, because every earlier tick keeps the source fact or meets a
    goal, and a tick at or past the deadline with the trigger meets one,
    given the source fact is still there. Nothing here proves that such a
    tick ever arrives: that is the platform's job (its clock sends a [clock]
    event every second), outside the verified core.

    A goal may name an input relation, and the deadline obligation starts
    from the facts [tick(rid)], [time(rid, ms)] and the trigger's fact. A
    goal on one of those three relations is met trivially, by the trigger
    tick itself, and says nothing about the program. The checker accepts
    such a goal (it is true, just empty); rejecting it belongs in the
    compiler, which can explain why. *)

From Stdlib Require Import ZArith String List Bool Lia Arith.
From OC Require Import Types Expr Rules Safety Semantics Props Outcomes Protocol Platform Temporal Static Answers.
Import ListNotations.
Open Scope list_scope.

(** ** Symbolic facts *)

(** A fact whose columns are terms, and a pattern: some columns unknown. *)
Definition sfact := (rel * list tm)%type.
Definition spat := (rel * list (option tm))%type.

Fixpoint tsems (V : valuation) (ts : list tm) : option (list value) :=
  match ts with
  | [] => Some []
  | t :: ts' =>
      match tsem V t, tsems V ts' with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

Definition spat_holds (V : valuation) (p : spat) (f : fact) : Prop :=
  fst p = fst f /\
  Forall2 (fun o v => match o with Some t => tsem V t = Some v | None => True end) (snd p) (snd f).

Inductive where_ : Type := Here | After.
Definition goal := (spat * where_)%type.

(** A goal is met in a tick with facts [d] and next state [st']. *)
Definition goal_met (V : valuation) (d st' : db) (g : goal) : Prop :=
  match snd g with
  | Here => exists f, In f d /\ spat_holds V (fst g) f
  | After => exists f, In f st' /\ spat_holds V (fst g) f
  end.

(** ** Certificates *)

Inductive cert : Type :=
| LDone (g i : nat)                       (** goal [g] is the known fact [i] *)
| LContra                                 (** what is known is contradictory *)
| LClash (i k : nat)                      (** known fact [i] matches a pattern known absent *)
| LSplit (t : tm) (yes no : cert)         (** on a condition *)
| LExists (p : spat) (yes no : cert)      (** on whether a fact like [p] exists *)
| LDerive (here : bool) (ri : nat) (inst : list (string * tm)) (uses : list nat) (k : cert)
    (** rule [ri] (of the tick, or a next rule) fires with its variables
        [inst]; [uses] are the known facts its positive literals match *)
| LProp (i : nat) (k : cert)              (** the properties of known fact [i] *)
| LCases (i : nat) (bs : cert)
    (** known fact [i], of a view or an output, was made by one of its rules:
        [bs] is an [LAlt] chain with a case for each, in order *)
| LAlt (c rest : cert)
| LNoAlt.

(** ** Checking *)

(** Atoms are the columns of facts introduced by [LExists] (and the first
    ones the obligation starts from): [AF j i] is column [i] of the [j]-th,
    whose relation is [nth j ats]. *)
Definition gamma (D : list reldecl) (ats : list rel) : aenv :=
  fun a =>
    match a with
    | AF j i => match nth_error ats j with Some r => match cols D r with Some ts => nth_error ts i | None => None end | None => None end
    | _ => None
    end.

Definition tm_bnd (n : nat) (t : tm) : bool :=
  forallb (fun a => match a with AF j _ => Nat.ltb j n | _ => false end) (tm_atoms t).

Definition lit_tm (l : lit) : tm := match l with LTrue t | LFalse t => t end.

Fixpoint hf_bnd (n : nat) (h : hf) : bool :=
  match h with
  | HT | HF => true
  | HL l => tm_bnd n (lit_tm l)
  | HA a b | HO a b => hf_bnd n a && hf_bnd n b
  end.

Definition opt_bnd (n : nat) (o : option tm) : bool := match o with Some t => tm_bnd n t | None => true end.

Definition typed (G : aenv) (t : tm) : bool := match tdef G t with Some _ => true | None => false end.

(** [t] holds whenever [hs] do: it is a boolean, and its negation is refuted. *)
Definition entails (G : aenv) (hs : list hf) (t : tm) : bool :=
  match tdef G t with
  | Some TBool => match refute refute_fuel G [] (hs ++ [HL (LFalse t)]) with None => true | Some _ => false end
  | _ => false
  end.

Definition eq_entailed (G : aenv) (hs : list hf) (a b : tm) : bool := entails G hs (TBin OEq a b).

(** A known fact's columns meet a pattern. *)
Fixpoint pat_entailed (G : aenv) (hs : list hf) (ps : list (option tm)) (ts : list tm) : bool :=
  match ps, ts with
  | [], [] => true
  | p :: ps', t :: ts' =>
      match p with Some q => eq_entailed G hs q t | None => true end && pat_entailed G hs ps' ts'
  | _, _ => false
  end.

(** No [let] (a [let]'s bound value is not evaluated when unused, so its
    translation can be defined where the expression is not). *)
Fixpoint no_let (e : expr) : bool :=
  match e with
  | EVar _ | EConst _ _ | ENil _ => true
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => no_let a
  | EBin _ a b | EPair a b | ECons a b => no_let a && no_let b
  | EIf a b c => no_let a && no_let b && no_let c
  | ELet _ _ _ | ECase _ _ _ _ _ | EFold _ _ _ _ _ => false
  end.

Definition trc (m : tmap) (e : expr) : option tm := if no_let e then tr m e else None.

Fixpoint trcs (m : tmap) (es : list expr) : option (list tm) :=
  match es with
  | [] => Some []
  | e :: es' => match trc m e, trcs m es' with Some t, Some ts => Some (t :: ts) | _, _ => None end
  end.

(** A body pattern, under the instantiation [m], against a known fact. *)
Fixpoint pats_ok (G : aenv) (hs : list hf) (m : tmap) (ps : list pat) (ts : list tm) : bool :=
  match ps, ts with
  | [], [] => true
  | p :: ps', t :: ts' =>
      match p with
      | PVar x => match m x with Some tx => eq_entailed G hs tx t | None => false end
      | PConst c => eq_entailed G hs (TC c) t
      | PWild => true
      end && pats_ok G hs m ps' ts'
  | _, _ => false
  end.

(** A negated body literal, under [m], is covered by a pattern known absent:
    every fact it would match matches the pattern. *)
Fixpoint covered (G : aenv) (hs : list hf) (m : tmap) (ps : list pat) (qs : list (option tm)) : bool :=
  match ps, qs with
  | [], [] => true
  | p :: ps', q :: qs' =>
      match q with
      | None => true
      | Some tq =>
          match p with
          | PVar x => match m x with Some tx => eq_entailed G hs tx tq | None => false end
          | PConst c => eq_entailed G hs (TC c) tq
          | PWild => false
          end
      end && covered G hs m ps' qs'
  | _, _ => false
  end.

Fixpoint body_ok (G : aenv) (hs : list hf) (kn : list sfact) (ab : list spat) (m : tmap)
    (ls : list literal) (uses : list nat) : bool :=
  match ls with
  | [] => match uses with [] => true | _ => false end
  | LPos x ps :: ls' =>
      match uses with
      | u :: us =>
          match nth_error kn u with
          | Some (x', ts) => String.eqb x x' && pats_ok G hs m ps ts && body_ok G hs kn ab m ls' us
          | None => false
          end
      | [] => false
      end
  | LNeg x ps :: ls' =>
      existsb (fun a => String.eqb x (fst a) && covered G hs m ps (snd a)) ab && body_ok G hs kn ab m ls' uses
  | LBind x e :: ls' =>
      match m x, trc m e with
      | Some tx, Some te => eq_entailed G hs tx te && body_ok G hs kn ab m ls' uses
      | _, _ => false
      end
  | LGuard e :: ls' =>
      match trc m e with
      | Some te => entails G hs te && body_ok G hs kn ab m ls' uses
      | None => false
      end
  (* that a list has a given element is not something this check proves *)
  | LIn _ _ :: _ => false
  end.

(** The columns of the [n]-th introduced fact, and what its pattern says of them. *)
Definition fresh_cols (n k : nat) : list tm := map (fun i => TA (AF n i)) (seq 0 k).

Definition pat_hyps (n : nat) (ps : list (option tm)) : list hf :=
  flat_map (fun ip => match snd ip with Some t => [HL (LTrue (TBin OEq (TA (AF n (fst ip))) t))] | None => [] end)
           (combine (seq 0 (length ps)) ps).

(** A property's facts that must exist: false when a pattern known absent
    covers them (otherwise they say nothing here). *)
Fixpoint pats_cover (m : tmap) (ps : list pat) (qs : list (option tm)) : bool :=
  match ps, qs with
  | [], [] => true
  | p :: ps', q :: qs' =>
      match q with
      | None => true
      | Some tq =>
          match p with
          | PVar x => match m x with Some t => tm_eqb t tq | None => false end
          | PConst c => tm_eqb (TC c) tq
          | PWild => false
          end
      end && pats_cover m ps' qs'
  | _, _ => false
  end.

Definition atom_covered (m : tmap) (ab : list spat) (r : rel) (ps : list pat) : bool :=
  existsb (fun a => String.eqb (fst a) r && pats_cover m ps (snd a)) ab.

Fixpoint pf_hyp_ab (m : tmap) (ab : list spat) (f : pf) : hf :=
  match f with
  | PfGuard e => guard_hf m e
  | PfAtom r ps => if atom_covered m ab r ps then HF else HT
  | PfAnd a b => HA (pf_hyp_ab m ab a) (pf_hyp_ab m ab b)
  | PfOr a b => HO (pf_hyp_ab m ab a) (pf_hyp_ab m ab b)
  end.

Definition prop_hyps (I : props) (ab : list spat) (r : rel) (ts : list tm) : list hf :=
  map (fun pr => pf_hyp_ab (fun x => lookup (combine (pvars pr) ts) x) ab (pbody pr)) (props_of I r).

(** *** Why a view fact exists: one of its rules fired

    A case for a rule names the facts its positive literals matched (fresh
    facts, whose columns are new atoms), the patterns its [not]s say are
    absent, and its conditions. What cannot be said exactly (an expression
    the checker cannot translate, a [not] over a variable it does not know)
    is left out, which is always sound. *)

(** The columns of a fresh fact against a pattern: a variable seen before is
    an equality, a new one names the column. *)
Fixpoint bind_new (n i : nat) (m : list (string * tm)) (ps : list pat) : list (string * tm) * list hf :=
  match ps with
  | [] => (m, [])
  | p :: ps' =>
      let col := TA (AF n i) in
      match p with
      | PVar v =>
          match lookup m v with
          | Some t => let (m', hs) := bind_new n (S i) m ps' in (m', HL (LTrue (TBin OEq t col)) :: hs)
          | None => bind_new n (S i) ((v, col) :: m) ps'
          end
      | PConst c => let (m', hs) := bind_new n (S i) m ps' in (m', HL (LTrue (TBin OEq (TC c) col)) :: hs)
      | PWild => bind_new n (S i) m ps'
      end
  end.

Fixpoint neg_pat (m : list (string * tm)) (ps : list pat) : option (list (option tm)) :=
  match ps with
  | [] => Some []
  | p :: ps' =>
      match neg_pat m ps' with
      | Some q =>
          match p with
          | PVar v => match lookup m v with Some t => Some (Some t :: q) | None => None end
          | PConst c => Some (Some (TC c) :: q)
          | PWild => Some (None :: q)
          end
      | None => None
      end
  end.

Fixpoint intro (D : list reldecl) (ats : list rel) (kn : list sfact) (ab : list spat) (hs : list hf)
    (m : list (string * tm)) (ls : list literal) : option (list rel * list sfact * list spat * list hf * list (string * tm)) :=
  match ls with
  | [] => Some (ats, kn, ab, hs, m)
  | LPos x ps :: ls' =>
      match cols D x with
      | Some cts =>
          if Nat.eqb (length ps) (length cts) then
            let n := length ats in
            let (m', eqs) := bind_new n 0 m ps in
            intro D (ats ++ [x]) (kn ++ [(x, fresh_cols n (length cts))]) ab (hs ++ eqs) m' ls'
          else None
      | None => None
      end
  | LNeg x ps :: ls' =>
      match neg_pat m ps with
      | Some q => intro D ats kn (ab ++ [(x, q)]) hs m ls'
      | None => intro D ats kn ab hs m ls'
      end
  | LBind x e :: ls' =>
      match trc (fun y => lookup m y) e with
      | Some t => intro D ats kn ab hs ((x, t) :: m) ls'
      | None => intro D ats kn ab hs m ls'
      end
  | LGuard e :: ls' =>
      match trc (fun y => lookup m y) e with
      | Some t => intro D ats kn ab (hs ++ [HL (LTrue t)]) m ls'
      | None => intro D ats kn ab hs m ls'
      end
  (* an element of a list: nothing is known of it *)
  | LIn _ _ :: ls' => intro D ats kn ab hs m ls'
  end.

(** The head's columns equal the known fact's. *)
Fixpoint head_hyps (m : list (string * tm)) (es : list expr) (ts : list tm) : list hf :=
  match es, ts with
  | e :: es', t :: ts' =>
      match trc (fun y => lookup m y) e with
      | Some te => HL (LTrue (TBin OEq te t)) :: head_hyps m es' ts'
      | None => head_hyps m es' ts'
      end
  | _, _ => []
  end.

Definition made_by_rules (D : list reldecl) (r : rel) : bool :=
  match find_decl D r with
  | Some dcl => match rrole dcl with Derived | Output => true | _ => false end
  | None => false
  end.

Section Check.
Variables (D : list reldecl) (I : props) (nows nexts : list rule) (goals : list goal).

Fixpoint lcheck (c : cert) (ats : list rel) (kn kn' : list sfact) (ab : list spat) (hs : list hf) : bool :=
  let G := gamma D ats in
  let n := length ats in
  match c with
  | LDone g i =>
      match nth_error goals g with
      | Some ((r, ps), w) =>
          match nth_error (match w with Here => kn | After => kn' end) i with
          | Some (r', ts) => String.eqb r r' && pat_entailed G hs ps ts
          | None => false
          end
      | None => false
      end
  | LContra => match refute refute_fuel G [] hs with None => true | Some _ => false end
  | LClash i k =>
      match nth_error kn i, nth_error ab k with
      | Some (r, ts), Some (r', ps) => String.eqb r r' && pat_entailed G hs ps ts
      | _, _ => false
      end
  | LSplit t yes no =>
      tm_bnd n t && match tdef G t with Some TBool => true | _ => false end
      && lcheck yes ats kn kn' ab (hs ++ [HL (LTrue t)])
      && lcheck no ats kn kn' ab (hs ++ [HL (LFalse t)])
  | LExists (r, ps) yes no =>
      match cols D r with
      | Some cts =>
          Nat.eqb (length ps) (length cts) && forallb (opt_bnd n) ps
          && lcheck yes (ats ++ [r]) (kn ++ [(r, fresh_cols n (length cts))]) kn' ab (hs ++ pat_hyps n ps)
          && lcheck no ats kn kn' (ab ++ [(r, ps)]) hs
      | None => false
      end
  | LDerive here ri inst uses k =>
      match nth_error (if here then nows else nexts) ri with
      | Some ru =>
          let m := fun x => lookup inst x in
          match ragg ru, trcs m (head_args ru) with
          | None, Some ts =>
              forallb (fun xt => tm_bnd n (snd xt) && typed G (snd xt)) inst
              && forallb (fun t => tm_bnd n t && typed G t) ts
              && body_ok G hs kn ab m (body ru) uses
              && (if here then lcheck k ats (kn ++ [(head ru, ts)]) kn' ab hs
                  else lcheck k ats kn (kn' ++ [(head ru, ts)]) ab hs)
          | _, _ => false
          end
      | None => false
      end
  | LProp i k =>
      match nth_error kn i with
      | Some (r, ts) =>
          let hs' := prop_hyps I ab r ts in
          forallb (hf_bnd n) hs' && lcheck k ats kn kn' ab (hs ++ hs')
      | None => false
      end
  | LCases i bs =>
      match nth_error kn i with
      | Some (r, ts) =>
          made_by_rules D r
          && (fix alts (rs : list rule) (bs : cert) {struct bs} : bool :=
                match rs, bs with
                | [], LNoAlt => true
                | ru :: rs', LAlt c bs' =>
                    match ragg ru with
                    | Some _ => lcheck c ats kn kn' ab hs
                    | None =>
                        match intro D ats kn ab hs [] (body ru) with
                        | Some (ats1, kn1, ab1, hs1, m1) =>
                            let heqs := head_hyps m1 (head_args ru) ts in
                            forallb (hf_bnd (length ats1)) heqs && lcheck c ats1 kn1 kn' ab1 (hs1 ++ heqs)
                        | None => false
                        end
                    end && alts rs' bs'
                | _, _ => false
                end) (filter (fun ru => String.eqb (head ru) r) nows) bs
      | None => false
      end
  | LAlt _ _ | LNoAlt => false
  end.

End Check.

(** ** Soundness *)

Lemma entails_sound : forall G hs t V, vtyped G V -> Forall (hf_holds V) hs ->
  entails G hs t = true -> tsem V t = Some (VBool true).
Proof.
  intros G hs t V HV Hh H. unfold entails in H.
  destruct (tdef G t) as [[]|] eqn:Ht; try discriminate.
  destruct (refute refute_fuel G [] (hs ++ [HL (LFalse t)])) eqn:Hr; try discriminate.
  destruct (tdef_sound G V t TBool HV Ht) as [v [Hv Hc]].
  destruct (canon_bool v Hc) as [[|] ->]; [exact Hv |].
  exfalso. eapply (refute_sound refute_fuel G V [] _ HV Hr); [constructor |].
  apply Forall_app. split; [exact Hh |]. constructor; [exact Hv | constructor].
Qed.

Lemma eval_eq_true : forall a b, eval_binop OEq a b = Some (VBool true) -> a = b.
Proof. intros a b H. simpl in H. injection H as H. apply value_eqb_eq. exact H. Qed.

Lemma eq_entailed_sound : forall G hs a b V, vtyped G V -> Forall (hf_holds V) hs ->
  eq_entailed G hs a b = true -> exists v, tsem V a = Some v /\ tsem V b = Some v.
Proof.
  intros G hs a b V HV Hh H. apply (entails_sound _ _ _ V HV Hh) in H.
  apply tsem_bin in H as [va [vb [Ha [Hb Hv]]]]. apply eval_eq_true in Hv. subst. eauto.
Qed.

Lemma pat_entailed_sound : forall G hs ps ts V vs, vtyped G V -> Forall (hf_holds V) hs ->
  pat_entailed G hs ps ts = true -> tsems V ts = Some vs ->
  Forall2 (fun o v => match o with Some t => tsem V t = Some v | None => True end) ps vs.
Proof.
  intros G hs ps. induction ps as [|p ps IH]; intros ts V vs HV Hh H Hts; destruct ts as [|t ts]; simpl in H; try discriminate.
  - simpl in Hts. injection Hts as <-. constructor.
  - apply andb_true_iff in H as [Hp H]. simpl in Hts.
    destruct (tsem V t) as [v|] eqn:Hv; try discriminate.
    destruct (tsems V ts) as [vs'|] eqn:Hvs; try discriminate. injection Hts as <-.
    constructor; [| eapply IH; eauto].
    destruct p as [q|]; [| exact I].
    destruct (eq_entailed_sound G hs q t V HV Hh Hp) as [w [Hq Ht]]. congruence.
Qed.

(** Bounded terms only depend on the atoms below the bound. *)
Definition agree_below (n : nat) (V V' : valuation) : Prop :=
  forall a, match a with AF j _ => j < n | _ => False end -> V a = V' a.

Lemma tsem_agree : forall n V V' t, agree_below n V V' -> tm_bnd n t = true -> tsem V t = tsem V' t.
Proof.
  intros n V V' t HA. unfold tm_bnd. induction t as [a | c | o a IHa | o a IHa b IHb | c IHc a IHa b IHb
                                                     | pa IHpa pb IHpb | px pe pa IHpa];
    simpl; intros H; try reflexivity.
  - rewrite andb_true_r in H. f_equal. apply HA. destruct a; try discriminate. apply Nat.ltb_lt. exact H.
  - rewrite IHa by exact H. reflexivity.
  - rewrite forallb_app in H. apply andb_true_iff in H as [Ha Hb]. rewrite IHa, IHb by assumption. reflexivity.
  - rewrite !forallb_app in H. apply andb_true_iff in H as [Hc H]. apply andb_true_iff in H as [Ha Hb].
    rewrite IHc, IHa, IHb by assumption. reflexivity.
  - rewrite forallb_app in H. apply andb_true_iff in H as [Ha Hb]. rewrite IHpa, IHpb by assumption. reflexivity.
  - rewrite IHpa by exact H. reflexivity.
Qed.

Lemma tsems_agree : forall n V V' ts, agree_below n V V' -> forallb (tm_bnd n) ts = true -> tsems V ts = tsems V' ts.
Proof.
  intros n V V' ts HA. induction ts as [|t ts IH]; simpl; intros H; [reflexivity |].
  apply andb_true_iff in H as [Ht H]. rewrite (tsem_agree n V V' t HA Ht), IH by exact H. reflexivity.
Qed.

Lemma hf_agree : forall n V V' h, agree_below n V V' -> hf_bnd n h = true -> hf_holds V h <-> hf_holds V' h.
Proof.
  intros n V V' h HA. induction h as [| | l | a IHa b IHb | a IHa b IHb]; simpl; intros H; try tauto.
  - destruct l as [t|t]; simpl in *; rewrite (tsem_agree n V V' t HA H); tauto.
  - apply andb_true_iff in H as [Ha Hb]. rewrite IHa, IHb by assumption. tauto.
  - apply andb_true_iff in H as [Ha Hb]. rewrite IHa, IHb by assumption. tauto.
Qed.

Lemma spat_agree : forall n V V' p f, agree_below n V V' -> forallb (opt_bnd n) (snd p) = true ->
  spat_holds V p f <-> spat_holds V' p f.
Proof.
  intros n V V' [r ps] [r' vs] HA H. unfold spat_holds. simpl in *. split; intros [Hr Hf]; split; auto;
    clear Hr; revert vs Hf; induction ps as [|o ps IH]; intros vs Hf; inversion Hf; subst; constructor;
    simpl in H; apply andb_true_iff in H as [Ho H]; auto;
    destruct o as [t|]; auto; simpl in Ho; [rewrite <- (tsem_agree n V V' t HA Ho) | rewrite (tsem_agree n V V' t HA Ho)]; auto.
Qed.

(** What the checker assumes of the facts of a tick [d] and its next state
    [st']: [d] is closed under the tick's rules, [st'] holds every
    consequence of the next rules, [d]'s facts meet the properties and are
    well typed. *)
Record tick_ok (D : list reldecl) (I : props) (nows nexts : list rule) (d st' : db) : Prop := {
  tk_closed : forall r f, In r nows -> consequence (in_db d) r f -> In f d;
  tk_next : forall r f, In r nexts -> consequence (in_db d) r f -> In f st';
  tk_props : forall f, In f d -> inv_fact I (in_db d) f;
  tk_typed : db_ok D d;
  tk_support : forall f, In f d ->
    (exists dcl, find_decl D (fst f) = Some dcl /\ (rrole dcl = Input \/ rrole dcl = State)) \/
    (exists r, In r nows /\ consequence (in_db d) r f)
}.

(** The invariant of a certificate's state. *)
Definition sfact_in (V : valuation) (d : db) (f : sfact) : Prop :=
  exists vs, tsems V (snd f) = Some vs /\ In (fst f, vs) d.

Definition bounded (n : nat) (kn kn' : list sfact) (ab : list spat) (hs : list hf) (goals : list goal) : Prop :=
  Forall (fun f => forallb (tm_bnd n) (snd f) = true) kn /\
  Forall (fun f => forallb (tm_bnd n) (snd f) = true) kn' /\
  Forall (fun p => forallb (opt_bnd n) (snd p) = true) ab /\
  Forall (fun h => hf_bnd n h = true) hs /\
  Forall (fun g => forallb (opt_bnd n) (snd (fst g)) = true) goals.

Definition linv (D : list reldecl) (d st' : db) (goals : list goal) (V : valuation)
    (ats : list rel) (kn kn' : list sfact) (ab : list spat) (hs : list hf) : Prop :=
  vtyped (gamma D ats) V /\
  Forall (sfact_in V d) kn /\ Forall (sfact_in V st') kn' /\
  Forall (fun p => ~ exists f, In f d /\ spat_holds V p f) ab /\
  Forall (hf_holds V) hs /\
  bounded (length ats) kn kn' ab hs goals.

(** *** Expressions without [let]: their translation means what they do *)

Lemma trs_complete : forall e bl m E V t v, no_let e = true ->
  (forall x t, m x = Some t -> lookup E x = tsem V t) ->
  trs bl m e = Some t -> tsem V t = Some v -> eval E e = Some v.
Proof.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros bl m E V t v HN HC Ht Hv; simpl in HN, Ht; try discriminate;
    try (eapply opaque_complete; [exact HC | exact Ht | exact Hv]).
  - simpl. rewrite (HC x t Ht). exact Hv.
  - injection Ht as <-. simpl in Hv. injection Hv as <-. reflexivity.
  - destruct (trs bl m a) as [ta|] eqn:Hta; [| eapply opaque_complete; [exact HC | exact Ht | exact Hv]].
    injection Ht as <-.
    apply tsem_un in Hv as [va [Hva Hv]]. simpl. rewrite (IHa bl m E V ta va HN HC Hta Hva). exact Hv.
  - apply andb_true_iff in HN as [Na Nb].
    destruct (trs bl m a) as [ta|] eqn:Hta; destruct (trs bl m b) as [tb|] eqn:Htb;
      try (eapply opaque_complete; [exact HC | exact Ht | exact Hv]).
    injection Ht as <-.
    apply tsem_bin in Hv as [va [vb [Hva [Hvb Hv]]]]. simpl.
    rewrite (IHa bl m E V ta va Na HC Hta Hva), (IHb bl m E V tb vb Nb HC Htb Hvb). exact Hv.
  - apply andb_true_iff in HN as [Na Nb].
    destruct (trs bl m a) as [ta|] eqn:Hta; destruct (trs bl m b) as [tb|] eqn:Htb;
      try (eapply opaque_complete; [exact HC | exact Ht | exact Hv]).
    injection Ht as <-. simpl in Hv.
    destruct (tsem V ta) as [va|] eqn:Hva; destruct (tsem V tb) as [vb|] eqn:Hvb; try discriminate.
    simpl. rewrite (IHa bl m E V ta va Na HC Hta Hva), (IHb bl m E V tb vb Nb HC Htb Hvb). exact Hv.
  - apply andb_true_iff in HN as [HN Nb]. apply andb_true_iff in HN as [Nc Na].
    destruct (trs bl m c) as [tc|] eqn:Htc; destruct (trs bl m a) as [ta|] eqn:Hta; destruct (trs bl m b) as [tb|] eqn:Htb;
      try (eapply opaque_complete; [exact HC | exact Ht | exact Hv]).
    injection Ht as <-.
    simpl in Hv. destruct (tsem V tc) as [vc|] eqn:Hvc; try discriminate.
    simpl. rewrite (IHc bl m E V tc vc Nc HC Htc Hvc).
    destruct vc as [| [|] | | | | | | |]; try discriminate; eauto.
Qed.

Lemma tr_complete : forall e m E V t v, no_let e = true ->
  (forall x t, m x = Some t -> lookup E x = tsem V t) ->
  tr m e = Some t -> tsem V t = Some v -> eval E e = Some v.
Proof. intros e m E V t v HN HC Ht Hv. eapply (trs_complete e []); [exact HN | exact HC | exact Ht | exact Hv]. Qed.

Lemma trc_complete : forall e m E V t v,
  (forall x t, m x = Some t -> lookup E x = tsem V t) ->
  trc m e = Some t -> tsem V t = Some v -> eval E e = Some v.
Proof.
  unfold trc. intros e m E V t v HC Ht Hv. destruct (no_let e) eqn:HN; try discriminate.
  eapply tr_complete; eauto.
Qed.

Lemma trcs_complete : forall es m E V ts vs,
  (forall x t, m x = Some t -> lookup E x = tsem V t) ->
  trcs m es = Some ts -> tsems V ts = Some vs -> eval_exprs E es = Some vs.
Proof.
  induction es as [|e es IH]; intros m E V ts vs HC Ht Hv; simpl in Ht.
  - injection Ht as <-. simpl in Hv. injection Hv as <-. reflexivity.
  - destruct (trc m e) as [t|] eqn:He; try discriminate.
    destruct (trcs m es) as [ts'|] eqn:Hes; try discriminate. injection Ht as <-.
    simpl in Hv. destruct (tsem V t) as [v|] eqn:Htv; try discriminate.
    destruct (tsems V ts') as [vs'|] eqn:Hvs; try discriminate. injection Hv as <-.
    simpl. rewrite (trc_complete e m E V t v HC He Htv), (IH m E V ts' vs' HC Hes Hvs). reflexivity.
Qed.

(** The environment a certificate's instantiation stands for. *)
Definition ienv (V : valuation) (inst : list (string * tm)) : env :=
  map (fun xt => (fst xt, match tsem V (snd xt) with Some v => v | None => VUnit end)) inst.

Lemma ienv_corr : forall V inst, Forall (fun xt => exists v, tsem V (snd xt) = Some v) inst ->
  forall x t, lookup inst x = Some t -> lookup (ienv V inst) x = tsem V t.
Proof.
  intros V inst H. induction H as [|[y u] inst Hu H IH]; intros x t Hx; simpl in *; [discriminate |].
  destruct (String.eqb x y).
  - injection Hx as <-. destruct Hu as [v Hv]. rewrite Hv. reflexivity.
  - apply IH. exact Hx.
Qed.

Lemma ienv_agrees : forall V inst, Forall (fun xt => exists v, tsem V (snd xt) = Some v) inst ->
  agrees (fun x => lookup inst x) (ienv V inst) V.
Proof.
  intros V inst H x v t Hx Ht. rewrite (ienv_corr V inst H x t Ht) in Hx. exact Hx.
Qed.

(** *** Body literals *)

Section Body.
Variables (G : aenv) (hs : list hf) (V : valuation) (s : env) (m : tmap).
Hypothesis HV : vtyped G V.
Hypothesis Hh : Forall (hf_holds V) hs.
Hypothesis HC : forall x t, m x = Some t -> lookup s x = tsem V t.

Lemma pats_ok_sound : forall ps ts vs, pats_ok G hs m ps ts = true -> tsems V ts = Some vs ->
  Forall2 (pmatch s) ps vs.
Proof.
  induction ps as [|p ps IH]; intros ts vs H Hts; destruct ts as [|t ts]; simpl in H; try discriminate.
  - simpl in Hts. injection Hts as <-. constructor.
  - apply andb_true_iff in H as [Hp H]. simpl in Hts.
    destruct (tsem V t) as [v|] eqn:Hv; try discriminate.
    destruct (tsems V ts) as [vs'|] eqn:Hvs; try discriminate. injection Hts as <-.
    constructor; [| eapply IH; eauto].
    destruct p as [x | | c]; simpl.
    + destruct (m x) as [tx|] eqn:Hm; try discriminate.
      destruct (eq_entailed_sound G hs tx t V HV Hh Hp) as [w [Hx Ht]].
      rewrite (HC x tx Hm), Hx. congruence.
    + exact I.
    + destruct (eq_entailed_sound G hs (TC c) t V HV Hh Hp) as [w [Hx Ht]].
      simpl in Hx. congruence.
Qed.

Lemma covered_sound : forall ps qs vs, covered G hs m ps qs = true -> Forall2 (pmatch s) ps vs ->
  Forall2 (fun o v => match o with Some t => tsem V t = Some v | None => True end) qs vs.
Proof.
  induction ps as [|p ps IH]; intros qs vs H Hm; destruct qs as [|q qs]; simpl in H; try discriminate;
    inversion Hm; subst.
  - constructor.
  - apply andb_true_iff in H as [Hq H]. constructor; [| eapply IH; eauto].
    destruct q as [tq|]; [| exact I].
    destruct p as [x | | c]; simpl in *; try discriminate.
    + destruct (m x) as [tx|] eqn:Hmx; try discriminate.
      destruct (eq_entailed_sound G hs tx tq V HV Hh Hq) as [w [Hx Ht]].
      rewrite (HC x tx Hmx), Hx in H2. congruence.
    + destruct (eq_entailed_sound G hs (TC c) tq V HV Hh Hq) as [w [Hx Ht]].
      simpl in Hx. congruence.
Qed.

Lemma body_ok_sound : forall d kn ab ls uses,
  Forall (sfact_in V d) kn -> Forall (fun p => ~ exists f, In f d /\ spat_holds V p f) ab ->
  body_ok G hs kn ab m ls uses = true -> Forall (holds (in_db d) s) ls.
Proof.
  intros d kn ab ls. induction ls as [|l ls IH]; intros uses Hkn Hab H; [constructor |].
  destruct l as [x ps | x ps | x e | e | x e]; simpl in H.
  - destruct uses as [|u us]; try discriminate.
    destruct (nth_error kn u) as [[x' ts]|] eqn:Hu; try discriminate.
    apply andb_true_iff in H as [H Hr]. apply andb_true_iff in H as [Hx Hp].
    apply String.eqb_eq in Hx. subst x'.
    destruct (proj1 (Forall_forall _ _) Hkn _ (nth_error_In _ _ Hu)) as [vs [Hvs Hin]].
    constructor; [| eapply IH; eauto].
    exists vs. split; [exact Hin | eapply pats_ok_sound; eauto].
  - apply andb_true_iff in H as [Ha Hr]. constructor; [| eapply IH; eauto].
    intros [vs [Hin Hm]]. apply existsb_exists in Ha as [[x' qs] [Hab' Hc]].
    apply andb_true_iff in Hc as [Hx Hc]. simpl in Hx, Hc. apply String.eqb_eq in Hx. subst x'.
    rewrite Forall_forall in Hab. apply (Hab _ Hab').
    exists (x, vs). split; [exact Hin |]. split; [reflexivity | eapply covered_sound; eauto].
  - destruct (m x) as [tx|] eqn:Hmx; try discriminate.
    destruct (trc m e) as [te|] eqn:Hte; try discriminate.
    apply andb_true_iff in H as [He Hr]. constructor; [| eapply IH; eauto].
    destruct (eq_entailed_sound G hs tx te V HV Hh He) as [w [Hx Ht]].
    exists w. split; [eapply trc_complete; eauto | rewrite (HC x tx Hmx); exact Hx].
  - destruct (trc m e) as [te|] eqn:Hte; try discriminate.
    apply andb_true_iff in H as [He Hr]. constructor; [| eapply IH; eauto].
    simpl. eapply trc_complete; eauto. exact (entails_sound G hs te V HV Hh He).
  - discriminate.
Qed.

End Body.

(** *** Introducing a fact: fresh atoms *)

Definition vext (V : valuation) (n : nat) (vs : list value) : valuation :=
  fun a => match a with AF j i => if Nat.eqb j n then nth i vs VUnit else V a | _ => V a end.

Lemma vext_agree : forall V n vs, agree_below n V (vext V n vs).
Proof.
  intros V n vs a Ha. destruct a as [x|j i|i|x|k]; try contradiction; simpl.
  destruct (Nat.eqb j n) eqn:E; [apply Nat.eqb_eq in E; lia | reflexivity].
Qed.

Lemma tm_bnd_mono : forall n n' t, n <= n' -> tm_bnd n t = true -> tm_bnd n' t = true.
Proof.
  unfold tm_bnd. intros n n' t Hn H. rewrite forallb_forall in *. intros a Ha.
  specialize (H a Ha). destruct a; try discriminate. apply Nat.ltb_lt in H. apply Nat.ltb_lt. lia.
Qed.

Lemma tms_bnd_mono : forall n n' ts, n <= n' -> forallb (tm_bnd n) ts = true -> forallb (tm_bnd n') ts = true.
Proof.
  intros n n' ts Hn H. rewrite forallb_forall in *. intros t Ht. eapply tm_bnd_mono; eauto.
Qed.

Lemma opts_bnd_mono : forall n n' os, n <= n' -> forallb (opt_bnd n) os = true -> forallb (opt_bnd n') os = true.
Proof.
  intros n n' os Hn H. rewrite forallb_forall in *. intros o Ho. specialize (H o Ho).
  destruct o as [t|]; simpl in *; [eapply tm_bnd_mono; eauto | reflexivity].
Qed.

Lemma hf_bnd_mono : forall n n' h, n <= n' -> hf_bnd n h = true -> hf_bnd n' h = true.
Proof.
  intros n n' h Hn. induction h as [| | l | a IHa b IHb | a IHa b IHb]; simpl; intros H; auto;
    [eapply tm_bnd_mono; eauto | apply andb_true_iff in H as [Ha Hb]; rewrite IHa, IHb; auto
    | apply andb_true_iff in H as [Ha Hb]; rewrite IHa, IHb; auto].
Qed.

Lemma bounded_mono : forall n n' kn kn' ab hs goals, n <= n' ->
  bounded n kn kn' ab hs goals -> bounded n' kn kn' ab hs goals.
Proof.
  intros n n' kn kn' ab hs goals Hn [H1 [H2 [H3 [H4 H5]]]].
  repeat split; eapply Forall_impl; try eassumption; intros x Hx; simpl in *;
    first [eapply tms_bnd_mono | eapply opts_bnd_mono | eapply hf_bnd_mono]; eauto.
Qed.

Lemma tsems_cols : forall W n vs off,
  (forall i, i < length vs -> W (AF n (off + i)) = nth i vs VUnit) ->
  tsems W (map (fun i => TA (AF n i)) (seq off (length vs))) = Some vs.
Proof.
  intros W n vs. induction vs as [|v vs IH]; intros off H; [reflexivity |].
  simpl. assert (H0 : W (AF n off) = v) by (rewrite <- (Nat.add_0_r off); exact (H 0 ltac:(simpl; lia))).
  rewrite H0. rewrite (IH (S off)); [reflexivity |].
  intros i Hi. replace (S off + i) with (off + S i) by lia. exact (H (S i) ltac:(simpl; lia)).
Qed.

Lemma tsems_fresh : forall V n vs, tsems (vext V n vs) (fresh_cols n (length vs)) = Some vs.
Proof.
  intros V n vs. unfold fresh_cols. apply tsems_cols. intros i Hi. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma check_values_nth : forall vs ts i t, check_values vs ts = true -> nth_error ts i = Some t ->
  check_value (nth i vs VUnit) t = true.
Proof.
  induction vs as [|v vs IH]; intros ts i t H Hi; destruct ts as [|u ts]; simpl in H; try discriminate.
  - destruct i; discriminate.
  - apply andb_true_iff in H as [Hv H]. destruct i as [|i]; simpl in *; [injection Hi as <-; exact Hv | eauto].
Qed.

Lemma check_values_length : forall vs ts, check_values vs ts = true -> length vs = length ts.
Proof.
  induction vs as [|v vs IH]; intros ts H; destruct ts as [|u ts]; simpl in H; try discriminate; auto.
  apply andb_true_iff in H as [_ H]. simpl. f_equal. auto.
Qed.

Lemma gamma_ext : forall D ats V r cts vs,
  vtyped (gamma D ats) V -> cols D r = Some cts -> check_values vs cts = true ->
  vtyped (gamma D (ats ++ [r])) (vext V (length ats) vs).
Proof.
  intros D ats V r cts vs HV Hc Hv a t Ha. destruct a as [x|j i|i|x|k]; try discriminate. simpl in Ha |- *.
  destruct (Nat.eqb j (length ats)) eqn:E.
  - apply Nat.eqb_eq in E. subst j. rewrite nth_error_app2, Nat.sub_diag in Ha by lia. simpl in Ha.
    rewrite Hc in Ha. eapply check_values_nth; eauto.
  - destruct (Nat.lt_ge_cases j (length ats)) as [Hlt | Hge].
    + rewrite nth_error_app1 in Ha by exact Hlt. apply (HV (AF j i) t). exact Ha.
    + apply Nat.eqb_neq in E. rewrite nth_error_app2 in Ha by lia.
      destruct (j - length ats) as [|k] eqn:Ek; [lia |]. destruct k; discriminate.
Qed.

(** Whether some fact of [d] matches a pattern is decided by looking. *)
Fixpoint pmatchb (V : valuation) (ps : list (option tm)) (vs : list value) : bool :=
  match ps, vs with
  | [], [] => true
  | o :: ps', v :: vs' =>
      match o with
      | Some t => match tsem V t with Some w => value_eqb w v | None => false end
      | None => true
      end && pmatchb V ps' vs'
  | _, _ => false
  end.

Lemma pmatchb_iff : forall V ps vs, pmatchb V ps vs = true <->
  Forall2 (fun o v => match o with Some t => tsem V t = Some v | None => True end) ps vs.
Proof.
  intros V ps. induction ps as [|o ps IH]; intros vs; destruct vs as [|v vs]; simpl; split; intros H;
    try discriminate; try (inversion H; fail).
  - constructor.
  - reflexivity.
  - apply andb_true_iff in H as [Ho H]. constructor; [| apply IH; exact H].
    destruct o as [t|]; [| exact I]. destruct (tsem V t) as [w|]; try discriminate.
    apply value_eqb_eq in Ho. subst. reflexivity.
  - inversion H; subst. apply andb_true_iff. split; [| apply IH; assumption].
    destruct o as [t|]; [| reflexivity]. rewrite H3. apply value_eqb_refl.
Qed.

Lemma spat_dec : forall V p d, (exists f, In f d /\ spat_holds V p f) \/ ~ (exists f, In f d /\ spat_holds V p f).
Proof.
  intros V [r ps] d.
  destruct (existsb (fun f => String.eqb r (fst f) && pmatchb V ps (snd f)) d) eqn:E.
  - left. apply existsb_exists in E as [f [Hf Hm]]. apply andb_true_iff in Hm as [Hr Hm].
    exists f. split; [exact Hf |]. split; [apply String.eqb_eq; exact Hr | apply pmatchb_iff; exact Hm].
  - right. intros [f [Hf [Hr Hm]]]. simpl in Hr.
    assert (existsb (fun f => String.eqb r (fst f) && pmatchb V ps (snd f)) d = true).
    { apply existsb_exists. exists f. split; [exact Hf |]. apply andb_true_iff. split.
      - apply String.eqb_eq. exact Hr.
      - apply pmatchb_iff. exact Hm. }
    congruence.
Qed.

Lemma pat_hyps_hold : forall n V W ps vs, agree_below n V W ->
  forallb (opt_bnd n) ps = true ->
  Forall2 (fun o v => match o with Some t => tsem V t = Some v | None => True end) ps vs ->
  (forall i, W (AF n i) = nth i vs VUnit) ->
  Forall (hf_holds W) (pat_hyps n ps).
Proof.
  intros n V W ps vs HA Hb Hm HW. unfold pat_hyps.
  assert (H : forall ps vs off, forallb (opt_bnd n) ps = true ->
            Forall2 (fun o v => match o with Some t => tsem V t = Some v | None => True end) ps vs ->
            (forall i, W (AF n (off + i)) = nth i vs VUnit) ->
            Forall (hf_holds W) (flat_map (fun ip => match snd ip with Some t => [HL (LTrue (TBin OEq (TA (AF n (fst ip))) t))] | None => [] end)
                       (combine (seq off (length ps)) ps))).
  { clear ps vs Hb Hm HW. induction ps as [|o ps IH]; intros vs off Hb Hm HW; [constructor |].
    inversion Hm as [|o' v ps' vs' Ho Hrest]; subst. simpl in Hb. apply andb_true_iff in Hb as [Hbo Hb].
    simpl. apply Forall_app. split.
    - destruct o as [t|]; [| constructor]. constructor; [| constructor]. simpl.
      assert (H0 : W (AF n off) = v) by (rewrite <- (Nat.add_0_r off); exact (HW 0)).
      rewrite H0. simpl in Hbo. rewrite <- (tsem_agree n V W t HA Hbo), Ho.
      simpl. rewrite value_eqb_refl. reflexivity.
    - apply (IH vs' (S off) Hb Hrest). intros i. replace (S off + i) with (off + S i) by lia. rewrite HW. reflexivity. }
  apply (H ps vs 0 Hb Hm). exact HW.
Qed.

Lemma lookup_combine_tsems : forall V xs ts vs x t v, tsems V ts = Some vs ->
  lookup (combine xs vs) x = Some v -> lookup (combine xs ts) x = Some t -> tsem V t = Some v.
Proof.
  intros V xs. induction xs as [|y xs IH]; intros ts vs x t v Hts Hv Ht; [discriminate |].
  destruct ts as [|u ts]; [discriminate |]. simpl in Hts.
  destruct (tsem V u) as [w|] eqn:Hu; try discriminate.
  destruct (tsems V ts) as [ws|] eqn:Hws; try discriminate. injection Hts as <-.
  simpl in Hv, Ht. destruct (String.eqb x y).
  - injection Hv as <-. injection Ht as <-. exact Hu.
  - eapply IH; eauto.
Qed.

(** *** Moving to a valuation that agrees below the bound *)

Lemma sfacts_agree : forall n V W d (kn : list sfact), agree_below n V W ->
  Forall (fun f => forallb (tm_bnd n) (snd f) = true) kn ->
  Forall (sfact_in V d) kn -> Forall (sfact_in W d) kn.
Proof.
  intros n V W d kn HA Hb H. induction H as [|f kn Hf H IH]; [constructor |].
  inversion Hb; subst. constructor; [| auto].
  destruct Hf as [vs [Hvs Hin]]. exists vs. split; [| exact Hin].
  rewrite <- (tsems_agree n V W (snd f) HA); assumption.
Qed.

Lemma absent_agree : forall n V W d (ab : list spat), agree_below n V W ->
  Forall (fun p => forallb (opt_bnd n) (snd p) = true) ab ->
  Forall (fun p => ~ exists f, In f d /\ spat_holds V p f) ab ->
  Forall (fun p => ~ exists f, In f d /\ spat_holds W p f) ab.
Proof.
  intros n V W d ab HA Hb H. induction H as [|p ab Hp H IH]; [constructor |].
  inversion Hb; subst. constructor; [| auto].
  intros [f [Hf Hs]]. apply Hp. exists f. split; [exact Hf |].
  apply (spat_agree n V W p f HA); assumption.
Qed.

Lemma hfs_agree : forall n V W hs, agree_below n V W ->
  Forall (fun h => hf_bnd n h = true) hs -> Forall (hf_holds V) hs -> Forall (hf_holds W) hs.
Proof.
  intros n V W hs HA Hb H. induction H as [|h hs Hh H IH]; [constructor |].
  inversion Hb; subst. constructor; [| auto]. apply (hf_agree n V W h HA); assumption.
Qed.

Lemma goals_agree : forall n V W d st' goals, agree_below n V W ->
  Forall (fun g => forallb (opt_bnd n) (snd (fst g)) = true) goals ->
  Exists (goal_met W d st') goals -> Exists (goal_met V d st') goals.
Proof.
  intros n V W d st' goals HA Hb H. induction H as [g goals Hg | g goals H IH].
  - inversion Hb; subst. apply Exists_cons_hd. unfold goal_met in *.
    destruct (snd g); destruct Hg as [f [Hf Hs]]; exists f; split; auto;
      apply (spat_agree n V W (fst g) f HA); assumption.
  - inversion Hb; subst. apply Exists_cons_tl. auto.
Qed.

Lemma hf_bnd_lits : forall n t, tm_bnd n t = true -> hf_bnd n (HL (LTrue t)) = true /\ hf_bnd n (HL (LFalse t)) = true.
Proof. intros n t H. simpl. auto. Qed.

Lemma pat_hyps_bnd : forall n ps, forallb (opt_bnd n) ps = true -> Forall (fun h => hf_bnd (S n) h = true) (pat_hyps n ps).
Proof.
  intros n ps H. unfold pat_hyps. apply Forall_forall. intros h Hh.
  apply in_flat_map in Hh as [[i o] [Hin Hh]]. simpl in Hh. destruct o as [t|]; [| contradiction].
  destruct Hh as [<- | []]. simpl. unfold tm_bnd. simpl.
  apply andb_true_iff. split; [apply Nat.ltb_lt; lia |].
  apply in_combine_r in Hin. rewrite forallb_forall in H. specialize (H _ Hin). simpl in H.
  pose proof (tm_bnd_mono n (S n) t ltac:(lia) H) as H'. unfold tm_bnd in H'. exact H'.
Qed.

Lemma fresh_bnd : forall n k, forallb (tm_bnd (S n)) (fresh_cols n k) = true.
Proof.
  intros n k. unfold fresh_cols. apply forallb_forall. intros t Ht. apply in_map_iff in Ht as [i [<- _]].
  unfold tm_bnd. simpl. rewrite andb_true_r. apply Nat.ltb_lt. lia.
Qed.

Lemma typed_tsem : forall G V t, vtyped G V -> typed G t = true -> exists v, tsem V t = Some v.
Proof.
  intros G V t HV H. unfold typed in H. destruct (tdef G t) as [ty|] eqn:Ht; try discriminate.
  destruct (tdef_sound G V t ty HV Ht) as [v [Hv _]]. eauto.
Qed.

Lemma typed_tsems : forall G V ts, vtyped G V -> Forall (fun t => typed G t = true) ts -> exists vs, tsems V ts = Some vs.
Proof.
  intros G V ts HV H. induction H as [|t ts Ht H IH]; [exists []; reflexivity |].
  destruct (typed_tsem G V t HV Ht) as [v Hv]. destruct IH as [vs Hvs]. exists (v :: vs). simpl. rewrite Hv, Hvs. reflexivity.
Qed.

Lemma pats_cover_sound : forall m E V ps qs vs, agrees m E V -> pats_cover m ps qs = true ->
  Forall2 (pmatch E) ps vs ->
  Forall2 (fun o v => match o with Some t => tsem V t = Some v | None => True end) qs vs.
Proof.
  intros m E V ps. induction ps as [|p ps IH]; intros qs vs HA H Hm; destruct qs as [|q qs]; simpl in H; try discriminate;
    inversion Hm; subst; [constructor |].
  apply andb_true_iff in H as [Hq H]. constructor; [| eapply IH; eauto].
  destruct q as [tq|]; [| exact I]. destruct p as [x | | c]; try discriminate; simpl in H2.
  - destruct (m x) as [t|] eqn:Hmx; try discriminate. apply tm_eqb_eq in Hq. subst tq. eapply HA; eauto.
  - apply tm_eqb_eq in Hq. subst tq. simpl. congruence.
Qed.

Lemma pf_hyp_ab_sound : forall f m d ab E V, agrees m E V ->
  Forall (fun p => ~ exists g, In g d /\ spat_holds V p g) ab ->
  pf_holds (in_db d) E f -> hf_holds V (pf_hyp_ab m ab f).
Proof.
  induction f as [e | r ps | a IHa b IHb | a IHa b IHb]; intros m d ab E V HA Hab H; simpl in *.
  - eapply guard_hf_sound; eauto.
  - destruct (atom_covered m ab r ps) eqn:Hc; [| exact I]. exfalso.
    destruct H as [vs [Hin Hm]]. unfold atom_covered in Hc. apply existsb_exists in Hc as [[r' qs] [Ha Hcov]].
    apply andb_true_iff in Hcov as [Hr Hcov]. simpl in Hr, Hcov. apply String.eqb_eq in Hr. subst r'.
    apply (proj1 (Forall_forall _ _) Hab _ Ha). exists (r, vs). split; [exact Hin |].
    split; [reflexivity | eapply pats_cover_sound; eauto].
  - destruct H as [Ha Hb]. split; eauto.
  - destruct H as [Ha | Hb]; [left | right]; eauto.
Qed.

(** *** The checker is sound *)


(** *** Introducing a rule's body *)

(** What the instantiation's terms stand for: the rule's values. *)
Definition minv (m : list (string * tm)) (s : env) (V : valuation) : Prop :=
  forall v t, lookup m v = Some t -> exists w, lookup s v = Some w /\ tsem V t = Some w.

Lemma minv_agrees : forall m s V, minv m s V -> agrees (fun y => lookup m y) s V.
Proof.
  intros m s V H x v t Hx Ht. destruct (H x t Ht) as [w [Hw Htw]]. congruence.
Qed.

Definition mbnd (n : nat) (m : list (string * tm)) : Prop := Forall (fun xt => tm_bnd n (snd xt) = true) m.

Lemma lookup_bnd : forall n m v t, mbnd n m -> lookup m v = Some t -> tm_bnd n t = true.
Proof.
  intros n m. induction m as [|[y u] m IH]; intros v t Hb Hl; simpl in Hl; [discriminate |].
  inversion Hb; subst. destruct (String.eqb v y); [injection Hl as <-; assumption | eauto].
Qed.

(* an opaque term's atoms are those of the terms [m] gives *)
Lemma opaque_bnd : forall bl e n (m : tmap) t, (forall x t', m x = Some t' -> tm_bnd n t' = true) ->
  opaque bl m e = Some t -> tm_bnd n t = true.
Proof.
  intros bl e n m t Hm Ho. unfold opaque in Ho. cbv zeta in Ho.
  set (ys := nodup string_dec (tx_fv [] e)) in *. clearbody ys.
  destruct (existsb (String.eqb tx_var) ys); [discriminate |].
  destruct (tx_terms bl m ys) as [ts|] eqn:Hts; [| discriminate].
  injection Ho as <-. unfold tm_bnd in *. cbn [tm_atoms].
  revert ts Hts. induction ys as [|y ys IH]; intros ts Hts; simpl in Hts.
  - injection Hts as <-. reflexivity.
  - destruct (m y) as [u|] eqn:Hu; [| discriminate].
    destruct (tx_terms bl m ys) as [ts'|] eqn:Hts'; [| discriminate].
    destruct (tm_total u || existsb (String.eqb y) bl); [| discriminate]. injection Hts as <-.
    cbn [tx_tuple tm_atoms]. rewrite forallb_app, (Hm y u Hu). simpl. apply (IH ts' eq_refl).
Qed.

Lemma trs_bnd : forall e bl n (m : tmap) t, (forall x t', m x = Some t' -> tm_bnd n t' = true) ->
  trs bl m e = Some t -> tm_bnd n t = true.
Proof.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros bl n m t Hm Ht; simpl in Ht; try (eapply opaque_bnd; [exact Hm | exact Ht]).
  - exact (Hm x t Ht).
  - injection Ht as <-. reflexivity.
  - destruct (trs bl m a) as [ta|] eqn:Ha; [| eapply opaque_bnd; [exact Hm | exact Ht]].
    injection Ht as <-. unfold tm_bnd in *. simpl. eapply IHa; eauto.
  - destruct (trs bl m a) as [ta|] eqn:Ha; destruct (trs bl m b) as [tb|] eqn:Hb;
      try (eapply opaque_bnd; [exact Hm | exact Ht]).
    injection Ht as <-. unfold tm_bnd in *. simpl.
    rewrite forallb_app. rewrite (IHa bl n m ta Hm Ha), (IHb bl n m tb Hm Hb). reflexivity.
  - destruct (trs bl m a) as [ta|] eqn:Ha; destruct (trs bl m b) as [tb|] eqn:Hb;
      try (eapply opaque_bnd; [exact Hm | exact Ht]).
    injection Ht as <-. unfold tm_bnd in *. simpl.
    rewrite forallb_app. rewrite (IHa bl n m ta Hm Ha), (IHb bl n m tb Hm Hb). reflexivity.
  - destruct (trs bl m c) as [tc|] eqn:Hc; destruct (trs bl m a) as [ta|] eqn:Ha; destruct (trs bl m b) as [tb|] eqn:Hb;
      try (eapply opaque_bnd; [exact Hm | exact Ht]).
    injection Ht as <-. unfold tm_bnd in *. simpl.
    rewrite !forallb_app. rewrite (IHc bl n m tc Hm Hc), (IHa bl n m ta Hm Ha), (IHb bl n m tb Hm Hb). reflexivity.
  - destruct (trs bl m a) as [ta|] eqn:Ha; [| eapply opaque_bnd; [exact Hm | exact Ht]].
    destruct (trs (x :: bl) (fun y => if String.eqb y x then Some ta else m y) b) as [tb|] eqn:Hb;
      [| eapply opaque_bnd; [exact Hm | exact Ht]].
    injection Ht as <-.
    eapply (IHb (x :: bl) n (fun y => if String.eqb y x then Some ta else m y)); [| exact Hb].
    intros y t' Hy. destruct (String.eqb y x); [injection Hy as <-; eapply IHa; eauto | eauto].
Qed.

Lemma tr_bnd : forall e n (m : tmap) t, (forall x t', m x = Some t' -> tm_bnd n t' = true) ->
  tr m e = Some t -> tm_bnd n t = true.
Proof. intros e n m t Hm Ht. eapply (trs_bnd e []); [exact Hm | exact Ht]. Qed.

Lemma trc_bnd : forall n m e t, mbnd n m -> trc (fun y => lookup m y) e = Some t -> tm_bnd n t = true.
Proof.
  intros n m e t Hb Ht. unfold trc in Ht. destruct (no_let e); try discriminate.
  eapply tr_bnd; [| exact Ht]. intros x t' Hx. eapply lookup_bnd; eauto.
Qed.

Lemma mbnd_mono : forall n n' m, n <= n' -> mbnd n m -> mbnd n' m.
Proof. intros n n' m Hn H. eapply Forall_impl; [| exact H]. intros x Hx. eapply tm_bnd_mono; eauto. Qed.

Lemma minv_agree : forall n V W m s, agree_below n V W -> mbnd n m -> minv m s V -> minv m s W.
Proof.
  intros n V W m s HA Hb H v t Hv. destruct (H v t Hv) as [w [Hw Ht]]. exists w. split; [exact Hw |].
  rewrite <- (tsem_agree n V W t HA (lookup_bnd n m v t Hb Hv)). exact Ht.
Qed.

Lemma bind_new_sound : forall n W s ps vs off m m' eqs,
  bind_new n off m ps = (m', eqs) ->
  Forall2 (pmatch s) ps vs ->
  (forall k, k < length vs -> W (AF n (off + k)) = nth k vs VUnit) ->
  minv m s W -> mbnd (S n) m ->
  minv m' s W /\ mbnd (S n) m' /\ Forall (hf_holds W) eqs /\ Forall (fun h => hf_bnd (S n) h = true) eqs.
Proof.
  intros n W s ps. induction ps as [|p ps IH]; intros vs off m m' eqs Hb Hm HW Hinv Hmb; simpl in Hb.
  - injection Hb as <- <-. repeat split; auto.
  - inversion Hm as [|p' v ps' vs' Hp Hrest]; subst.
    assert (Hcol : W (AF n off) = v) by (rewrite <- (Nat.add_0_r off); exact (HW 0 ltac:(simpl; lia))).
    assert (HW' : forall k, k < length vs' -> W (AF n (S off + k)) = nth k vs' VUnit).
    { intros k Hk. replace (S off + k) with (off + S k) by lia. exact (HW (S k) ltac:(simpl; lia)). }
    assert (Hcb : tm_bnd (S n) (TA (AF n off)) = true) by (unfold tm_bnd; simpl; rewrite andb_true_r; apply Nat.ltb_lt; lia).
    destruct p as [x | | c].
    + destruct (lookup m x) as [t|] eqn:Hx.
      * destruct (bind_new n (S off) m ps) as [m1 hs1] eqn:Hb1. injection Hb as <- <-.
        destruct (IH vs' (S off) m m1 hs1 Hb1 Hrest HW' Hinv Hmb) as [H1 [H2 [H3 H4]]].
        repeat split; auto.
        -- constructor; [| exact H3]. simpl. destruct (Hinv x t Hx) as [w [Hw Htw]].
           simpl in Hp. rewrite Hp in Hw. injection Hw as <-. rewrite Htw, Hcol. simpl. rewrite value_eqb_refl. reflexivity.
        -- constructor; [| exact H4]. simpl. unfold tm_bnd. simpl. rewrite forallb_app.
           pose proof (lookup_bnd (S n) m x t Hmb Hx) as Ht. unfold tm_bnd in Ht. rewrite Ht. simpl.
           rewrite andb_true_r. apply Nat.ltb_lt. lia.
      * apply (IH vs' (S off) ((x, TA (AF n off)) :: m) m' eqs Hb Hrest HW').
        -- intros y t Hy. simpl in Hy. destruct (String.eqb y x) eqn:E.
           ++ injection Hy as <-. apply String.eqb_eq in E. subst y. exists v. split; [exact Hp |]. simpl. rewrite Hcol. reflexivity.
           ++ exact (Hinv y t Hy).
        -- constructor; [exact Hcb | exact Hmb].
    + apply (IH vs' (S off) m m' eqs Hb Hrest HW' Hinv Hmb).
    + destruct (bind_new n (S off) m ps) as [m1 hs1] eqn:Hb1. injection Hb as <- <-.
      destruct (IH vs' (S off) m m1 hs1 Hb1 Hrest HW' Hinv Hmb) as [H1 [H2 [H3 H4]]].
      simpl in Hp. subst v.
      refine (conj H1 (conj H2 (conj _ _))).
      * constructor; [| exact H3]. simpl. rewrite Hcol. rewrite value_eqb_refl. reflexivity.
      * constructor; [| exact H4]. simpl. exact Hcb.
Qed.

Lemma neg_pat_sound : forall m s V ps q vs, neg_pat m ps = Some q -> minv m s V ->
  Forall2 (fun o v => match o with Some t => tsem V t = Some v | None => True end) q vs ->
  Forall2 (pmatch s) ps vs.
Proof.
  intros m s V ps. induction ps as [|p ps IH]; intros q vs Hq Hinv Hm; simpl in Hq.
  - injection Hq as <-. inversion Hm. constructor.
  - destruct (neg_pat m ps) as [q'|] eqn:Hq'; try discriminate.
    destruct p as [x | | c].
    + destruct (lookup m x) as [t|] eqn:Hx; try discriminate. injection Hq as <-.
      inversion Hm as [|o v q'' vs' Ho Hrest]; subst. constructor; [| eapply IH; eauto].
      destruct (Hinv x t Hx) as [w [Hw Htw]]. simpl. congruence.
    + injection Hq as <-. inversion Hm as [|o v q'' vs' Ho Hrest]; subst. constructor; [exact I | eapply IH; eauto].
    + injection Hq as <-. inversion Hm as [|o v q'' vs' Ho Hrest]; subst. constructor; [| eapply IH; eauto].
      simpl in Ho. injection Ho as Ho. exact Ho.
Qed.

Lemma neg_pat_bnd : forall n m ps q, mbnd n m -> neg_pat m ps = Some q -> forallb (opt_bnd n) q = true.
Proof.
  intros n m ps. induction ps as [|p ps IH]; intros q Hb Hq; simpl in Hq.
  - injection Hq as <-. reflexivity.
  - destruct (neg_pat m ps) as [q'|] eqn:Hq'; try discriminate.
    destruct p as [x | | c].
    + destruct (lookup m x) as [t|] eqn:Hx; try discriminate. injection Hq as <-. simpl.
      rewrite (lookup_bnd n m x t Hb Hx). simpl. eapply IH; eauto.
    + injection Hq as <-. simpl. eapply IH; eauto.
    + injection Hq as <-. simpl. unfold tm_bnd. simpl. eapply IH; eauto.
Qed.

(** The state of a case, compared with the state before. *)
Definition cinv (D : list reldecl) (d : db) (V : valuation) (ats : list rel) (kn : list sfact) (ab : list spat)
    (hs : list hf) (m : list (string * tm)) (s : env) : Prop :=
  vtyped (gamma D ats) V /\ Forall (sfact_in V d) kn /\
  Forall (fun p => ~ exists f, In f d /\ spat_holds V p f) ab /\ Forall (hf_holds V) hs /\
  minv m s V /\ mbnd (length ats) m /\
  Forall (fun f => forallb (tm_bnd (length ats)) (snd f) = true) kn /\
  Forall (fun p => forallb (opt_bnd (length ats)) (snd p) = true) ab /\
  Forall (fun h => hf_bnd (length ats) h = true) hs.

Lemma intro_sound : forall D d s ls ats kn ab hs m V ats1 kn1 ab1 hs1 m1,
  db_ok D d ->
  intro D ats kn ab hs m ls = Some (ats1, kn1, ab1, hs1, m1) ->
  Forall (holds (in_db d) s) ls ->
  cinv D d V ats kn ab hs m s ->
  exists V', agree_below (length ats) V V' /\ length ats <= length ats1 /\ cinv D d V' ats1 kn1 ab1 hs1 m1 s.
Proof.
  intros D d s ls. induction ls as [|l ls IH]; intros ats kn ab hs m V ats1 kn1 ab1 hs1 m1 Hdb Hi Hh Hc; simpl in Hi.
  - injection Hi as <- <- <- <- <-. exists V. split; [intros a _; reflexivity |]. split; [lia | exact Hc].
  - inversion Hh as [|l' ls' Hl Hrest]; subst.
    destruct Hc as [HV [Hkn [Hab [Hhs [Hm [Hmb [Bkn [Bab Bhs]]]]]]]].
    destruct l as [x ps | x ps | x e | e | x e].
    + (* a fact the rule read: name its columns *)
      destruct (cols D x) as [cts|] eqn:Hcx; try discriminate.
      destruct (Nat.eqb (length ps) (length cts)) eqn:Hlen; try discriminate. apply Nat.eqb_eq in Hlen.
      set (n := length ats) in *.
      destruct (bind_new n 0 m ps) as [m' eqs] eqn:Hbn.
      destruct Hl as [vs [Hin Hpm]].
      destruct (Hdb _ Hin) as [cts' [Hc' Hcv]]. simpl in Hc'. rewrite Hcx in Hc'. injection Hc' as <-. simpl in Hcv.
      pose proof (check_values_length _ _ Hcv) as Hvl.
      set (W := vext V n vs).
      assert (HA : agree_below n V W) by apply vext_agree.
      assert (HWc : forall k, k < length vs -> W (AF n (0 + k)) = nth k vs VUnit).
      { intros k _. unfold W, vext. simpl. rewrite Nat.eqb_refl. reflexivity. }
      destruct (bind_new_sound n W s ps vs 0 m m' eqs Hbn Hpm HWc (minv_agree n V W m s HA Hmb Hm)
                  (mbnd_mono n (S n) m ltac:(lia) Hmb)) as [Hm' [Hmb' [Heqs Beqs]]].
      edestruct (IH (ats ++ [x]) (kn ++ [(x, fresh_cols n (length cts))]) ab (hs ++ eqs) m' W ats1 kn1 ab1 hs1 m1 Hdb Hi Hrest)
        as [V' [HA' [Hle Hc']]].
      { unfold cinv. rewrite length_app. simpl. try change (Datatypes.length ats) with n. replace (n + 1) with (S n) by lia.
        split; [eapply gamma_ext; eauto |].
        split; [apply Forall_app; split; [eapply sfacts_agree; eauto | constructor; [| constructor]] |].
        { exists vs. split; [| exact Hin]. simpl. rewrite <- Hvl. apply tsems_fresh. }
        split; [eapply absent_agree; eauto |].
        split; [apply Forall_app; split; [eapply hfs_agree; eauto | exact Heqs] |].
        split; [exact Hm' |]. split; [exact Hmb' |].
        split; [apply Forall_app; split; [eapply Forall_impl; [| exact Bkn]; intros f Hf; eapply tms_bnd_mono; [| exact Hf]; lia
                                        | constructor; [apply fresh_bnd | constructor]] |].
        split; [eapply Forall_impl; [| exact Bab]; intros p Hp; eapply opts_bnd_mono; [| exact Hp]; lia |].
        apply Forall_app. split; [eapply Forall_impl; [| exact Bhs]; intros h Hh'; eapply hf_bnd_mono; [| exact Hh']; lia | exact Beqs]. }
      exists V'. split; [| split; [rewrite length_app in Hle; simpl in Hle; lia | exact Hc']].
      intros a Ha. rewrite (HA a Ha). apply HA'. rewrite length_app. simpl. destruct a; try contradiction. lia.
    + (* a [not]: what it says is absent, if it can be said *)
      destruct (neg_pat m ps) as [q|] eqn:Hq.
      * eapply IH; eauto. repeat split; auto.
        -- apply Forall_app. split; [exact Hab |]. constructor; [| constructor].
           intros [[x' vs] [Hin [Hx' Hmq]]]. simpl in Hx'. subst x'. apply Hl. exists vs. split; [exact Hin |].
           eapply neg_pat_sound; eauto.
        -- apply Forall_app. split; [exact Bab |]. constructor; [| constructor]. simpl. eapply neg_pat_bnd; eauto.
      * eapply IH; eauto. repeat split; auto.
    + (* a binding *)
      destruct (trc (fun y => lookup m y) e) as [t|] eqn:Ht.
      * eapply IH; eauto. repeat split; auto.
        -- destruct Hl as [v [Hev Hx]]. intros y u Hy. simpl in Hy. destruct (String.eqb y x) eqn:E.
           ++ injection Hy as <-. apply String.eqb_eq in E. subst y. exists v. split; [exact Hx |].
              unfold trc in Ht. destruct (no_let e); try discriminate. eapply tr_sound; eauto. apply minv_agrees. exact Hm.
           ++ exact (Hm y u Hy).
        -- constructor; [simpl; eapply trc_bnd; eauto | exact Hmb].
      * eapply IH; eauto. repeat split; auto.
    + (* a condition *)
      destruct (trc (fun y => lookup m y) e) as [t|] eqn:Ht.
      * eapply IH; eauto. repeat split; auto.
        -- apply Forall_app. split; [exact Hhs |]. constructor; [| constructor]. simpl.
           unfold trc in Ht. destruct (no_let e); try discriminate. eapply tr_sound; eauto. apply minv_agrees. exact Hm.
        -- apply Forall_app. split; [exact Bhs |]. constructor; [| constructor]. simpl. eapply trc_bnd; eauto.
      * eapply IH; eauto. repeat split; auto.
    + (* an element of a list: nothing is learned *)
      eapply IH; eauto. repeat split; auto.
Qed.

Lemma head_hyps_sound : forall m s V es ts vs,
  minv m s V -> eval_exprs s es = Some vs -> tsems V ts = Some vs ->
  Forall (hf_holds V) (head_hyps m es ts).
Proof.
  intros m s V es. induction es as [|e es IH]; intros ts vs Hm He Hts; [constructor |].
  destruct ts as [|t ts]; [constructor |]. simpl in He, Hts |- *.
  destruct (eval s e) as [v|] eqn:Hev; try discriminate.
  destruct (eval_exprs s es) as [vs'|] eqn:Hes; try discriminate. injection He as <-.
  destruct (tsem V t) as [w|] eqn:Htw; try discriminate.
  destruct (tsems V ts) as [ws|] eqn:Hws; try discriminate. injection Hts as Ewv Ews. subst w ws.
  destruct (trc (fun y => lookup m y) e) as [te|] eqn:Hte; [constructor |]; eauto.
  simpl. unfold trc in Hte. destruct (no_let e); try discriminate.
  rewrite (tr_sound e _ s V te v (minv_agrees m s V Hm) Hte Hev), Htw. simpl. rewrite value_eqb_refl. reflexivity.
Qed.

Fixpoint cert_size (c : cert) : nat :=
  match c with
  | LDone _ _ | LContra | LClash _ _ | LNoAlt => 1
  | LSplit _ a b | LExists _ a b | LAlt a b => S (cert_size a + cert_size b)
  | LDerive _ _ _ _ k | LProp _ k | LCases _ k => S (cert_size k)
  end.

Theorem lcheck_sound_n : forall D I nows nexts goals d st', tick_ok D I nows nexts d st' ->
  forall sz c, cert_size c <= sz -> forall ats kn kn' ab hs V,
  lcheck D I nows nexts goals c ats kn kn' ab hs = true ->
  linv D d st' goals V ats kn kn' ab hs ->
  Exists (goal_met V d st') goals.
Proof.
  intros D I nows nexts goals d st' Hok sz. induction sz as [|sz IH]; intros c Hsz.
  { destruct c; simpl in Hsz; lia. }
  destruct c as [g i | | i k | t yes no | [r ps] yes no | here ri inst uses k | i k | i bs | c rest |];
    intros ats kn kn' ab hs V Hc [HV [Hkn [Hkn' [Hab [Hh Hb]]]]]; simpl in Hc, Hsz.
  - (* LDone *)
    destruct (nth_error goals g) as [[[r ps] w]|] eqn:Hg; try discriminate.
    apply Exists_exists. exists ((r, ps), w). split; [eapply nth_error_In; eauto |].
    unfold goal_met. simpl. destruct w.
    + destruct (nth_error kn i) as [[r' ts]|] eqn:Hi; try discriminate.
      apply andb_true_iff in Hc as [Hr Hp]. apply String.eqb_eq in Hr. subst r'.
      destruct (proj1 (Forall_forall _ _) Hkn _ (nth_error_In _ _ Hi)) as [vs [Hvs Hin]].
      exists (r, vs). split; [exact Hin |]. split; [reflexivity | eapply pat_entailed_sound; eauto].
    + destruct (nth_error kn' i) as [[r' ts]|] eqn:Hi; try discriminate.
      apply andb_true_iff in Hc as [Hr Hp]. apply String.eqb_eq in Hr. subst r'.
      destruct (proj1 (Forall_forall _ _) Hkn' _ (nth_error_In _ _ Hi)) as [vs [Hvs Hin]].
      exists (r, vs). split; [exact Hin |]. split; [reflexivity | eapply pat_entailed_sound; eauto].
  - (* LContra *)
    destruct (refute refute_fuel (gamma D ats) [] hs) eqn:Hr; try discriminate.
    exfalso. eapply (refute_sound _ _ V [] hs HV Hr); [constructor | exact Hh].
  - (* LClash *)
    destruct (nth_error kn i) as [[r ts]|] eqn:Hi; try discriminate.
    destruct (nth_error ab k) as [[r' ps]|] eqn:Hk; try discriminate.
    apply andb_true_iff in Hc as [Hr Hp]. apply String.eqb_eq in Hr. subst r'.
    destruct (proj1 (Forall_forall _ _) Hkn _ (nth_error_In _ _ Hi)) as [vs [Hvs Hin]].
    exfalso. apply (proj1 (Forall_forall _ _) Hab _ (nth_error_In _ _ Hk)).
    exists (r, vs). split; [exact Hin |]. split; [reflexivity | eapply pat_entailed_sound; eauto].
  - (* LSplit *)
    destruct (tm_bnd (length ats) t) eqn:Htb; try discriminate.
    destruct (tdef (gamma D ats) t) as [[]|] eqn:Ht; try discriminate.
    apply andb_true_iff in Hc as [Hc Hno]. apply andb_true_iff in Hc as [_ Hyes].
    destruct (tdef_sound _ V t TBool HV Ht) as [v [Hv Hcv]].
    destruct Hb as [B1 [B2 [B3 [B4 B5]]]].
    destruct (canon_bool v Hcv) as [[|] ->].
    + apply (IH yes ltac:(lia) ats kn kn' ab _ V Hyes). repeat split; auto.
      * apply Forall_app. split; [exact Hh | constructor; [exact Hv | constructor]].
      * apply Forall_app. split; [exact B4 | constructor; [simpl; exact Htb | constructor]].
    + apply (IH no ltac:(lia) ats kn kn' ab _ V Hno). repeat split; auto.
      * apply Forall_app. split; [exact Hh | constructor; [exact Hv | constructor]].
      * apply Forall_app. split; [exact B4 | constructor; [simpl; exact Htb | constructor]].
  - (* LExists *)
    destruct (cols D r) as [cts|] eqn:Hcols; try discriminate.
    apply andb_true_iff in Hc as [Hc Hno]. apply andb_true_iff in Hc as [Hc Hyes].
    apply andb_true_iff in Hc as [Hlen Hpb]. apply Nat.eqb_eq in Hlen.
    destruct Hb as [B1 [B2 [B3 [B4 B5]]]].
    destruct (spat_dec V (r, ps) d) as [[f [Hf [Hr Hm]]] | Hnone].
    + (* it exists: name its columns *)
      destruct f as [r' vs]. simpl in Hr. subst r'. simpl in Hm.
      destruct (tk_typed _ _ _ _ _ _ Hok _ Hf) as [cts' [Hc' Hcv]]. simpl in Hc'. rewrite Hcols in Hc'.
      injection Hc' as <-. pose proof (check_values_length _ _ Hcv) as Hvl.
      set (n := length ats). set (W := vext V n vs).
      assert (HA : agree_below n V W) by apply vext_agree.
      apply (goals_agree n V W d st' goals HA B5).
      apply (IH yes ltac:(lia) (ats ++ [r]) _ kn' ab _ W Hyes). unfold linv.
      rewrite length_app. simpl. change (Datatypes.length ats) with n. replace (n + 1) with (S n) by lia.
      split; [eapply gamma_ext; eauto |].
      split.
      { apply Forall_app. split; [eapply sfacts_agree; eauto |].
        constructor; [| constructor]. exists vs. split; [| exact Hf].
        simpl. rewrite <- Hvl. apply tsems_fresh. }
      split; [eapply sfacts_agree; eauto |].
      split; [eapply absent_agree; eauto |].
      split.
      { apply Forall_app. split; [eapply hfs_agree; eauto |].
        eapply pat_hyps_hold; eauto. intros i. unfold W, vext. rewrite Nat.eqb_refl. reflexivity. }
      assert (Hb' : bounded (S n) kn kn' ab hs goals) by (apply (bounded_mono n); [lia | repeat split; assumption]).
      destruct Hb' as [C1 [C2 [C3 [C4 C5]]]].
      repeat split; auto.
      * apply Forall_app. split; [exact C1 | constructor; [simpl; apply fresh_bnd | constructor]].
      * apply Forall_app. split; [exact C4 | apply pat_hyps_bnd; exact Hpb].
    + (* it does not *)
      apply (IH no ltac:(lia) ats kn kn' _ hs V Hno). repeat split; auto.
      * apply Forall_app. split; [exact Hab | constructor; [exact Hnone | constructor]].
      * apply Forall_app. split; [exact B3 | constructor; [exact Hpb | constructor]].
  - (* LDerive *)
    destruct (nth_error (if here then nows else nexts) ri) as [ru|] eqn:Hru; try discriminate.
    destruct (ragg ru) eqn:Hagg; try discriminate.
    destruct (trcs (fun x => lookup inst x) (head_args ru)) as [ts|] eqn:Hts; try discriminate.
    apply andb_true_iff in Hc as [Hc Hk]. apply andb_true_iff in Hc as [Hc Hbody].
    apply andb_true_iff in Hc as [Hinst Hhead].
    destruct Hb as [B1 [B2 [B3 [B4 B5]]]].
    set (s := ienv V inst).
    assert (Hev : Forall (fun xt => exists v, tsem V (snd xt) = Some v) inst).
    { apply Forall_forall. intros xt Hxt. rewrite forallb_forall in Hinst. specialize (Hinst xt Hxt).
      apply andb_true_iff in Hinst as [_ Hty]. eapply typed_tsem; eauto. }
    pose proof (ienv_corr V inst Hev) as HC.
    assert (Hhb : Forall (holds (in_db d) s) (body ru)) by (eapply body_ok_sound; eauto).
    assert (Hty : Forall (fun t => typed (gamma D ats) t = true) ts).
    { apply Forall_forall. intros t Ht. rewrite forallb_forall in Hhead. specialize (Hhead t Ht).
      apply andb_true_iff in Hhead as [_ H]. exact H. }
    destruct (typed_tsems _ V ts HV Hty) as [vs Hvs].
    assert (Hcons : consequence (in_db d) ru (head ru, vs)).
    { unfold consequence. rewrite Hagg. exists s, vs. split; [exact Hhb |]. split; [| reflexivity].
      eapply trcs_complete; eauto. }
    assert (Htsb : forallb (tm_bnd (length ats)) ts = true).
    { apply forallb_forall. intros t Ht. rewrite forallb_forall in Hhead. specialize (Hhead t Ht).
      apply andb_true_iff in Hhead as [H _]. exact H. }
    destruct here.
    + assert (Hin : In (head ru, vs) d) by (eapply (tk_closed _ _ _ _ _ _ Hok); [eapply nth_error_In; eauto | exact Hcons]).
      apply (IH k ltac:(lia) ats _ kn' ab hs V Hk). repeat split; auto.
      * apply Forall_app. split; [exact Hkn | constructor; [exists vs; split; [exact Hvs | exact Hin] | constructor]].
      * apply Forall_app. split; [exact B1 | constructor; [exact Htsb | constructor]].
    + assert (Hin : In (head ru, vs) st') by (eapply (tk_next _ _ _ _ _ _ Hok); [eapply nth_error_In; eauto | exact Hcons]).
      apply (IH k ltac:(lia) ats kn _ ab hs V Hk). repeat split; auto.
      * apply Forall_app. split; [exact Hkn' | constructor; [exists vs; split; [exact Hvs | exact Hin] | constructor]].
      * apply Forall_app. split; [exact B2 | constructor; [exact Htsb | constructor]].
  - (* LProp *)
    destruct (nth_error kn i) as [[r ts]|] eqn:Hi; try discriminate.
    apply andb_true_iff in Hc as [Hpb Hk].
    destruct Hb as [B1 [B2 [B3 [B4 B5]]]].
    destruct (proj1 (Forall_forall _ _) Hkn _ (nth_error_In _ _ Hi)) as [vs [Hvs Hin]]. simpl in Hvs, Hin.
    pose proof (tk_props _ _ _ _ _ _ Hok _ Hin) as Hinv.
    apply (IH k ltac:(lia) ats kn kn' ab _ V Hk). repeat split; auto.
    + apply Forall_app. split; [exact Hh |]. unfold prop_hyps. apply Forall_forall. intros h Hh'.
      apply in_map_iff in Hh' as [pr [<- Hpr]]. apply props_of_In in Hpr.
      specialize (Hinv pr Hpr). unfold prop_holds in Hinv.
      eapply pf_hyp_ab_sound; [| exact Hab | exact Hinv].
      intros x v t Hxv Hxt. eapply lookup_combine_tsems; eauto.
    + apply Forall_app. split; [exact B4 |]. apply Forall_forall. intros h Hh'.
      rewrite forallb_forall in Hpb. apply Hpb. exact Hh'.
  - (* LCases: the rule that made it *)
    destruct (nth_error kn i) as [[r ts]|] eqn:Hi; try discriminate.
    apply andb_true_iff in Hc as [Hmade Halts].
    destruct (proj1 (Forall_forall _ _) Hkn _ (nth_error_In _ _ Hi)) as [vs [Hvs Hin]]. simpl in Hvs, Hin.
    destruct (tk_support _ _ _ _ _ _ Hok _ Hin) as [[dcl [Hf Hrole]] | [ru [Hru Hcq]]].
    { exfalso. unfold made_by_rules in Hmade. simpl in Hf. rewrite Hf in Hmade. destruct Hrole as [Hr | Hr]; rewrite Hr in Hmade; discriminate. }
    assert (Hrh : head ru = r) by (apply consequence_head in Hcq; simpl in Hcq; congruence).
    assert (Hrin : In ru (filter (fun ru => String.eqb (head ru) r) nows))
      by (apply filter_In; split; [exact Hru | apply String.eqb_eq; exact Hrh]).
    destruct Hb as [B1 [B2 [B3 [B4 B5]]]].
    assert (Hbts : forallb (tm_bnd (length ats)) ts = true)
      by exact (proj1 (Forall_forall _ _) B1 _ (nth_error_In _ _ Hi)).
    assert (Hsz' : cert_size bs <= sz) by lia. clear Hsz.
    revert bs Halts Hsz' Hrin. generalize (filter (fun ru => String.eqb (head ru) r) nows) as rs.
    intros rs. induction rs as [|ru' rs IHrs]; intros bs Halts Hsz Hrin0; [contradiction |].
    destruct bs as [| | | | | | | | c rest |]; try discriminate.
    simpl in Halts, Hsz. apply andb_true_iff in Halts as [Hthis Hrest].
    destruct Hrin0 as [Heqr | Hrin']; [subst ru' |].
    + destruct (ragg ru) as [e|] eqn:Hagg.
      * apply (IH c ltac:(lia) ats kn kn' ab hs V Hthis). repeat split; assumption.
      * destruct (intro D ats kn ab hs [] (body ru)) as [[[[[ats1 kn1] ab1] hs1] m1]|] eqn:Hint; try discriminate.
        apply andb_true_iff in Hthis as [Hhb Hc'].
        unfold consequence in Hcq. rewrite Hagg in Hcq. destruct Hcq as [s [vs' [Hbody [Hhead Heq]]]].
        injection Heq as Heq. subst vs'.
        destruct (intro_sound D d s (body ru) ats kn ab hs [] V ats1 kn1 ab1 hs1 m1 (tk_typed _ _ _ _ _ _ Hok) Hint Hbody)
          as [V' [HA [Hle [HV' [Hkn1 [Hab1 [Hhs1 [Hm1 [Hmb1 [Bkn1 [Bab1 Bhs1]]]]]]]]]]].
        { repeat split; auto. intros v t Hv. discriminate. constructor. }
        apply (goals_agree (length ats) V V' d st' goals HA B5).
        apply (IH c ltac:(lia) ats1 kn1 kn' ab1 _ V' Hc'). unfold linv.
        split; [exact HV' |]. split; [exact Hkn1 |]. split; [eapply sfacts_agree; eauto |].
        split; [exact Hab1 |].
        split.
        { apply Forall_app. split; [exact Hhs1 |]. eapply head_hyps_sound; [exact Hm1 | exact Hhead |].
          rewrite <- (tsems_agree (length ats) V V' ts HA Hbts). exact Hvs. }
        repeat split.
        -- exact Bkn1.
        -- eapply Forall_impl; [| exact B2]. intros f Hf'. eapply tms_bnd_mono; [| exact Hf']. lia.
        -- exact Bab1.
        -- apply Forall_app. split; [exact Bhs1 |]. apply Forall_forall. intros h Hh'.
           rewrite forallb_forall in Hhb. apply Hhb. exact Hh'.
        -- eapply Forall_impl; [| exact B5]. intros g Hg. eapply opts_bnd_mono; [| exact Hg]. lia.
    + apply (IHrs rest Hrest); [lia | exact Hrin'].
  - (* LAlt *) discriminate.
  - (* LNoAlt *) discriminate.
Qed.

Theorem lcheck_sound : forall D I nows nexts goals d st', tick_ok D I nows nexts d st' ->
  forall c ats kn kn' ab hs V,
  lcheck D I nows nexts goals c ats kn kn' ab hs = true ->
  linv D d st' goals V ats kn kn' ab hs ->
  Exists (goal_met V d st') goals.
Proof. intros D I nows nexts goals d st' Hok c. eapply (lcheck_sound_n D I nows nexts goals d st' Hok (cert_size c) c). lia. Qed.

(** ** Over a run of ticks *)

(** An [eventually] declaration, compiled: the relation [src] (a state
    relation) and its column names, the conditions on its facts, the
    deadline, the goals (their terms are over the source's columns, atoms
    [AF 0 i]), and the two certificates. The checks start from the source
    fact ([AF 0 i]) and the tick's [tick(rid)] fact ([AF 1 0]). *)
Record live := mkLive {
  lv_src : rel;
  lv_vars : list string;
  lv_conds : list expr;
  lv_deadline : expr;
  lv_trig : rel;      (** the event the deadline is checked on: [tick] (any), or e.g. [clock] *)
  lv_goals : list goal;
  lv_persist : cert;
  lv_due : cert
}.

Definition src_map (xs : list string) : tmap := fun x => lookup (combine xs (map (fun i => TA (AF 0 i)) (seq 0 (length xs)))) x.

Fixpoint trcs_all (m : tmap) (es : list expr) : option (list tm) :=
  match es with
  | [] => Some []
  | e :: es' => match trc m e, trcs_all m es' with Some t, Some ts => Some (t :: ts) | _, _ => None end
  end.

(** The facts the checks start from, and what is known of them: the source
    fact ([AF 0 i]), the tick ([tick(rid)], [AF 1 0]) and its time
    ([time(rid, ms)], [AF 2 1]; the deadline is a time). *)
Definition start_kn (lv : live) : list sfact :=
  [(lv_src lv, map (fun i => TA (AF 0 i)) (seq 0 (length (lv_vars lv)))); ("tick", [TA (AF 1 0)]);
   ("time", [TA (AF 1 0); TA (AF 2 1)])].

Definition live_ats (lv : live) : list rel := [lv_src lv; "tick"; "time"].

Definition persist_goals (lv : live) : list goal :=
  ((lv_src lv, map (fun i => Some (TA (AF 0 i))) (seq 0 (length (lv_vars lv)))), After) :: lv_goals lv.

Definition live_ok (D : list reldecl) (I : props) (p : prog) (lv : live) : bool :=
  match cols D (lv_src lv), cols D "tick", cols D "time", trcs_all (src_map (lv_vars lv)) (lv_conds lv),
        trc (src_map (lv_vars lv)) (lv_deadline lv) with
  | Some ts, Some [TInt], Some [TInt; TInt], Some cs, Some dl =>
      Nat.eqb (length ts) (length (lv_vars lv))
      && forallb (fun g => forallb (opt_bnd 1) (snd (fst g))) (lv_goals lv)
      && forallb (tm_bnd 1) cs && tm_bnd 1 dl
      && lcheck D I (concat (strata p)) (next_rules p) (persist_goals lv) (lv_persist lv)
           (live_ats lv) (start_kn lv) [] [] (map (fun c => HL (LTrue c)) cs)
      && lcheck D I (concat (strata p)) (next_rules p) (lv_goals lv) (lv_due lv)
           (live_ats lv) (start_kn lv ++ [(lv_trig lv, [TA (AF 1 0)])]) [] []
           (map (fun c => HL (LTrue c)) cs ++ [HL (LTrue (TBin OLe dl (TA (AF 2 1))))])
  | _, _, _, _, _ => false
  end.

(** A run: a tick for each event, in order. *)
Inductive run (fuel : nat) (p : prog) (S : schema) : db -> list event -> Prop :=
| run_nil : forall st, run fuel p S st []
| run_cons : forall st ev evs st' out,
    tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
    run fuel p S st' evs -> run fuel p S st (ev :: evs).

(** One of the goals is met in one of the ticks of a run. *)
Inductive met (fuel : nat) (p : prog) (S : schema) (V : valuation) (goals : list goal) : db -> list event -> Prop :=
| met_now : forall st ev evs d st' out,
    run_strata fuel (strata p) (add_facts (inputs_of (decls p) S ev) st) = Some d ->
    tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
    Exists (goal_met V d st') goals -> met fuel p S V goals st (ev :: evs)
| met_later : forall st ev evs st' out,
    tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
    met fuel p S V goals st' evs -> met fuel p S V goals st (ev :: evs).

(** The source fact's columns, as the atoms [AF 0 i]. *)
Definition src_val (vs : list value) : valuation :=
  fun a => match a with AF 0 i => nth i vs VUnit | _ => VUnit end.

(** ... and in a tick: its id as [AF 1 0] (and [AF 2 0]), its time as [AF 2 1]. *)
Definition tick_val (vs : list value) (rid tm : Z) : valuation :=
  fun a => match a with AF 0 i => nth i vs VUnit | AF 1 0 | AF 2 0 => VInt rid | AF 2 1 => VInt tm | _ => VUnit end.

Lemma tick_val_agree : forall vs rid tm, agree_below 1 (src_val vs) (tick_val vs rid tm).
Proof. intros vs rid tm a Ha. destruct a as [x|j i|i|x|k]; try contradiction. destruct j; [reflexivity | lia]. Qed.

Lemma tsems_src : forall W vs off,
  (forall i, i < length vs -> W (AF 0 (off + i)) = nth i vs VUnit) ->
  tsems W (map (fun i => TA (AF 0 i)) (seq off (length vs))) = Some vs.
Proof.
  intros W vs. induction vs as [|v vs IH]; intros off H; [reflexivity |].
  simpl. assert (H0 : W (AF 0 off) = v) by (rewrite <- (Nat.add_0_r off); exact (H 0 ltac:(simpl; lia))).
  rewrite H0. rewrite (IH (S off)); [reflexivity |].
  intros i Hi. replace (S off + i) with (off + S i) by lia. exact (H (S i) ltac:(simpl; lia)).
Qed.

Lemma src_map_agrees : forall xs vs W, length xs = length vs ->
  (forall i, W (AF 0 i) = nth i vs VUnit) -> agrees (src_map xs) (combine xs vs) W.
Proof.
  intros xs vs W Hlen HW. unfold src_map.
  assert (H : forall (xs : list string) (vs : list value) off, length xs = length vs ->
            forall x v t, lookup (combine xs vs) x = Some v ->
            lookup (combine xs (map (fun i => TA (AF 0 i)) (seq off (length xs)))) x = Some t ->
            exists i, t = TA (AF 0 (off + i)) /\ nth_error vs i = Some v).
  { clear. induction xs as [|y xs IH]; intros vs off Hl x v t Hv Ht; [discriminate |].
    destruct vs as [|w vs]; [discriminate |]. simpl in Hv, Ht. injection Hl as Hl.
    destruct (String.eqb x y).
    - injection Hv as <-. injection Ht as <-. exists 0. rewrite Nat.add_0_r. auto.
    - destruct (IH vs (S off) Hl x v t Hv Ht) as [i [-> Hi]]. exists (S i).
      rewrite Nat.add_succ_comm. auto. }
  intros x v t Hv Ht. destruct (H xs vs 0 Hlen x v t Hv Ht) as [i [-> Hi]]. simpl.
  rewrite HW. f_equal. apply nth_error_nth. exact Hi.
Qed.

Lemma persist_goal_fact : forall V vs (st' : db) r n f,
  length vs = n -> (forall i, i < n -> V (AF 0 i) = nth i vs VUnit) ->
  In f st' -> spat_holds V (r, map (fun i => Some (TA (AF 0 i))) (seq 0 n)) f -> f = (r, vs).
Proof.
  intros V vs st' r n [r' ws] Hn HV Hin [Hr Hm]. simpl in Hr, Hm. subst r'. f_equal.
  assert (H : forall (vs ws : list value) off, (forall i, i < length vs -> V (AF 0 (off + i)) = nth i vs VUnit) ->
            Forall2 (fun o v => match o with Some t => tsem V t = Some v | None => True end)
                    (map (fun i => Some (TA (AF 0 i))) (seq off (length vs))) ws -> ws = vs).
  { clear. induction vs as [|v vs IH]; intros ws off HV Hm; inversion Hm; subst; [reflexivity |].
    simpl in H1. injection H1 as <-. rewrite <- (Nat.add_0_r off). rewrite (HV 0 ltac:(simpl; lia)). simpl.
    f_equal. apply (IH l' (S off)); [| exact H3].
    intros i Hi. replace (S off + i) with (off + S i) by lia. exact (HV (S i) ltac:(simpl; lia)). }
  subst n. apply (H vs ws 0); [| exact Hm]. intros i Hi. exact (HV i Hi).
Qed.

(** What a real tick gives the checker. *)
Lemma tick_tick_ok : forall fuel p I st inp st' out d,
  wf_prog p = true -> props_ok p I = true ->
  db_ok (decls p) st -> db_ok (decls p) inp ->
  (forall f, In f st -> inv_fact I (in_db st) f) ->
  (forall f, In f inp -> inv_fact I (in_db inp) f) ->
  (forall f, In f st -> has_role (decls p) State f = true) ->
  (forall f, In f inp -> has_role (decls p) Input f = true) ->
  run_strata fuel (strata p) (add_facts inp st) = Some d ->
  tick fuel p st inp = Some (st', out) ->
  tick_ok (decls p) I (concat (strata p)) (next_rules p) d st' /\
  (forall f, In f st -> In f d) /\ (forall f, In f inp -> In f d).
Proof.
  intros fuel p I st inp st' out d Hwf Hok Hst Hinp Hist Hiinp Hrst Hrinp Hr Ht.
  pose proof (run_strata_model _ fuel _ _ _ (wf_strata_ok p Hwf) Hr) as Hm.
  pose proof Hwf as Hw. unfold wf_prog in Hw. repeat rewrite andb_true_iff in Hw.
  destruct Hw as [[[[Hc _] Hcn] _] Hso].
  destruct (tick_model_inv fuel p I st inp d Hwf Hok Hst Hinp Hist Hiinp Hr) as [Hdb Hinv].
  rewrite tick_eq in Ht. rewrite Hr in Ht. injection Ht as Hst' _.
  split; [split | split].
  - intros r f Hrin Hcq. exact (strata_closed _ _ _ Hm Hso r f Hrin Hcq).
  - intros r f Hrin Hcq. subst st'. rewrite forallb_forall in Hcn.
    apply (proj1 (apply_all_spec d (next_rules p) [])). right. apply in_flat_map. exists r. split; [exact Hrin |].
    apply (proj2 (apply_rule_iff (decls p) r d f (Hcn r Hrin))). exact Hcq.
  - exact Hinv.
  - exact Hdb.
  - (* every fact of the tick is an input, old state, or made by a rule *)
    intros f Hf.
    destruct (strata_supported _ _ _ Hm Hso (strata_frozen _ _ (wf_strata_ok p Hwf)) f Hf) as [Hb | Hx]; [left | right; exact Hx].
    unfold in_db in Hb. apply in_add_facts in Hb as [Hb | Hb];
      [pose proof (Hrinp f Hb) as Hro | pose proof (Hrst f Hb) as Hro];
      unfold has_role in Hro; destruct (find_decl (decls p) (fst f)) as [dcl|]; try discriminate;
      exists dcl; split; auto; destruct (rrole dcl); simpl in Hro; try discriminate; auto.
  - intros f Hf. apply (strata_model_sub _ _ _ Hm). apply add_facts_keep. exact Hf.
  - intros f Hf. apply (strata_model_sub _ _ _ Hm). apply add_facts_in. exact Hf.
Qed.


Lemma tick_in_inputs : forall D S ev,
  (exists dcl, find_decl D "tick" = Some dcl /\ rrole dcl = Input /\ rcols dcl = [TInt]) ->
  props_of (contract S) "tick" = [] ->
  In ("tick", [VInt (ev_rid ev)]) (inputs_of D S ev).
Proof.
  intros D S ev [dcl [Hf [Hr Hc]]] Hct. unfold inputs_of. apply filter_In. split; [left; reflexivity |].
  apply andb_true_iff. split.
  - unfold input_ok. simpl. rewrite Hf, Hr, Hc. reflexivity.
  - unfold contract_ok. simpl. rewrite Hct. reflexivity.
Qed.

Lemma time_in_inputs : forall D S ev,
  (exists dcl, find_decl D "time" = Some dcl /\ rrole dcl = Input /\ rcols dcl = [TInt; TInt]) ->
  props_of (contract S) "time" = [] ->
  In ("time", [VInt (ev_rid ev); VInt (ev_time ev)]) (inputs_of D S ev).
Proof.
  intros D S ev [dcl [Hf [Hr Hc]]] Hct. unfold inputs_of. apply filter_In. split; [right; left; reflexivity |].
  apply andb_true_iff. split.
  - unfold input_ok. simpl. rewrite Hf, Hr, Hc. reflexivity.
  - unfold contract_ok. simpl. rewrite Hct. reflexivity.
Qed.

Lemma conds_hold : forall m E V cs es, agrees m E V ->
  trcs_all m es = Some cs -> Forall (fun c => eval E c = Some (VBool true)) es ->
  Forall (hf_holds V) (map (fun c => HL (LTrue c)) cs).
Proof.
  intros m E V cs es HA. revert cs. induction es as [|e es IH]; intros cs Hcs Hes; simpl in Hcs.
  - injection Hcs as <-. constructor.
  - destruct (trc m e) as [t|] eqn:Ht; try discriminate.
    destruct (trcs_all m es) as [ts|] eqn:Hts; try discriminate. injection Hcs as <-.
    inversion Hes; subst. constructor; [| apply IH; auto].
    simpl. unfold trc in Ht. destruct (no_let e); try discriminate. eapply tr_sound; eauto.
Qed.

Lemma live_ok_parts : forall D I p lv, live_ok D I p lv = true ->
  exists cts cs dt,
    cols D (lv_src lv) = Some cts /\ cols D "tick" = Some [TInt] /\ cols D "time" = Some [TInt; TInt] /\
    trcs_all (src_map (lv_vars lv)) (lv_conds lv) = Some cs /\ trc (src_map (lv_vars lv)) (lv_deadline lv) = Some dt /\
    length cts = length (lv_vars lv) /\
    forallb (fun g => forallb (opt_bnd 1) (snd (fst g))) (lv_goals lv) = true /\
    forallb (tm_bnd 1) cs = true /\ tm_bnd 1 dt = true /\
    lcheck D I (concat (strata p)) (next_rules p) (persist_goals lv) (lv_persist lv)
      (live_ats lv) (start_kn lv) [] [] (map (fun c => HL (LTrue c)) cs) = true /\
    lcheck D I (concat (strata p)) (next_rules p) (lv_goals lv) (lv_due lv)
      (live_ats lv) (start_kn lv ++ [(lv_trig lv, [TA (AF 1 0)])]) [] []
      (map (fun c => HL (LTrue c)) cs ++ [HL (LTrue (TBin OLe dt (TA (AF 2 1))))]) = true.
Proof.
  intros D I p lv H. unfold live_ok in H.
  destruct (cols D (lv_src lv)) as [cts|]; try discriminate.
  destruct (cols D "tick") as [[|[] [|]]|]; try discriminate.
  destruct (cols D "time") as [[|[] [|[] [|]]]|]; try discriminate.
  destruct (trcs_all (src_map (lv_vars lv)) (lv_conds lv)) as [cs|]; try discriminate.
  destruct (trc (src_map (lv_vars lv)) (lv_deadline lv)) as [dt|]; try discriminate.
  repeat rewrite andb_true_iff in H. destruct H as [[[[[H1 H2] H3] H4] H5] H6].
  apply Nat.eqb_eq in H1. exists cts, cs, dt. repeat split; auto.
Qed.

Lemma inputs_roles : forall D S ev f, In f (inputs_of D S ev) -> has_role D Input f = true.
Proof.
  intros D S ev f Hf. unfold inputs_of in Hf. apply filter_In in Hf as [_ Hf].
  apply andb_true_iff in Hf as [Hf _]. unfold input_ok in Hf. unfold has_role.
  destruct (find_decl D (fst f)) as [dcl|]; try discriminate.
  apply andb_true_iff in Hf as [Hf _]. apply andb_true_iff in Hf as [Hf _]. exact Hf.
Qed.

Lemma reach_roles : forall fuel p S init st, wf_prog p = true ->
  db_okb (decls p) init = true -> forallb (has_role (decls p) State) init = true ->
  reach_ev fuel p S init st -> forall f, In f st -> has_role (decls p) State f = true.
Proof.
  intros fuel p S init st Hwf Hdb Hro Hr. induction Hr as [| st ev st' out Hr IH Ht].
  - intros f Hf. rewrite forallb_forall in Hro. auto.
  - assert (Hok : db_ok (decls p) st).
    { clear IH Ht. induction Hr as [| st0 ev0 st1 out0 Hr0 IH0 Ht0]; [apply db_okb_ok; exact Hdb |].
      destruct (tick_sound fuel p st0 _ st1 out0 Hwf IH0 (inputs_db_ok _ S ev0) Ht0) as [H _]. exact H. }
    destruct (tick_sound fuel p st _ st' out Hwf Hok (inputs_db_ok _ S ev) Ht) as [_ [_ [H _]]]. exact H.
Qed.

(** One tick from a reachable state with the source fact: the fact stays, or
    a goal is met; and a goal is met if the tick is at or past the deadline. *)
Lemma live_tick : forall fuel p S U init lv st ev vs st' out,
  let I := (platform_props_for (decls p) ++ contract S ++ U)%list in
  wf_prog p = true -> props_ok p I = true -> no_input_props (decls p) U = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  (exists dcl, find_decl (decls p) "tick" = Some dcl /\ rrole dcl = Input /\ rcols dcl = [TInt]) ->
  props_of (contract S) "tick" = [] ->
  (exists dcl, find_decl (decls p) "time" = Some dcl /\ rrole dcl = Input /\ rcols dcl = [TInt; TInt]) ->
  props_of (contract S) "time" = [] ->
  forallb (has_role (decls p) State) init = true ->
  live_ok (decls p) I p lv = true ->
  reach_ev fuel p S init st -> In (lv_src lv, vs) st ->
  Forall (fun c => eval (combine (lv_vars lv) vs) c = Some (VBool true)) (lv_conds lv) ->
  tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
  exists d, run_strata fuel (strata p) (add_facts (inputs_of (decls p) S ev) st) = Some d /\
    (Exists (goal_met (src_val vs) d st') (lv_goals lv) \/ In (lv_src lv, vs) st') /\
    (forall dl, eval (combine (lv_vars lv) vs) (lv_deadline lv) = Some (VInt dl) -> (dl <= ev_time ev)%Z ->
       In (lv_trig lv, [VInt (ev_rid ev)]) (inputs_of (decls p) S ev) ->
       Exists (goal_met (src_val vs) d st') (lv_goals lv)).
Proof.
  intros fuel p S U init lv st ev vs st' out I Hwf Hok HU Hdb Hinit Htick Hct Htime Hctm Hro Hlive Hreach Hsrc Hconds Ht.
  destruct (live_ok_parts _ _ _ _ Hlive)
    as [cts [cs [dt [Hcs [Hct' [Htm [Hcs' [Hdt [Hlen [Hgb [Hcb [Hdb' [Hpers Hduec]]]]]]]]]]]]].
  destruct (reach_ev_props fuel p S U init st Hwf Hok HU Hdb Hinit Hreach) as [Hst Hist].
  set (inp := inputs_of (decls p) S ev) in *.
  pose proof Ht as Ht0. rewrite tick_eq in Ht0.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|] eqn:Hr; try discriminate.
  destruct (tick_tick_ok fuel p I st inp st' out d Hwf Hok Hst (inputs_db_ok _ S ev) Hist
              (fun f Hf => inputs_inv _ S U ev f HU Hf) (reach_roles fuel p S init st Hwf Hdb Hro Hreach)
              (inputs_roles _ S ev) Hr Ht) as [Hok' [Hstd Hinpd]].
  exists d. split; [reflexivity |].
  (* the source's columns in the source fact's order *)
  destruct (Hst _ Hsrc) as [cts' [Hc' Hcv]]. simpl in Hc'. rewrite Hcs in Hc'. injection Hc' as <-.
  pose proof (check_values_length _ _ Hcv) as Hvl. simpl in Hvl, Hcv.
  set (V := tick_val vs (ev_rid ev) (ev_time ev)).
  assert (HVs : forall i, V (AF 0 i) = nth i vs VUnit) by reflexivity.
  assert (HA : agrees (src_map (lv_vars lv)) (combine (lv_vars lv) vs) V)
    by (apply src_map_agrees; [lia | exact HVs]).
  assert (Hgoals1 : Forall (fun g => forallb (opt_bnd 1) (snd (fst g)) = true) (lv_goals lv))
    by (apply Forall_forall; intros g Hg; rewrite forallb_forall in Hgb; apply Hgb; exact Hg).
  assert (Hstart : forall goals hs extra, Forall (hf_holds V) hs -> Forall (fun h => hf_bnd 3 h = true) hs ->
            Forall (fun g => forallb (opt_bnd 3) (snd (fst g)) = true) goals ->
            Forall (sfact_in V d) extra -> Forall (fun f => forallb (tm_bnd 3) (snd f) = true) extra ->
            linv (decls p) d st' goals V (live_ats lv) (start_kn lv ++ extra) [] [] hs).
  { intros goals hs extra Hh Hhb Hgb2 Hx Hxb. unfold linv. split; [| split; [| split; [constructor | split; [constructor | split; [exact Hh |]]]]].
    - intros a t Ha. destruct a as [x|j i|i|x|k]; try discriminate. simpl in Ha.
      destruct j as [|[|[|j]]]; simpl in Ha.
      + rewrite Hcs in Ha. simpl. eapply check_values_nth; eauto.
      + rewrite Hct' in Ha. destruct i as [|[|i]]; simpl in Ha; try discriminate. injection Ha as <-. reflexivity.
      + rewrite Htm in Ha. destruct i as [|[|[|i]]]; simpl in Ha; try discriminate; injection Ha as <-; reflexivity.
      + destruct j; discriminate.
    - apply Forall_app. split; [| exact Hx]. constructor; [| constructor; [| constructor; [| constructor]]].
      + exists vs. split; [| apply Hstd; exact Hsrc]. simpl. rewrite <- Hlen, <- Hvl.
        apply tsems_src. intros i _. reflexivity.
      + exists [VInt (ev_rid ev)]. split; [reflexivity |]. apply Hinpd. apply tick_in_inputs; assumption.
      + exists [VInt (ev_rid ev); VInt (ev_time ev)]. split; [reflexivity |]. apply Hinpd. apply time_in_inputs; assumption.
    - repeat split; auto.
      + apply Forall_app. split; [| exact Hxb]. constructor; [| constructor; [| constructor; [| constructor]]]; simpl.
        * apply forallb_forall. intros t Ht1. apply in_map_iff in Ht1 as [i [<- _]].
          unfold tm_bnd. simpl. reflexivity.
        * reflexivity.
        * reflexivity. }
  assert (Hcsh : Forall (hf_holds V) (map (fun c => HL (LTrue c)) cs)) by (eapply conds_hold; eauto).
  assert (Hcsb : Forall (fun h => hf_bnd 3 h = true) (map (fun c => HL (LTrue c)) cs)).
  { apply Forall_forall. intros h Hh. apply in_map_iff in Hh as [c [<- Hc]]. simpl.
    rewrite forallb_forall in Hcb. eapply tm_bnd_mono; [| apply Hcb; exact Hc]. lia. }
  assert (Hg2 : Forall (fun g => forallb (opt_bnd 3) (snd (fst g)) = true) (lv_goals lv)).
  { eapply Forall_impl; [| exact Hgoals1]. intros g Hg. eapply opts_bnd_mono; [| exact Hg]. lia. }
  split.
  - (* persistence *)
    assert (Hx : Exists (goal_met V d st') (persist_goals lv)).
    { eapply (lcheck_sound _ _ _ _ _ _ _ Hok' _ _ _ _ _ _ V Hpers). rewrite <- (app_nil_r (start_kn lv)).
      apply Hstart; [exact Hcsh | exact Hcsb | | constructor | constructor].
      constructor; [| exact Hg2]. simpl. apply forallb_forall. intros o Ho. apply in_map_iff in Ho as [i [<- _]].
      simpl. unfold tm_bnd. simpl. reflexivity. }
    inversion Hx as [g gs Hg Heq | g gs Hrest Heq]; subst.
    + right. unfold goal_met in Hg. simpl in Hg. destruct Hg as [f [Hf Hm]].
      rewrite (persist_goal_fact V vs st' (lv_src lv) (length (lv_vars lv)) f ltac:(lia) (fun i _ => HVs i) Hf Hm) in Hf.
      exact Hf.
    + left. eapply (goals_agree 1 (src_val vs) V); [apply tick_val_agree | exact Hgoals1 | exact Hrest].
  - (* the deadline *)
    intros dl Hdl Hdue Htrig.
    eapply (goals_agree 1 (src_val vs) V); [apply tick_val_agree | exact Hgoals1 |].
    eapply (lcheck_sound _ _ _ _ _ _ _ Hok' _ _ _ _ _ _ V Hduec). apply Hstart; [| | exact Hg2 | |].
    + apply Forall_app. split; [exact Hcsh |]. constructor; [| constructor]. simpl.
      unfold trc in Hdt. destruct (no_let (lv_deadline lv)); try discriminate.
      rewrite (tr_sound _ _ _ V dt (VInt dl) HA Hdt Hdl). simpl. f_equal. f_equal. apply Z.leb_le. exact Hdue.
    + apply Forall_app. split; [exact Hcsb |]. constructor; [| constructor]. simpl. unfold tm_bnd. simpl.
      rewrite forallb_app. apply andb_true_iff. split; [| reflexivity].
      eapply tm_bnd_mono; [| exact Hdb']. lia.
    + constructor; [| constructor]. exists [VInt (ev_rid ev)]. split; [reflexivity | apply Hinpd; exact Htrig].
    + constructor; [| constructor]. simpl. unfold tm_bnd. reflexivity.
Qed.

(** The theorem: from a reachable state with a source fact meeting the
    conditions, take any run of successful ticks ([run]) in which the [k]-th
    event is at or past the deadline ([dl <= ev_time ev], its time: [time(rid, ms)]) and carries the
    trigger fact [lv_trig(rid)]. Then a goal is met in one of the first
    [k + 1] ticks: at the [k]-th at the latest, or earlier (while the source
    fact persists, every tick either keeps it or meets a goal).

    Assumed, not proved: that such an event exists in the run, and that the
    ticks up to it succeed. The arrival of a trigger tick after the deadline
    is the platform's job: with its clock event every second, the first is
    within about a second of the deadline. A goal on [tick], [time] or the
    trigger relation itself is met trivially by that tick (see the header). *)
Theorem eventually_met : forall fuel p S U init lv k st evs ev vs dl,
  let I := (platform_props_for (decls p) ++ contract S ++ U)%list in
  wf_prog p = true -> props_ok p I = true -> no_input_props (decls p) U = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  (exists dcl, find_decl (decls p) "tick" = Some dcl /\ rrole dcl = Input /\ rcols dcl = [TInt]) ->
  props_of (contract S) "tick" = [] ->
  (exists dcl, find_decl (decls p) "time" = Some dcl /\ rrole dcl = Input /\ rcols dcl = [TInt; TInt]) ->
  props_of (contract S) "time" = [] ->
  forallb (has_role (decls p) State) init = true ->
  live_ok (decls p) I p lv = true ->
  reach_ev fuel p S init st -> run fuel p S st evs ->
  In (lv_src lv, vs) st ->
  Forall (fun c => eval (combine (lv_vars lv) vs) c = Some (VBool true)) (lv_conds lv) ->
  eval (combine (lv_vars lv) vs) (lv_deadline lv) = Some (VInt dl) ->
  nth_error evs k = Some ev -> (dl <= ev_time ev)%Z ->
  In (lv_trig lv, [VInt (ev_rid ev)]) (inputs_of (decls p) S ev) ->
  met fuel p S (src_val vs) (lv_goals lv) st (firstn (k + 1) evs).
Proof.
  intros fuel p S U init lv k. induction k as [|k IH];
    intros st evs ev vs dl I Hwf Hok HU Hdb Hinit Htick Hct Htime Hctm Hro Hlive Hreach Hrun Hsrc Hconds Hdl Hev Hdue Htrig;
    (destruct evs as [|ev0 evs]; [discriminate |]);
    inversion Hrun as [|st0 ev1 evs1 st1 out Ht Hrun']; subst;
    destruct (live_tick fuel p S U init lv st ev0 vs st1 out Hwf Hok HU Hdb Hinit Htick Hct Htime Hctm Hro Hlive Hreach Hsrc Hconds Ht)
      as [d [Hr [Hpers Hdue']]].
  - simpl in Hev. injection Hev as <-. simpl. eapply met_now; eauto.
  - simpl. destruct Hpers as [Hgoal | Hstay].
    + eapply met_now; eauto.
    + eapply met_later; [exact Ht |].
      eapply (IH st1 evs ev vs dl); eauto. eapply rev_step; eauto.
Qed.
