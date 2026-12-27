(** * CostRoute: mutually exclusive route specialization and post-reordered cost bounds

    [CostAnalysis.an_W] sums the worst-case cost of every stratum and every
    next-rule as if all HTTP routes fired simultaneously in one tick. Because
    a single HTTP tick carries at most one [request] fact and at most one
    [segment(rid, 0, s)] fact (enforced by [CostCheck.inputs_okb]), we can
    partition every tick into a finite, exhaustive list of mutually exclusive
    route cases ([RCNone], [RCPath], [RCSeg0], [RCOther]) and specialize the
    program to each case by dropping rules that are provably unsatisfiable in
    that case ([prune_prog]).

    Combined with static join-body reordering ([GirOrder.ord_prog]), this gives
    two axiom-free theorems:
    - [routed_tick_eq]: dispatching each tick to its matching specialized
      program computes the exact same [Rules.tick] as the original program, for
      every state and every input satisfying the platform's request/segment
      keys.
    - [routed_sandbox_tick]: the worst-case reference cost of any tick is
      bounded by [routed_W] = the MAXIMUM across route cases rather than the
      SUM, with every rule evaluated in post-reordered ([ord_prog]) literal
      order. *)

From Stdlib Require Import String List Bool Arith Lia NArith ZArith Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Incr IncrProof Plan IncrState Carried
  Bound TickLimit CostBase CostIncr CostAnalysis CostCheck NextOrder GirOrder.
Import ListNotations.

(** ** Route cases *)

Inductive rcase : Type :=
| RCNone                                          (* no [request] fact in this tick *)
| RCPath (m path : string)                        (* [request(rid, m, path)] *)
| RCSeg0 (m : string) (seg0 : option string)      (* [request(rid, m, _)] and optional [segment(rid, 0, s)] *)
| RCOther (cases : list rcase).                   (* [request] present, none of [cases] matched *)

Definition opt_str_eqb (a b : option string) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => String.eqb x y
  | _, _ => false
  end.

Lemma opt_str_eqb_eq : forall a b, opt_str_eqb a b = true <-> a = b.
Proof.
  intros [x|] [y|]; cbn; try (split; discriminate).
  - rewrite String.eqb_eq. split; [congruence | intro H; injection H; auto].
  - split; reflexivity.
Qed.

(** Extract the canonical [(rid, method, path)] of a tick's [request] fact. *)
Fixpoint find_request (inputs : db) : option (value * string * string) :=
  match inputs with
  | [] => None
  | (r, [rid; VStr m; VStr p]) :: rest =>
      if String.eqb r "request"%string then Some (rid, m, p) else find_request rest
  | _ :: rest => find_request rest
  end.

(** Extract the [seg0] string of [segment(rid, 0, seg0)] for [rid]. *)
Fixpoint find_seg0 (rid : value) (inputs : db) : option string :=
  match inputs with
  | [] => None
  | (r, [rid'; VInt z; VStr s]) :: rest =>
      if String.eqb r "segment"%string && value_eqb rid' rid && Z.eqb z 0%Z
      then Some s else find_seg0 rid rest
  | _ :: rest => find_seg0 rid rest
  end.

Definition input_route_tag (inputs : db) : option (string * string * option string) :=
  match find_request inputs with
  | None => None
  | Some (rid, m, p) => Some (m, p, find_seg0 rid inputs)
  end.

Fixpoint matches_case (c : rcase) (inputs : db) : bool :=
  match c with
  | RCNone => match input_route_tag inputs with None => true | Some _ => false end
  | RCPath m p =>
      match input_route_tag inputs with
      | Some (m', p', _) => String.eqb m m' && String.eqb p p'
      | None => false
      end
  | RCSeg0 m s =>
      match input_route_tag inputs with
      | Some (m', _, s') => String.eqb m m' && opt_str_eqb s s'
      | None => false
      end
  | RCOther cs =>
      match input_route_tag inputs with
      | Some _ => forallb (fun c' => negb (matches_case c' inputs)) cs
      | None => false
      end
  end.

Definition full_cases (cs : list rcase) : list rcase := RCNone :: cs ++ [RCOther cs].

Fixpoint pick_case (cs : list rcase) (inputs : db) : rcase :=
  match cs with
  | [] => RCOther []
  | [c] => c
  | c :: rest => if matches_case c inputs then c else pick_case rest inputs
  end.

Lemma pick_case_in : forall cs inputs, cs <> [] -> In (pick_case cs inputs) cs.
Proof.
  induction cs as [|c [|c2 rest] IH]; intros inputs Hne; [contradiction | left; reflexivity |].
  cbn [pick_case]. destruct (matches_case c inputs); [left; reflexivity |].
  right. apply IH. discriminate.
Qed.

Lemma pick_case_matches : forall cs inputs,
  Exists (fun c => matches_case c inputs = true) cs ->
  matches_case (pick_case cs inputs) inputs = true.
Proof.
  induction cs as [|c [|c2 rest] IH]; intros inputs He.
  - inversion He.
  - inversion He; [exact H0 | inversion H0].
  - cbn [pick_case]. destruct (matches_case c inputs) eqn:Em; [exact Em |].
    apply IH. inversion He; [congruence | exact H0].
Qed.

Lemma exists_in_cases : forall cs inputs,
  Exists (fun c => matches_case c inputs = true) (full_cases cs).
Proof.
  intros cs inputs. unfold full_cases.
  destruct (input_route_tag inputs) as [[[m p] s]|] eqn:Et.
  - apply Exists_cons_tl.
    destruct (existsb (fun c => matches_case c inputs) cs) eqn:Ex.
    + apply existsb_exists in Ex as [c [Hc Hm]].
      apply Exists_exists. exists c. split; [apply in_or_app; left; exact Hc | exact Hm].
    + apply Exists_exists. exists (RCOther cs).
      split; [apply in_or_app; right; left; reflexivity |].
      cbn [matches_case]. rewrite Et. apply forallb_forall. intros c Hc.
      destruct (matches_case c inputs) eqn:Em; [| reflexivity].
      exfalso. assert (H : existsb (fun c' => matches_case c' inputs) cs = true)
        by (apply existsb_exists; exists c; auto).
      congruence.
  - apply Exists_cons_hd. cbn [matches_case]. rewrite Et. reflexivity.
Qed.

Theorem pick_full_case_matches : forall cs inputs,
  matches_case (pick_case (full_cases cs) inputs) inputs = true.
Proof. intros cs inputs. apply pick_case_matches, exists_in_cases. Qed.

Theorem pick_full_case_in : forall cs inputs,
  In (pick_case (full_cases cs) inputs) (full_cases cs).
Proof. intros cs inputs. apply pick_case_in. unfold full_cases. discriminate. Qed.

(** ** Syntactic extraction of route cases from a program *)

Fixpoint binds_var (x : string) (ls : list literal) : bool :=
  match ls with
  | [] => false
  | LBind y _ :: rest | LIn y _ :: rest => String.eqb x y || binds_var x rest
  | _ :: rest => binds_var x rest
  end.

Fixpoint req_method_const (ls : list literal) : option string :=
  match ls with
  | [] => None
  | LPos r [_; PConst (VStr m); _] :: rest =>
      if String.eqb r "request"%string then Some m else req_method_const rest
  | _ :: rest => req_method_const rest
  end.

Fixpoint req_path_const (ls : list literal) : option string :=
  match ls with
  | [] => None
  | LPos r [_; _; PConst (VStr p)] :: rest =>
      if String.eqb r "request"%string then Some p else req_path_const rest
  | _ :: rest => req_path_const rest
  end.

Fixpoint req_rid_var (ls : list literal) : option string :=
  match ls with
  | [] => None
  | LPos r [PVar rid; _; _] :: rest =>
      if String.eqb r "request"%string then Some rid else req_rid_var rest
  | _ :: rest => req_rid_var rest
  end.

Fixpoint seg0_const_for (rid : string) (ls : list literal) : option string :=
  match ls with
  | [] => None
  | LPos r [PVar rid'; PConst (VInt z); PConst (VStr s)] :: rest =>
      if String.eqb r "segment"%string && String.eqb rid' rid && Z.eqb z 0%Z
      then Some s else seg0_const_for rid rest
  | _ :: rest => seg0_const_for rid rest
  end.

Fixpoint seg0_neg_for (rid : string) (ls : list literal) : bool :=
  match ls with
  | [] => false
  | LNeg r [PVar rid'; PConst (VInt z); PWild] :: rest =>
      if String.eqb r "segment"%string && String.eqb rid' rid && Z.eqb z 0%Z
      then true else seg0_neg_for rid rest
  | _ :: rest => seg0_neg_for rid rest
  end.

Definition rcase_eqb (a b : rcase) : bool :=
  match a, b with
  | RCNone, RCNone => true
  | RCPath m1 p1, RCPath m2 p2 => String.eqb m1 m2 && String.eqb p1 p2
  | RCSeg0 m1 s1, RCSeg0 m2 s2 => String.eqb m1 m2 && opt_str_eqb s1 s2
  | _, _ => false
  end.

Fixpoint dedup_rcases (cs : list rcase) : list rcase :=
  match cs with
  | [] => []
  | c :: rest => if existsb (rcase_eqb c) rest then dedup_rcases rest else c :: dedup_rcases rest
  end.

Definition rule_rcase (r : rule) : option rcase :=
  match req_method_const (body r) with
  | None => None
  | Some m =>
      match req_path_const (body r) with
      | Some p => Some (RCPath m p)
      | None =>
          match req_rid_var (body r) with
          | None => None
          | Some rid =>
              match seg0_const_for rid (body r) with
              | Some s => Some (RCSeg0 m (Some s))
              | None => if seg0_neg_for rid (body r) then Some (RCSeg0 m None) else None
              end
          end
      end
  end.

Definition infer_route_cases (p : prog) : list rcase :=
  let all_rules := flat_map (fun rs => rs) (strata p) ++ next_rules p in
  dedup_rcases (flat_map (fun r => match rule_rcase r with Some c => [c] | None => [] end) all_rules).

(** ** Dead-rule detection under a route case *)

Definition has_pos_rel (x : rel) (ls : list literal) : bool :=
  existsb (fun l => match l with LPos r _ => String.eqb r x | _ => false end) ls.

Definition body_requires_case (c : rcase) (ls : list literal) : bool :=
  match c with
  | RCNone => false
  | RCPath m p =>
      existsb (fun l => match l with
                        | LPos r [_; PConst (VStr m'); PConst (VStr p')] =>
                            String.eqb r "request"%string && String.eqb m m' && String.eqb p p'
                        | _ => false
                        end) ls
  | RCSeg0 m (Some s) =>
      match req_rid_var ls with
      | None => false
      | Some rid =>
          negb (binds_var rid ls) &&
          existsb (fun l => match l with
                            | LPos r [PVar rid'; PConst (VStr m'); _] =>
                                String.eqb r "request"%string && String.eqb rid' rid && String.eqb m m'
                            | _ => false
                            end) ls &&
          match seg0_const_for rid ls with Some s' => String.eqb s s' | None => false end
      end
  | RCSeg0 m None =>
      match req_rid_var ls with
      | None => false
      | Some rid =>
          negb (binds_var rid ls) &&
          existsb (fun l => match l with
                            | LPos r [PVar rid'; PConst (VStr m'); _] =>
                                String.eqb r "request"%string && String.eqb rid' rid && String.eqb m m'
                            | _ => false
                            end) ls &&
          seg0_neg_for rid ls
      end
  | RCOther _ => false
  end.

Definition body_dead_case (c : rcase) (ls : list literal) : bool :=
  match c with
  | RCNone => has_pos_rel "request"%string ls
  | RCPath m p =>
      existsb (fun l => match l with
                        | LPos r [_; PConst (VStr m'); _] => String.eqb r "request"%string && negb (String.eqb m m')
                        | _ => false
                        end) ls ||
      existsb (fun l => match l with
                        | LPos r [_; _; PConst (VStr p')] => String.eqb r "request"%string && negb (String.eqb p p')
                        | _ => false
                        end) ls
  | RCSeg0 m (Some s) =>
      existsb (fun l => match l with
                        | LPos r [_; PConst (VStr m'); _] => String.eqb r "request"%string && negb (String.eqb m m')
                        | _ => false
                        end) ls ||
      match req_rid_var ls with
      | None => false
      | Some rid =>
          negb (binds_var rid ls) &&
          (existsb (fun l => match l with
                             | LPos r [PVar rid'; PConst (VInt z); PConst (VStr s')] =>
                                 String.eqb r "segment"%string && String.eqb rid' rid && Z.eqb z 0%Z && negb (String.eqb s s')
                             | _ => false
                             end) ls ||
           seg0_neg_for rid ls)
      end
  | RCSeg0 m None =>
      existsb (fun l => match l with
                        | LPos r [_; PConst (VStr m'); _] => String.eqb r "request"%string && negb (String.eqb m m')
                        | _ => false
                        end) ls ||
      match req_rid_var ls with
      | None => false
      | Some rid =>
          negb (binds_var rid ls) &&
          existsb (fun l => match l with
                            | LPos r [PVar rid'; PConst (VInt z); _] =>
                                String.eqb r "segment"%string && String.eqb rid' rid && Z.eqb z 0%Z
                            | _ => false
                            end) ls
      end
  | RCOther cs => existsb (fun c' => body_requires_case c' ls) cs
  end.

Definition rule_dead (dead : list rel) (c : rcase) (r : rule) : bool :=
  existsb (fun x => has_pos_rel x (body r)) dead || body_dead_case c (body r).

Definition rel_defined_in (h : rel) (ss : list (list rule)) : bool :=
  existsb (fun rs => existsb (fun r => String.eqb (head r) h) rs) ss.

Definition base_rels (D : list reldecl) : list rel :=
  filter (fun r =>
    match find_decl D r with
    | Some d => match rrole d with Input | State => true | _ => false end
    | None => false
    end) (map rname D).

Definition req_seg_input_decls (D : list reldecl) : bool :=
  (match find_decl D "request"%string with
   | Some d => match rrole d with Input => true | _ => false end
   | None => true
   end) &&
  (match find_decl D "segment"%string with
   | Some d => match rrole d with Input => true | _ => false end
   | None => true
   end).

Fixpoint prune_strata (live dead : list rel) (c : rcase) (ss : list (list rule))
    : list (list rule) * list rel :=
  match ss with
  | [] => ([], dead)
  | rs :: rest =>
      let rs' := filter (fun r => negb (rule_dead dead c r)) rs in
      let live' := map head rs' ++ live in
      let hs := uniq (map head rs) in
      let newly_dead :=
        filter (fun h => negb (mem h live') && negb (rel_defined_in h rest)) hs in
      let '(rest', dead') := prune_strata live' (newly_dead ++ dead) c rest in
      (rs' :: rest', dead')
  end.

Definition prune_prog (c : rcase) (p : prog) : prog :=
  if req_seg_input_decls (decls p) then
    let '(ss', dead) := prune_strata (base_rels (decls p)) [] c (strata p) in
    mkProg (decls p) ss' (filter (fun r => negb (rule_dead dead c r)) (next_rules p))
  else p.

Definition case_prog (c : rcase) (p : prog) : prog := ord_prog (prune_prog c p).

(** ** Soundness of route pruning *)

Definition req_seg_db (d : db) : Prop :=
  (forall f, In f d -> fst f = "request"%string ->
     exists rid m p, snd f = [rid; VStr m; VStr p]) /\
  (forall f g, In f d -> In g d -> fst f = "request"%string -> fst g = "request"%string -> f = g) /\
  (forall f, In f d -> fst f = "segment"%string ->
     exists rid pos s, snd f = [rid; VInt pos; VStr s]) /\
  (forall f g, In f d -> In g d -> fst f = "segment"%string -> fst g = "segment"%string ->
     firstn 2 (snd f) = firstn 2 (snd g) -> f = g).

Lemma find_request_in : forall inputs rid m p,
  find_request inputs = Some (rid, m, p) ->
  In ("request"%string, [rid; VStr m; VStr p]) inputs.
Proof.
  induction inputs as [|[r vs] rest IH]; intros rid m p H; cbn [find_request] in H; [discriminate |].
  destruct vs as [|v0 [|v1 [|v2 [|v3 vs]]]]; cbn in H; try (right; exact (IH _ _ _ H)).
  - destruct v1; right; exact (IH _ _ _ H).
  - destruct v1, v2; cbn in H; try (right; exact (IH _ _ _ H)).
    destruct (String.eqb r "request"%string) eqn:Er.
    + apply String.eqb_eq in Er. subst r. inversion H; subst. left. reflexivity.
    + right. exact (IH _ _ _ H).
  - destruct v1, v2; right; exact (IH _ _ _ H).
Qed.

Lemma find_request_none : forall inputs,
  (forall f, In f inputs -> fst f = "request"%string -> exists rid m p, snd f = [rid; VStr m; VStr p]) ->
  find_request inputs = None ->
  forall f, In f inputs -> fst f <> "request"%string.
Proof.
  induction inputs as [|[r vs] rest IH]; intros Hty Hnone f Hf; [contradiction |].
  cbn [find_request] in Hnone.
  destruct Hf as [<- | Hf].
  - cbn [fst]. intro Er. subst r.
    destruct (Hty ("request"%string, vs) (or_introl eq_refl) eq_refl) as [rid [m [p Evs]]].
    cbn [snd] in Evs. subst vs. rewrite String.eqb_refl in Hnone. discriminate.
  - assert (Hrest : find_request rest = None).
    { destruct vs as [|v0 [|[| | |s1| | | | | ] [|[| | |s2| | | | | ] [|]]]]; try exact Hnone.
      destruct (String.eqb r "request"%string); [discriminate | exact Hnone]. }
    exact (IH (fun g Hg => Hty g (or_intror Hg)) Hrest f Hf).
Qed.

Lemma find_seg0_in : forall rid inputs s,
  find_seg0 rid inputs = Some s ->
  In ("segment"%string, [rid; VInt 0%Z; VStr s]) inputs.
Proof.
  induction inputs as [|[r vs] rest IH]; intros s H; cbn [find_seg0] in H; [discriminate |].
  destruct vs as [|v0 [|v1 [|v2 [|v3 vs]]]]; cbn in H; try (right; exact (IH _ H)).
  - destruct v1; right; exact (IH _ H).
  - destruct v1, v2; cbn in H; try (right; exact (IH _ H)).
    destruct (String.eqb r "segment"%string && value_eqb v0 rid && Z.eqb z 0%Z) eqn:Ec.
    + apply andb_true_iff in Ec as [Ec Ez]. apply andb_true_iff in Ec as [Er Ev].
      apply String.eqb_eq in Er. apply value_eqb_eq in Ev. apply Z.eqb_eq in Ez.
      subst. injection H as <-. left. reflexivity.
    + right. exact (IH _ H).
  - destruct v1, v2; right; exact (IH _ H).
Qed.

Lemma find_seg0_none : forall rid inputs,
  (forall f, In f inputs -> fst f = "segment"%string -> exists rid' pos s, snd f = [rid'; VInt pos; VStr s]) ->
  find_seg0 rid inputs = None ->
  forall s, ~ In ("segment"%string, [rid; VInt 0%Z; VStr s]) inputs.
Proof.
  induction inputs as [|[r vs] rest IH]; intros Hty Hnone s Hin; [contradiction |].
  cbn [find_seg0] in Hnone.
  destruct Hin as [Heq | Hin].
  - injection Heq as -> ->. rewrite String.eqb_refl, value_eqb_refl, Z.eqb_refl in Hnone. discriminate.
  - assert (Hrest : find_seg0 rid rest = None).
    { destruct vs as [|v0 [|[| |z| | | | | | ] [|[| | |s2| | | | | ] [|]]]]; try exact Hnone.
      destruct (String.eqb r "segment"%string && value_eqb v0 rid && Z.eqb z 0%Z); [discriminate | exact Hnone]. }
    exact (IH (fun g Hg => Hty g (or_intror Hg)) Hrest s Hin).
Qed.

Lemma match_pats_const_at : forall k ps vs E E1 c,
  match_pats E ps vs = Some E1 ->
  nth_error ps k = Some (PConst c) ->
  nth_error vs k = Some c.
Proof.
  induction k as [|k IH]; intros [|p ps] [|v vs] E E1 c Hm Hn; cbn [match_pats nth_error] in *; try discriminate.
  - injection Hn as ->. destruct (value_eqb c v) eqn:Ev; [| discriminate].
    apply value_eqb_eq in Ev. subst v. reflexivity.
  - destruct p as [x| |c0].
    + destruct (lookup E x); [destruct (value_eqb v0 v); [| discriminate] |]; eapply IH; eauto.
    + eapply IH; eauto.
    + destruct (value_eqb c0 v); [| discriminate]. eapply IH; eauto.
Qed.

Lemma match_pats_var_at : forall k ps vs E E1 x,
  match_pats E ps vs = Some E1 ->
  nth_error ps k = Some (PVar x) ->
  exists v, nth_error vs k = Some v /\ lookup E1 x = Some v.
Proof.
  induction k as [|k IH]; intros [|p ps] [|v vs] E E1 x Hm Hn; cbn [match_pats nth_error] in *; try discriminate.
  - injection Hn as ->. destruct (lookup E x) as [v0|] eqn:El.
    + destruct (value_eqb v0 v) eqn:Ev; [| discriminate]. apply value_eqb_eq in Ev. subst v0.
      exists v. split; [reflexivity |]. eapply match_pats_ext; eauto.
    + exists v. split; [reflexivity |]. eapply match_pats_ext; [exact Hm |]. cbn [lookup]. rewrite String.eqb_refl. reflexivity.
  - destruct p as [y| |c0].
    + destruct (lookup E y); [destruct (value_eqb v0 v); [| discriminate] |]; eapply IH; eauto.
    + eapply IH; eauto.
    + destruct (value_eqb c0 v); [| discriminate]. eapply IH; eauto.
Qed.

Lemma eval_body_preserves_var : forall d ls x v E E',
  binds_var x ls = false ->
  lookup E x = Some v ->
  In E' (eval_body d ls E) ->
  lookup E' x = Some v.
Proof.
  intros d. induction ls as [|l ls IH]; intros x v E E' Hb Hl Hin; cbn [eval_body] in Hin.
  - destruct Hin as [<- | []]. exact Hl.
  - cbn [binds_var] in Hb. destruct l as [r ps | r ps | y e | e | y e].
    + apply in_flat_map in Hin as [[fr fvs] [_ Hin]]. cbn [fst snd] in Hin.
      destruct (String.eqb fr r); [| contradiction].
      destruct (match_pats E ps fvs) as [E1|] eqn:Hm; [| contradiction].
      exact (IH x v E1 E' Hb (match_pats_ext ps fvs E E1 Hm x v Hl) Hin).
    + destruct (existsb (matches E r ps) d); [contradiction |]. exact (IH x v E E' Hb Hl Hin).
    + apply orb_false_iff in Hb as [Hxy Hb].
      destruct (eval E e) as [w|]; [| contradiction].
      eapply IH; [exact Hb | | exact Hin]. cbn [lookup]. rewrite Hxy. exact Hl.
    + destruct (eval E e) as [[| | | | | | | |]|]; try contradiction.
      destruct b; [exact (IH x v E E' Hb Hl Hin) | contradiction].
    + apply orb_false_iff in Hb as [Hxy Hb].
      destruct (eval E e) as [lv|]; [| contradiction].
      apply in_flat_map in Hin as [w [_ Hin]].
      eapply IH; [exact Hb | | exact Hin]. cbn [lookup]. rewrite Hxy. exact Hl.
Qed.

Lemma eval_body_pos_witness : forall d ls r ps E E',
  In E' (eval_body d ls E) ->
  In (LPos r ps) ls ->
  exists vs E0 E1,
    In (r, vs) d /\ match_pats E0 ps vs = Some E1 /\
    forall x v, binds_var x ls = false -> lookup E1 x = Some v -> lookup E' x = Some v.
Proof.
  intros d. induction ls as [|l ls IH]; intros r ps E E' Hin Hlit; [contradiction |].
  destruct Hlit as [-> | Hlit].
  - cbn [eval_body] in Hin. apply in_flat_map in Hin as [[fr fvs] [Hf Hin]]. cbn [fst snd] in Hin.
    destruct (String.eqb fr r) eqn:Er; [| contradiction]. apply String.eqb_eq in Er. subst fr.
    destruct (match_pats E ps fvs) as [E1|] eqn:Hm; [| contradiction].
    exists fvs, E, E1. split; [exact Hf | split; [exact Hm |]].
    intros x v Hb Hl. cbn [binds_var] in Hb. exact (eval_body_preserves_var d ls x v E1 E' Hb Hl Hin).
  - cbn [eval_body] in Hin. destruct l as [r0 ps0 | r0 ps0 | y e | e | y e].
    + apply in_flat_map in Hin as [[fr fvs] [_ Hin]]. cbn [fst snd] in Hin.
      destruct (String.eqb fr r0); [| contradiction].
      destruct (match_pats E ps0 fvs) as [E1|]; [| contradiction].
      destruct (IH r ps E1 E' Hin Hlit) as [vs [E0 [E2 [Hd [Hm Hext]]]]].
      exists vs, E0, E2. repeat split; auto.
    + destruct (existsb (matches E r0 ps0) d); [contradiction |].
      destruct (IH r ps E E' Hin Hlit) as [vs [E0 [E2 [Hd [Hm Hext]]]]].
      exists vs, E0, E2. repeat split; auto.
    + destruct (eval E e) as [w|]; [| contradiction].
      destruct (IH r ps ((y, w) :: E) E' Hin Hlit) as [vs [E0 [E2 [Hd [Hm Hext]]]]].
      exists vs, E0, E2. repeat split; auto.
      intros x v Hb Hl. cbn [binds_var] in Hb. apply orb_false_iff in Hb as [_ Hb]. exact (Hext x v Hb Hl).
    + destruct (eval E e) as [[| | | | | | | |]|]; try contradiction.
      destruct b; [| contradiction].
      destruct (IH r ps E E' Hin Hlit) as [vs [E0 [E2 [Hd [Hm Hext]]]]].
      exists vs, E0, E2. repeat split; auto.
    + destruct (eval E e) as [lv|]; [| contradiction].
      apply in_flat_map in Hin as [w [_ Hin]].
      destruct (IH r ps ((y, w) :: E) E' Hin Hlit) as [vs [E0 [E2 [Hd [Hm Hext]]]]].
      exists vs, E0, E2. repeat split; auto.
      intros x v Hb Hl. cbn [binds_var] in Hb. apply orb_false_iff in Hb as [_ Hb]. exact (Hext x v Hb Hl).
Qed.

Lemma eval_body_neg_witness : forall d ls r ps E E',
  In E' (eval_body d ls E) ->
  In (LNeg r ps) ls ->
  exists E0,
    (forall vs, In (r, vs) d -> match_pats E0 ps vs = None) /\
    (forall x v, binds_var x ls = false -> lookup E0 x = Some v -> lookup E' x = Some v).
Proof.
  intros d. induction ls as [|l ls IH]; intros r ps E E' Hin Hlit; [contradiction |].
  destruct Hlit as [-> | Hlit].
  - cbn [eval_body] in Hin. destruct (existsb (matches E r ps) d) eqn:Ex; [contradiction |].
    exists E. split.
    + intros vs Hvs. destruct (match_pats E ps vs) as [E1|] eqn:Hm; [| reflexivity].
      exfalso. assert (Ht : existsb (matches E r ps) d = true).
      { apply existsb_exists. exists (r, vs). split; [exact Hvs |].
        unfold matches. cbn [fst snd]. rewrite String.eqb_refl, Hm. reflexivity. }
      congruence.
    + intros x v Hb Hl. cbn [binds_var] in Hb. exact (eval_body_preserves_var d ls x v E E' Hb Hl Hin).
  - cbn [eval_body] in Hin. destruct l as [r0 ps0 | r0 ps0 | y e | e | y e].
    + apply in_flat_map in Hin as [[fr fvs] [_ Hin]]. cbn [fst snd] in Hin.
      destruct (String.eqb fr r0); [| contradiction].
      destruct (match_pats E ps0 fvs) as [E1|]; [| contradiction].
      exact (IH r ps E1 E' Hin Hlit).
    + destruct (existsb (matches E r0 ps0) d); [contradiction |]. exact (IH r ps E E' Hin Hlit).
    + destruct (eval E e) as [w|]; [| contradiction].
      destruct (IH r ps ((y, w) :: E) E' Hin Hlit) as [E0 [Hno Hext]].
      exists E0. split; [exact Hno |]. intros x v Hb Hl.
      cbn [binds_var] in Hb. apply orb_false_iff in Hb as [_ Hb]. exact (Hext x v Hb Hl).
    + destruct (eval E e) as [[| | | | | | | |]|]; try contradiction.
      destruct b; [exact (IH r ps E E' Hin Hlit) | contradiction].
    + destruct (eval E e) as [lv|]; [| contradiction].
      apply in_flat_map in Hin as [w [_ Hin]].
      destruct (IH r ps ((y, w) :: E) E' Hin Hlit) as [E0 [Hno Hext]].
      exists E0. split; [exact Hno |]. intros x v Hb Hl.
      cbn [binds_var] in Hb. apply orb_false_iff in Hb as [_ Hb]. exact (Hext x v Hb Hl).
Qed.

Lemma req_rid_var_in : forall ls rid,
  req_rid_var ls = Some rid -> exists p1 p2, In (LPos "request"%string [PVar rid; p1; p2]) ls.
Proof.
  induction ls as [|l rest IH]; intros rid H; cbn [req_rid_var] in H; [discriminate |].
  destruct l as [r [|[x| | ] [|p1 [|p2 [|? ?]]]]| | | |]; try (destruct (IH rid H) as [a [b Hab]]; exists a, b; right; exact Hab).
  destruct (String.eqb r "request"%string) eqn:Er.
  - apply String.eqb_eq in Er. subst r. injection H as <-. exists p1, p2. left. reflexivity.
  - destruct (IH rid H) as [a [b Hab]]. exists a, b. right. exact Hab.
Qed.

Lemma seg0_const_for_in : forall rid ls s,
  seg0_const_for rid ls = Some s -> In (LPos "segment"%string [PVar rid; PConst (VInt 0%Z); PConst (VStr s)]) ls.
Proof.
  induction ls as [|l rest IH]; intros s H; cbn [seg0_const_for] in H; [discriminate |].
  destruct l as [r [|[x| | ] [|[| |[| |z| | | | | | ]] [|[| |[| | |s0| | | | | ]] [|? ?]]]]| | | |];
    try (right; exact (IH s H)).
  destruct (String.eqb r "segment"%string && String.eqb x rid && Z.eqb z 0%Z) eqn:Ec.
  - apply andb_true_iff in Ec as [Ec Ez]. apply andb_true_iff in Ec as [Er Ex].
    apply String.eqb_eq in Er. apply String.eqb_eq in Ex. apply Z.eqb_eq in Ez.
    subst. injection H as <-. left. reflexivity.
  - right. exact (IH s H).
Qed.

Lemma seg0_neg_for_in : forall rid ls,
  seg0_neg_for rid ls = true -> In (LNeg "segment"%string [PVar rid; PConst (VInt 0%Z); PWild]) ls.
Proof.
  induction ls as [|l rest IH]; intros H; cbn [seg0_neg_for] in H; [discriminate |].
  destruct l as [|r [|[x| | ] [|[| |[| |z| | | | | | ]] [|[| | ] [|? ?]]]]| | |];
    try (right; exact (IH H)).
  destruct (String.eqb r "segment"%string && String.eqb x rid && Z.eqb z 0%Z) eqn:Ec.
  - apply andb_true_iff in Ec as [Ec Ez]. apply andb_true_iff in Ec as [Er Ex].
    apply String.eqb_eq in Er. apply String.eqb_eq in Ex. apply Z.eqb_eq in Ez.
    subst. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma req_seg_match_seg0_neg_absurd : forall d inputs ls E E' rid rid0 s,
  (forall f, In f inputs -> In f d) ->
  In ("segment"%string, [rid0; VInt 0%Z; VStr s]) inputs ->
  binds_var rid ls = false ->
  In E' (eval_body d ls E) ->
  lookup E' rid = Some rid0 ->
  In (LNeg "segment"%string [PVar rid; PConst (VInt 0%Z); PWild]) ls ->
  False.
Proof.
  intros d inputs ls E E' rid rid0 s Hid Hseg Hb Hin Hrid Hneg.
  destruct (eval_body_neg_witness d ls _ _ E E' Hin Hneg) as [E0 [Hno Hext]].
  specialize (Hno [rid0; VInt 0%Z; VStr s] (Hid _ Hseg)).
  cbn [match_pats] in Hno.
  destruct (lookup E0 rid) as [v|] eqn:El.
  - pose proof (Hext rid v Hb El) as Hev. rewrite Hrid in Hev. injection Hev as ->.
    rewrite value_eqb_refl in Hno. cbn [value_eqb] in Hno. discriminate.
  - cbn [value_eqb] in Hno. discriminate.
Qed.

Lemma body_requires_case_sound : forall d inputs c ls E E',
  req_seg_db inputs ->
  (forall f, In f d -> fst f = "request"%string \/ fst f = "segment"%string -> In f inputs) ->
  (forall f, In f inputs -> In f d) ->
  In E' (eval_body d ls E) ->
  body_requires_case c ls = true ->
  matches_case c inputs = true.
Proof.
  intros d inputs c ls E E' [Hrty [Hruniq [Hsty Hsuniq]]] Hdi Hid Hin Hreq.
  destruct c as [| m p | m [s|] | cs]; cbn [body_requires_case] in Hreq; try discriminate.
  - (* RCPath m p *)
    apply existsb_exists in Hreq as [l [Hl Hc]].
    destruct l as [r [|p0 [|[| |[| | |m'| | | | | ]] [|[| |[| | |p'| | | | | ]] [|? ?]]]]| | | |]; try discriminate.
    apply andb_true_iff in Hc as [Hc Ep]. apply andb_true_iff in Hc as [Er Em].
    apply String.eqb_eq in Er. apply String.eqb_eq in Em. apply String.eqb_eq in Ep. subst.
    destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vs [E0 [E1 [Hfd [Hm _]]]]].
    pose proof (Hdi _ Hfd (or_introl eq_refl)) as Hfi.
    pose proof (match_pats_const_at 1 _ _ _ _ _ Hm eq_refl) as H1.
    pose proof (match_pats_const_at 2 _ _ _ _ _ Hm eq_refl) as H2.
    destruct (find_request inputs) as [[[rid1 m1] p1]|] eqn:Efr.
    + pose proof (find_request_in inputs rid1 m1 p1 Efr) as Hfi1.
      pose proof (Hruniq _ _ Hfi Hfi1 eq_refl eq_refl) as Heq.
      injection Heq as Evs. subst vs. cbn [nth_error] in H1, H2.
      injection H1 as ->. injection H2 as ->.
      cbn [matches_case]. unfold input_route_tag. rewrite Efr.
      rewrite !String.eqb_refl. reflexivity.
    + exfalso. exact (find_request_none inputs Hrty Efr _ Hfi eq_refl).
  - (* RCSeg0 m (Some s) *)
    destruct (req_rid_var ls) as [rid|] eqn:Erid; [| discriminate].
    apply andb_true_iff in Hreq as [Hreq Hs].
    apply andb_true_iff in Hreq as [Hb Hrm].
    apply negb_true_iff in Hb.
    destruct (seg0_const_for rid ls) as [s'|] eqn:Es0; [| discriminate].
    apply String.eqb_eq in Hs. subst s'.
    apply existsb_exists in Hrm as [l [Hl Hc]].
    destruct l as [r [|[rid'| | ] [|[| |[| | |m'| | | | | ]] [|p2 [|? ?]]]]| | | |]; try discriminate.
    apply andb_true_iff in Hc as [Hc Em]. apply andb_true_iff in Hc as [Er Erid'].
    apply String.eqb_eq in Er. apply String.eqb_eq in Erid'. apply String.eqb_eq in Em. subst.
    destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vsr [E0r [E1r [Hrfd [Hrm' Hrext]]]]].
    pose proof (Hdi _ Hrfd (or_introl eq_refl)) as Hrfi.
    destruct (match_pats_var_at 0 _ _ _ _ _ Hrm' eq_refl) as [ridv [Hv0 Hl1]].
    pose proof (match_pats_const_at 1 _ _ _ _ _ Hrm' eq_refl) as Hrm1.
    pose proof (Hrext rid ridv Hb Hl1) as HridE'.
    pose proof (seg0_const_for_in rid ls s Es0) as Hslit.
    destruct (eval_body_pos_witness d ls _ _ E E' Hin Hslit) as [vss [E0s [E1s [Hsfd [Hsm Hsext]]]]].
    pose proof (Hdi _ Hsfd (or_intror eq_refl)) as Hsfi.
    destruct (match_pats_var_at 0 _ _ _ _ _ Hsm eq_refl) as [ridvs [Hsv0 Hsl1]].
    pose proof (match_pats_const_at 1 _ _ _ _ _ Hsm eq_refl) as Hsm1.
    pose proof (match_pats_const_at 2 _ _ _ _ _ Hsm eq_refl) as Hsm2.
    pose proof (Hsext rid ridvs Hb Hsl1) as HridEs'.
    rewrite HridE' in HridEs'. injection HridEs' as <-.
    destruct (find_request inputs) as [[[rid1 m1] p1]|] eqn:Efr;
      [| exfalso; exact (find_request_none inputs Hrty Efr _ Hrfi eq_refl)].
    pose proof (find_request_in inputs rid1 m1 p1 Efr) as Hrfi1.
    pose proof (Hruniq _ _ Hrfi Hrfi1 eq_refl eq_refl) as Heqr.
    injection Heqr as Evsr. subst vsr. cbn [nth_error] in Hv0, Hrm1.
    injection Hv0 as <-. injection Hrm1 as ->.
    destruct (Hsty _ Hsfi eq_refl) as [rid2 [pos2 [s2 Evss]]]. cbn [snd] in Evss. subst vss.
    cbn [nth_error] in Hsv0, Hsm1, Hsm2.
    injection Hsv0 as ->. injection Hsm1 as ->. injection Hsm2 as ->.
    destruct (find_seg0 rid1 inputs) as [s1|] eqn:Efs;
      [| exfalso; exact (find_seg0_none rid1 inputs Hsty Efs s Hsfi)].
    pose proof (find_seg0_in rid1 inputs s1 Efs) as Hsfi1.
    pose proof (Hsuniq _ _ Hsfi Hsfi1 eq_refl eq_refl eq_refl) as Heqs.
    injection Heqs as <-.
    cbn [matches_case]. unfold input_route_tag. rewrite Efr, Efs.
    cbn [opt_str_eqb]. rewrite !String.eqb_refl. reflexivity.
  - (* RCSeg0 m None *)
    destruct (req_rid_var ls) as [rid|] eqn:Erid; [| discriminate].
    apply andb_true_iff in Hreq as [Hreq Hneg].
    apply andb_true_iff in Hreq as [Hb Hrm].
    apply negb_true_iff in Hb.
    apply existsb_exists in Hrm as [l [Hl Hc]].
    destruct l as [r [|[rid'| | ] [|[| |[| | |m'| | | | | ]] [|p2 [|? ?]]]]| | | |]; try discriminate.
    apply andb_true_iff in Hc as [Hc Em]. apply andb_true_iff in Hc as [Er Erid'].
    apply String.eqb_eq in Er. apply String.eqb_eq in Erid'. apply String.eqb_eq in Em. subst.
    destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vsr [E0r [E1r [Hrfd [Hrm' Hrext]]]]].
    pose proof (Hdi _ Hrfd (or_introl eq_refl)) as Hrfi.
    destruct (match_pats_var_at 0 _ _ _ _ _ Hrm' eq_refl) as [ridv [Hv0 Hl1]].
    pose proof (match_pats_const_at 1 _ _ _ _ _ Hrm' eq_refl) as Hrm1.
    pose proof (Hrext rid ridv Hb Hl1) as HridE'.
    destruct (find_request inputs) as [[[rid1 m1] p1]|] eqn:Efr;
      [| exfalso; exact (find_request_none inputs Hrty Efr _ Hrfi eq_refl)].
    pose proof (find_request_in inputs rid1 m1 p1 Efr) as Hrfi1.
    pose proof (Hruniq _ _ Hrfi Hrfi1 eq_refl eq_refl) as Heqr.
    injection Heqr as Evsr. subst vsr. cbn [nth_error] in Hv0, Hrm1.
    injection Hv0 as <-. injection Hrm1 as ->.
    destruct (find_seg0 rid1 inputs) as [s1|] eqn:Efs.
    + exfalso. eapply req_seg_match_seg0_neg_absurd;
        [exact Hid | exact (find_seg0_in rid1 inputs s1 Efs) | exact Hb | exact Hin | exact HridE' | exact (seg0_neg_for_in rid ls Hneg)].
    + cbn [matches_case]. unfold input_route_tag. rewrite Efr, Efs.
      cbn [opt_str_eqb]. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma body_dead_case_empty : forall d inputs c ls E,
  req_seg_db inputs ->
  (forall f, In f d -> fst f = "request"%string \/ fst f = "segment"%string -> In f inputs) ->
  (forall f, In f inputs -> In f d) ->
  matches_case c inputs = true ->
  body_dead_case c ls = true ->
  eval_body d ls E = [].
Proof.
  intros d inputs c ls E Hreqdb Hdi Hid Hmc Hdead.
  destruct (eval_body d ls E) as [|E' rest] eqn:Eev; [reflexivity |].
  exfalso. assert (Hin : In E' (eval_body d ls E)) by (rewrite Eev; left; reflexivity).
  destruct Hreqdb as [Hrty [Hruniq [Hsty Hsuniq]]].
  destruct c as [| m p | m [s|] | cs]; cbn [matches_case body_dead_case] in Hmc, Hdead.
  - (* RCNone *)
    unfold input_route_tag in Hmc.
    destruct (find_request inputs) as [[[rid m] p]|] eqn:Efr; [discriminate |].
    unfold has_pos_rel in Hdead. apply existsb_exists in Hdead as [l [Hl Hr]].
    destruct l as [r ps | | | |]; try discriminate. apply String.eqb_eq in Hr. subst r.
    destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vs [E0 [E1 [Hfd _]]]].
    exact (find_request_none inputs Hrty Efr _ (Hdi _ Hfd (or_introl eq_refl)) eq_refl).
  - (* RCPath m p *)
    unfold input_route_tag in Hmc.
    destruct (find_request inputs) as [[[rid1 m1] p1]|] eqn:Efr; [| discriminate].
    apply andb_true_iff in Hmc as [Em Ep]. apply String.eqb_eq in Em. apply String.eqb_eq in Ep. subst m1 p1.
    pose proof (find_request_in inputs rid1 m p Efr) as Hrfi1.
    apply orb_true_iff in Hdead as [Hdm | Hdp].
    + apply existsb_exists in Hdm as [l [Hl Hc]].
      destruct l as [r [|p0 [|[| |[| | |m'| | | | | ]] [|p2 [|? ?]]]]| | | |]; try discriminate.
      apply andb_true_iff in Hc as [Er Enm]. apply String.eqb_eq in Er. subst r.
      destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vs [E0 [E1 [Hfd [Hm _]]]]].
      pose proof (Hruniq _ _ (Hdi _ Hfd (or_introl eq_refl)) Hrfi1 eq_refl eq_refl) as Heq.
      injection Heq as Evs. subst vs.
      pose proof (match_pats_const_at 1 _ _ _ _ _ Hm eq_refl) as H1. cbn [nth_error] in H1.
      injection H1 as ->. rewrite String.eqb_refl in Enm. discriminate.
    + apply existsb_exists in Hdp as [l [Hl Hc]].
      destruct l as [r [|p0 [|p1 [|[| |[| | |p'| | | | | ]] [|? ?]]]]| | | |]; try discriminate.
      apply andb_true_iff in Hc as [Er Enp]. apply String.eqb_eq in Er. subst r.
      destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vs [E0 [E1 [Hfd [Hm _]]]]].
      pose proof (Hruniq _ _ (Hdi _ Hfd (or_introl eq_refl)) Hrfi1 eq_refl eq_refl) as Heq.
      injection Heq as Evs. subst vs.
      pose proof (match_pats_const_at 2 _ _ _ _ _ Hm eq_refl) as H2. cbn [nth_error] in H2.
      injection H2 as ->. rewrite String.eqb_refl in Enp. discriminate.
  - (* RCSeg0 m (Some s) *)
    unfold input_route_tag in Hmc.
    destruct (find_request inputs) as [[[rid1 m1] p1]|] eqn:Efr; [| discriminate].
    apply andb_true_iff in Hmc as [Em Es]. apply String.eqb_eq in Em. apply opt_str_eqb_eq in Es. subst m1.
    pose proof (find_request_in inputs rid1 m p1 Efr) as Hrfi1.
    pose proof (find_seg0_in rid1 inputs s (eq_sym Es)) as Hsfi1.
    apply orb_true_iff in Hdead as [Hdm | Hds].
    + apply existsb_exists in Hdm as [l [Hl Hc]].
      destruct l as [r [|p0 [|[| |[| | |m'| | | | | ]] [|p2 [|? ?]]]]| | | |]; try discriminate.
      apply andb_true_iff in Hc as [Er Enm]. apply String.eqb_eq in Er. subst r.
      destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vs [E0 [E1 [Hfd [Hm _]]]]].
      pose proof (Hruniq _ _ (Hdi _ Hfd (or_introl eq_refl)) Hrfi1 eq_refl eq_refl) as Heq.
      injection Heq as Evs. subst vs.
      pose proof (match_pats_const_at 1 _ _ _ _ _ Hm eq_refl) as H1. cbn [nth_error] in H1.
      injection H1 as ->. rewrite String.eqb_refl in Enm. discriminate.
    + destruct (req_rid_var ls) as [rid|] eqn:Erid; [| discriminate].
      apply andb_true_iff in Hds as [Hb Hds]. apply negb_true_iff in Hb.
      destruct (req_rid_var_in ls rid Erid) as [rp1 [rp2 Hrlit]].
      destruct (eval_body_pos_witness d ls _ _ E E' Hin Hrlit) as [vsr [E0r [E1r [Hrfd [Hrm Hrext]]]]].
      pose proof (Hruniq _ _ (Hdi _ Hrfd (or_introl eq_refl)) Hrfi1 eq_refl eq_refl) as Heqr.
      injection Heqr as Evsr. subst vsr.
      destruct (match_pats_var_at 0 _ _ _ _ _ Hrm eq_refl) as [ridv [Hv0 Hl1]].
      cbn [nth_error] in Hv0. injection Hv0 as <-.
      pose proof (Hrext rid rid1 Hb Hl1) as HridE'.
      apply orb_true_iff in Hds as [Hsp | Hsn].
      * apply existsb_exists in Hsp as [l [Hl Hc]].
        destruct l as [r [|[rid'| | ] [|[| |[| |z| | | | | | ]] [|[| |[| | |s'| | | | | ]] [|? ?]]]]| | | |]; try discriminate.
        apply andb_true_iff in Hc as [Hc Ens]. apply andb_true_iff in Hc as [Hc Ez]. apply andb_true_iff in Hc as [Er Erid'].
        apply String.eqb_eq in Er. apply String.eqb_eq in Erid'. apply Z.eqb_eq in Ez. subst.
        destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vss [E0s [E1s [Hsfd [Hsm Hsext]]]]].
        pose proof (Hdi _ Hsfd (or_intror eq_refl)) as Hsfi.
        destruct (Hsty _ Hsfi eq_refl) as [rid2 [pos2 [s2 Evss]]]. cbn [snd] in Evss. subst vss.
        destruct (match_pats_var_at 0 _ _ _ _ _ Hsm eq_refl) as [ridvs [Hsv0 Hsl1]].
        pose proof (match_pats_const_at 1 _ _ _ _ _ Hsm eq_refl) as Hsm1.
        pose proof (match_pats_const_at 2 _ _ _ _ _ Hsm eq_refl) as Hsm2.
        cbn [nth_error] in Hsv0, Hsm1, Hsm2. injection Hsv0 as <-. injection Hsm1 as ->. injection Hsm2 as ->.
        pose proof (Hsext rid rid2 Hb Hsl1) as HridEs'. rewrite HridE' in HridEs'. injection HridEs' as <-.
        pose proof (Hsuniq _ _ Hsfi Hsfi1 eq_refl eq_refl eq_refl) as Heqs.
        injection Heqs as ->. rewrite String.eqb_refl in Ens. discriminate.
      * exact (req_seg_match_seg0_neg_absurd d inputs ls E E' rid rid1 s Hid Hsfi1 Hb Hin HridE' (seg0_neg_for_in rid ls Hsn)).
  - (* RCSeg0 m None *)
    unfold input_route_tag in Hmc.
    destruct (find_request inputs) as [[[rid1 m1] p1]|] eqn:Efr; [| discriminate].
    apply andb_true_iff in Hmc as [Em Es]. apply String.eqb_eq in Em. apply opt_str_eqb_eq in Es. subst m1.
    pose proof (find_request_in inputs rid1 m p1 Efr) as Hrfi1.
    apply orb_true_iff in Hdead as [Hdm | Hds].
    + apply existsb_exists in Hdm as [l [Hl Hc]].
      destruct l as [r [|p0 [|[| |[| | |m'| | | | | ]] [|p2 [|? ?]]]]| | | |]; try discriminate.
      apply andb_true_iff in Hc as [Er Enm]. apply String.eqb_eq in Er. subst r.
      destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vs [E0 [E1 [Hfd [Hm _]]]]].
      pose proof (Hruniq _ _ (Hdi _ Hfd (or_introl eq_refl)) Hrfi1 eq_refl eq_refl) as Heq.
      injection Heq as Evs. subst vs.
      pose proof (match_pats_const_at 1 _ _ _ _ _ Hm eq_refl) as H1. cbn [nth_error] in H1.
      injection H1 as ->. rewrite String.eqb_refl in Enm. discriminate.
    + destruct (req_rid_var ls) as [rid|] eqn:Erid; [| discriminate].
      apply andb_true_iff in Hds as [Hb Hds]. apply negb_true_iff in Hb.
      destruct (req_rid_var_in ls rid Erid) as [rp1 [rp2 Hrlit]].
      destruct (eval_body_pos_witness d ls _ _ E E' Hin Hrlit) as [vsr [E0r [E1r [Hrfd [Hrm Hrext]]]]].
      pose proof (Hruniq _ _ (Hdi _ Hrfd (or_introl eq_refl)) Hrfi1 eq_refl eq_refl) as Heqr.
      injection Heqr as Evsr. subst vsr.
      destruct (match_pats_var_at 0 _ _ _ _ _ Hrm eq_refl) as [ridv [Hv0 Hl1]].
      cbn [nth_error] in Hv0. injection Hv0 as <-.
      pose proof (Hrext rid rid1 Hb Hl1) as HridE'.
      apply existsb_exists in Hds as [l [Hl Hc]].
      destruct l as [r [|[rid'| | ] [|[| |[| |z| | | | | | ]] [|p2 [|? ?]]]]| | | |]; try discriminate.
      apply andb_true_iff in Hc as [Hc Ez]. apply andb_true_iff in Hc as [Er Erid'].
      apply String.eqb_eq in Er. apply String.eqb_eq in Erid'. apply Z.eqb_eq in Ez. subst.
      destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vss [E0s [E1s [Hsfd [Hsm Hsext]]]]].
      pose proof (Hdi _ Hsfd (or_intror eq_refl)) as Hsfi.
      destruct (Hsty _ Hsfi eq_refl) as [rid2 [pos2 [s2 Evss]]]. cbn [snd] in Evss. subst vss.
      destruct (match_pats_var_at 0 _ _ _ _ _ Hsm eq_refl) as [ridvs [Hsv0 Hsl1]].
      pose proof (match_pats_const_at 1 _ _ _ _ _ Hsm eq_refl) as Hsm1.
      cbn [nth_error] in Hsv0, Hsm1. injection Hsv0 as <-. injection Hsm1 as ->.
      pose proof (Hsext rid rid2 Hb Hsl1) as HridEs'. rewrite HridE' in HridEs'. injection HridEs' as <-.
      exact (find_seg0_none rid1 inputs Hsty (eq_sym Es) s2 Hsfi).
  - (* RCOther cs *)
    unfold input_route_tag in Hmc.
    destruct (find_request inputs) as [[[rid1 m1] p1]|] eqn:Efr; [| discriminate].
    apply existsb_exists in Hdead as [c' [Hc' Hreq]].
    rewrite forallb_forall in Hmc. specialize (Hmc c' Hc').
    apply negb_true_iff in Hmc.
    pose proof (body_requires_case_sound d inputs c' ls E E'
                  (conj Hrty (conj Hruniq (conj Hsty Hsuniq))) Hdi Hid Hin Hreq) as Hm'.
    congruence.
Qed.

Lemma has_pos_rel_empty : forall d x ls E,
  (forall f, In f d -> fst f <> x) ->
  has_pos_rel x ls = true ->
  eval_body d ls E = [].
Proof.
  intros d x ls E Hno Hpos.
  destruct (eval_body d ls E) as [|E' rest] eqn:Eev; [reflexivity |].
  exfalso. assert (Hin : In E' (eval_body d ls E)) by (rewrite Eev; left; reflexivity).
  unfold has_pos_rel in Hpos. apply existsb_exists in Hpos as [l [Hl Hr]].
  destruct l as [r ps | | | |]; try discriminate. apply String.eqb_eq in Hr. subst r.
  destruct (eval_body_pos_witness d ls _ _ E E' Hin Hl) as [vs [E0 [E1 [Hfd _]]]].
  exact (Hno _ Hfd eq_refl).
Qed.

Lemma apply_rule_nil_body : forall d r,
  eval_body d (body r) [] = [] -> apply_rule d r = [].
Proof.
  intros d r Hev.
  assert (Hsols : sols d r = []).
  { destruct (sols d r) as [|E rest] eqn:Es; [reflexivity |].
    exfalso. assert (Hin : In E (eval_body d (body r) [])).
    { apply sols_iff. rewrite Es. left. reflexivity. }
    rewrite Hev in Hin. exact Hin. }
  unfold apply_rule, apply_plain, apply_agg, agg_pairs. rewrite Hsols.
  destruct (ragg r); reflexivity.
Qed.

Lemma rule_dead_empty : forall d inputs dead c r,
  req_seg_db inputs ->
  (forall f, In f d -> fst f = "request"%string \/ fst f = "segment"%string -> In f inputs) ->
  (forall f, In f inputs -> In f d) ->
  (forall f, In f d -> ~ In (fst f) dead) ->
  matches_case c inputs = true ->
  rule_dead dead c r = true ->
  apply_rule d r = [].
Proof.
  intros d inputs dead c r Hreq Hdi Hid Hnd Hmc Hd.
  apply apply_rule_nil_body. unfold rule_dead in Hd.
  apply orb_true_iff in Hd as [Hdead | Hbody].
  - apply existsb_exists in Hdead as [x [Hx Hpos]].
    eapply has_pos_rel_empty; [| exact Hpos]. intros f Hf Ef. exact (Hnd f Hf (eq_ind_r (fun y => In y dead) Hx Ef)).
  - exact (body_dead_case_empty d inputs c (body r) [] Hreq Hdi Hid Hmc Hbody).
Qed.

Lemma apply_rule_head : forall d r f, In f (apply_rule d r) -> fst f = head r.
Proof.
  intros d r f Hf. unfold apply_rule, apply_plain, apply_agg, apply_agg_ps in Hf.
  destruct (ragg r) as [e|].
  - destruct (agg_pairs d r e) as [|[k0 v0] ps]; [contradiction |].
    destruct (forallb (fun kv => vals_eqb (fst kv) k0) ((k0, v0) :: ps)).
    + destruct Hf as [<- | []]. reflexivity.
    + apply in_map_iff in Hf as [kvs [<- _]]. reflexivity.
  - apply in_flat_map in Hf as [E [_ Hf]]. destruct (eval_exprs E (head_args r)) as [vs|]; [| contradiction].
    destruct Hf as [<- | []]. reflexivity.
Qed.

Lemma filter_reads_own_false : forall (P : rule -> bool) rs,
  reads_own rs = false -> reads_own (filter P rs) = false.
Proof.
  intros P rs H. unfold reads_own in *. cbv zeta in *.
  destruct (existsb _ (filter P rs)) eqn:Ex; [| reflexivity].
  exfalso. apply existsb_exists in Ex as [r [Hr Hl]].
  apply filter_In in Hr as [Hr _]. apply existsb_exists in Hl as [l [Hl Hm]].
  assert (Ht : existsb (fun r0 => existsb (fun l0 =>
    match l0 with LPos x _ | LNeg x _ => mem x (heads rs) | _ => false end) (body r0)) rs = true).
  { apply existsb_exists. exists r. split; [exact Hr |].
    apply existsb_exists. exists l. split; [exact Hl |].
    destruct l as [x ps | x ps | | |]; try discriminate;
      (apply mem_iff in Hm; apply mem_iff; unfold heads in *;
       apply in_map_iff in Hm as [r1 [<- Hr1]]; apply filter_In in Hr1 as [Hr1 _];
       apply in_map, Hr1). }
  congruence.
Qed.

Lemma apply_all_filter_dead : forall d rs dead c inputs acc,
  StronglySorted flt acc ->
  req_seg_db inputs ->
  (forall f, In f d -> fst f = "request"%string \/ fst f = "segment"%string -> In f inputs) ->
  (forall f, In f inputs -> In f d) ->
  (forall f, In f d -> ~ In (fst f) dead) ->
  matches_case c inputs = true ->
  apply_all d (filter (fun r => negb (rule_dead dead c r)) rs) acc = apply_all d rs acc.
Proof.
  intros d rs dead c inputs acc Sa Hreq Hdi Hid Hnd Hmc.
  apply apply_all_ext; [exact Sa |].
  intros x. rewrite !in_flat_map. split.
  - intros [r [Hr Hx]]. apply filter_In in Hr as [Hr _]. exists r. split; assumption.
  - intros [r [Hr Hx]]. exists r. split; [| exact Hx]. apply filter_In. split; [exact Hr |].
    destruct (rule_dead dead c r) eqn:Ed; [| reflexivity].
    rewrite (rule_dead_empty d inputs dead c r Hreq Hdi Hid Hnd Hmc Ed) in Hx. contradiction.
Qed.

Lemma apply_all_preserves_heads : forall src rs acc d' ch (P : rel -> Prop),
  apply_all src rs acc = (d', ch) ->
  (forall f, In f acc -> P (fst f)) ->
  (forall r, In r rs -> P (head r)) ->
  forall f, In f d' -> P (fst f).
Proof.
  intros src rs acc d' ch P Heq Hacc Hrs f Hf.
  destruct (apply_all_spec src rs acc) as [HI _]. rewrite Heq in HI. cbn [fst] in HI.
  apply HI in Hf as [Hf | Hf].
  - exact (Hacc f Hf).
  - apply in_flat_map in Hf as [r [Hr Hfr]]. rewrite (apply_rule_head src r f Hfr). exact (Hrs r Hr).
Qed.

Lemma apply_all_monotone_in : forall src rs acc d' ch f,
  apply_all src rs acc = (d', ch) -> In f acc -> In f d'.
Proof.
  intros src rs acc d' ch f Heq Hf.
  destruct (apply_all_spec src rs acc) as [HI _]. rewrite Heq in HI. cbn [fst] in HI.
  apply HI. left. exact Hf.
Qed.

Lemma saturate_ref_prune_nonrec : forall fuel rs dead c inputs d,
  StronglySorted flt d ->
  reads_own rs = false ->
  req_seg_db inputs ->
  (forall f, In f d -> fst f = "request"%string \/ fst f = "segment"%string -> In f inputs) ->
  (forall f, In f inputs -> In f d) ->
  (forall f, In f d -> ~ In (fst f) dead) ->
  matches_case c inputs = true ->
  saturate_ref fuel (filter (fun r => negb (rule_dead dead c r)) rs) d = saturate_ref fuel rs d.
Proof.
  intros [|n] rs dead c inputs d Sd Hnr Hreq Hdi Hid Hnd Hmc; [reflexivity |].
  cbn [saturate_ref].
  rewrite Hnr, (filter_reads_own_false _ rs Hnr).
  rewrite (apply_all_filter_dead d rs dead c inputs d Sd Hreq Hdi Hid Hnd Hmc).
  destruct (apply_all d rs d) as [d' ch]. reflexivity.
Qed.

Lemma prune_strata_nonrec_ok : forall fuel ss live dead c inputs d,
  StronglySorted flt d ->
  forallb (fun rs => negb (reads_own rs)) ss = true ->
  req_seg_db inputs ->
  (forall f, In f d -> fst f = "request"%string \/ fst f = "segment"%string -> In f inputs) ->
  (forall f, In f inputs -> In f d) ->
  (forall f, In f d -> In (fst f) live) ->
  (forall f, In f d -> ~ In (fst f) dead) ->
  (forall rs r, In rs ss -> In r rs -> head r <> "request"%string /\ head r <> "segment"%string) ->
  (forall rs r, In rs ss -> In r rs -> ~ In (head r) dead) ->
  matches_case c inputs = true ->
  let '(ss', dead') := prune_strata live dead c ss in
  run_strata fuel ss' d = run_strata fuel ss d /\
  forall d', run_strata fuel ss d = Some d' ->
    (forall f, In f d' -> fst f = "request"%string \/ fst f = "segment"%string -> In f inputs) /\
    (forall f, In f inputs -> In f d') /\
    (forall f, In f d' -> ~ In (fst f) dead').
Proof.
  intros fuel. induction ss as [|rs rest IH]; intros live dead c inputs d Sd Hnr Hreq Hdi Hid Hlive Hnd Hnrs Hnhd Hmc.
  - cbn [prune_strata run_strata]. split; [reflexivity |]. intros d' H. injection H as <-. repeat split; assumption.
  - cbn [forallb] in Hnr. apply andb_true_iff in Hnr as [Hnr1 Hnr2]. apply negb_true_iff in Hnr1.
    cbn [prune_strata].
    set (rs' := filter (fun r => negb (rule_dead dead c r)) rs).
    set (live' := map head rs' ++ live).
    set (newly_dead := filter (fun h => negb (mem h live') && negb (rel_defined_in h rest)) (uniq (map head rs))).
    destruct (prune_strata live' (newly_dead ++ dead) c rest) as [rest' dead'] eqn:Epr.
    assert (Hsat : saturate fuel rs' d = saturate fuel rs d).
    { rewrite !saturate_eq. exact (saturate_ref_prune_nonrec fuel rs dead c inputs d Sd Hnr1 Hreq Hdi Hid Hnd Hmc). }
    cbn [run_strata]. rewrite Hsat.
    destruct (saturate fuel rs d) as [d1|] eqn:Esat; [| split; [reflexivity | intros; discriminate]].
    rewrite saturate_eq in Esat.
    assert (Hd1_sorted : StronglySorted flt d1) by exact (Safety.saturate_ref_sorted fuel rs d d1 Sd Esat).
    destruct fuel as [|n]; [cbn in Esat; discriminate |].
    cbn [saturate_ref] in Esat. rewrite Hnr1 in Esat. cbn [negb] in Esat.
    rewrite <- (apply_all_filter_dead d rs dead c inputs d Sd Hreq Hdi Hid Hnd Hmc) in Esat.
    fold rs' in Esat.
    destruct (apply_all d rs' d) as [d1' ch] eqn:Eaa. cbn in Esat. injection Esat as ->.
    assert (Hdi1 : forall f, In f d1 -> fst f = "request"%string \/ fst f = "segment"%string -> In f inputs).
    { intros f Hf Hk. destruct (apply_all_spec d rs' d) as [HI _]. rewrite Eaa in HI. cbn [fst] in HI.
      apply HI in Hf as [Hf | Hf]; [exact (Hdi f Hf Hk) |].
      apply in_flat_map in Hf as [r [Hr Hfr]]. apply filter_In in Hr as [Hr _].
      rewrite (apply_rule_head d r f Hfr) in Hk.
      destruct (Hnrs rs r (or_introl eq_refl) Hr) as [H1 H2]. destruct Hk; contradiction. }
    assert (Hid1 : forall f, In f inputs -> In f d1)
      by (intros f Hf; exact (apply_all_monotone_in d rs' d d1 ch f Eaa (Hid f Hf))).
    assert (Hlive1 : forall f, In f d1 -> In (fst f) live').
    { eapply apply_all_preserves_heads with (P := fun x => In x live');
        [exact Eaa | intros f Hf; apply in_or_app; right; exact (Hlive f Hf) |].
      intros r Hr. apply in_or_app; left; apply in_map, Hr. }
    assert (Hnd1 : forall f, In f d1 -> ~ In (fst f) (newly_dead ++ dead)).
    { intros f Hf Hin. apply in_app_or in Hin as [Hnew | Hold].
      - apply filter_In in Hnew as [_ Hfl]. apply andb_true_iff in Hfl as [Hnl _].
        apply negb_true_iff in Hnl. apply Hlive1 in Hf.
        assert (Hm : mem (fst f) live' = true) by (apply mem_iff; exact Hf). congruence.
      - revert Hold. eapply apply_all_preserves_heads with (P := fun x => ~ In x dead);
          [exact Eaa | exact Hnd | | exact Hf].
        intros r Hr. apply filter_In in Hr as [Hr _]. exact (Hnhd rs r (or_introl eq_refl) Hr). }
    assert (Hnhd_rest : forall rs0 r0, In rs0 rest -> In r0 rs0 -> ~ In (head r0) (newly_dead ++ dead)).
    { intros rs0 r0 Hrs0 Hr0 Hin. apply in_app_or in Hin as [Hnew | Hold].
      - apply filter_In in Hnew as [_ Hfl]. apply andb_true_iff in Hfl as [_ Hndef].
        apply negb_true_iff in Hndef.
        assert (Hdef : rel_defined_in (head r0) rest = true).
        { unfold rel_defined_in. apply existsb_exists. exists rs0. split; [exact Hrs0 |].
          apply existsb_exists. exists r0. split; [exact Hr0 | apply String.eqb_refl]. }
        congruence.
      - exact (Hnhd rs0 r0 (or_intror Hrs0) Hr0 Hold). }
    specialize (IH live' (newly_dead ++ dead) c inputs d1 Hd1_sorted Hnr2 Hreq Hdi1 Hid1 Hlive1 Hnd1
                  (fun rs0 r0 Hrs0 Hr0 => Hnrs rs0 r0 (or_intror Hrs0) Hr0) Hnhd_rest Hmc).
    rewrite Epr in IH. destruct IH as [Hrun Hpost].
    split; [exact Hrun | exact Hpost].
Qed.

Lemma find_decl_in_names : forall D r d,
  find_decl D r = Some d -> In r (map rname D).
Proof.
  induction D as [|x D IH]; intros r d H; cbn [find_decl] in H; [discriminate |].
  destruct (String.eqb (rname x) r) eqn:Er.
  - apply String.eqb_eq in Er. subst r. left. reflexivity.
  - right. exact (IH r d H).
Qed.

Lemma wf_prog_now_heads_not_req_seg : forall p rs r,
  wf_prog p = true ->
  req_seg_input_decls (decls p) = true ->
  In rs (strata p) ->
  In r rs ->
  head r <> "request"%string /\ head r <> "segment"%string.
Proof.
  intros p rs r Hwf Hri Hrs Hr.
  unfold wf_prog in Hwf.
  apply andb_true_iff in Hwf as [Hwf _]. apply andb_true_iff in Hwf as [Hwf _].
  apply andb_true_iff in Hwf as [Hwf _]. apply andb_true_iff in Hwf as [Hchk Hnow].
  assert (Hrc : In r (concat (strata p))) by (apply in_concat; exists rs; split; assumption).
  rewrite forallb_forall in Hchk, Hnow.
  specialize (Hchk r Hrc). specialize (Hnow r Hrc).
  unfold check_rule in Hchk.
  destruct (find_decl (decls p) (head r)) as [d|] eqn:Efd; [| discriminate].
  destruct (check_body (decls p) [] (body r)); [| discriminate].
  apply andb_true_iff in Hchk as [Hro _].
  destruct (rwhen r); [| discriminate].
  cbn [head_role_ok] in Hro.
  unfold req_seg_input_decls in Hri. apply andb_true_iff in Hri as [Hreq Hseg].
  split; intro E; rewrite E in Efd; [rewrite Efd in Hreq | rewrite Efd in Hseg];
    destruct (rrole d); discriminate.
Qed.

Lemma add_facts_in_iff : forall inputs s f,
  In f (add_facts inputs s) <-> In f inputs \/ In f s.
Proof.
  intros inputs s f. split; [apply in_add_facts | intros [H | H]; [apply add_facts_in | apply add_facts_keep]; exact H].
Qed.

Theorem prune_prog_tick : forall fuel p s inputs c,
  wf_prog p = true ->
  forallb (fun rs => negb (reads_own rs)) (strata p) = true ->
  StronglySorted flt s ->
  (forall f, In f s -> exists d, find_decl (decls p) (fst f) = Some d /\ rrole d = State) ->
  (forall f, In f inputs -> exists d, find_decl (decls p) (fst f) = Some d /\ rrole d = Input) ->
  req_seg_db inputs ->
  matches_case c inputs = true ->
  tick fuel (prune_prog c p) s inputs = tick fuel p s inputs.
Proof.
  intros fuel p s inputs c Hwf Hnr Ss Hs Hin Hreq Hmc.
  unfold prune_prog. destruct (req_seg_input_decls (decls p)) eqn:Hri; [| reflexivity].
  rewrite !tick_eq.
  set (d0 := add_facts inputs s).
  assert (Sd0 : StronglySorted flt d0) by (apply add_facts_sorted; exact Ss).
  assert (Hdi0 : forall f, In f d0 -> fst f = "request"%string \/ fst f = "segment"%string -> In f inputs).
  { intros f Hf Hk. apply add_facts_in_iff in Hf as [Hf | Hf]; [exact Hf |].
    destruct (Hs f Hf) as [d [Efd Hro]].
    unfold req_seg_input_decls in Hri. apply andb_true_iff in Hri as [Hrq Hsg].
    destruct Hk as [Hk | Hk]; rewrite Hk in Efd; [rewrite Efd in Hrq | rewrite Efd in Hsg];
      rewrite Hro in *; discriminate. }
  assert (Hid0 : forall f, In f inputs -> In f d0)
    by (intros f Hf; apply add_facts_in_iff; left; exact Hf).
  assert (Hlive0 : forall f, In f d0 -> In (fst f) (base_rels (decls p))).
  { intros f Hf. unfold base_rels. apply filter_In.
    apply add_facts_in_iff in Hf as [Hf | Hf].
    - destruct (Hin f Hf) as [d [Efd Hro]]. split; [eapply find_decl_in_names; exact Efd | rewrite Efd, Hro; reflexivity].
    - destruct (Hs f Hf) as [d [Efd Hro]]. split; [eapply find_decl_in_names; exact Efd | rewrite Efd, Hro; reflexivity]. }
  assert (Hnd0 : forall f, In f d0 -> ~ In (fst f) []) by (intros f _ H; exact H).
  assert (Hnhd0 : forall rs r, In rs (strata p) -> In r rs -> ~ In (head r) []) by (intros rs r _ _ H; exact H).
  pose proof (prune_strata_nonrec_ok fuel (strata p) (base_rels (decls p)) [] c inputs d0
                Sd0 Hnr Hreq Hdi0 Hid0 Hlive0 Hnd0
                (fun rs r Hrs Hr => wf_prog_now_heads_not_req_seg p rs r Hwf Hri Hrs Hr)
                Hnhd0 Hmc) as Hpr.
  destruct (prune_strata (base_rels (decls p)) [] c (strata p)) as [ss' dead] eqn:Epr.
  cbn [strata decls next_rules]. destruct Hpr as [Hrun Hpost].
  fold d0. rewrite Hrun.
  destruct (run_strata fuel (strata p) d0) as [d|] eqn:Ers; [| reflexivity].
  destruct (Hpost d eq_refl) as [Hdi [Hid Hnd]].
  rewrite (apply_all_filter_dead d (next_rules p) dead c inputs [] ltac:(constructor) Hreq Hdi Hid Hnd Hmc).
  reflexivity.
Qed.

(** Headline semantics theorem: dispatching any tick to the matching
    specialized and statically reordered program computes the exact same
    [Rules.tick] as the original program. *)
Theorem routed_tick_eq : forall fuel p s inputs cs,
  wf_prog p = true ->
  forallb (fun rs => negb (reads_own rs)) (strata p) = true ->
  StronglySorted flt s ->
  (forall f, In f s -> exists d, find_decl (decls p) (fst f) = Some d /\ rrole d = State) ->
  (forall f, In f inputs -> exists d, find_decl (decls p) (fst f) = Some d /\ rrole d = Input) ->
  req_seg_db inputs ->
  tick fuel (case_prog (pick_case (full_cases cs) inputs) p) s inputs = tick fuel p s inputs.
Proof.
  intros fuel p s inputs cs Hwf Hnr Ss Hs Hin Hreq.
  unfold case_prog.
  rewrite tick_ord_prog by exact Ss.
  apply prune_prog_tick; try assumption.
  apply pick_full_case_matches.
Qed.

(** ** Routed worst-case tick bound (MAX across mutually exclusive routes) *)

Local Open Scope N_scope.

(** For each route case [c], choose the cheaper of the route-pruned program
    [prune_prog c p] and its statically reordered form [ord_prog (prune_prog c p)].
    Both compute the exact [Rules.tick] of [p] on matching inputs, so choosing the
    smaller cost bound strictly dominates both without ever regressing from
    heuristic reordering. *)
Definition use_ord_for (p : prog) (keys : list (rel * list nat)) (lims : list (rel * nat * nat))
    (caps : list (rel * nat)) (S Nin Nst Zl : N) (c : rcase) : bool :=
  let p0 := prune_prog c p in
  let p1 := ord_prog p0 in
  let cp0 := cplan_of p0 in
  let sg0 := sandbox_symbols cp0 keys lims caps S Nin Nst Zl in
  let cp1 := cplan_of p1 in
  let sg1 := sandbox_symbols cp1 keys lims caps S Nin Nst Zl in
  sandbox_ok cp1 keys lims caps sg1 &&
  (negb (sandbox_ok cp0 keys lims caps sg0) || (sandbox_W cp1 keys lims sg1 <? sandbox_W cp0 keys lims sg0)).

Global Strategy opaque [use_ord_for].

Definition case_prog_for (p : prog) (keys : list (rel * list nat)) (lims : list (rel * nat * nat))
    (caps : list (rel * nat)) (S Nin Nst Zl : N) (c : rcase) : prog :=
  if use_ord_for p keys lims caps S Nin Nst Zl c
  then ord_prog (prune_prog c p)
  else prune_prog c p.

Lemma case_prog_for_tick : forall fuel p keys lims caps S Nin Nst Zl s inputs cs,
  wf_prog p = true ->
  forallb (fun rs => negb (reads_own rs)) (strata p) = true ->
  StronglySorted flt s ->
  (forall f, In f s -> exists d, find_decl (decls p) (fst f) = Some d /\ rrole d = State) ->
  (forall f, In f inputs -> exists d, find_decl (decls p) (fst f) = Some d /\ rrole d = Input) ->
  req_seg_db inputs ->
  tick fuel (case_prog_for p keys lims caps S Nin Nst Zl (pick_case (full_cases cs) inputs)) s inputs =
  tick fuel p s inputs.
Proof.
  intros fuel p keys lims caps S Nin Nst Zl s inputs cs Hwf Hnr Ss Hs Hin Hreq.
  unfold case_prog_for.
  destruct (use_ord_for p keys lims caps S Nin Nst Zl (pick_case (full_cases cs) inputs)).
  - rewrite tick_ord_prog by exact Ss.
    apply prune_prog_tick; try assumption. apply pick_full_case_matches.
  - apply prune_prog_tick; try assumption. apply pick_full_case_matches.
Qed.

Definition case_W (p : prog) (keys : list (rel * list nat)) (lims : list (rel * nat * nat))
    (caps : list (rel * nat)) (S Nin Nst Zl : N) (c : rcase) : N :=
  let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
  let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
  sandbox_W cp keys lims sg.

Definition routed_ok (p : prog) (keys : list (rel * list nat)) (lims : list (rel * nat * nat))
    (caps : list (rel * nat)) (S Nin Nst Zl : N) (cs : list rcase) : bool :=
  forallb (fun c =>
    let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
    let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
    sandbox_ok cp keys lims caps sg) (full_cases cs).

Definition routed_W (p : prog) (keys : list (rel * list nat)) (lims : list (rel * nat * nat))
    (caps : list (rel * nat)) (S Nin Nst Zl : N) (cs : list rcase) : N :=
  fold_left N.max
    (map (fun c =>
      let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
      let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
      sandbox_W cp keys lims sg) (full_cases cs)) 0.

Lemma fold_left_max_ge_init : forall l acc, acc <= fold_left N.max l acc.
Proof.
  induction l as [|x r IH]; intros acc; cbn [fold_left]; [lia |].
  specialize (IH (N.max acc x)). lia.
Qed.

Lemma fold_left_max_ge_in : forall l acc x, In x l -> x <= fold_left N.max l acc.
Proof.
  induction l as [|y r IH]; intros acc x Hin; [contradiction |].
  cbn [fold_left]. destruct Hin as [-> | Hin].
  - pose proof (fold_left_max_ge_init r (N.max acc x)). lia.
  - exact (IH (N.max acc y) x Hin).
Qed.

Lemma case_W_le_routed_W : forall p keys lims caps S Nin Nst Zl cs c,
  In c (full_cases cs) ->
  let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
  let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
  sandbox_W cp keys lims sg <= routed_W p keys lims caps S Nin Nst Zl cs.
Proof.
  intros p keys lims caps S Nin Nst Zl cs c Hc.
  unfold routed_W. apply fold_left_max_ge_in.
  exact (in_map (fun c0 =>
    let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c0) in
    let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
    sandbox_W cp keys lims sg) (full_cases cs) c Hc).
Qed.

(** Headline cost theorem: every tick on a route-specialized program finishes
    within [routed_W] (the MAX over mutually exclusive route cases, taking
    the tighter of pruned vs statically reordered per case) and computes the
    exact [Rules.tick] of [p]. *)
Theorem routed_sandbox_tick : forall p keys lims caps S Nin Nst Zl cs fuel s inputs,
  wf_prog p = true ->
  forallb (fun rs => negb (reads_own rs)) (strata p) = true ->
  StronglySorted flt s ->
  (forall f, In f s -> exists d, find_decl (decls p) (fst f) = Some d /\ rrole d = State) ->
  (forall f, In f inputs -> exists d, find_decl (decls p) (fst f) = Some d /\ rrole d = Input) ->
  req_seg_db inputs ->
  routed_ok p keys lims caps S Nin Nst Zl cs = true ->
  let c := pick_case (full_cases cs) inputs in
  let p_c := case_prog_for p keys lims caps S Nin Nst Zl c in
  let cp_c := cplan_of p_c in
  let sg_c := sandbox_symbols cp_c keys lims caps S Nin Nst Zl in
  let i_c := ist_new_with false (Datatypes.S fuel) p_c s in
  state_okb cp_c keys lims caps sg_c s = true ->
  inputs_okb cp_c keys lims sg_c inputs = true ->
  (fast_path_c i_c inputs <= N.to_nat (routed_W p keys lims caps S Nin Nst Zl cs))%nat /\
  (fast_path i_c inputs = true ->
   (ist_tick_c i_c inputs <= N.to_nat (routed_W p keys lims caps S Nin Nst Zl cs))%nat /\
   exists i' adds dels outs,
     ist_tick i_c inputs = Some (i', adds, dels, outs) /\
     tick (Datatypes.S fuel) p s inputs = Some (ist_db i', outs) /\
     (commit_okb cp_c keys lims caps sg_c (ist_db i') adds = true ->
      IB cp_c keys lims caps (toNat sg_c) i')).
Proof.
  intros p keys lims caps S Nin Nst Zl cs fuel s inputs Hwf Hnr Ss Hs Hin Hreq Hrok c p_c cp_c sg_c i_c Hstok Hinok.
  assert (Hcin : In c (full_cases cs)) by apply pick_full_case_in.
  assert (Hok : sandbox_ok cp_c keys lims caps sg_c = true).
  { unfold routed_ok in Hrok. rewrite forallb_forall in Hrok. exact (Hrok c Hcin). }
  assert (HleN : sandbox_W cp_c keys lims sg_c <= routed_W p keys lims caps S Nin Nst Zl cs).
  { exact (case_W_le_routed_W p keys lims caps S Nin Nst Zl cs c Hcin). }
  assert (Hteq : tick (Datatypes.S fuel) p_c s inputs = tick (Datatypes.S fuel) p s inputs).
  { exact (case_prog_for_tick (Datatypes.S fuel) p keys lims caps S Nin Nst Zl s inputs cs Hwf Hnr Ss Hs Hin Hreq). }
  clear Hrok Hcin Hwf Hnr Ss Hs Hin Hreq.
  clearbody p_c c.
  assert (Hle : (N.to_nat (sandbox_W cp_c keys lims sg_c) <= N.to_nat (routed_W p keys lims caps S Nin Nst Zl cs))%nat).
  { clearbody sg_c cp_c. clear -HleN. lia. }
  destruct (sandbox_new p_c keys lims caps sg_c fuel s Hstok) as [HIB Hids].
  destruct (sandbox_tick cp_c keys lims caps sg_c i_c inputs Hids Hok HIB Hinok) as [Hfc Hrun].
  split; [exact (Nat.le_trans _ _ _ Hfc Hle) |].
  intros Hfp. destruct (Hrun Hfp) as [Htc [i' [adds [dels [outs [Etick Hcom]]]]]].
  split; [exact (Nat.le_trans _ _ _ Htc Hle) |].
  exists i', adds, dels, outs. split; [exact Etick |]. split; [| exact Hcom].
  destruct (ist_new_with_spec false (Datatypes.S fuel) p_c s) as [Hiok [Hiprog [Hifuel [Hidb _]]]].
  pose proof (ist_tick_spec i_c inputs Hiok) as Hsp.
  rewrite Etick in Hsp. destruct Hsp as [Ht _].
  fold i_c in Hiprog, Hifuel, Hidb.
  rewrite Hiprog, Hifuel, Hidb in Ht.
  exact (eq_trans (eq_sym Hteq) Ht).
Qed.

