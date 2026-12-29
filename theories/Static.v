(** * Keys and answers, proved at compile time.

    [key R(cols)] says at most one [R] fact per value of [cols]; [answers
    request(rid) by response(rid)] says every request gets a response. The
    runtime can check these on every tick ([Outcomes.v]); this file proves
    them for every tick instead, before the program runs.

    The checker reasons about facts that must exist and facts that must not:
    a boolean atom [AE k] stands for "a fact matching query [k] exists in this
    tick", and its meaning comes from the tick's facts ([with_ex]). So the
    decision procedure of [Props.v] is used unchanged.

    For a key, two rules (or one rule twice) that produce facts with the same
    key are compared side by side, the second one's variables as [AW] atoms:
    from both bodies, the properties of what they read, the keys already
    known, [not] literals, and small rules fired forward (like
    [edited(x, y, z) :- edit(_, x, y, z, _)]), the two facts must be equal.

    Main results:
    - [strata_closed]: the facts of a tick are closed under the program's
      rules (every rule whose body holds has its head fact there).
    - [key_pair_sound]: what the pair check proves holds of the tick.
    - [tick_keys]: one tick, from a state with the state's keys, has the
      keys of views and outputs on its facts and the state's on its next
      state.
    - [reach_keys]: the same for every run of the platform: every reachable
      state has the state's keys (the initial state is checked, each tick
      keeps them), and every tick from one has the keys of views and
      outputs.
    - [enum_shape_unique], [same_pos_hyps_hold]: in [enumerate], a position
      determines its element, also across the two rules of a pair. *)

From Stdlib Require Import ZArith String Ascii List Bool Lia Arith.
From OC Require Import Types Order Expr Rules Safety Semantics Props Outcomes Protocol Platform Temporal.
Import ListNotations.
Open Scope list_scope.

(** ** The facts of a tick are closed under the rules *)

Lemma strata_model_framed : forall ss B M, strata_model ss B M ->
  forall f, M f -> B f \/ In (fst f) (flat_map heads ss).
Proof.
  intros ss B M H. induction H as [B M HS | s ss B M1 M Hl Hm IH]; intros f Hf.
  - left. apply HS, Hf.
  - destruct (IH f Hf) as [H1 | H1].
    + destruct Hl as [_ [_ [HF _]]]. destruct (HF f H1) as [H2 | H2]; [left; exact H2 |].
      right. simpl. apply in_or_app. left. exact H2.
    + right. simpl. apply in_or_app. right. exact H1.
Qed.

Lemma strat_ok_reads : forall s ss r, strat_ok (s :: ss) = true -> In r s ->
  forall x ps, (In (LPos x ps) (body r) \/ In (LNeg x ps) (body r)) -> ~ In x (flat_map heads ss).
Proof.
  intros s ss r Hs Hr x ps Hl Hin. simpl in Hs. apply andb_true_iff in Hs as [Hs _].
  rewrite forallb_forall in Hs. specialize (Hs r Hr). unfold strat_ok_rule in Hs.
  rewrite forallb_forall in Hs. apply mem_In in Hin.
  destruct Hl as [Hl | Hl]; specialize (Hs _ Hl); simpl in Hs;
    apply andb_true_iff in Hs as [Hs _]; rewrite Hin in Hs; discriminate.
Qed.

Theorem strata_closed : forall ss B M, strata_model ss B M -> strat_ok ss = true ->
  forall r f, In r (concat ss) -> consequence M r f -> M f.
Proof.
  intros ss B M H. induction H as [B M HS | s ss B M1 M Hl Hm IH]; intros Hok r f Hr Hc.
  - contradiction.
  - simpl in Hr. apply in_app_or in Hr as [Hr | Hr].
    + assert (HM1 : M1 f).
      { destruct Hl as [HB [HC [HF Hmin]]]. apply (HC r f Hr).
        eapply consequence_transfer; [| | | exact Hc].
        - intros x ps vs Hx Hf. destruct (strata_model_framed _ _ _ Hm _ Hf) as [H1 | H1]; [exact H1 |].
          exfalso. eapply (strat_ok_reads s ss r Hok Hr x ps); [left; exact Hx | exact H1].
        - intros x ps vs _ Hf. eapply strata_model_sub; eauto.
        - intros _ x ps vs Hx. split.
          + intros Hf. destruct (strata_model_framed _ _ _ Hm _ Hf) as [H1 | H1]; [exact H1 |].
            exfalso. eapply (strat_ok_reads s ss r Hok Hr x ps); [exact Hx | exact H1].
          + intros Hf. eapply strata_model_sub; eauto. }
      eapply strata_model_sub; eauto.
    + simpl in Hok. apply andb_true_iff in Hok as [_ Hok]. eapply IH; eauto.
Qed.

(** ** Facts asked about *)

(** [(R, args)]: is there an [R] fact whose columns are [args] ([None]: any)? *)
Definition query := (rel * list (option tm))%type.

Definition arg_ok (V : valuation) (a : option tm) (v : value) : bool :=
  match a with
  | None => true
  | Some t => match tsem V t with Some w => value_eqb w v | None => false end
  end.

Fixpoint args_ok (V : valuation) (args : list (option tm)) (vs : list value) : bool :=
  match args, vs with
  | [], [] => true
  | a :: args', v :: vs' => arg_ok V a v && args_ok V args' vs'
  | _, _ => false
  end.

Definition q_holds (V : valuation) (d : db) (q : query) : bool :=
  existsb (fun f => String.eqb (fst f) (fst q) && args_ok V (snd q) (snd f)) d.

(** Query arguments are atoms (never [AE]) or constants. *)
Definition simple (t : tm) : bool :=
  match t with TA (AE _) => false | TA _ | TC _ => true | _ => false end.

Definition q_simple (q : query) : bool :=
  forallb (fun a => match a with Some t => simple t | None => true end) (snd q).

(** Every [AE k] means query [k] in [d]; other atoms keep their values. *)
Definition with_ex (V0 : valuation) (d : db) (Qs : list query) : valuation :=
  fun a =>
    match a with
    | AE k => match nth_error Qs k with Some q => VBool (q_holds V0 d q) | None => VUnit end
    | _ => V0 a
    end.

Lemma simple_same : forall V0 d Qs t, simple t = true -> tsem (with_ex V0 d Qs) t = tsem V0 t.
Proof. intros V0 d Qs [[]| | | | | |] H; simpl in *; try discriminate; reflexivity. Qed.

Lemma args_ok_same : forall V0 d Qs args vs,
  forallb (fun a => match a with Some t => simple t | None => true end) args = true ->
  args_ok (with_ex V0 d Qs) args vs = args_ok V0 args vs.
Proof.
  intros V0 d Qs args. induction args as [|a args IH]; intros vs H; destruct vs; simpl in *; auto.
  apply andb_true_iff in H as [Ha H]. rewrite IH by exact H. f_equal.
  destruct a as [t|]; auto. unfold arg_ok. rewrite simple_same; auto.
Qed.

Lemma ae_true : forall V0 d Qs k q, nth_error Qs k = Some q ->
  q_holds V0 d q = true -> lit_holds (with_ex V0 d Qs) (LTrue (TA (AE k))).
Proof. intros V0 d Qs k q Hq H. simpl. rewrite Hq, H. reflexivity. Qed.

Lemma ae_false : forall V0 d Qs k q, nth_error Qs k = Some q ->
  q_holds V0 d q = false -> lit_holds (with_ex V0 d Qs) (LFalse (TA (AE k))).
Proof. intros V0 d Qs k q Hq H. simpl. rewrite Hq, H. reflexivity. Qed.

(** Equality of two atoms or constants is always a boolean. *)
Lemma eq_def : forall V a b, simple a = true -> simple b = true ->
  exists bb, tsem V (TBin OEq a b) = Some (VBool bb).
Proof.
  intros V [[]| | | | | |] [[]| | | | | |] Ha Hb; simpl in *; try discriminate; eexists; reflexivity.
Qed.

(** A disjunction of literals, as a formula. *)
Fixpoint hor (ls : list lit) (last : hf) : hf :=
  match ls with [] => last | l :: ls' => HO (HL l) (hor ls' last) end.

Fixpoint hand (ls : list lit) : hf :=
  match ls with [] => HT | l :: ls' => HA (HL l) (hand ls') end.

Lemma hor_holds : forall V ls last,
  (Exists (lit_holds V) ls \/ hf_holds V last) -> hf_holds V (hor ls last).
Proof.
  intros V ls. induction ls as [|l ls IH]; intros last H; simpl.
  - destruct H as [H | H]; [inversion H | exact H].
  - destruct H as [H | H]; [inversion H; subst; [left; assumption | right; apply IH; auto] |].
    right. apply IH. auto.
Qed.

Lemma hand_holds : forall V ls, Forall (lit_holds V) ls -> hf_holds V (hand ls).
Proof. intros V ls H. induction H; simpl; auto. Qed.

(** "If these pairs are equal, then the last formula": some pair differs, or
    the formula holds. *)
Definition implied (eqs : list (tm * tm)) (concl : hf) : hf :=
  hor (map (fun ab => LFalse (TBin OEq (fst ab) (snd ab))) eqs) concl.

Lemma implied_holds : forall V eqs concl,
  Forall (fun ab => simple (fst ab) = true /\ simple (snd ab) = true) eqs ->
  ((Forall (fun ab => tsem V (fst ab) = tsem V (snd ab)) eqs) -> hf_holds V concl) ->
  hf_holds V (implied eqs concl).
Proof.
  intros V eqs concl Hs H. unfold implied. apply hor_holds.
  revert H. induction Hs as [|[a b] eqs [Ha Hb] Hs IH]; intros H; simpl.
  - right. apply H. constructor.
  - simpl in Ha, Hb. destruct (eq_def V a b Ha Hb) as [[|] E].
    + assert (Hab : tsem V a = tsem V b).
      { simpl in E. destruct (tsem V a) as [va|], (tsem V b) as [vb|]; try discriminate.
        simpl in E. injection E as E. apply value_eqb_eq in E. subst. reflexivity. }
      destruct (IH (fun Hall => H (Forall_cons (a, b) Hab Hall))) as [H1 | H1].
      * left. apply Exists_cons_tl. exact H1.
      * right. exact H1.
    + left. apply Exists_cons_hd. exact E.
Qed.

(** ** What a body says, for either of two rules

    The same as [Props.body_hyps], with the rule's variables as [mkv] atoms
    ([AV] for the first rule of a pair, [AW] for the second). *)

Section Names.
Variable mkv : string -> atom.

Definition nmap : tmap := fun x => Some (TA (mkv x)).

Fixpoint pat_eqs_n (j i : nat) (ps : list pat) : list hf :=
  match ps with
  | [] => []
  | PVar x :: ps' => HL (LTrue (TBin OEq (TA (mkv x)) (TA (AF j i)))) :: pat_eqs_n j (S i) ps'
  | PConst c :: ps' => HL (LTrue (TBin OEq (TC c) (TA (AF j i)))) :: pat_eqs_n j (S i) ps'
  | PWild :: ps' => pat_eqs_n j (S i) ps'
  end.

Definition inst_hyps_n (I : props) (j : nat) (r : rel) (ps : list pat) : list hf :=
  pat_eqs_n j 0 ps ++ map (fun pr => pf_hyp (col_map (AF j) (pvars pr)) (pbody pr)) (props_of I r).

(** The dependency pass uses equal inputs to establish equal computed columns.
    Only variables and constants need explicit value equations in that pass. *)
Variable compact : bool.
Definition key_detail (e : expr) := negb compact || match e with EVar _ | EConst _ _ => true | _ => false end.
Definition key_term (e : expr) := if key_detail e then tr nmap e else None.
Arguments key_term : simpl never.
Lemma key_term_tr : forall e t, key_term e = Some t -> tr nmap e = Some t.
Proof. intros e t. unfold key_term. destruct (key_detail e); congruence. Qed.

Fixpoint body_hyps_n (I : props) (j : nat) (ls : list literal) : list hf :=
  match ls with
  | [] => []
  | LPos r ps :: ls' => inst_hyps_n I j r ps ++ body_hyps_n I (S j) ls'
  | LNeg _ _ :: ls' => body_hyps_n I j ls'
  | LBind x e :: ls' =>
      match key_term e with
      | Some t => HL (LTrue (TBin OEq (TA (mkv x)) t)) :: body_hyps_n I j ls'
      | None => body_hyps_n I j ls'
      end
  | LGuard e :: ls' =>
      if key_detail e then guard_hf nmap e :: body_hyps_n I j ls' else body_hyps_n I j ls'
  | LIn x e :: ls' =>
      if negb compact then
        in_const_hyps mkv x e
        ++ (if enum_nonneg_shape e then enum_pos_hyps mkv x ls' else [])
        ++ body_hyps_n I j ls'
      else body_hyps_n I j ls'
  end.

Fixpoint head_eqs_n (mkh : nat -> atom) (i : nat) (es : list expr) : list hf :=
  match es with
  | [] => []
  | e :: es' =>
      match key_term e with
      | Some t => HL (LTrue (TBin OEq (TA (mkh i)) t)) :: head_eqs_n mkh (S i) es'
      | None => head_eqs_n mkh (S i) es'
      end
  end.

Lemma nmap_agrees : forall s V,
  (forall x v, lookup s x = Some v -> V (mkv x) = v) -> agrees nmap s V.
Proof.
  intros s V Hs x v t Hx Hm. unfold nmap in Hm. inversion Hm; subst. simpl.
  rewrite (Hs x v Hx). reflexivity.
Qed.

Lemma pat_eqs_n_hold : forall V s j ps i vs,
  (forall x v, lookup s x = Some v -> V (mkv x) = v) ->
  (forall k, V (AF j (i + k)) = nth k vs VUnit) ->
  Forall2 (pmatch s) ps vs -> Forall (hf_holds V) (pat_eqs_n j i ps).
Proof.
  intros V s j ps i vs Hs Hf Hm. revert i Hf.
  induction Hm as [|p v ps vs Hp Hps IH]; intros i Hf; simpl; [constructor |].
  assert (Hv : V (AF j i) = v) by (rewrite <- (Nat.add_0_r i), Hf; reflexivity).
  assert (Hf' : forall k, V (AF j (S i + k)) = nth k vs VUnit).
  { intros k. rewrite Nat.add_succ_comm, Hf. reflexivity. }
  destruct p as [x| |c]; simpl in Hp.
  - constructor; [| apply IH; exact Hf'].
    simpl. rewrite (Hs x v Hp), Hv. simpl. rewrite value_eqb_refl. reflexivity.
  - apply IH. exact Hf'.
  - constructor; [| apply IH; exact Hf'].
    simpl. rewrite Hv, Hp. simpl. rewrite value_eqb_refl. reflexivity.
Qed.

Lemma body_hyps_n_hold : forall I V P Q s ls j,
  (forall x v, lookup s x = Some v -> V (mkv x) = v) ->
  (forall k r ps, nth_error (insts ls) k = Some (r, ps) ->
     exists vs, P (r, vs) /\ Forall2 (pmatch s) ps vs /\
                (forall i, V (AF (j + k) i) = nth i vs VUnit)) ->
  Forall (holds P s) ls -> body_inv I P Q s ls ->
  Forall (hf_holds V) (body_hyps_n I j ls).
Proof.
  intros I V P Q s ls. induction ls as [|l ls IH]; intros j Hs Hf Hall Hinv; simpl;
    [constructor |].
  inversion Hall as [|l' ls' Hl Hls]; subst.
  assert (Hinv' : body_inv I P Q s ls).
  { intros x ps vs Hin. apply Hinv. right. exact Hin. }
  destruct l as [r ps | r ps | x e | e | x e]; simpl in Hf.
  - apply Forall_app. split.
    + destruct (Hf 0 r ps eq_refl) as [vs [Hp [Hm Hc]]].
      rewrite Nat.add_0_r in Hc. unfold inst_hyps_n. apply Forall_app. split.
      * eapply pat_eqs_n_hold; eauto.
      * apply Forall_forall. intros h Hh. apply in_map_iff in Hh as [pr [<- Hpr]].
        apply props_of_In in Hpr.
        assert (Hi : inv_fact I Q (r, vs)) by (eapply Hinv; [left; reflexivity | eauto | eauto]).
        eapply pf_hyp_sound; [| exact (Hi pr Hpr)].
        apply (col_agrees V (AF j) (pvars pr) vs 0). exact Hc.
    + apply IH; auto. intros k r' ps' Hn.
      destruct (Hf (S k) r' ps' Hn) as [vs Hvs]. exists vs.
      rewrite Nat.add_succ_comm. exact Hvs.
  - apply IH; auto.
  - destruct Hl as [v [He Hx]].
    destruct (key_term e) as [t|] eqn:Ht; [constructor |]; auto. apply key_term_tr in Ht.
    simpl. rewrite (Hs x v Hx), (tr_sound e nmap s V t v (nmap_agrees s V Hs) Ht He).
    simpl. rewrite value_eqb_refl. reflexivity.
  - destruct (key_detail e); auto. constructor; auto; exact (guard_hf_sound e nmap s V (nmap_agrees s V Hs) Hl).
  - destruct (negb compact); [| apply IH; auto].
    apply Forall_app. split; [eapply in_const_hyps_hold; eauto |].
    apply Forall_app. split; [| apply IH; auto].
    destruct (enum_nonneg_shape e) eqn:Esh; [eapply enum_pos_hyps_hold; eauto | constructor].
Qed.

Lemma head_eqs_n_hold : forall mkh V s es i k,
  (forall x v, lookup s x = Some v -> V (mkv x) = v) ->
  eval_exprs s es = Some k ->
  (forall n, n < length k -> V (mkh (i + n)) = nth n k VUnit) ->
  Forall (hf_holds V) (head_eqs_n mkh i es).
Proof.
  intros mkh V s es. induction es as [|e es IH]; intros i k Hs He Hk; simpl; [constructor |].
  simpl in He. destruct (eval s e) as [v|] eqn:Hv; try discriminate.
  destruct (eval_exprs s es) as [k'|] eqn:Hk'; try discriminate. inversion He; subst k.
  assert (Hrest : Forall (hf_holds V) (head_eqs_n mkh (S i) es)).
  { apply (IH (S i) k'); auto. intros n Hn.
    rewrite Nat.add_succ_comm. apply (Hk (S n)). simpl. lia. }
  destruct (key_term e) as [t|] eqn:Ht; [constructor |]; auto. apply key_term_tr in Ht.
  simpl. rewrite (tr_sound e nmap s V t v (nmap_agrees s V Hs) Ht Hv).
  rewrite <- (Nat.add_0_r i), (Hk 0) by (simpl; lia). simpl. rewrite value_eqb_refl. reflexivity.
Qed.

(** The [not] literals of a body, as queries that must fail. *)
Definition pat_arg (p : pat) : option tm :=
  match p with
  | PVar x => Some (TA (mkv x))
  | PConst c => Some (TC c)
  | PWild => None
  end.

Fixpoint neg_queries (ls : list literal) : list query :=
  match ls with
  | [] => []
  | LNeg r ps :: ls' => (r, map pat_arg ps) :: neg_queries ls'
  | _ :: ls' => neg_queries ls'
  end.

End Names.

(** ** Facts that exist *)

(** The facts read by a body, with the values the rule matched. *)
Lemma insts_facts_len : forall P s ls, Forall (holds P s) ls ->
  exists fs, length fs = length (insts ls) /\
    forall k r ps, nth_error (insts ls) k = Some (r, ps) ->
      P (r, nth k fs []) /\ Forall2 (pmatch s) ps (nth k fs []).
Proof.
  intros P s ls H. induction H as [|l ls Hl Hls IH]; simpl.
  - exists []. split; [reflexivity |]. intros k r ps Hn. destruct k; discriminate.
  - destruct IH as [fs [Hlen IH]]. destruct l as [r ps | r ps | x e | e | x e]; try (exists fs; split; [exact Hlen | exact IH]).
    destruct Hl as [vs [Hf Hm]]. exists (vs :: fs). split; [simpl; f_equal; exact Hlen |].
    intros [|k] r' ps' Hn; simpl in Hn.
    + inversion Hn; subst. simpl. auto.
    + simpl. apply IH. exact Hn.
Qed.

(** ** Kinds of knowledge, and why each is true

    Facts read by the two bodies are numbered together ([all]); fact [j]'s
    column [i] is [AF j i]. Queries are numbered too; [AE k] is query [k]. *)

Definition numbered_from {A} (l : list A) : list (nat * A) := combine (seq 0 (length l)) l.

Lemma numbered_from_nth : forall {A} (l : list A) j x, In (j, x) (numbered_from l) -> nth_error l j = Some x.
Proof.
  intros A l. unfold numbered_from.
  assert (H : forall k j x, In (j, x) (combine (seq k (length l)) l) -> nth_error l (j - k) = Some x /\ k <= j).
  { induction l as [|y l IH]; intros k j x H; simpl in H; [contradiction |].
    destruct H as [H | H].
    - inversion H; subst. rewrite Nat.sub_diag. split; [reflexivity | lia].
    - destruct (IH (S k) j x H) as [H1 H2]. split; [| lia].
      replace (j - k) with (S (j - S k)) by lia. exact H1. }
  intros j x Hin. destruct (H 0 j x Hin) as [H1 _]. rewrite Nat.sub_0_r in H1. exact H1.
Qed.

Fixpoint pairs_of {A} (l : list A) : list (A * A) :=
  match l with
  | [] => []
  | x :: l' => map (fun y => (x, y)) l' ++ pairs_of l'
  end.

Lemma pairs_of_in : forall {A} (l : list A) a b, In (a, b) (pairs_of l) -> In a l /\ In b l.
Proof.
  intros A l. induction l as [|x l IH]; intros a b H; simpl in H; [contradiction |].
  apply in_app_or in H as [H | H].
  - apply in_map_iff in H as [y [E Hy]]. inversion E; subst. simpl. auto.
  - destruct (IH a b H). simpl. auto.
Qed.

(** *** Keys already known, among the facts read *)

Definition known_keys (K : list (rel * list nat)) (r : rel) : list (list nat) :=
  map snd (filter (fun k => String.eqb (fst k) r) K).

Definition col_pair (a b i : nat) : tm * tm := (TA (AF a i), TA (AF b i)).

Definition key_hyps (K : list (rel * list nat)) (all : list (rel * list pat)) : list hf :=
  flat_map (fun ab =>
    match ab with
    | ((a, (ra, psa)), (b, (rb, psb))) =>
        if String.eqb ra rb && Nat.eqb (length psa) (length psb) then
          map (fun ks => implied (map (col_pair a b) ks)
                           (hand (map (fun i => LTrue (TBin OEq (TA (AF a i)) (TA (AF b i)))) (seq 0 (length psa)))))
              (known_keys K ra)
        else []
    end) (pairs_of (numbered_from all)).

(** The facts the hypotheses are about: fact [j] of [all] is [nth j fs []],
    a fact of [d] matching its pattern. *)
Definition facts_ok (V : valuation) (d : db) (all : list (rel * list pat)) (fs : list (list value)) : Prop :=
  forall j r ps, nth_error all j = Some (r, ps) ->
    In (r, nth j fs []) d /\ length (nth j fs []) = length ps /\
    (forall i, V (AF j i) = nth i (nth j fs []) VUnit).

Lemma nth_eq_nth_error : forall (vs ws : list value) i, length vs = length ws ->
  nth i vs VUnit = nth i ws VUnit -> nth_error vs i = nth_error ws i.
Proof.
  intros vs ws i Hl H. destruct (Nat.lt_ge_cases i (length vs)) as [Hi | Hi].
  - rewrite (nth_error_nth' vs VUnit Hi), (nth_error_nth' ws VUnit) by lia. f_equal. exact H.
  - rewrite (proj2 (nth_error_None vs i) Hi), (proj2 (nth_error_None ws i)) by lia. reflexivity.
Qed.

Lemma key_hyps_hold : forall V d K all fs,
  facts_ok V d all fs -> (forall r ks, In (r, ks) K -> key_holds (in_db d) r ks) ->
  Forall (hf_holds V) (key_hyps K all).
Proof.
  intros V d K all fs Hf HK. apply Forall_forall. intros h Hh.
  apply in_flat_map in Hh as [[[a [ra psa]] [b [rb psb]]] [Hab Hh]].
  destruct (String.eqb ra rb && Nat.eqb (length psa) (length psb)) eqn:E; [| contradiction].
  apply andb_true_iff in E as [E1 E2]. apply String.eqb_eq in E1. apply Nat.eqb_eq in E2. subst rb.
  apply in_map_iff in Hh as [ks [<- Hks]].
  apply pairs_of_in in Hab as [Ha Hb].
  apply numbered_from_nth in Ha. apply numbered_from_nth in Hb.
  destruct (Hf _ _ _ Ha) as [Ia [La Va]]. destruct (Hf _ _ _ Hb) as [Ib [Lb Vb]].
  unfold known_keys in Hks. apply in_map_iff in Hks as [[r' ks'] [Hs Hk]]. simpl in Hs. subst ks'.
  apply filter_In in Hk as [Hk Hr]. simpl in Hr. apply String.eqb_eq in Hr. subst r'.
  apply implied_holds.
  - apply Forall_forall. intros p Hp. apply in_map_iff in Hp as [i [<- _]]. simpl. auto.
  - intros Heqs.
    assert (Heq : nth a fs [] = nth b fs []).
    { apply (HK ra ks Hk); [exact Ia | exact Ib |].
      unfold project. apply map_ext_in. intros i Hi.
      rewrite Forall_forall in Heqs. specialize (Heqs (col_pair a b i) (in_map _ _ _ Hi)).
      simpl in Heqs. rewrite Va, Vb in Heqs. injection Heqs as Heqs.
      apply nth_eq_nth_error; [lia | exact Heqs]. }
    apply hand_holds. apply Forall_forall. intros l Hl. apply in_map_iff in Hl as [i [<- _]].
    simpl. rewrite Va, Vb, Heq. simpl. rewrite value_eqb_refl. reflexivity.
Qed.

(** *** Facts read answer queries *)

Definition query_eqs (j : nat) (args : list (option tm)) : list (tm * tm) :=
  flat_map (fun ia => match snd ia with Some t => [(t, TA (AF j (fst ia)))] | None => [] end)
           (numbered_from args).

Definition inst_query_hyps (all : list (rel * list pat)) (Qs : list query) : list hf :=
  flat_map (fun jr =>
    match jr with
    | (j, (r, ps)) =>
        flat_map (fun kq =>
          match kq with
          | (k, (qr, args)) =>
              if String.eqb qr r && Nat.eqb (length args) (length ps)
              then [implied (query_eqs j args) (HL (LTrue (TA (AE k))))]
              else []
          end) (numbered_from Qs)
    end) (numbered_from all).

Lemma in_numbered_from : forall {A} (l : list A) j x, In (j, x) (numbered_from l) -> j < length l.
Proof. intros A l j x H. apply numbered_from_nth in H. apply nth_error_Some. congruence. Qed.

Lemma args_ok_eqs : forall V args vs,
  length args = length vs ->
  (forall i t, nth_error args i = Some (Some t) -> tsem V t = Some (nth i vs VUnit)) ->
  args_ok V args vs = true.
Proof.
  intros V args. induction args as [|a args IH]; intros vs Hl H; destruct vs as [|v vs];
    simpl in *; try discriminate; auto.
  apply andb_true_iff. split.
  - destruct a as [t|]; simpl; auto. rewrite (H 0 t eq_refl). simpl. apply value_eqb_refl.
  - apply IH; [lia |]. intros i t Hi. exact (H (S i) t Hi).
Qed.

Lemma query_eqs_simple : forall j args, forallb (fun a => match a with Some t => simple t | None => true end) args = true ->
  Forall (fun ab => simple (fst ab) = true /\ simple (snd ab) = true) (query_eqs j args).
Proof.
  intros j args H. apply Forall_forall. intros p Hp. unfold query_eqs in Hp.
  apply in_flat_map in Hp as [[i [t|]] [Hi Hp]]; [| contradiction].
  destruct Hp as [<- | []]. simpl. split; [| reflexivity].
  rewrite forallb_forall in H. apply numbered_from_nth in Hi.
  specialize (H (Some t) (nth_error_In _ _ Hi)). exact H.
Qed.

Lemma query_eqs_args : forall V j args vs,
  Forall (fun ab => tsem V (fst ab) = tsem V (snd ab)) (query_eqs j args) ->
  (forall i, V (AF j i) = nth i vs VUnit) ->
  forall i t, nth_error args i = Some (Some t) -> tsem V t = Some (nth i vs VUnit).
Proof.
  intros V j args vs Heqs Hv i t Hi. rewrite Forall_forall in Heqs.
  assert (Hin : In (t, TA (AF j i)) (query_eqs j args)).
  { unfold query_eqs. apply in_flat_map. exists (i, Some t). split; [| left; reflexivity].
    unfold numbered_from.
    assert (Hgen : forall k (l : list (option tm)) i x, nth_error l i = Some x ->
              In (k + i, x) (combine (seq k (length l)) l)).
    { intros k l. revert k. induction l as [|y l IH]; intros k i' x H; [destruct i'; discriminate |].
      destruct i' as [|i']; simpl in H.
      - inversion H; subst. left. f_equal. lia.
      - right. replace (k + S i') with (S k + i') by lia. apply IH. exact H. }
    exact (Hgen 0 args i (Some t) Hi). }
  specialize (Heqs _ Hin). simpl in Heqs. rewrite Heqs. simpl. rewrite Hv. reflexivity.
Qed.

Lemma inst_query_hyps_hold : forall V0 d all fs Qs,
  facts_ok (with_ex V0 d Qs) d all fs -> forallb q_simple Qs = true ->
  Forall (hf_holds (with_ex V0 d Qs)) (inst_query_hyps all Qs).
Proof.
  intros V0 d all fs Qs Hf Hs. apply Forall_forall. intros h Hh.
  apply in_flat_map in Hh as [[j [r ps]] [Hj Hh]].
  apply in_flat_map in Hh as [[k [qr args]] [Hk Hh]].
  destruct (String.eqb qr r && Nat.eqb (length args) (length ps)) eqn:E; [| contradiction].
  destruct Hh as [<- | []].
  apply andb_true_iff in E as [E1 E2]. apply String.eqb_eq in E1. apply Nat.eqb_eq in E2. subst qr.
  apply numbered_from_nth in Hj. apply numbered_from_nth in Hk.
  destruct (Hf _ _ _ Hj) as [Hin [Hl Hv]].
  rewrite forallb_forall in Hs. pose proof (Hs _ (nth_error_In _ _ Hk)) as Hqs. unfold q_simple in Hqs.
  simpl in Hqs.
  apply implied_holds; [apply query_eqs_simple; exact Hqs |].
  intros Heqs. apply (ae_true V0 d Qs k (r, args) Hk).
  unfold q_holds. apply existsb_exists. exists (r, nth j fs []). split; [exact Hin |].
  simpl. rewrite String.eqb_refl. simpl.
  rewrite <- (args_ok_same V0 d Qs) by exact Hqs.
  apply args_ok_eqs; [lia |]. eapply query_eqs_args; eauto.
Qed.

(** *** One query implies another *)

Fixpoint cover_eqs (args args' : list (option tm)) : option (list (tm * tm)) :=
  match args, args' with
  | [], [] => Some []
  | a :: r, a' :: r' =>
      match cover_eqs r r' with
      | None => None
      | Some eqs =>
          match a, a' with
          | _, None => Some eqs
          | Some t, Some t' => Some ((t, t') :: eqs)
          | None, Some _ => None
          end
      end
  | _, _ => None
  end.

Definition cover_hyps (Qs : list query) : list hf :=
  flat_map (fun kk =>
    match kk with
    | ((k, (r, args)), (k', (r', args'))) =>
        if String.eqb r r' then
          (match cover_eqs args args' with
           | Some eqs => [HO (HL (LFalse (TA (AE k)))) (implied eqs (HL (LTrue (TA (AE k')))))]
           | None => []
           end) ++
          (match cover_eqs args' args with
           | Some eqs => [HO (HL (LFalse (TA (AE k')))) (implied eqs (HL (LTrue (TA (AE k)))))]
           | None => []
           end)
        else []
    end) (pairs_of (numbered_from Qs)).

Lemma cover_eqs_sound : forall V args args' eqs vs,
  cover_eqs args args' = Some eqs ->
  Forall (fun ab => tsem V (fst ab) = tsem V (snd ab)) eqs ->
  args_ok V args vs = true -> args_ok V args' vs = true.
Proof.
  intros V args. induction args as [|a args IH]; intros args' eqs vs Hc He Ho;
    destruct args' as [|a' args']; simpl in Hc; try discriminate.
  - destruct vs; [reflexivity | discriminate].
  - destruct (cover_eqs args args') as [eqs'|] eqn:E; try discriminate.
    destruct vs as [|v vs]; simpl in Ho; try discriminate. apply andb_true_iff in Ho as [Ha Ho].
    simpl. apply andb_true_iff.
    destruct a as [t|], a' as [t'|]; inversion Hc; subst.
    + inversion He as [|ab eqs'' Ht He']; subst. simpl in Ht.
      split; [| eapply IH; eauto]. unfold arg_ok in *. rewrite <- Ht. exact Ha.
    + split; [reflexivity | eapply IH; eauto].
    + split; [reflexivity | eapply IH; eauto].
Qed.

Lemma cover_eqs_simple : forall args args' eqs,
  forallb (fun a => match a with Some t => simple t | None => true end) args = true ->
  forallb (fun a => match a with Some t => simple t | None => true end) args' = true ->
  cover_eqs args args' = Some eqs ->
  Forall (fun ab => simple (fst ab) = true /\ simple (snd ab) = true) eqs.
Proof.
  intros args. induction args as [|a args IH]; intros args' eqs H1 H2 Hc;
    destruct args' as [|a' args']; simpl in Hc; try discriminate.
  - inversion Hc. constructor.
  - simpl in H1, H2. apply andb_true_iff in H1 as [Ha H1]. apply andb_true_iff in H2 as [Ha' H2].
    destruct (cover_eqs args args') as [eqs'|] eqn:E; try discriminate.
    destruct a as [t|], a' as [t'|]; inversion Hc; subst; clear Hc; try (eapply IH; eauto; fail).
    constructor; [simpl; auto | eapply IH; eauto].
Qed.

Lemma cover_one : forall V0 d Qs k k' r args args' eqs,
  nth_error Qs k = Some (r, args) -> nth_error Qs k' = Some (r, args') ->
  q_simple (r, args) = true -> q_simple (r, args') = true ->
  cover_eqs args args' = Some eqs ->
  hf_holds (with_ex V0 d Qs) (HO (HL (LFalse (TA (AE k)))) (implied eqs (HL (LTrue (TA (AE k')))))).
Proof.
  intros V0 d Qs k k' r args args' eqs Hk Hk' Hs Hs' Hc. cbn [hf_holds].
  destruct (q_holds V0 d (r, args)) eqn:Q; [right | left; exact (ae_false V0 d Qs k _ Hk Q)].
  apply implied_holds; [eapply cover_eqs_simple; [exact Hs | exact Hs' | exact Hc] |].
  intros Heqs. apply (ae_true V0 d Qs k' (r, args') Hk').
  unfold q_holds in *. apply existsb_exists in Q as [f [Hf Hm]]. apply existsb_exists.
  exists f. split; [exact Hf |]. apply andb_true_iff in Hm as [Hr Ho]. simpl in *.
  rewrite Hr. simpl. rewrite <- (args_ok_same V0 d Qs) in Ho by exact Hs.
  rewrite <- (args_ok_same V0 d Qs) by exact Hs'.
  eapply cover_eqs_sound; eauto.
Qed.

Lemma cover_hyps_hold : forall V0 d Qs, forallb q_simple Qs = true ->
  Forall (hf_holds (with_ex V0 d Qs)) (cover_hyps Qs).
Proof.
  intros V0 d Qs Hs. rewrite forallb_forall in Hs. apply Forall_forall. intros h Hh.
  apply in_flat_map in Hh as [[[k [r args]] [k' [r' args']]] [Hkk Hh]].
  apply pairs_of_in in Hkk as [Hk Hk']. apply numbered_from_nth in Hk. apply numbered_from_nth in Hk'.
  destruct (String.eqb r r') eqn:E; [| contradiction]. apply String.eqb_eq in E. subst r'.
  pose proof (Hs _ (nth_error_In _ _ Hk)) as S1. pose proof (Hs _ (nth_error_In _ _ Hk')) as S2.
  apply in_app_or in Hh as [Hh | Hh].
  - destruct (cover_eqs args args') as [eqs|] eqn:C; [| contradiction].
    destruct Hh as [<- | []]. eapply cover_one; eauto.
  - destruct (cover_eqs args' args) as [eqs|] eqn:C; [| contradiction].
    destruct Hh as [<- | []]. eapply cover_one; eauto.
Qed.

(** *** [not] literals: their queries fail *)

Lemma check_body_keeps : forall ls D G0 G, check_body D G0 ls = Some G ->
  forall x t, lookup G0 x = Some t -> lookup G x = Some t.
Proof.
  induction ls as [|l ls IH]; intros D G0 G Hc x t Hx; simpl in Hc.
  - inversion Hc; subst. exact Hx.
  - destruct l as [r ps | r ps | y e | e | y e].
    + destruct (cols D r) as [ts|]; try discriminate.
      destruct (check_pats G0 ps ts) as [G1|] eqn:Hp; try discriminate.
      destruct (check_pats_ext _ _ _ _ Hp) as [Hext _]. eapply IH; eauto.
    + destruct (cols D r); try discriminate. destruct (check_neg_pats G0 ps l); try discriminate.
      eapply IH; eauto.
    + destruct (lookup G0 y) eqn:Hy; try discriminate. destruct (typeof G0 e); try discriminate.
      eapply IH; [exact Hc |]. simpl. destruct (String.eqb x y) eqn:E; [| exact Hx].
      apply String.eqb_eq in E. subst. congruence.
    + destruct (typeof G0 e) as [[]|]; try discriminate. eapply IH; eauto.
    + destruct (lookup G0 y) eqn:Hy; try discriminate.
      destruct (typeof G0 e) as [[| | | | ? ? | ? ? | ?]|]; try discriminate.
      eapply IH; [exact Hc |]. simpl. destruct (String.eqb x y) eqn:E; [| exact Hx].
      apply String.eqb_eq in E. subst. congruence.
Qed.

Lemma neg_vars_bound : forall ls D G0 G, check_body D G0 ls = Some G ->
  forall r ps x, In (LNeg r ps) ls -> In (PVar x) ps -> lookup G x <> None.
Proof.
  induction ls as [|l ls IH]; intros D G0 G Hc r ps x Hl Hx; [contradiction |].
  simpl in Hc. destruct Hl as [-> | Hl].
  - destruct (cols D r) as [ts|]; try discriminate.
    destruct (check_neg_pats G0 ps ts) eqn:Hn; try discriminate.
    pose proof (check_neg_bound _ _ _ Hn x Hx) as Hb.
    destruct (lookup G0 x) as [t|] eqn:Hx0; [| contradiction].
    rewrite (check_body_keeps _ _ _ _ Hc x t Hx0). discriminate.
  - destruct l as [r' ps' | r' ps' | y e | e | y e].
    + destruct (cols D r'); try discriminate. destruct (check_pats G0 ps' l); try discriminate. eauto.
    + destruct (cols D r'); try discriminate. destruct (check_neg_pats G0 ps' l); try discriminate. eauto.
    + destruct (lookup G0 y); try discriminate. destruct (typeof G0 e); try discriminate. eauto.
    + destruct (typeof G0 e) as [[]|]; try discriminate. eauto.
    + destruct (lookup G0 y); try discriminate.
      destruct (typeof G0 e) as [[| | | | ? ? | ? ? | ?]|]; try discriminate. eauto.
Qed.

Lemma args_pats : forall mkv V s ps vs,
  (forall x v, lookup s x = Some v -> V (mkv x) = v) ->
  (forall x, In (PVar x) ps -> exists v, lookup s x = Some v) ->
  args_ok V (map (pat_arg mkv) ps) vs = true -> Forall2 (pmatch s) ps vs.
Proof.
  intros mkv V s ps. induction ps as [|p ps IH]; intros vs Hs Hb Ho; destruct vs as [|v vs];
    simpl in Ho; try discriminate; [constructor |].
  apply andb_true_iff in Ho as [Ha Ho]. constructor; [| apply IH; auto; intros x Hx; apply Hb; right; exact Hx].
  destruct p as [x| |c]; simpl in *.
  - destruct (Hb x (or_introl eq_refl)) as [w Hw]. rewrite (Hs x w Hw) in Ha.
    apply value_eqb_eq in Ha. subst. exact Hw.
  - exact I.
  - apply value_eqb_eq in Ha. exact Ha.
Qed.

Lemma neg_queries_fail : forall mkv V0 d s ls D G,
  check_body D [] ls = Some G -> env_ok G s ->
  (forall x v, lookup s x = Some v -> V0 (mkv x) = v) ->
  Forall (holds (in_db d) s) ls ->
  forall q, In q (neg_queries mkv ls) -> q_holds V0 d q = false.
Proof.
  intros mkv V0 d s ls D G Hc HE Hs Hall q Hq.
  assert (Hneg : forall r ps, In (LNeg r ps) ls -> In (r, map (pat_arg mkv) ps) (neg_queries mkv ls) ->
            q_holds V0 d (r, map (pat_arg mkv) ps) = false).
  { intros r ps Hl _. rewrite Forall_forall in Hall. specialize (Hall _ Hl). simpl in Hall.
    destruct (q_holds V0 d (r, map (pat_arg mkv) ps)) eqn:Q; [exfalso | reflexivity].
    apply existsb_exists in Q as [[r' vs] [Hf Hm]]. apply andb_true_iff in Hm as [Hr Ho].
    simpl in Hr, Ho. apply String.eqb_eq in Hr. subst r'.
    apply Hall. exists vs. split; [exact Hf |].
    eapply args_pats; eauto. intros x Hx.
    pose proof (neg_vars_bound _ _ _ _ Hc r ps x Hl Hx) as Hb.
    destruct (lookup G x) as [t|] eqn:HG; [| contradiction].
    destruct (HE x t HG) as [v [Hv _]]. eauto. }
  clear Hall.
  induction ls as [|l ls IH] in Hq, Hneg |- *; [contradiction |].
  destruct l as [r ps | r ps | x e | e | x e]; simpl in Hq.
  - apply IH; auto. intros r' ps' Hl Hin. apply Hneg; [right; exact Hl | simpl; exact Hin].
  - destruct Hq as [<- | Hq].
    + apply Hneg; [left; reflexivity | left; reflexivity].
    + apply IH; auto. intros r' ps' Hl Hin. apply Hneg; [right; exact Hl | right; exact Hin].
  - apply IH; auto. intros r' ps' Hl Hin. apply Hneg; [right; exact Hl | simpl; exact Hin].
  - apply IH; auto. intros r' ps' Hl Hin. apply Hneg; [right; exact Hl | simpl; exact Hin].
  - apply IH; auto. intros r' ps' Hl Hin. apply Hneg; [right; exact Hl | simpl; exact Hin].
Qed.

(** *** Small rules fired forward

    A rule [Q(hs) :- S(ps), guards] (one fact read, then conditions) fires
    on any fact of [S] that matches [ps] and meets the guards, so [Q]'s fact
    is there: if the matching conditions and guards hold of fact [j], query
    [Q(hs)] succeeds. *)

(** Every variable of a pattern with its position; [lookup] finds the first. *)
Definition first_vars (ps : list pat) : list (string * nat) :=
  flat_map (fun ip => match snd ip with PVar x => [(x, fst ip)] | _ => [] end) (numbered_from ps).

Definition fv_map (j : nat) (fvs : list (string * nat)) : tmap :=
  fun x => match lookup fvs x with Some i => Some (TA (AF j i)) | None => None end.

Fixpoint match_conds (j i : nat) (fvs : list (string * nat)) (ps : list pat) : list (tm * tm) :=
  match ps with
  | [] => []
  | PVar x :: ps' =>
      match lookup fvs x with
      | Some i0 => if Nat.eqb i0 i then match_conds j (S i) fvs ps'
                   else (TA (AF j i0), TA (AF j i)) :: match_conds j (S i) fvs ps'
      | None => match_conds j (S i) fvs ps'
      end
  | PConst c :: ps' => (TC c, TA (AF j i)) :: match_conds j (S i) fvs ps'
  | PWild :: ps' => match_conds j (S i) fvs ps'
  end.

Definition head_q (m : tmap) (e : expr) : option (option tm) :=
  match e with
  | EVar x => match m x with Some t => Some (Some t) | None => None end
  | EConst v _ => Some (Some (TC v))
  | _ => None
  end.

Fixpoint all_some {A} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | Some x :: l' => match all_some l' with Some r => Some (x :: r) | None => None end
  | None :: _ => None
  end.

Fixpoint guards_of (ls : list literal) : option (list expr) :=
  match ls with
  | [] => Some []
  | LGuard e :: ls' => match guards_of ls' with Some es => Some (e :: es) | None => None end
  | _ => None
  end.

Definition closure_of (rq : rule) : option (rel * list pat * list expr) :=
  match ragg rq, body rq with
  | None, LPos s ps :: rest => match guards_of rest with Some gs => Some (s, ps, gs) | None => None end
  | _, _ => None
  end.

Definition closure_entry (j : nat) (r : rel) (ps0 : list pat) (rq : rule)
  : option (query * list (tm * tm) * list tm) :=
  match closure_of rq with
  | Some (s, ps, gs) =>
      if String.eqb s r && Nat.eqb (length ps) (length ps0) then
        let fvs := first_vars ps in
        let m := fv_map j fvs in
        match all_some (map (head_q m) (head_args rq)), all_some (map (tr m) gs) with
        | Some args, Some ts => Some ((head rq, args), match_conds j 0 fvs ps, ts)
        | _, _ => None
        end
      else None
  | None => None
  end.

Definition closures (defs : list rule) (all : list (rel * list pat)) : list (query * list (tm * tm) * list tm) :=
  flat_map (fun jr =>
    match jr with
    | (j, (r, ps)) => flat_map (fun rq => match closure_entry j r ps rq with Some e => [e] | None => [] end) defs
    end) (numbered_from all).

Definition closure_hyps (off : nat) (cl : list (query * list (tm * tm) * list tm)) : list hf :=
  map (fun ke =>
    match ke with
    | (k, (_, eqs, ts)) => implied eqs (hor (map LFalse ts) (HL (LTrue (TA (AE (off + k))))))
    end) (numbered_from cl).

(** **** Why firing forward is sound *)

Fixpoint ae_free (t : tm) : bool :=
  match t with
  | TA (AE _) => false
  | TA _ | TC _ => true
  | TUn _ a => ae_free a
  | TBin _ a b => ae_free a && ae_free b
  | TIf c a b => ae_free c && ae_free a && ae_free b
  | TPr a b => ae_free a && ae_free b
  | TE _ _ a => ae_free a
  end.

Lemma ae_free_same : forall V0 d Qs t, ae_free t = true -> tsem (with_ex V0 d Qs) t = tsem V0 t.
Proof.
  intros V0 d Qs t. induction t as [a | c | o a IHa | o a IHa b IHb | c IHc a IHa b IHb
                                   | pa IHpa pb IHpb | px pe pa IHpa];
    intros H; simpl in *.
  - destruct a; try discriminate; reflexivity.
  - reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. rewrite IHa, IHb by assumption. reflexivity.
  - apply andb_true_iff in H as [H Hb]. apply andb_true_iff in H as [Hc Ha].
    rewrite IHc, IHa, IHb by assumption. reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. rewrite IHpa, IHpb by assumption. reflexivity.
  - rewrite IHpa by exact H. reflexivity.
Qed.

(* an opaque term holds only the terms [m] gives *)
Lemma opaque_ae_free : forall bl e m t, (forall x u, m x = Some u -> ae_free u = true) ->
  opaque bl m e = Some t -> ae_free t = true.
Proof.
  intros bl e m t Hm Ho. unfold opaque in Ho. cbv zeta in Ho.
  set (ys := nodup string_dec (tx_fv [] e)) in *. clearbody ys.
  destruct (existsb (String.eqb tx_var) ys); [discriminate |].
  destruct (tx_terms bl m ys) as [ts|] eqn:Hts; [| discriminate].
  injection Ho as <-. cbn [ae_free].
  revert ts Hts. induction ys as [|y ys IH]; intros ts Hts; simpl in Hts.
  - injection Hts as <-. reflexivity.
  - destruct (m y) as [u|] eqn:Hu; [| discriminate].
    destruct (tx_terms bl m ys) as [ts'|] eqn:Hts'; [| discriminate].
    destruct (tm_total u || existsb (String.eqb y) bl); [| discriminate]. injection Hts as <-.
    cbn [tx_tuple ae_free]. rewrite (Hm y u Hu). simpl. apply (IH ts' eq_refl).
Qed.

Lemma trs_ae_free : forall e bl m t, (forall x u, m x = Some u -> ae_free u = true) ->
  trs bl m e = Some t -> ae_free t = true.
Proof.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros bl m t Hm Ht; simpl in Ht; try (eapply opaque_ae_free; [exact Hm | exact Ht]).
  - eapply Hm; eauto.
  - inversion Ht; reflexivity.
  - destruct (trs bl m a) eqn:E; try (eapply opaque_ae_free; [exact Hm | exact Ht]).
    inversion Ht; subst. simpl. eauto.
  - destruct (trs bl m a) eqn:E1; destruct (trs bl m b) eqn:E2; try (eapply opaque_ae_free; [exact Hm | exact Ht]).
    inversion Ht; subst. simpl. erewrite IHa, IHb; eauto.
  - destruct (trs bl m a) eqn:E1; destruct (trs bl m b) eqn:E2; try (eapply opaque_ae_free; [exact Hm | exact Ht]).
    inversion Ht; subst. simpl. erewrite IHa, IHb; eauto.
  - destruct (trs bl m c) eqn:E1; destruct (trs bl m a) eqn:E2; destruct (trs bl m b) eqn:E3;
      try (eapply opaque_ae_free; [exact Hm | exact Ht]).
    inversion Ht; subst. simpl. erewrite IHc, IHa, IHb; eauto.
  - destruct (trs bl m a) as [ta|] eqn:E; [| eapply opaque_ae_free; [exact Hm | exact Ht]].
    destruct (trs (x :: bl) (fun y => if String.eqb y x then Some ta else m y) b) as [tb|] eqn:Eb;
      [| eapply opaque_ae_free; [exact Hm | exact Ht]].
    inversion Ht; subst.
    eapply IHb; [| exact Eb]. intros y u Hy. cbv beta in Hy. destruct (String.eqb y x).
    + injection Hy as <-. eapply IHa; eauto.
    + eauto.
Qed.

Lemma tr_ae_free : forall e m t, (forall x u, m x = Some u -> ae_free u = true) ->
  tr m e = Some t -> ae_free t = true.
Proof. intros e m t Hm Ht. eapply (trs_ae_free e []); [exact Hm | exact Ht]. Qed.

Lemma lookup_in : forall {A} (l : list (string * A)) x v, lookup l x = Some v -> In (x, v) l.
Proof.
  intros A l. induction l as [|[y w] l IH]; intros x v H; simpl in H; [discriminate |].
  destruct (String.eqb x y) eqn:E.
  - apply String.eqb_eq in E. subst. injection H as <-. left. reflexivity.
  - right. eauto.
Qed.

Lemma in_lookup : forall {A} (l : list (string * A)) x v, In (x, v) l -> exists w, lookup l x = Some w.
Proof.
  intros A l. induction l as [|[y w] l IH]; intros x v H; [contradiction |].
  simpl. destruct (String.eqb x y) eqn:E; [eauto |].
  destruct H as [H | H]; [inversion H; subst; rewrite String.eqb_refl in E; discriminate | eauto].
Qed.

Lemma first_vars_has : forall ps i x, nth_error ps i = Some (PVar x) -> exists i0, lookup (first_vars ps) x = Some i0.
Proof.
  intros ps i x H. eapply in_lookup. unfold first_vars. apply in_flat_map.
  exists (i, PVar x). split; [| left; reflexivity].
  unfold numbered_from.
  assert (Hgen : forall k (l : list pat) i x, nth_error l i = Some x -> In (k + i, x) (combine (seq k (length l)) l)).
  { intros k l. revert k. induction l as [|y l IH]; intros k i' x' H'; [destruct i'; discriminate |].
    destruct i' as [|i']; simpl in H'.
    - inversion H'; subst. left. f_equal. lia.
    - right. replace (k + S i') with (S k + i') by lia. apply IH. exact H'. }
  exact (Hgen 0 ps i (PVar x) H).
Qed.

(** The environment a forward firing uses: each variable at its first
    position's value. *)
Definition fire_env (fvs : list (string * nat)) (vs : list value) : env :=
  map (fun xi => (fst xi, nth (snd xi) vs VUnit)) fvs.

Lemma lookup_fire_env : forall fvs vs x,
  lookup (fire_env fvs vs) x = match lookup fvs x with Some i => Some (nth i vs VUnit) | None => None end.
Proof.
  intros fvs vs x. induction fvs as [|[y i] fvs IH]; simpl; [reflexivity |].
  destruct (String.eqb x y); [reflexivity | exact IH].
Qed.

Lemma fire_agrees : forall V j fvs vs,
  (forall i, V (AF j i) = nth i vs VUnit) -> agrees (fv_map j fvs) (fire_env fvs vs) V.
Proof.
  intros V j fvs vs Hv x v t Hx Hm. rewrite lookup_fire_env in Hx. unfold fv_map in Hm.
  destruct (lookup fvs x) as [i|]; try discriminate. injection Hx as <-. injection Hm as <-.
  simpl. rewrite Hv. reflexivity.
Qed.

Lemma match_conds_pmatch : forall V j fvs vs ps i ws,
  (forall n, V (AF j n) = nth n vs VUnit) ->
  (forall k x, nth_error ps k = Some (PVar x) -> exists i0, lookup fvs x = Some i0) ->
  length ps = length ws -> (forall k, nth k ws VUnit = nth (i + k) vs VUnit) ->
  Forall (fun ab => tsem V (fst ab) = tsem V (snd ab)) (match_conds j i fvs ps) ->
  Forall2 (pmatch (fire_env fvs vs)) ps ws.
Proof.
  intros V j fvs vs ps. induction ps as [|p ps IH]; intros i ws Hv Hb Hl Hw Hc;
    destruct ws as [|w ws]; simpl in Hl; try discriminate; [constructor |].
  assert (Hw0 : w = nth i vs VUnit) by (rewrite <- (Nat.add_0_r i), <- Hw; reflexivity).
  assert (Hw' : forall k, nth k ws VUnit = nth (S i + k) vs VUnit).
  { intros k. change (nth k ws VUnit) with (nth (S k) (w :: ws) VUnit). rewrite Hw. f_equal. lia. }
  assert (Hb' : forall k x, nth_error ps k = Some (PVar x) -> exists i0, lookup fvs x = Some i0)
    by (intros k x H; apply (Hb (S k)); exact H).
  destruct p as [x| |c]; simpl in Hc.
  - destruct (Hb 0 x eq_refl) as [i0 Hi0]. rewrite Hi0 in Hc.
    destruct (Nat.eqb i0 i) eqn:E.
    + apply Nat.eqb_eq in E. subst i0.
      constructor; [| eapply IH; eauto]. simpl. rewrite lookup_fire_env, Hi0, Hw0. reflexivity.
    + apply Forall_cons_iff in Hc as [Hab Hc']. simpl in Hab. rewrite !Hv in Hab. injection Hab as Hab.
      constructor; [| eapply IH; eauto]. simpl. rewrite lookup_fire_env, Hi0, Hab, Hw0. reflexivity.
  - constructor; [exact I | eapply IH; eauto].
  - apply Forall_cons_iff in Hc as [Hab Hc']. simpl in Hab. rewrite Hv in Hab. injection Hab as Hab.
    constructor; [simpl; rewrite Hw0; exact Hab | eapply IH; eauto].
Qed.

Lemma all_some_map2 : forall {A B} (f : A -> option B) l r, all_some (map f l) = Some r ->
  Forall2 (fun a b => f a = Some b) l r.
Proof.
  intros A B f l. induction l as [|a l IH]; intros r H; simpl in H.
  - inversion H. constructor.
  - destruct (f a) as [b|] eqn:E; try discriminate.
    destruct (all_some (map f l)) as [r'|] eqn:E'; try discriminate. inversion H; subst.
    constructor; auto.
Qed.

Lemma guards_of_spec : forall ls gs, guards_of ls = Some gs -> ls = map LGuard gs.
Proof.
  induction ls as [|l ls IH]; intros gs H; simpl in H.
  - inversion H. reflexivity.
  - destruct l; try discriminate. destruct (guards_of ls) as [gs'|] eqn:E; try discriminate.
    inversion H; subst. simpl. f_equal. auto.
Qed.

Lemma check_guards : forall D G gs G', check_body D G (map LGuard gs) = Some G' ->
  G' = G /\ Forall (fun g => typeof G g = Some TBool) gs.
Proof.
  intros D G gs. induction gs as [|g gs IH]; intros G' H; simpl in H.
  - inversion H. split; [reflexivity | constructor].
  - destruct (typeof G g) as [[]|] eqn:E; try discriminate.
    destruct (IH G' H) as [-> Hf]. split; [reflexivity | constructor; auto].
Qed.

(** Booleans are true or false. *)
Lemma bools_split : forall V ts, (forall t, In t ts -> exists b, tsem V t = Some (VBool b)) ->
  Forall (fun t => tsem V t = Some (VBool true)) ts \/ Exists (lit_holds V) (map LFalse ts).
Proof.
  intros V ts. induction ts as [|t ts IH]; intros H; [left; constructor |].
  destruct (H t (or_introl eq_refl)) as [[|] Ht].
  - destruct (IH (fun u Hu => H u (or_intror Hu))) as [H1 | H1].
    + left. constructor; auto.
    + right. simpl. apply Exists_cons_tl. exact H1.
  - right. simpl. apply Exists_cons_hd. exact Ht.
Qed.

(** If fact [j] (values [vs], a fact of [S] in [d]) matches the rule's
    pattern, then one of its guards is false, or the rule's head fact is in
    [d]. *)
Theorem closure_entry_sound : forall D V d j r ps0 rq q eqs ts vs,
  closure_entry j r ps0 rq = Some (q, eqs, ts) ->
  check_rule D rq = true -> (forall f, consequence (in_db d) rq f -> In f d) ->
  typed D (in_db d) -> In (r, vs) d -> length vs = length ps0 ->
  (forall i, V (AF j i) = nth i vs VUnit) ->
  Forall (fun ab => tsem V (fst ab) = tsem V (snd ab)) eqs ->
  Exists (lit_holds V) (map LFalse ts) \/ q_holds V d q = true.
Proof.
  intros D V d j r ps0 rq q eqs ts vs He Hc Hcl Hty Hin Hlen Hv Heqs.
  unfold closure_entry in He.
  destruct (closure_of rq) as [[[s0 ps] gs]|] eqn:Hco; try discriminate.
  destruct (String.eqb s0 r && Nat.eqb (length ps) (length ps0)) eqn:E; try discriminate.
  apply andb_true_iff in E as [E1 E2]. apply String.eqb_eq in E1. apply Nat.eqb_eq in E2. subst s0.
  destruct (all_some (map (head_q (fv_map j (first_vars ps))) (head_args rq))) as [args|] eqn:Ha;
    try discriminate.
  destruct (all_some (map (tr (fv_map j (first_vars ps))) gs)) as [ts'|] eqn:Ht; try discriminate.
  inversion He; subst q eqs ts'. clear He.
  set (fvs := first_vars ps) in *. set (s := fire_env fvs vs).
  unfold closure_of in Hco. destruct (ragg rq) eqn:Hagg; try discriminate.
  destruct (body rq) as [|[s0 ps' | | | |] rest] eqn:Hb; try discriminate.
  destruct (guards_of rest) as [gs'|] eqn:Hg; try discriminate.
  inversion Hco; subst s0 ps' gs'. clear Hco.
  pose proof (guards_of_spec _ _ Hg) as Hrest.
  (* the pattern matches *)
  assert (Hpm : Forall2 (pmatch s) ps vs).
  { apply (match_conds_pmatch V j fvs vs ps 0 vs Hv);
      [intros k x Hk; eapply first_vars_has; eauto | lia | intros k; reflexivity | exact Heqs]. }
  (* typing *)
  unfold check_rule in Hc. destruct (find_decl D (head rq)) as [dcl|] eqn:Hd; try discriminate.
  rewrite Hb in Hc. simpl in Hc.
  destruct (cols D r) as [tsr|] eqn:Hcr; try discriminate.
  destruct (check_pats [] ps tsr) as [G1|] eqn:Hps; try discriminate.
  destruct (check_body D G1 rest) as [G|] eqn:Hbody; try discriminate.
  rewrite Hrest in Hbody. destruct (check_guards _ _ _ _ Hbody) as [-> Hgt].
  assert (Hvt : check_values vs tsr = true).
  { destruct (Hty _ Hin) as [ts0 [Hc0 Hv0]]. simpl in Hc0. rewrite Hcr in Hc0. inversion Hc0; subst. exact Hv0. }
  assert (HE : env_ok G1 s) by (eapply pats_env_ok; eauto; intros x t H; discriminate).
  assert (HA : agrees (fv_map j fvs) s V) by (apply fire_agrees; exact Hv).
  pose proof (all_some_map2 _ _ _ Ht) as Hts.
  assert (Hgval : forall g t, In g gs -> tr (fv_map j fvs) g = Some t ->
            exists b, eval s g = Some (VBool b) /\ tsem V t = Some (VBool b)).
  { intros g t Hgi Htr. rewrite Forall_forall in Hgt.
    destruct (eval_sound g G1 s TBool (Hgt g Hgi) HE) as [v [Hev Hvt']].
    destruct (canon_bool v Hvt') as [b ->]. exists b. split; [exact Hev |].
    eapply tr_sound; eauto. }
  assert (Hdef : forall t, In t ts -> exists b, tsem V t = Some (VBool b)).
  { intros t Hti. clear -Hts Hti Hgval.
    induction Hts as [|g t' gs' ts' Hp _ IH]; [contradiction |].
    destruct Hti as [<- | Hti].
    - destruct (Hgval g t' (or_introl eq_refl) Hp) as [b [_ Hb]]. eauto.
    - apply IH; auto. intros g' t'' Hg' Htr. apply Hgval; [right; exact Hg' | exact Htr]. }
  destruct (bools_split V ts Hdef) as [Htrue | Hfalse]; [right | left; exact Hfalse].
  (* every guard holds, so the body holds under [s] *)
  assert (Hbody_holds : Forall (holds (in_db d) s) (body rq)).
  { rewrite Hb. constructor; [simpl; exists vs; split; [exact Hin | exact Hpm] |].
    rewrite Hrest. apply Forall_forall. intros l Hl. apply in_map_iff in Hl as [g [<- Hgi]].
    simpl. clear -Hts Hgi Hgval Htrue.
    induction Hts as [|g' t' gs' ts' Hp _ IH]; [contradiction |].
    inversion Htrue as [|t0 l0 Ht0 Htrue']; subst.
    destruct Hgi as [<- | Hgi].
    - destruct (Hgval g' t' (or_introl eq_refl) Hp) as [b [Hev Htb]].
      rewrite Ht0 in Htb. injection Htb as <-. exact Hev.
    - apply IH; auto. intros g'' t'' Hg'' Htr. apply Hgval; [right; exact Hg'' | exact Htr]. }
  (* the head evaluates to the query's arguments *)
  pose proof (all_some_map2 _ _ _ Ha) as Hargs.
  assert (Hhead : exists hv, eval_exprs s (head_args rq) = Some hv /\ args_ok V args hv = true).
  { unfold s. clear -Hargs Hv. induction Hargs as [|e a es args' Hea _ IH]; [exists []; split; reflexivity |].
    destruct IH as [hv [Hh Ho]].
    unfold head_q in Hea. destruct e; try discriminate.
    - destruct (fv_map j fvs x) as [t|] eqn:Hm; try discriminate. injection Hea as <-.
      unfold fv_map in Hm. destruct (lookup fvs x) as [i|] eqn:Hi; try discriminate. injection Hm as <-.
      exists (nth i vs VUnit :: hv). split.
      + simpl. rewrite lookup_fire_env, Hi, Hh. reflexivity.
      + simpl. rewrite Hv, Ho, value_eqb_refl. reflexivity.
    - injection Hea as <-. exists (v :: hv). split.
      + simpl. rewrite Hh. reflexivity.
      + simpl. rewrite Ho, value_eqb_refl. reflexivity. }
  destruct Hhead as [hv [Hh Ho]].
  assert (Hf : In (head rq, hv) d).
  { apply Hcl. unfold consequence. rewrite Hagg. exists s, hv. auto. }
  unfold q_holds. apply existsb_exists. exists (head rq, hv). split; [exact Hf |].
  simpl. rewrite String.eqb_refl. exact Ho.
Qed.

Lemma match_conds_simple : forall j i fvs ps,
  Forall (fun ab => simple (fst ab) = true /\ simple (snd ab) = true) (match_conds j i fvs ps).
Proof.
  intros j i fvs ps. revert i. induction ps as [|p ps IH]; intros i; simpl; [constructor |].
  destruct p as [x| |c].
  - destruct (lookup fvs x); [destruct (Nat.eqb n i); [apply IH | constructor; [simpl; auto | apply IH]] | apply IH].
  - apply IH.
  - constructor; [simpl; auto | apply IH].
Qed.

Lemma closure_entry_simple : forall j r ps0 rq q eqs ts,
  closure_entry j r ps0 rq = Some (q, eqs, ts) ->
  q_simple q = true /\ Forall (fun ab => simple (fst ab) = true /\ simple (snd ab) = true) eqs.
Proof.
  intros j r ps0 rq q eqs ts H. unfold closure_entry in H.
  destruct (closure_of rq) as [[[s ps] gs]|]; try discriminate.
  destruct (String.eqb s r && Nat.eqb (length ps) (length ps0)); try discriminate.
  destruct (all_some (map (head_q (fv_map j (first_vars ps))) (head_args rq))) as [args|] eqn:Ha;
    try discriminate.
  destruct (all_some (map (tr (fv_map j (first_vars ps))) gs)); try discriminate.
  inversion H; subst. split; [| apply match_conds_simple].
  unfold q_simple. simpl. apply forallb_forall. intros a Ha'.
  pose proof (all_some_map2 _ _ _ Ha) as Hf.
  clear -Hf Ha'. induction Hf as [|e a' es args' Hea _ IH]; [contradiction |].
  destruct Ha' as [<- | Ha']; auto.
  unfold head_q in Hea. destruct e; try discriminate.
  - unfold fv_map in Hea. destruct (lookup (first_vars ps) x); try discriminate.
    injection Hea as <-. reflexivity.
  - injection Hea as <-. reflexivity.
Qed.

Lemma closures_in : forall defs all k e, nth_error (closures defs all) k = Some e ->
  exists j r ps rq, nth_error all j = Some (r, ps) /\ In rq defs /\ closure_entry j r ps rq = Some e.
Proof.
  intros defs all k e H. apply nth_error_In in H. unfold closures in H.
  apply in_flat_map in H as [[j [r ps]] [Hj H]]. apply in_flat_map in H as [rq [Hrq H]].
  destruct (closure_entry j r ps rq) eqn:E; [| contradiction]. destruct H as [<- | []].
  exists j, r, ps, rq. split; [apply numbered_from_nth; exact Hj | auto].
Qed.

Lemma q_holds_same : forall V0 d Qs q, q_simple q = true ->
  q_holds (with_ex V0 d Qs) d q = q_holds V0 d q.
Proof.
  intros V0 d Qs [r args] H. unfold q_holds. simpl.
  assert (Hl : forall l, existsb (fun f => (fst f =? r)%string && args_ok (with_ex V0 d Qs) args (snd f)) l
                       = existsb (fun f => (fst f =? r)%string && args_ok V0 args (snd f)) l).
  { induction l as [|f l IH]; simpl; [reflexivity |]. rewrite IH, args_ok_same by exact H. reflexivity. }
  apply Hl.
Qed.

Lemma closure_hyps_hold : forall D V0 d negs defs all fs,
  let cl := closures defs all in
  let Qs := negs ++ map (fun e => fst (fst e)) cl in
  facts_ok (with_ex V0 d Qs) d all fs -> typed D (in_db d) ->
  (forall rq, In rq defs -> check_rule D rq = true) ->
  (forall rq f, In rq defs -> consequence (in_db d) rq f -> In f d) ->
  Forall (hf_holds (with_ex V0 d Qs)) (closure_hyps (length negs) cl).
Proof.
  intros D V0 d negs defs all fs cl Qs Hf Hty Hok Hcl. apply Forall_forall. intros h Hh.
  unfold closure_hyps in Hh. apply in_map_iff in Hh as [[k [[q eqs] ts]] [<- Hk]].
  apply numbered_from_nth in Hk.
  destruct (closures_in defs all k _ Hk) as [j [r [ps [rq [Hj [Hrq He]]]]]].
  destruct (closure_entry_simple _ _ _ _ _ _ _ He) as [Hqs Heqs].
  destruct (Hf _ _ _ Hj) as [Hin [Hlen Hv]].
  assert (HQ : nth_error Qs (length negs + k) = Some q).
  { unfold Qs. rewrite nth_error_app2 by lia. replace (length negs + k - length negs) with k by lia.
    rewrite nth_error_map, Hk. reflexivity. }
  apply implied_holds; [exact Heqs |]. intros Hall.
  destruct (closure_entry_sound D (with_ex V0 d Qs) d j r ps rq q eqs ts (nth j fs [])
              He (Hok _ Hrq) (fun f => Hcl rq f Hrq) Hty Hin Hlen Hv Hall) as [Hx | Hx].
  - apply hor_holds. left. exact Hx.
  - apply hor_holds. right. apply (ae_true V0 d Qs _ q HQ).
    rewrite <- (q_holds_same V0 d Qs q Hqs). exact Hx.
Qed.

(** ** The pair check for a key *)

Definition pair_aenv (D : list reldecl) (G1 G2 : ctx) (all : list (rel * list pat)) (h : rel) (h2 : nat) : aenv :=
  fun a =>
    match a with
    | AV x => lookup G1 x
    | AW x => lookup G2 x
    | AF j i =>
        if Nat.eqb j h2 then match cols D h with Some ts => nth_error ts i | None => None end
        else match nth_error all j with
             | Some (r, _) => match cols D r with Some ts => nth_error ts i | None => None end
             | None => None
             end
    | AH i => match cols D h with Some ts => nth_error ts i | None => None end
    | AE _ => None
    end.

(** [None]: a fact made by [r1] and one made by [r2] (rules of the same
    relation) that agree on the columns [ks] are the same fact. *)
(** *** Columns computed the same way

    A head column the checker cannot translate (a fold, a call it cannot
    see into) still has a value: if both rules compute it with the same
    expression, and the variables it reads are equal, the values are equal. *)

Definition unop_eq_dec : forall a b : unop, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition binop_eq_dec : forall a b : binop, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition expr_eq_dec : forall a b : expr, {a = b} + {a <> b}.
Proof.
  decide equality; first [apply value_eq_dec | apply ty_eq_dec | apply string_dec
                          | apply unop_eq_dec | apply binop_eq_dec].
Defined.

(** Every variable name in [e] (bound ones too: more names only ask for more). *)
Fixpoint expr_vars (e : expr) : list string :=
  match e with
  | EVar x => [x]
  | EConst _ _ | ENil _ => []
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => expr_vars a
  | EBin _ a b | EPair a b | ECons a b => expr_vars a ++ expr_vars b
  | ECase a x l y r => expr_vars a ++ x :: expr_vars l ++ y :: expr_vars r
  | EIf c a b => expr_vars c ++ expr_vars a ++ expr_vars b
  | ELet x a b => x :: expr_vars a ++ expr_vars b
  | EFold l i x acc b => expr_vars l ++ expr_vars i ++ x :: acc :: expr_vars b
  end.

Definition restrict (G : ctx) (e : expr) : ctx :=
  filter (fun xt => existsb (String.eqb (fst xt)) (expr_vars e)) G.

Definition same_col_hyps (G1 G2 : ctx) (r1 r2 : rule) (h2 : nat) : list hf :=
  flat_map (fun ie =>
    match ie with
    | (i, (e1, e2)) =>
        if expr_eq_dec e1 e2 then
          if forallb (fun xt => match lookup G2 (fst xt) with Some t => ty_eqb t (snd xt) | None => false end)
                     (restrict G1 e1) then
            match typeof (restrict G1 e1) e1 with
            | Some _ =>
                [implied (map (fun xt => (TA (AV (fst xt)), TA (AW (fst xt)))) (restrict G1 e1))
                         (HL (LTrue (TBin OEq (TA (AH i)) (TA (AF h2 i)))))]
            | None => []
            end
          else []
        else []
    end) (numbered_from (combine (head_args r1) (head_args r2))).

Lemma nth_error_combine2 : forall {A B} (a : list A) (b : list B) i x y,
  nth_error (combine a b) i = Some (x, y) -> nth_error a i = Some x /\ nth_error b i = Some y.
Proof.
  intros A B a. induction a as [|u a IH]; intros [|w b] i x y H; [destruct i; discriminate | destruct i; discriminate
    | destruct i; discriminate |].
  destruct i as [|i]; simpl in H |- *; [injection H as -> ->; auto | eauto].
Qed.

Lemma eval_exprs_at : forall s es vs p e, eval_exprs s es = Some vs -> nth_error es p = Some e ->
  exists v, eval s e = Some v /\ nth_error vs p = Some v.
Proof.
  intros s es. induction es as [|e0 es IH]; intros vs p e H Hp; [destruct p; discriminate |].
  simpl in H. destruct (eval s e0) as [v|] eqn:E; try discriminate.
  destruct (eval_exprs s es) as [vs'|] eqn:E'; try discriminate. injection H as <-.
  destruct p as [|p]; simpl in Hp.
  - injection Hp as <-. exists v. auto.
  - simpl. eauto.
Qed.

Lemma same_col_hyps_hold : forall G1 G2 r1 r2 h2 V s1 s2 vs1 vs2,
  env_ok G1 s1 -> env_ok G2 s2 ->
  (forall x v, lookup s1 x = Some v -> V (AV x) = v) -> (forall x v, lookup s2 x = Some v -> V (AW x) = v) ->
  eval_exprs s1 (head_args r1) = Some vs1 -> eval_exprs s2 (head_args r2) = Some vs2 ->
  (forall i, V (AH i) = nth i vs1 VUnit) -> (forall i, V (AF h2 i) = nth i vs2 VUnit) ->
  Forall (hf_holds V) (same_col_hyps G1 G2 r1 r2 h2).
Proof.
  intros G1 G2 r1 r2 h2 V s1 s2 vs1 vs2 HE1 HE2 Hs1 Hs2 He1 He2 HH HF.
  apply Forall_forall. intros h Hh. unfold same_col_hyps in Hh.
  apply in_flat_map in Hh as [[i [e1 e2]] [Hi Hh]].
  destruct (expr_eq_dec e1 e2) as [<- | _]; [| contradiction].
  destruct (forallb (fun xt => match lookup G2 (fst xt) with Some t => ty_eqb t (snd xt) | None => false end)
              (restrict G1 e1)) eqn:Hg2; [| contradiction].
  destruct (typeof (restrict G1 e1) e1) as [t|] eqn:Ht; [| contradiction].
  destruct Hh as [<- | []].
  apply implied_holds.
  - apply Forall_forall. intros ab Hab. apply in_map_iff in Hab as [xt [<- _]]. split; reflexivity.
  - intros Heqs. apply numbered_from_nth in Hi. apply nth_error_combine2 in Hi as [Hi1 Hi2].
    assert (HA : agree (restrict G1 e1) s1 s2).
    { intros x tx Hx. apply lookup_in in Hx as Hin.
      pose proof (proj1 (filter_In _ _ _) Hin) as [HinG1 _].
      destruct (in_lookup _ _ _ HinG1) as [t1 Ht1]. destruct (HE1 x t1 Ht1) as [v1 [Hv1 _]].
      rewrite forallb_forall in Hg2. specialize (Hg2 _ Hin). simpl in Hg2.
      destruct (lookup G2 x) as [t2|] eqn:Ht2; [| discriminate].
      destruct (HE2 x t2 Ht2) as [v2 [Hv2 _]].
      rewrite Forall_forall in Heqs.
      assert (Hq : In (TA (AV x), TA (AW x)) (map (fun xt => (TA (AV (fst xt)), TA (AW (fst xt)))) (restrict G1 e1)))
        by (apply in_map_iff; exists (x, tx); auto).
      specialize (Heqs _ Hq). simpl in Heqs. injection Heqs as Heqs.
      rewrite (Hs1 x v1 Hv1), (Hs2 x v2 Hv2) in Heqs. rewrite Hv1, Hv2, Heqs. reflexivity. }
    pose proof (eval_agree e1 _ s1 s2 t Ht HA) as Ev.
    destruct (eval_exprs_at _ _ _ _ _ He1 Hi1) as [w1 [Hw1 Hn1]].
    destruct (eval_exprs_at _ _ _ _ _ He2 Hi2) as [w2 [Hw2 Hn2]].
    rewrite Ev, Hw2 in Hw1. injection Hw1 as ->.
    unfold hf_holds, lit_holds. cbn [tsem]. rewrite HH, HF.
    rewrite (nth_error_nth _ _ _ Hn1), (nth_error_nth _ _ _ Hn2). simpl. rewrite value_eqb_refl. reflexivity.
Qed.

(** The same for the variables the bodies bind: [x = e] in one rule and
    [y = e] in the other, with [e]'s variables equal, give [x = y], even when
    [e] is opaque to the checker. *)
Definition binds (ls : list literal) : list (string * expr) :=
  flat_map (fun l => match l with LBind x e => [(x, e)] | _ => [] end) ls.

Definition same_bind_hyps (G1 G2 : ctx) (r1 r2 : rule) : list hf :=
  flat_map (fun xe1 =>
    flat_map (fun xe2 =>
      if expr_eq_dec (snd xe1) (snd xe2) then
        if forallb (fun xt => match lookup G2 (fst xt) with Some t => ty_eqb t (snd xt) | None => false end)
                   (restrict G1 (snd xe1)) then
          match typeof (restrict G1 (snd xe1)) (snd xe1) with
          | Some _ =>
              [implied (map (fun xt => (TA (AV (fst xt)), TA (AW (fst xt)))) (restrict G1 (snd xe1)))
                       (HL (LTrue (TBin OEq (TA (AV (fst xe1))) (TA (AW (fst xe2))))))]
          | None => []
          end
        else []
      else []) (binds (body r2))) (binds (body r1)).

Lemma binds_holds : forall P s ls x e, Forall (holds P s) ls -> In (x, e) (binds ls) ->
  exists v, eval s e = Some v /\ lookup s x = Some v.
Proof.
  intros P s ls x e Hf Hin. unfold binds in Hin. apply in_flat_map in Hin as [l [Hl Hx]].
  rewrite Forall_forall in Hf. pose proof (Hf l Hl) as H.
  destruct l as [r ps | r ps | y e' | e' | y e']; simpl in Hx; try contradiction.
  destruct Hx as [E | []]. injection E as <- <-. exact H.
Qed.

Lemma same_bind_hyps_hold : forall G1 G2 r1 r2 V s1 s2 P Q,
  env_ok G1 s1 -> env_ok G2 s2 ->
  (forall x v, lookup s1 x = Some v -> V (AV x) = v) -> (forall x v, lookup s2 x = Some v -> V (AW x) = v) ->
  Forall (holds P s1) (body r1) -> Forall (holds Q s2) (body r2) ->
  Forall (hf_holds V) (same_bind_hyps G1 G2 r1 r2).
Proof.
  intros G1 G2 r1 r2 V s1 s2 P Q HE1 HE2 Hs1 Hs2 Hb1 Hb2.
  apply Forall_forall. intros h Hh. unfold same_bind_hyps in Hh.
  apply in_flat_map in Hh as [[x1 e1] [Hx1 Hh]]. apply in_flat_map in Hh as [[x2 e2] [Hx2 Hh]].
  simpl in Hh.
  destruct (expr_eq_dec e1 e2) as [<- | _]; [| contradiction].
  destruct (forallb (fun xt => match lookup G2 (fst xt) with Some t => ty_eqb t (snd xt) | None => false end)
              (restrict G1 e1)) eqn:Hg2; [| contradiction].
  destruct (typeof (restrict G1 e1) e1) as [t|] eqn:Ht; [| contradiction].
  destruct Hh as [<- | []].
  apply implied_holds.
  - apply Forall_forall. intros ab Hab. apply in_map_iff in Hab as [xt [<- _]]. split; reflexivity.
  - intros Heqs.
    assert (HA : agree (restrict G1 e1) s1 s2).
    { intros x tx Hx. apply lookup_in in Hx as Hin.
      pose proof (proj1 (filter_In _ _ _) Hin) as [HinG1 _].
      destruct (in_lookup _ _ _ HinG1) as [t1 Ht1]. destruct (HE1 x t1 Ht1) as [v1 [Hv1 _]].
      rewrite forallb_forall in Hg2. specialize (Hg2 _ Hin). simpl in Hg2.
      destruct (lookup G2 x) as [t2|] eqn:Ht2; [| discriminate].
      destruct (HE2 x t2 Ht2) as [v2 [Hv2 _]].
      rewrite Forall_forall in Heqs.
      assert (Hq : In (TA (AV x), TA (AW x)) (map (fun xt => (TA (AV (fst xt)), TA (AW (fst xt)))) (restrict G1 e1)))
        by (apply in_map_iff; exists (x, tx); auto).
      specialize (Heqs _ Hq). simpl in Heqs. injection Heqs as Heqs.
      rewrite (Hs1 x v1 Hv1), (Hs2 x v2 Hv2) in Heqs. rewrite Hv1, Hv2, Heqs. reflexivity. }
    pose proof (eval_agree e1 _ s1 s2 t Ht HA) as Ev.
    destruct (binds_holds _ _ _ _ _ Hb1 Hx1) as [w1 [Hw1 Hl1]].
    destruct (binds_holds _ _ _ _ _ Hb2 Hx2) as [w2 [Hw2 Hl2]].
    rewrite Ev, Hw2 in Hw1. injection Hw1 as ->.
    unfold hf_holds, lit_holds. cbn [tsem]. rewrite (Hs1 _ _ Hl1), (Hs2 _ _ Hl2).
    simpl. rewrite value_eqb_refl. reflexivity.
Qed.

(** *** A position in [enumerate] determines its element

    [(k, x) in enumerate(l)] is [el in E], [k = el.0] and [x = el.1] in the
    core, where [E] is [enumerate]'s fold ([enum_shape]: a right fold that
    counts down from the list's length, consing [(position, element)] onto
    its list). The positions in a list it makes are distinct
    ([enum_shape_unique]). So two solutions that read the same list (the
    variables [E] reads are equal) and have equal positions have the same
    element, and the same parts of it ([same_pos_hyps_hold]), although the
    checker knows nothing else about an element. *)

(** No two elements of [L] are pairs with the same first part and different
    second parts. *)
Definition pos_unique (L : value) : Prop :=
  forall p a b, In (VPair p a) (elems L) -> In (VPair p b) (elems L) -> a = b.

(** [enumerate]'s step: [(acc.0 - 1, (acc.0, x) :: acc.1)]. *)
Definition enum_step (x a : string) : expr :=
  EPair (EBin OSub (EFst (EVar a)) (EConst (VInt 1) TInt))
        (ECons (EPair (EFst (EVar a)) (EVar x)) (ESnd (EVar a))).

(** [let ... in (fold l from (i, nil) with (x, a) => enum_step x a).1]. *)
Fixpoint enum_shape (e : expr) : bool :=
  match e with
  | ELet _ _ b => enum_shape b
  | ESnd (EFold _ (EPair _ (ENil _)) x a b) =>
      negb (String.eqb x a) && (if expr_eq_dec b (enum_step x a) then true else false)
  | _ => false
  end.

(** What the fold keeps: a counter below every position in its list. *)
Definition enum_inv (v : value) : Prop :=
  exists c L, v = VPair c L /\ pos_unique L /\
    forall w, In w (elems L) -> exists z q u, c = VInt z /\ w = VPair (VInt q) u /\ (z < q)%Z.

Lemma enum_step_inv : forall E x a h va v, String.eqb x a = false -> enum_inv va ->
  eval ((x, h) :: (a, va) :: E) (enum_step x a) = Some v -> enum_inv v.
Proof.
  intros E x a h va v Hxa [c [L [-> [HU HB]]]] Hv.
  assert (Hax : String.eqb a x = false) by (rewrite String.eqb_sym; exact Hxa).
  simpl in Hv. rewrite Hax, String.eqb_refl, String.eqb_refl in Hv.
  destruct c as [| | z | | | | | |]; simpl in Hv; try discriminate.
  injection Hv as <-.
  exists (VInt (z - 1)), (VCons (VPair (VInt z) h) L). split; [reflexivity |]. split.
  - intros p a1 b1 H1 H2. simpl in H1, H2.
    destruct H1 as [E1 | H1]; destruct H2 as [E2 | H2].
    + injection E1 as <- <-. injection E2 as E2. exact E2.
    + injection E1 as <- <-. destruct (HB _ H2) as [z' [q [u [Ez [Ew Hq]]]]].
      injection Ez as <-. injection Ew as <- _. lia.
    + injection E2 as <- <-. destruct (HB _ H1) as [z' [q [u [Ez [Ew Hq]]]]].
      injection Ez as <-. injection Ew as <- _. lia.
    + exact (HU p a1 b1 H1 H2).
  - intros w Hw. simpl in Hw. destruct Hw as [<- | Hw].
    + exists (z - 1)%Z, z, h. split; [reflexivity |]. split; [reflexivity | lia].
    + destruct (HB _ Hw) as [z' [q [u [Ez [Ew Hq]]]]]. injection Ez as <-.
      exists (z - 1)%Z, q, u. split; [reflexivity |]. split; [exact Ew | lia].
Qed.

Lemma enum_fold_inv : forall E l i0 t x a v, String.eqb x a = false ->
  eval E (EFold l (EPair i0 (ENil t)) x a (enum_step x a)) = Some v -> enum_inv v.
Proof.
  intros E l i0 t x a v Hxa Hv. cbn [eval] in Hv.
  destruct (eval E l) as [vl|]; [| discriminate].
  destruct (eval E i0) as [vi|]; [| discriminate].
  revert v Hv. induction vl; intros v Hv; try discriminate.
  - injection Hv as <-. exists vi, VNil. split; [reflexivity |]. split.
    + intros p a1 b1 [].
    + intros w [].
  - destruct ((fix go (v : value) : option value :=
                 match v with
                 | VNil => Some (VPair vi VNil)
                 | VCons h t => match go t with
                                | Some va => eval ((x, h) :: (a, va) :: E) (enum_step x a)
                                | None => None
                                end
                 | _ => None
                 end) vl2) as [va|] eqn:Hgo; [| discriminate].
    exact (enum_step_inv E x a vl1 va v Hxa (IHvl2 va eq_refl) Hv).
Qed.

Lemma enum_shape_cases : forall e, enum_shape e = true ->
  (exists y a b, e = ELet y a b /\ enum_shape b = true) \/
  (exists l i0 t x a, e = ESnd (EFold l (EPair i0 (ENil t)) x a (enum_step x a)) /\ String.eqb x a = false).
Proof.
  intros e H. destruct e; try discriminate H.
  - right. destruct e; try discriminate H.
    destruct e2; try discriminate H. destruct e2_2; try discriminate H.
    cbn [enum_shape] in H. apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H1.
    destruct (expr_eq_dec e3 (enum_step x acc)) as [-> | _]; [| discriminate].
    eexists _, _, _, _, _. split; [reflexivity | exact H1].
  - left. eauto.
Qed.

Theorem enum_shape_unique : forall e E v, enum_shape e = true -> eval E e = Some v -> pos_unique v.
Proof.
  induction e; intros E0 v0 Hs Hv;
    destruct (enum_shape_cases _ Hs) as [[y' [a' [b' [Ee Hb]]]] | [l' [i' [t' [x' [a' [Ee Hxa]]]]]]];
    try discriminate Ee.
  - (* ESnd *) injection Ee as ->.
    remember (EFold l' (EPair i' (ENil t')) x' a' (enum_step x' a')) as f eqn:Hf. cbn [eval] in Hv. subst f.
    destruct (eval E0 (EFold l' (EPair i' (ENil t')) x' a' (enum_step x' a'))) as [w|] eqn:Hw; [| discriminate].
    destruct (enum_fold_inv E0 l' i' t' x' a' w Hxa Hw) as [c [L [-> [HU _]]]].
    injection Hv as <-. exact HU.
  - (* ELet *) injection Ee as -> -> ->. cbn [eval] in Hv.
    destruct (eval E0 a') as [va|]; [| discriminate]. exact (IHe2 _ _ Hb Hv).
Qed.

(** A chain of [.0] and [.1] from a variable. *)
Fixpoint path_of (el : string) (e : expr) : option (list bool) :=
  match e with
  | EVar y => if String.eqb y el then Some [] else None
  | EFst a => option_map (cons true) (path_of el a)
  | ESnd a => option_map (cons false) (path_of el a)
  | _ => None
  end.

Lemma path_of_eval : forall e1 e2 el1 el2 p s1 s2 v,
  path_of el1 e1 = Some p -> path_of el2 e2 = Some p ->
  lookup s1 el1 = Some v -> lookup s2 el2 = Some v -> eval s1 e1 = eval s2 e2.
Proof.
  induction e1; intros e2 el1 el2 p s1 s2 w0 H1 H2 L1 L2; cbn [path_of] in H1; try discriminate H1.
  - destruct (String.eqb x el1) eqn:E; [| discriminate]. apply String.eqb_eq in E. subst x.
    injection H1 as <-.
    destruct e2; cbn [path_of] in H2; try discriminate H2;
      [| destruct (path_of el2 e2); discriminate ..].
    destruct (String.eqb x el2) eqn:E; [| discriminate]. apply String.eqb_eq in E. subst x.
    cbn [eval]. rewrite L1, L2. reflexivity.
  - destruct (path_of el1 e1) as [p1|] eqn:P1; [| discriminate]. injection H1 as <-.
    destruct e2; cbn [path_of] in H2; try discriminate H2.
    + destruct (String.eqb x el2); discriminate.
    + destruct (path_of el2 e2) as [p2|] eqn:P2; [| discriminate]. injection H2 as ->.
      cbn [eval]. rewrite (IHe1 e2 el1 el2 p1 s1 s2 w0 P1 P2 L1 L2). reflexivity.
    + destruct (path_of el2 e2); discriminate.
  - destruct (path_of el1 e1) as [p1|] eqn:P1; [| discriminate]. injection H1 as <-.
    destruct e2; cbn [path_of] in H2; try discriminate H2.
    + destruct (String.eqb x el2); discriminate.
    + destruct (path_of el2 e2); discriminate.
    + destruct (path_of el2 e2) as [p2|] eqn:P2; [| discriminate]. injection H2 as ->.
      cbn [eval]. rewrite (IHe1 e2 el1 el2 p1 s1 s2 w0 P1 P2 L1 L2). reflexivity.
Qed.

(** The [x in e] literals of a body. *)
Definition ins (ls : list literal) : list (string * expr) :=
  flat_map (fun l => match l with LIn x e => [(x, e)] | _ => [] end) ls.

Lemma ins_holds : forall P s ls x e, Forall (holds P s) ls -> In (x, e) (ins ls) ->
  exists l v, eval s e = Some l /\ In v (elems l) /\ lookup s x = Some v.
Proof.
  intros P s ls x e Hf Hin. unfold ins in Hin. apply in_flat_map in Hin as [l [Hl Hx]].
  rewrite Forall_forall in Hf. pose proof (Hf l Hl) as H.
  destruct l as [r ps | r ps | y e' | e' | y e']; simpl in Hx; try contradiction.
  destruct Hx as [E | []]. injection E as <- <-. exact H.
Qed.

(** The variables [e] reads, equal in both rules (as in [same_bind_hyps]). *)
Definition vars_eq (G1 : ctx) (e : expr) : list (tm * tm) :=
  map (fun xt => (TA (AV (fst xt)), TA (AW (fst xt)))) (restrict G1 e).

Definition reads_same (G1 G2 : ctx) (e : expr) : bool :=
  forallb (fun xt => match lookup G2 (fst xt) with Some t => ty_eqb t (snd xt) | None => false end)
          (restrict G1 e)
  && match typeof (restrict G1 e) e with Some _ => true | None => false end.

Lemma vars_eq_eval : forall G1 G2 e V s1 s2,
  env_ok G1 s1 -> env_ok G2 s2 ->
  (forall x v, lookup s1 x = Some v -> V (AV x) = v) -> (forall x v, lookup s2 x = Some v -> V (AW x) = v) ->
  reads_same G1 G2 e = true ->
  Forall (fun ab => tsem V (fst ab) = tsem V (snd ab)) (vars_eq G1 e) ->
  eval s1 e = eval s2 e.
Proof.
  intros G1 G2 e V s1 s2 HE1 HE2 Hs1 Hs2 Hr Heqs. unfold reads_same in Hr.
  apply andb_true_iff in Hr as [Hg2 Ht].
  destruct (typeof (restrict G1 e) e) as [t|] eqn:Hty; [| discriminate].
  apply (eval_agree e (restrict G1 e) s1 s2 t Hty).
  intros x tx Hx. apply lookup_in in Hx as Hin.
  pose proof (proj1 (filter_In _ _ _) Hin) as [HinG1 _].
  destruct (in_lookup _ _ _ HinG1) as [t1 Ht1]. destruct (HE1 x t1 Ht1) as [v1 [Hv1 _]].
  rewrite forallb_forall in Hg2. specialize (Hg2 _ Hin). simpl in Hg2.
  destruct (lookup G2 x) as [t2|] eqn:Ht2; [| discriminate].
  destruct (HE2 x t2 Ht2) as [v2 [Hv2 _]].
  rewrite Forall_forall in Heqs.
  assert (Hq : In (TA (AV x), TA (AW x)) (vars_eq G1 e))
    by (apply in_map_iff; exists (x, tx); auto).
  specialize (Heqs _ Hq). simpl in Heqs. injection Heqs as Heqs.
  rewrite (Hs1 x v1 Hv1), (Hs2 x v2 Hv2) in Heqs. rewrite Hv1, Hv2, Heqs. reflexivity.
Qed.

Definition at_eq (y1 y2 : string) : hf := HL (LTrue (TBin OEq (TA (AV y1)) (TA (AW y2)))).

(** For [el1 in e] in the first rule and [el2 in e] in the second, [e] an
    [enumerate], and positions [k1 = el1.0], [k2 = el2.0]: if [e] reads equal
    variables and [k1 = k2], then [el1 = el2], and every [y1 = el1.p] equals
    every [y2 = el2.p] (the same chain [p] of [.0] and [.1]). *)
Definition same_pos_hyps (G1 G2 : ctx) (r1 r2 : rule) : list hf :=
  let b1 := binds (body r1) in
  let b2 := binds (body r2) in
  flat_map (fun xe1 : string * expr => flat_map (fun xe2 : string * expr =>
    let (el1, e) := xe1 in
    let (el2, e2) := xe2 in
    if expr_eq_dec e e2 then
      if enum_shape e && reads_same G1 G2 e then
        flat_map (fun kb1 : string * expr => flat_map (fun kb2 : string * expr =>
          if expr_eq_dec (snd kb1) (EFst (EVar el1)) then
            if expr_eq_dec (snd kb2) (EFst (EVar el2)) then
              let pre := vars_eq G1 e ++ [(TA (AV (fst kb1)), TA (AW (fst kb2)))] in
              implied pre (at_eq el1 el2) ::
              flat_map (fun yb1 : string * expr => flat_map (fun yb2 : string * expr =>
                match path_of el1 (snd yb1), path_of el2 (snd yb2) with
                | Some p1, Some p2 =>
                    if list_eq_dec Bool.bool_dec p1 p2 then
                      if list_eq_dec Bool.bool_dec p1 [true] then [] (* the positions themselves *)
                      else [implied pre (at_eq (fst yb1) (fst yb2))]
                    else []
                | _, _ => []
                end) b2) b1
            else []
          else []) b2) b1
      else []
    else []) (ins (body r2))) (ins (body r1)).

Lemma same_pos_hyps_hold : forall G1 G2 r1 r2 V s1 s2 P Q,
  env_ok G1 s1 -> env_ok G2 s2 ->
  (forall x v, lookup s1 x = Some v -> V (AV x) = v) -> (forall x v, lookup s2 x = Some v -> V (AW x) = v) ->
  Forall (holds P s1) (body r1) -> Forall (holds Q s2) (body r2) ->
  Forall (hf_holds V) (same_pos_hyps G1 G2 r1 r2).
Proof.
  intros G1 G2 r1 r2 V s1 s2 P Q HE1 HE2 Hs1 Hs2 Hb1 Hb2.
  apply Forall_forall. intros h Hh. unfold same_pos_hyps in Hh.
  apply in_flat_map in Hh as [[el1 e] [Hx1 Hh]]. apply in_flat_map in Hh as [[el2 e2] [Hx2 Hh]].
  destruct (expr_eq_dec e e2) as [<- | _]; [| contradiction].
  destruct (enum_shape e && reads_same G1 G2 e) eqn:Hsh; [| contradiction].
  apply andb_true_iff in Hsh as [Hsh Hrs].
  apply in_flat_map in Hh as [[k1 ek1] [Hk1 Hh]]. apply in_flat_map in Hh as [[k2 ek2] [Hk2 Hh]].
  cbn [fst snd] in Hh.
  destruct (expr_eq_dec ek1 (EFst (EVar el1))) as [-> | _]; [| contradiction].
  destruct (expr_eq_dec ek2 (EFst (EVar el2))) as [-> | _]; [| contradiction].
  set (pre := vars_eq G1 e ++ [(TA (AV k1), TA (AW k2))]) in Hh.
  (* the two elements are equal when [pre] holds *)
  destruct (ins_holds _ _ _ _ _ Hb1 Hx1) as [L1 [w1 [Hl1 [Hw1 Hv1]]]].
  destruct (ins_holds _ _ _ _ _ Hb2 Hx2) as [L2 [w2 [Hl2 [Hw2 Hv2]]]].
  assert (Hsame : Forall (fun ab => tsem V (fst ab) = tsem V (snd ab)) pre -> w1 = w2).
  { intros Heqs. unfold pre in Heqs. apply Forall_app in Heqs as [Hvars Hk].
    rewrite (vars_eq_eval G1 G2 e V s1 s2 HE1 HE2 Hs1 Hs2 Hrs Hvars), Hl2 in Hl1.
    injection Hl1 as HL. subst L2.
    destruct (binds_holds _ _ _ _ _ Hb1 Hk1) as [u1 [Hu1 Hlk1]].
    destruct (binds_holds _ _ _ _ _ Hb2 Hk2) as [u2 [Hu2 Hlk2]].
    cbn [eval] in Hu1, Hu2. rewrite Hv1 in Hu1. rewrite Hv2 in Hu2.
    destruct w1 as [| | | | a1 b1 | | | |]; try discriminate Hu1.
    destruct w2 as [| | | | a2 b2 | | | |]; try discriminate Hu2.
    injection Hu1 as <-. injection Hu2 as <-.
    inversion Hk as [| ab ? Hk0 _]. subst. cbn [fst snd tsem] in Hk0. injection Hk0 as Hk0.
    rewrite (Hs1 _ _ Hlk1), (Hs2 _ _ Hlk2) in Hk0. subst a2.
    rewrite (enum_shape_unique e s2 L1 Hsh Hl2 a1 b1 b2 Hw1 Hw2). reflexivity. }
  assert (Hpre : Forall (fun ab => simple (fst ab) = true /\ simple (snd ab) = true) pre).
  { unfold pre, vars_eq. apply Forall_app. split.
    - apply Forall_forall. intros ab Hab. apply in_map_iff in Hab as [xt [<- _]]. split; reflexivity.
    - constructor; [split; reflexivity | constructor]. }
  destruct Hh as [<- | Hh].
  - apply implied_holds; [exact Hpre |]. intros Heqs. rewrite <- (Hsame Heqs) in Hv2.
    unfold at_eq, hf_holds, lit_holds. cbn [tsem]. rewrite (Hs1 _ _ Hv1), (Hs2 _ _ Hv2).
    simpl. rewrite value_eqb_refl. reflexivity.
  - apply in_flat_map in Hh as [[y1 ey1] [Hy1 Hh]]. apply in_flat_map in Hh as [[y2 ey2] [Hy2 Hh]].
    cbn [fst snd] in Hh.
    destruct (path_of el1 ey1) as [p1|] eqn:P1; [| contradiction].
    destruct (path_of el2 ey2) as [p2|] eqn:P2; [| contradiction].
    destruct (list_eq_dec Bool.bool_dec p1 p2) as [<- | _]; [| contradiction].
    destruct (list_eq_dec Bool.bool_dec p1 [true]) as [_ | _]; [contradiction |].
    destruct Hh as [<- | []].
    apply implied_holds; [exact Hpre |]. intros Heqs. rewrite <- (Hsame Heqs) in Hv2.
    destruct (binds_holds _ _ _ _ _ Hb1 Hy1) as [z1 [Hz1 Hly1]].
    destruct (binds_holds _ _ _ _ _ Hb2 Hy2) as [z2 [Hz2 Hly2]].
    rewrite (path_of_eval ey1 ey2 el1 el2 p1 s1 s2 w1 P1 P2 Hv1 Hv2), Hz2 in Hz1. injection Hz1 as <-.
    unfold at_eq, hf_holds, lit_holds. cbn [tsem]. rewrite (Hs1 _ _ Hly1), (Hs2 _ _ Hly2).
    simpl. rewrite value_eqb_refl. reflexivity.
Qed.

Definition key_pair_pass (compact : bool) (D : list reldecl) (I : props) (K : list (rel * list nat)) (defs : list rule)
    (ks : list nat) (r1 r2 : rule) : option (list lit) :=
  match check_body D [] (body r1), check_body D [] (body r2), cols D (head r1) with
  | Some G1, Some G2, Some ts =>
      let n1 := length (insts (body r1)) in
      let all := insts (body r1) ++ insts (body r2) in
      let h2 := length all in
      let negs := neg_queries AV (body r1) ++ neg_queries AW (body r2) in
      let cl := closures defs all in
      let Qs := negs ++ map (fun e => fst (fst e)) cl in
      refute refute_fuel (pair_aenv D G1 G2 all (head r1) h2) []
        ((body_hyps_n AV compact I 0 (body r1) ++ body_hyps_n AW compact I n1 (body r2)
          ++ head_eqs_n AV compact AH 0 (head_args r1) ++ head_eqs_n AW compact (AF h2) 0 (head_args r2)
          ++ map (fun i => HL (LTrue (TBin OEq (TA (AH i)) (TA (AF h2 i))))) ks
          ++ key_hyps K all
          ++ map (fun k => HL (LFalse (TA (AE k)))) (seq 0 (length negs))
          ++ inst_query_hyps all Qs ++ cover_hyps Qs ++ closure_hyps (length negs) cl
          ++ same_col_hyps G1 G2 r1 r2 h2 ++ same_bind_hyps G1 G2 r1 r2 ++ same_pos_hyps G1 G2 r1 r2)
         ++ [hor (map (fun i => LFalse (TBin OEq (TA (AH i)) (TA (AF h2 i)))) (seq 0 (length ts))) HF])
  | _, _, _ => Some []
  end.

Lemma neg_queries_simple : forall mkv ls, (forall x, simple (TA (mkv x)) = true) ->
  forallb q_simple (neg_queries mkv ls) = true.
Proof.
  intros mkv ls Hm. induction ls as [|l ls IH]; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; simpl; auto.
  rewrite IH, andb_true_r. unfold q_simple. simpl. apply forallb_forall. intros a Ha.
  apply in_map_iff in Ha as [p [<- _]]. destruct p as [x| |c]; simpl; auto. exact (Hm x).
Qed.

Lemma closures_simple : forall defs all, forallb q_simple (map (fun e => fst (fst e)) (closures defs all)) = true.
Proof.
  intros defs all. apply forallb_forall. intros q Hq. apply in_map_iff in Hq as [[[q' eqs] ts] [<- Hin]].
  apply In_nth_error in Hin as [k Hk]. destruct (closures_in _ _ _ _ Hk) as [j [r [ps [rq [_ [_ He]]]]]].
  apply (closure_entry_simple _ _ _ _ _ _ _ He).
Qed.

Lemma nth_differs : forall (vs ws : list value), length vs = length ws -> vs <> ws ->
  exists i, i < length vs /\ nth i vs VUnit <> nth i ws VUnit.
Proof.
  induction vs as [|v vs IH]; intros [|w ws] Hl Hne; simpl in Hl; try discriminate.
  - contradiction.
  - destruct (value_eq_dec v w) as [-> | Hvw].
    + destruct (IH ws ltac:(lia) (fun E => Hne (f_equal _ E))) as [i [Hi Hn]].
      exists (S i). simpl. split; [lia | exact Hn].
    + exists 0. simpl. split; [lia | exact Hvw].
Qed.

Lemma in_seq_lt : forall i n, In i (seq 0 n) -> i < n.
Proof. intros i n H. apply in_seq in H. lia. Qed.

Theorem key_pair_pass_sound : forall compact D I K defs ks r1 r2 d s1 s2 vs1 vs2 ts,
  key_pair_pass compact D I K defs ks r1 r2 = None ->
  cols D (head r1) = Some ts ->
  typed D (in_db d) -> (forall f, In f d -> inv_fact I (in_db d) f) ->
  (forall r k, In (r, k) K -> key_holds (in_db d) r k) ->
  (forall rq, In rq defs -> check_rule D rq = true) ->
  (forall rq f, In rq defs -> consequence (in_db d) rq f -> In f d) ->
  Forall (holds (in_db d) s1) (body r1) -> Forall (holds (in_db d) s2) (body r2) ->
  eval_exprs s1 (head_args r1) = Some vs1 -> eval_exprs s2 (head_args r2) = Some vs2 ->
  check_values vs1 ts = true -> check_values vs2 ts = true ->
  project ks vs1 = project ks vs2 -> vs1 = vs2.
Proof.
  intros compact D I K defs ks r1 r2 d s1 s2 vs1 vs2 ts Hk Hc Hty Hall HK Hdefs Hcl Hb1 Hb2 He1 He2 Ht1 Ht2 Hp.
  unfold key_pair_pass in Hk.
  destruct (check_body D [] (body r1)) as [G1|] eqn:Hg1; try discriminate.
  destruct (check_body D [] (body r2)) as [G2|] eqn:Hg2; try discriminate.
  rewrite Hc in Hk.
  destruct (list_eq_dec value_eq_dec vs1 vs2) as [E | Hne]; [exact E | exfalso].
  destruct (insts_facts_len _ _ _ Hb1) as [fs1 [Hl1 Hf1]].
  destruct (insts_facts_len _ _ _ Hb2) as [fs2 [Hl2 Hf2]].
  set (n1 := length (insts (body r1))) in *.
  set (all := insts (body r1) ++ insts (body r2)) in *.
  set (h2 := length all) in *.
  set (negs := neg_queries AV (body r1) ++ neg_queries AW (body r2)) in *.
  set (cl := closures defs all) in *.
  set (Qs := negs ++ map (fun e => fst (fst e)) cl) in *.
  set (V0 := fun a => match a with
                      | AV x => match lookup s1 x with Some v => v | None => VUnit end
                      | AW x => match lookup s2 x with Some v => v | None => VUnit end
                      | AF j i => nth i (nth j (fs1 ++ fs2 ++ [vs2]) []) VUnit
                      | AH i => nth i vs1 VUnit
                      | AE _ => VUnit
                      end).
  set (V := with_ex V0 d Qs).
  assert (HP : typed D (in_db d)) by exact Hty.
  assert (HE1 : env_ok G1 s1) by (eapply holds_env_ok; eauto; intros x t H; discriminate).
  assert (HE2 : env_ok G2 s2) by (eapply holds_env_ok; eauto; intros x t H; discriminate).
  assert (Hs1 : forall x v, lookup s1 x = Some v -> V (AV x) = v).
  { intros x v Hx. unfold V, with_ex, V0. rewrite Hx. reflexivity. }
  assert (Hs2 : forall x v, lookup s2 x = Some v -> V (AW x) = v).
  { intros x v Hx. unfold V, with_ex, V0. rewrite Hx. reflexivity. }
  assert (Hlen12 : length (fs1 ++ fs2) = h2) by (unfold h2, all; rewrite !length_app; lia).
  assert (HV1 : forall k i, k < n1 -> V (AF k i) = nth i (nth k fs1 []) VUnit).
  { intros k i Hk'. unfold V, with_ex, V0. rewrite app_nth1 by lia. reflexivity. }
  assert (HV2 : forall k i, k < length (insts (body r2)) -> V (AF (n1 + k) i) = nth i (nth k fs2 []) VUnit).
  { intros k i Hk'. unfold V, with_ex, V0. rewrite app_nth2 by lia.
    replace (n1 + k - length fs1) with k by lia. rewrite app_nth1 by lia. reflexivity. }
  assert (HVh : forall i, V (AF h2 i) = nth i vs2 VUnit).
  { intros i. unfold V, with_ex, V0. rewrite <- Hlen12, app_assoc, app_nth2 by lia.
    rewrite Nat.sub_diag. reflexivity. }
  assert (Hfacts : facts_ok V d all (fs1 ++ fs2)).
  { intros j r ps Hj. unfold all in Hj.
    destruct (Nat.lt_ge_cases j n1) as [Hj1 | Hj1].
    - rewrite nth_error_app1 in Hj by lia. destruct (Hf1 j r ps Hj) as [Hin Hm].
      rewrite app_nth1 by lia. split; [exact Hin |]. split; [symmetry; eapply Forall2_length; eauto |].
      intros i. apply HV1. exact Hj1.
    - rewrite nth_error_app2 in Hj by lia. destruct (Hf2 (j - n1) r ps Hj) as [Hin Hm].
      assert (Hlt : j - n1 < length (insts (body r2))) by (apply nth_error_Some; unfold n1; intros Hn0; rewrite Hn0 in Hj; discriminate).
      rewrite app_nth2 by lia. replace (j - length fs1) with (j - n1) by lia.
      split; [exact Hin |]. split; [symmetry; eapply Forall2_length; eauto |].
      intros i. replace j with (n1 + (j - n1)) at 1 by lia. apply HV2. exact Hlt. }
  (* the types of the atoms *)
  assert (HVt : vtyped (pair_aenv D G1 G2 all (head r1) h2) V).
  { intros a t Ha. destruct a as [x | j i | i | x | k]; simpl in Ha; try discriminate.
    - destruct (HE1 x t Ha) as [v [Hx Hv]]. rewrite (Hs1 x v Hx). exact Hv.
    - destruct (Nat.eqb j h2) eqn:Ej.
      + apply Nat.eqb_eq in Ej. subst j. rewrite HVh. rewrite Hc in Ha.
        eapply check_values_nth; eauto.
      + destruct (nth_error all j) as [[r ps]|] eqn:Hj; try discriminate.
        destruct (cols D r) as [ts'|] eqn:Hcr; try discriminate.
        destruct (Hfacts j r ps Hj) as [Hin [_ Hv]]. rewrite Hv.
        destruct (Hty _ Hin) as [ts'' [Hc'' Hv'']]. simpl in Hc'', Hv''. rewrite Hcr in Hc''.
        inversion Hc''; subst. eapply check_values_nth; eauto.
    - rewrite Hc in Ha. unfold V, with_ex, V0. eapply check_values_nth; eauto.
    - destruct (HE2 x t Ha) as [v [Hx Hv]]. rewrite (Hs2 x v Hx). exact Hv. }
  assert (Hqs : forallb q_simple Qs = true).
  { unfold Qs, negs, cl. rewrite !forallb_app, !neg_queries_simple, closures_simple by reflexivity. reflexivity. }
  apply (refute_sound _ _ V [] _ HVt Hk); [constructor |].
  repeat rewrite <- app_assoc. repeat (apply Forall_app; split).
  - apply (body_hyps_n_hold AV compact I V (in_db d) (in_db d) s1 (body r1) 0 Hs1); [| exact Hb1 |].
    + intros k r ps Hn. destruct (Hf1 k r ps Hn) as [Hin Hm]. exists (nth k fs1 []).
      split; [exact Hin |]. split; [exact Hm |]. intros i. apply HV1.
      apply nth_error_Some. intros Hn0. rewrite Hn0 in Hn. discriminate.
    + intros x ps vs _ Hin _. apply Hall, Hin.
  - apply (body_hyps_n_hold AW compact I V (in_db d) (in_db d) s2 (body r2) n1 Hs2); [| exact Hb2 |].
    + intros k r ps Hn. destruct (Hf2 k r ps Hn) as [Hin Hm]. exists (nth k fs2 []).
      split; [exact Hin |]. split; [exact Hm |]. intros i. apply HV2.
      apply nth_error_Some. intros Hn0. rewrite Hn0 in Hn. discriminate.
    + intros x ps vs _ Hin _. apply Hall, Hin.
  - apply (head_eqs_n_hold AV compact AH V s1 (head_args r1) 0 vs1 Hs1 He1). intros n _. reflexivity.
  - apply (head_eqs_n_hold AW compact (AF h2) V s2 (head_args r2) 0 vs2 Hs2 He2). intros n _. apply HVh.
  - apply Forall_forall. intros h Hh. apply in_map_iff in Hh as [i [<- Hi]].
    assert (Hn : nth i vs1 VUnit = nth i vs2 VUnit).
    { assert (Hpi : nth_error vs1 i = nth_error vs2 i).
      { clear -Hp Hi. unfold project in Hp. induction ks as [|k ks IH]; [contradiction |]. simpl in Hp.
        injection Hp as H1 H2. destruct Hi as [<- | Hi]; [exact H1 | apply IH; auto]. }
      destruct (nth_error vs1 i) eqn:E1; destruct (nth_error vs2 i) eqn:E2; try discriminate.
      - injection Hpi as ->. erewrite !nth_error_nth by eassumption. reflexivity.
      - apply nth_error_None in E1. apply nth_error_None in E2. rewrite !nth_overflow by lia. reflexivity. }
    unfold hf_holds, lit_holds. cbn [tsem]. rewrite HVh.
    replace (V (AH i)) with (nth i vs1 VUnit) by reflexivity.
    rewrite Hn. simpl. rewrite value_eqb_refl. reflexivity.
  - eapply key_hyps_hold; eauto.
  - apply Forall_forall. intros h Hh. apply in_map_iff in Hh as [k [<- Hk']].
    apply in_seq_lt in Hk'.
    assert (Hq : exists q, nth_error Qs k = Some q /\ In q negs).
    { unfold Qs. rewrite nth_error_app1 by exact Hk'.
      destruct (nth_error negs k) as [q|] eqn:Eq; [| apply nth_error_None in Eq; lia].
      exists q. split; [reflexivity | eapply nth_error_In; eauto]. }
    destruct Hq as [q [Hq Hqn]]. apply (ae_false V0 d Qs k q Hq).
    unfold negs in Hqn. apply in_app_or in Hqn as [Hqn | Hqn].
    + eapply (neg_queries_fail AV V0 d s1 (body r1) D G1); eauto;
        intros x v Hx; unfold V0; rewrite Hx; reflexivity.
    + eapply (neg_queries_fail AW V0 d s2 (body r2) D G2); eauto;
        intros x v Hx; unfold V0; rewrite Hx; reflexivity.
  - eapply inst_query_hyps_hold; eauto.
  - apply cover_hyps_hold. exact Hqs.
  - eapply closure_hyps_hold; eauto.
  - exact (same_col_hyps_hold G1 G2 r1 r2 h2 V s1 s2 vs1 vs2 HE1 HE2 Hs1 Hs2 He1 He2 (fun i => eq_refl) HVh).
  - exact (same_bind_hyps_hold G1 G2 r1 r2 V s1 s2 _ _ HE1 HE2 Hs1 Hs2 Hb1 Hb2).
  - exact (same_pos_hyps_hold G1 G2 r1 r2 V s1 s2 _ _ HE1 HE2 Hs1 Hs2 Hb1 Hb2).
  - constructor; [| constructor]. apply hor_holds. left.
    pose proof (check_values_length _ _ Ht1) as L1. pose proof (check_values_length _ _ Ht2) as L2.
    destruct (nth_differs vs1 vs2 ltac:(lia) Hne) as [i [Hi Hd]].
    apply Exists_exists. exists (LFalse (TBin OEq (TA (AH i)) (TA (AF h2 i)))). split.
    + apply in_map_iff. exists i. split; [reflexivity | apply in_seq; lia].
    + unfold lit_holds. cbn [tsem]. rewrite HVh.
      replace (V (AH i)) with (nth i vs1 VUnit) by reflexivity. simpl.
      destruct (value_eqb (nth i vs1 VUnit) (nth i vs2 VUnit)) eqn:Eb; [| reflexivity].
      apply value_eqb_eq in Eb. contradiction.
Qed.

(** Expanding a deep chain of lets can duplicate earlier symbolic values at
    every read. First try the existing functional-dependency hypotheses for
    such rules. If more arithmetic or guards are needed, run the full check. *)
Fixpoint deep_lets (remaining : nat) (e : expr) : bool :=
  match e with
  | ELet _ a b => match remaining with O => true | S n => deep_lets remaining a || deep_lets n b end
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => deep_lets remaining a
  | EBin _ a b | EPair a b | ECons a b => deep_lets remaining a || deep_lets remaining b
  | ECase a _ b _ c | EIf a b c | EFold a b _ _ c =>
      deep_lets remaining a || deep_lets remaining b || deep_lets remaining c
  | _ => false
  end.

Definition uses_deep_lets r :=
  existsb (deep_lets 7) (head_args r) ||
  existsb (fun l => match l with LBind _ e | LGuard e => deep_lets 7 e | _ => false end) (body r).

Definition key_pair0 D I K defs ks r1 r2 :=
  let pass compact := key_pair_pass compact D I K defs ks r1 r2 in
  if uses_deep_lets r1 || uses_deep_lets r2 then
    match pass true with None => None | Some _ => pass false end
  else pass false.

Theorem key_pair0_sound : forall D I K defs ks r1 r2 d s1 s2 vs1 vs2 ts,
  key_pair0 D I K defs ks r1 r2 = None ->
  cols D (head r1) = Some ts ->
  typed D (in_db d) -> (forall f, In f d -> inv_fact I (in_db d) f) ->
  (forall r k, In (r, k) K -> key_holds (in_db d) r k) ->
  (forall rq, In rq defs -> check_rule D rq = true) ->
  (forall rq f, In rq defs -> consequence (in_db d) rq f -> In f d) ->
  Forall (holds (in_db d) s1) (body r1) -> Forall (holds (in_db d) s2) (body r2) ->
  eval_exprs s1 (head_args r1) = Some vs1 -> eval_exprs s2 (head_args r2) = Some vs2 ->
  check_values vs1 ts = true -> check_values vs2 ts = true ->
  project ks vs1 = project ks vs2 -> vs1 = vs2.
Proof.
  intros D I K defs ks r1 r2 d s1 s2 vs1 vs2 ts Hk. unfold key_pair0 in Hk.
  destruct (uses_deep_lets r1 || uses_deep_lets r2); [destruct (key_pair_pass true D I K defs ks r1 r2) eqn:F|];
    eapply key_pair_pass_sound; eassumption.
Qed.

(** The pair check proper. Its closures (a one-atom rule firing forward
    from a fact the pair reads) only ever meet a contradiction through a
    fact the two rules ask about with [not]: nothing else says that a fact
    asked about is missing. So only the rules making a relation the pair
    negates are offered, and the rest are left out, which is always sound
    (fewer hypotheses). With many one-atom rules reading what the pair reads
    (many rules for one reply, each on its own path), this keeps one pair's
    proof from growing with the program. *)
Definition neg_rels (ls : list literal) : list rel :=
  flat_map (fun l => match l with LNeg r _ => [r] | _ => [] end) ls.

Definition closure_rules (b1 b2 : list literal) (defs : list rule) : list rule :=
  filter (fun rq => existsb (String.eqb (head rq)) (neg_rels b1 ++ neg_rels b2)) defs.

Definition key_pair (D : list reldecl) (I : props) (K : list (rel * list nat)) (defs : list rule)
    (ks : list nat) (r1 r2 : rule) : option (list lit) :=
  key_pair0 D I K (closure_rules (body r1) (body r2) defs) ks r1 r2.

Theorem key_pair_sound : forall D I K defs ks r1 r2 d s1 s2 vs1 vs2 ts,
  key_pair D I K defs ks r1 r2 = None ->
  cols D (head r1) = Some ts ->
  typed D (in_db d) -> (forall f, In f d -> inv_fact I (in_db d) f) ->
  (forall r k, In (r, k) K -> key_holds (in_db d) r k) ->
  (forall rq, In rq defs -> check_rule D rq = true) ->
  (forall rq f, In rq defs -> consequence (in_db d) rq f -> In f d) ->
  Forall (holds (in_db d) s1) (body r1) -> Forall (holds (in_db d) s2) (body r2) ->
  eval_exprs s1 (head_args r1) = Some vs1 -> eval_exprs s2 (head_args r2) = Some vs2 ->
  check_values vs1 ts = true -> check_values vs2 ts = true ->
  project ks vs1 = project ks vs2 -> vs1 = vs2.
Proof.
  intros D I K defs ks r1 r2 d s1 s2 vs1 vs2 ts Hk Hc Hty Hall HK Hdefs Hcl.
  eapply key_pair0_sound; [exact Hk | exact Hc | exact Hty | exact Hall | exact HK | |].
  - intros rq Hrq. apply filter_In in Hrq as [Hrq _]. exact (Hdefs rq Hrq).
  - intros rq f Hrq. apply filter_In in Hrq as [Hrq _]. exact (Hcl rq f Hrq).
Qed.

(** ** Every derived fact has a rule that made it *)

Theorem strata_supported : forall ss B M, strata_model ss B M -> strat_ok ss = true ->
  Forall neg_frozen ss ->
  forall f, M f -> B f \/ exists r, In r (concat ss) /\ consequence M r f.
Proof.
  intros ss B M H. induction H as [B M HS | s ss B M1 M Hl Hm IH]; intros Hok Hfz f Hf.
  - left. apply HS, Hf.
  - inversion Hfz as [|s' ss' Hfs Hfss]; subst.
    pose proof Hok as Hok'. simpl in Hok'. apply andb_true_iff in Hok' as [_ Hok'].
    destruct (IH Hok' Hfss f Hf) as [H1 | [r [Hr Hc]]].
    + destruct (least_model_supported s B M1 Hfs Hl f H1) as [H2 | [r [Hr Hc]]]; [left; exact H2 |].
      right. exists r. split; [simpl; apply in_or_app; left; exact Hr |].
      eapply consequence_transfer; [| | | exact Hc].
      * intros x ps vs _ Hx. eapply strata_model_sub; eauto.
      * intros x ps vs Hx HM. destruct (strata_model_framed _ _ _ Hm _ HM) as [H3 | H3]; [exact H3 |].
        exfalso. eapply (strat_ok_reads s ss r Hok Hr x ps); [right; exact Hx | exact H3].
      * intros _ x ps vs Hx. split.
        -- intros H3. eapply strata_model_sub; eauto.
        -- intros HM. destruct (strata_model_framed _ _ _ Hm _ HM) as [H3 | H3]; [exact H3 |].
           exfalso. eapply (strat_ok_reads s ss r Hok Hr x ps); [exact Hx | exact H3].
    + right. exists r. split; [simpl; apply in_or_app; right; exact Hr | exact Hc].
Qed.

(** ** Keys of a relation, from its rules *)

(** Every pair of rules of [R] (plain rules, each pair checked). *)
(** Two rules whose heads put different constants in a key column never
    make facts that share the key: no case split needed (a page has hundreds
    of node rules, one constant kind each). *)
Definition head_const (r : rule) (i : nat) : option value :=
  match nth_error (head_args r) i with Some (EConst v _) => Some v | _ => None end.

Definition const_clash (ks : list nat) (r1 r2 : rule) : bool :=
  existsb (fun i => match head_const r1 i, head_const r2 i with
                    | Some a, Some b => negb (value_eqb a b)
                    | _, _ => false
                    end) ks.

(** Each unordered pair of [rs] once: a rule with itself, and with each
    rule after it. A key is symmetric (two facts that agree on it are the
    same, whichever came from which rule), so one order of each pair is
    enough. *)
Fixpoint tri_ok (f : rule -> rule -> bool) (rs : list rule) : bool :=
  match rs with
  | [] => true
  | r :: rest => f r r && forallb (f r) rest && tri_ok f rest
  end.

Lemma tri_ok_pair : forall f rs r1 r2, tri_ok f rs = true -> In r1 rs -> In r2 rs -> f r1 r2 = true \/ f r2 r1 = true.
Proof.
  intros f. induction rs as [|r rest IH]; intros r1 r2 H H1 H2; [contradiction |].
  simpl in H. apply andb_true_iff in H as [H Ht]. apply andb_true_iff in H as [Hrr Hf].
  rewrite forallb_forall in Hf.
  destruct H1 as [<- | H1]; destruct H2 as [<- | H2].
  - left. exact Hrr.
  - left. apply Hf, H2.
  - right. apply Hf, H1.
  - apply IH; assumption.
Qed.

Lemma tri_ok_mono : forall (f g : rule -> rule -> bool) rs, (forall a b, g a b = true -> f a b = true) ->
  tri_ok g rs = true -> tri_ok f rs = true.
Proof.
  intros f g. induction rs as [|r rest IH]; intros Hfg H; [reflexivity |].
  simpl in *. apply andb_true_iff in H as [H Ht]. apply andb_true_iff in H as [Hrr Hg].
  rewrite (Hfg _ _ Hrr), (IH Hfg Ht). simpl.
  rewrite forallb_forall in Hg. rewrite andb_true_r. apply forallb_forall. intros x Hx. apply Hfg, Hg, Hx.
Qed.

(** Constant-column bucket partitioning for key checks: rules with distinct
    constants in a key column cannot agree on that key, so checking rules
    partitioned into equal-constant buckets plus wildcards avoids quadratic
    pairs across large UI/route rule sets (O(N log N) instead of O(N^2)). *)
Definition vle (a b : value) : Prop := value_cmp a b <> Gt.

Lemma vle_trans : forall a b c, vle a b -> vle b c -> vle a c.
Proof.
  intros a b c Hab Hbc. unfold vle in *.
  destruct (value_cmp a b) eqn:E1; [apply value_cmp_eq in E1; subst; exact Hbc | | contradiction].
  destruct (value_cmp b c) eqn:E2; [apply value_cmp_eq in E2; subst; rewrite E1; discriminate | | contradiction].
  rewrite (value_cmp_trans a b c E1 E2). discriminate.
Qed.

Lemma vlt_vle_trans : forall a b c, value_cmp a b = Lt -> vle b c -> value_cmp a c = Lt.
Proof.
  intros a b c Hab Hbc. unfold vle in Hbc.
  destruct (value_cmp b c) eqn:E2; [apply value_cmp_eq in E2; subst; exact Hab | | contradiction].
  exact (value_cmp_trans a b c Hab E2).
Qed.

Fixpoint vle_sorted (l : list (value * rule)) : bool :=
  match l with
  | [] | [_] => true
  | (v1, _) :: (((v2, _) :: _) as rest) =>
      match value_cmp v1 v2 with Gt => false | _ => vle_sorted rest end
  end.

Lemma vle_sorted_hd : forall v r l, vle_sorted ((v, r) :: l) = true ->
  forall v' r', In (v', r') l -> vle v v'.
Proof.
  intros v r l. revert v r. induction l as [|[v2 r2] rest IH]; intros v r Hs v' r' Hin; [contradiction |].
  cbn [vle_sorted] in Hs.
  destruct (value_cmp v v2) eqn:Ev; try discriminate.
  - apply value_cmp_eq in Ev. subst v2.
    destruct Hin as [E | Hin]; [injection E as <- <-; unfold vle; rewrite value_cmp_refl; discriminate | exact (IH v r2 Hs v' r' Hin)].
  - destruct Hin as [E | Hin]; [injection E as <- <-; unfold vle; rewrite Ev; discriminate |].
    apply (vle_trans v v2 v'); [unfold vle; rewrite Ev; discriminate | exact (IH v2 r2 Hs v' r' Hin)].
Qed.

Fixpoint rmerge (fuel : nat) (a b : list (value * rule)) : list (value * rule) :=
  match fuel, a, b with
  | O, _, _ => a ++ b
  | _, [], _ => b
  | _, _, [] => a
  | S f, ((va, ra) as x) :: a', ((vb, rb) as y) :: b' =>
      match value_cmp va vb with
      | Gt => y :: rmerge f a b'
      | _ => x :: rmerge f a' b
      end
  end.

Lemma rmerge_in : forall fuel a b x, In x a \/ In x b -> In x (rmerge fuel a b).
Proof.
  induction fuel as [|f IH]; intros a b x H; simpl.
  - apply in_or_app. exact H.
  - destruct a as [|[va ra] a']; [destruct H as [[] | H]; exact H |].
    destruct b as [|[vb rb] b']; [destruct H as [H | []]; exact H |].
    destruct (value_cmp va vb).
    + destruct H as [[<- | H] | H]; [left; reflexivity | right; apply IH; auto | right; apply IH; auto].
    + destruct H as [[<- | H] | H]; [left; reflexivity | right; apply IH; auto | right; apply IH; auto].
    + destruct H as [H | [<- | H]]; [right; apply IH; auto | left; reflexivity | right; apply IH; auto].
Qed.

Fixpoint rmerge_pairs (l : list (list (value * rule))) : list (list (value * rule)) :=
  match l with
  | a :: b :: rest => rmerge (length a + length b) a b :: rmerge_pairs rest
  | _ => l
  end.

Lemma rmerge_pairs_in : forall l g x, In g l -> In x g -> exists g', In g' (rmerge_pairs l) /\ In x g'.
Proof.
  intro l. induction l as [l IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ (@length _))).
  destruct l as [|a [|b rest]]; intros g x Hg Hx.
  - contradiction.
  - destruct Hg as [<- | []]. exists a. simpl. auto.
  - destruct Hg as [<- | [<- | Hg]]; cbn [rmerge_pairs].
    + exists (rmerge (length a + length b) a b). split; [left; reflexivity | apply rmerge_in; auto].
    + exists (rmerge (length a + length b) a b). split; [left; reflexivity | apply rmerge_in; auto].
    + destruct (IH rest ltac:(unfold Wf_nat.ltof; simpl; lia) g x Hg Hx) as [g' [Hg' Hx']].
      exists g'. split; [right; exact Hg' | exact Hx'].
Qed.

Fixpoint rsort_runs (fuel : nat) (runs : list (list (value * rule))) : list (value * rule) :=
  match runs with
  | [] => []
  | [r] => r
  | _ =>
      match fuel with
      | O => concat runs
      | S f => rsort_runs f (rmerge_pairs runs)
      end
  end.

Lemma rsort_runs_in : forall fuel runs g x, In g runs -> In x g -> In x (rsort_runs fuel runs).
Proof.
  induction fuel as [|f IH]; intros runs g x Hg Hx.
  - destruct runs as [|r1 [|r2 rest]]; cbn [rsort_runs].
    + contradiction.
    + destruct Hg as [<- | []]. exact Hx.
    + apply in_concat. exists g. auto.
  - destruct runs as [|r1 [|r2 rest]]; cbn [rsort_runs].
    + contradiction.
    + destruct Hg as [<- | []]. exact Hx.
    + destruct (rmerge_pairs_in (r1 :: r2 :: rest) g x Hg Hx) as [g' [Hg' Hx']].
      exact (IH _ g' x Hg' Hx').
Qed.

Definition rsort (l : list (value * rule)) : list (value * rule) :=
  rsort_runs (length l) (map (fun x => [x]) l).

Lemma rsort_in : forall l x, In x l -> In x (rsort l).
Proof.
  intros l x Hx. unfold rsort.
  eapply rsort_runs_in; [apply in_map_iff; exists x; split; [reflexivity | exact Hx] | left; reflexivity].
Qed.

Fixpoint group_sorted_acc (v : value) (acc : list rule) (l : list (value * rule)) : list (list rule) :=
  match l with
  | [] => [acc]
  | (v', r) :: rest =>
      if value_eqb v v' then group_sorted_acc v (r :: acc) rest
      else acc :: group_sorted_acc v' [r] rest
  end.

Definition group_sorted (l : list (value * rule)) : list (list rule) :=
  match l with
  | [] => []
  | (v, r) :: rest => group_sorted_acc v [r] rest
  end.

Lemma group_sorted_acc_in : forall l v acc r,
  In r acc \/ (exists w, In (w, r) l) ->
  exists g, In g (group_sorted_acc v acc l) /\ In r g.
Proof.
  induction l as [|[v' r'] rest IH]; intros v acc r H; cbn [group_sorted_acc].
  - destruct H as [H | [w []]]. exists acc. split; [left; reflexivity | exact H].
  - destruct (value_eqb v v').
    + apply IH. destruct H as [H | [w [E | H]]].
      * left; right; exact H.
      * injection E as _ ->. left; left; reflexivity.
      * right; eauto.
    + destruct H as [H | [w [E | H]]].
      * exists acc. split; [left; reflexivity | exact H].
      * injection E as _ ->.
        destruct (IH v' [r] r (or_introl (or_introl eq_refl))) as [g [Hg Hr]].
        exists g. split; [right; exact Hg | exact Hr].
      * destruct (IH v' [r'] r (or_intror (ex_intro _ w H))) as [g [Hg Hr]].
        exists g. split; [right; exact Hg | exact Hr].
Qed.

Lemma group_sorted_acc_same : forall l v acc,
  (forall w r', In (w, r') l -> vle v w) ->
  vle_sorted l = true ->
  forall u r1 r2,
    ((u = v /\ In r1 acc) \/ In (u, r1) l) ->
    ((u = v /\ In r2 acc) \/ In (u, r2) l) ->
    exists g, In g (group_sorted_acc v acc l) /\ In r1 g /\ In r2 g.
Proof.
  induction l as [|[v' r'] rest IH]; intros v acc Hle Hs u r1 r2 H1 H2; cbn [group_sorted_acc].
  - destruct H1 as [[-> H1] | []]; destruct H2 as [[_ H2] | []].
    exists acc. split; [left; reflexivity | split; assumption].
  - assert (Hvv' : vle v v') by (apply (Hle v' r'); left; reflexivity).
    assert (Hrest : vle_sorted rest = true).
    { destruct rest as [|[v2 r2'] rest']; [reflexivity |].
      cbn [vle_sorted] in Hs. destruct (value_cmp v' v2); [exact Hs | exact Hs | discriminate]. }
    destruct (value_eqb v v') eqn:Eqv.
    + apply value_eqb_eq in Eqv. subst v'.
      apply (IH v (r' :: acc) (fun w rw Hw => Hle w rw (or_intror Hw)) Hrest u r1 r2).
      * destruct H1 as [[-> H1] | [E | H1]]; [left; split; [reflexivity | right; exact H1] | injection E as -> ->; left; split; [reflexivity | left; reflexivity] | right; exact H1].
      * destruct H2 as [[-> H2] | [E | H2]]; [left; split; [reflexivity | right; exact H2] | injection E as -> ->; left; split; [reflexivity | left; reflexivity] | right; exact H2].
    + assert (Hvlt : value_cmp v v' = Lt).
      { unfold vle in Hvv'. destruct (value_cmp v v') eqn:Ec; [| reflexivity | contradiction].
        apply value_cmp_eq in Ec. subst v'. rewrite value_eqb_refl in Eqv. discriminate. }
      assert (Hno_v : forall rw, ~ In (v, rw) ((v', r') :: rest)).
      { intros rw [E | Hin].
        - injection E as E _. subst v'. rewrite value_eqb_refl in Eqv. discriminate.
        - pose proof (vle_sorted_hd v' r' rest Hs v rw Hin) as Hv'v.
          pose proof (vlt_vle_trans v v' v Hvlt Hv'v) as Hc.
          rewrite value_cmp_refl in Hc. discriminate. }
      destruct (value_eq_dec u v) as [-> | Huv].
      * destruct H1 as [[_ H1] | H1]; [| exfalso; exact (Hno_v r1 H1)].
        destruct H2 as [[_ H2] | H2]; [| exfalso; exact (Hno_v r2 H2)].
        exists acc. split; [left; reflexivity | split; assumption].
      * destruct H1 as [[Heq _] | H1]; [contradiction |].
        destruct H2 as [[Heq _] | H2]; [contradiction |].
        destruct (IH v' [r'] (vle_sorted_hd v' r' rest Hs) Hrest u r1 r2) as [g [Hg [Hr1 Hr2]]].
        -- destruct H1 as [E | H1]; [injection E as -> ->; left; split; [reflexivity | left; reflexivity] | right; exact H1].
        -- destruct H2 as [E | H2]; [injection E as -> ->; left; split; [reflexivity | left; reflexivity] | right; exact H2].
        -- exists g. split; [right; exact Hg | split; assumption].
Qed.

Lemma group_sorted_in : forall l v r, In (v, r) l -> exists g, In g (group_sorted l) /\ In r g.
Proof.
  intros [|[v0 r0] rest] v r Hin; [contradiction |].
  cbn [group_sorted]. apply group_sorted_acc_in.
  destruct Hin as [E | Hin]; [injection E as _ ->; left; left; reflexivity | right; eauto].
Qed.

Lemma group_sorted_same : forall l, vle_sorted l = true ->
  forall v r1 r2, In (v, r1) l -> In (v, r2) l ->
  exists g, In g (group_sorted l) /\ In r1 g /\ In r2 g.
Proof.
  intros [|[v0 r0] rest] Hs v r1 r2 H1 H2; [contradiction |].
  cbn [group_sorted].
  assert (Hrest : vle_sorted rest = true).
  { destruct rest as [|[v2 r2'] rest']; [reflexivity |].
    cbn [vle_sorted] in Hs. destruct (value_cmp v0 v2); [exact Hs | exact Hs | discriminate]. }
  apply (group_sorted_acc_same rest v0 [r0] (vle_sorted_hd v0 r0 rest Hs) Hrest v r1 r2).
  - destruct H1 as [E | H1]; [injection E as -> ->; left; split; [reflexivity | left; reflexivity] | right; exact H1].
  - destruct H2 as [E | H2]; [injection E as -> ->; left; split; [reflexivity | left; reflexivity] | right; exact H2].
Qed.

Fixpoint partition_col (k : nat) (rs : list rule) : list rule * list (value * rule) :=
  match rs with
  | [] => ([], [])
  | r :: rest =>
      let '(ws, cs) := partition_col k rest in
      match head_const r k with
      | Some v => (ws, (v, r) :: cs)
      | None => (r :: ws, cs)
      end
  end.

Lemma partition_col_in : forall k rs r, In r rs ->
  match head_const r k with
  | Some v => In (v, r) (snd (partition_col k rs))
  | None => In r (fst (partition_col k rs))
  end.
Proof.
  intros k. induction rs as [|r0 rest IH]; intros r Hin; [contradiction |].
  cbn [partition_col]. destruct (partition_col k rest) as [ws cs] eqn:Ep.
  destruct Hin as [<- | Hin].
  - destruct (head_const r0 k) as [v|]; cbn [fst snd]; left; reflexivity.
  - specialize (IH r Hin). cbn [fst snd] in IH.
    destruct (head_const r0 k) as [v0|]; destruct (head_const r k) as [v|]; cbn [fst snd]; simpl; auto.
Qed.

Fixpoint bucket_pairs_ok (ks : list nat) (f : rule -> rule -> bool) (rs : list rule) : bool :=
  match ks with
  | [] => tri_ok f rs
  | k :: ks' =>
      let '(wilds, consts) := partition_col k rs in
      match consts with
      | [] => bucket_pairs_ok ks' f wilds
      | _ :: _ =>
          let sorted := rsort consts in
          if vle_sorted sorted then
            let gs := group_sorted sorted in
            bucket_pairs_ok ks' f wilds
            && forallb (fun g => forallb (fun w => forallb (f w) g) wilds && bucket_pairs_ok ks' f g) gs
          else tri_ok f rs
      end
  end.

Lemma bucket_pairs_ok_mono : forall ks (f g : rule -> rule -> bool) rs,
  (forall a b, g a b = true -> f a b = true) ->
  bucket_pairs_ok ks g rs = true -> bucket_pairs_ok ks f rs = true.
Proof.
  induction ks as [|k ks' IH]; intros f g rs Hfg H; cbn [bucket_pairs_ok] in *.
  - exact (tri_ok_mono f g rs Hfg H).
  - destruct (partition_col k rs) as [wilds consts].
    destruct consts as [|c cs]; [exact (IH f g wilds Hfg H) |].
    destruct (vle_sorted (rsort (c :: cs))); [| exact (tri_ok_mono f g rs Hfg H)].
    apply andb_true_iff in H as [Hw Hgs].
    rewrite (IH f g wilds Hfg Hw). simpl.
    rewrite forallb_forall in Hgs |- *. intros gr Hgr. specialize (Hgs gr Hgr).
    apply andb_true_iff in Hgs as [Hcross Hg].
    apply andb_true_iff. split; [| exact (IH f g gr Hfg Hg)].
    rewrite forallb_forall in Hcross |- *. intros w Hw'. specialize (Hcross w Hw').
    rewrite forallb_forall in Hcross |- *. intros r Hr. exact (Hfg w r (Hcross r Hr)).
Qed.

Lemma bucket_pairs_ok_pair : forall ks f rs r1 r2,
  bucket_pairs_ok ks f rs = true -> In r1 rs -> In r2 rs ->
  const_clash ks r1 r2 = true \/ f r1 r2 = true \/ f r2 r1 = true.
Proof.
  induction ks as [|k ks' IH]; intros f rs r1 r2 H H1 H2; cbn [bucket_pairs_ok] in H.
  - right. exact (tri_ok_pair f rs r1 r2 H H1 H2).
  - pose proof (partition_col_in k rs r1 H1) as P1.
    pose proof (partition_col_in k rs r2 H2) as P2.
    destruct (partition_col k rs) as [wilds consts] eqn:Ep. cbn [fst snd] in P1, P2.
    destruct consts as [|c cs].
    + destruct (head_const r1 k) eqn:E1; [contradiction |].
      destruct (head_const r2 k) eqn:E2; [contradiction |].
      destruct (IH f wilds r1 r2 H P1 P2) as [Hc | Hf]; [left; unfold const_clash in *; cbn [existsb]; rewrite Hc; apply orb_true_r | right; exact Hf].
    + destruct (vle_sorted (rsort (c :: cs))) eqn:Hs; [| right; exact (tri_ok_pair f rs r1 r2 H H1 H2)].
      apply andb_true_iff in H as [Hw Hgs]. rewrite forallb_forall in Hgs.
      destruct (head_const r1 k) as [v1|] eqn:E1; destruct (head_const r2 k) as [v2|] eqn:E2.
      * destruct (value_eq_dec v1 v2) as [-> | Hne].
        -- pose proof (rsort_in (c :: cs) (v2, r1) P1) as S1.
           pose proof (rsort_in (c :: cs) (v2, r2) P2) as S2.
           destruct (group_sorted_same _ Hs v2 r1 r2 S1 S2) as [g [Hg [Hg1 Hg2]]].
           specialize (Hgs g Hg). apply andb_true_iff in Hgs as [_ Hgk].
           destruct (IH f g r1 r2 Hgk Hg1 Hg2) as [Hc | Hf];
             [left; unfold const_clash in *; cbn [existsb]; rewrite Hc; apply orb_true_r | right; exact Hf].
        -- left. unfold const_clash. cbn [existsb]. rewrite E1, E2.
           unfold value_eqb. destruct (value_eq_dec v1 v2); [contradiction | reflexivity].
      * pose proof (rsort_in (c :: cs) (v1, r1) P1) as S1.
        destruct (group_sorted_in _ v1 r1 S1) as [g [Hg Hg1]].
        specialize (Hgs g Hg). apply andb_true_iff in Hgs as [Hcross _].
        rewrite forallb_forall in Hcross. specialize (Hcross r2 P2).
        rewrite forallb_forall in Hcross. right. right. exact (Hcross r1 Hg1).
      * pose proof (rsort_in (c :: cs) (v2, r2) P2) as S2.
        destruct (group_sorted_in _ v2 r2 S2) as [g [Hg Hg2]].
        specialize (Hgs g Hg). apply andb_true_iff in Hgs as [Hcross _].
        rewrite forallb_forall in Hcross. specialize (Hcross r1 P1).
        rewrite forallb_forall in Hcross. right. left. exact (Hcross r2 Hg2).
      * destruct (IH f wilds r1 r2 Hw P1 P2) as [Hc | Hf];
          [left; unfold const_clash in *; cbn [existsb]; rewrite Hc; apply orb_true_r | right; exact Hf].
Qed.

Definition key_pair_ok (D : list reldecl) (I : props) (K : list (rel * list nat)) (defs : list rule)
    (R : rel) (ks : list nat) (r1 r2 : rule) : bool :=
  negb (String.eqb (head r1) R && String.eqb (head r2) R)
  || (match ragg r1, ragg r2 with None, None => true | _, _ => false end
      && (const_clash ks r1 r2
          || match key_pair D I K defs ks r1 r2 with None => true | Some _ => false end)).

Definition key_rules_pairs_ok (D : list reldecl) (I : props) (K : list (rel * list nat)) (defs : list rule)
    (R : rel) (ks : list nat) (rs : list rule) : bool :=
  let writers := filter (fun r => String.eqb (head r) R) rs in
  forallb (fun r => match ragg r with None => true | Some _ => false end) writers
  && bucket_pairs_ok ks (key_pair_ok D I K defs R ks) writers.



(** [R] is made by one aggregate rule, and [ks] covers its group columns:
    one fact per group, so the key holds by construction. *)
Definition agg_key_ok (R : rel) (ks : list nat) (rs : list rule) : bool :=
  match filter (fun r => String.eqb (head r) R) rs with
  | [ra] =>
      match ragg ra with
      | Some _ => forallb (fun i => existsb (Nat.eqb i) ks) (seq 0 (length (head_args ra)))
      | None => false
      end
  | _ => false
  end.

Definition key_rules_ok (D : list reldecl) (I : props) (K : list (rel * list nat)) (defs : list rule)
    (R : rel) (ks : list nat) (rs : list rule) : bool :=
  agg_key_ok R ks rs || key_rules_pairs_ok D I K defs R ks rs.

Lemma eval_exprs_len : forall s es vs, eval_exprs s es = Some vs -> length vs = length es.
Proof.
  intros s es. induction es as [|e es IH]; intros vs H; simpl in H; [injection H as <-; reflexivity |].
  destruct (eval s e); try discriminate. destruct (eval_exprs s es) as [vs'|] eqn:E; try discriminate.
  injection H as <-. simpl. f_equal. auto.
Qed.

Lemma project_nth : forall ks vs1 vs2 i, project ks vs1 = project ks vs2 -> In i ks ->
  nth_error vs1 i = nth_error vs2 i.
Proof.
  unfold project. intros ks. induction ks as [|k ks IH]; intros vs1 vs2 i Hp Hi; [contradiction |].
  simpl in Hp. injection Hp as H1 H2. destruct Hi as [<- | Hi]; [exact H1 | eauto].
Qed.

(** Two facts of one aggregate rule that agree on the group columns are the same. *)
Lemma agg_key : forall P r e vs1 vs2 ks,
  agg_consequence P r e (head r, vs1) -> agg_consequence P r e (head r, vs2) ->
  (forall i, i < length (head_args r) -> In i ks) ->
  project ks vs1 = project ks vs2 -> vs1 = vs2.
Proof.
  intros P r e vs1 vs2 ks H1 H2 Hks Hp.
  destruct H1 as [k1 [l1 [[v1 [s1 [_ [Hk1 _]]]] [S1 [I1 E1]]]]].
  destruct H2 as [k2 [l2 [[v2 [s2 [_ [Hk2 _]]]] [S2 [I2 E2]]]]].
  injection E1 as ->. injection E2 as ->.
  pose proof (eval_exprs_len _ _ _ Hk1) as L1. pose proof (eval_exprs_len _ _ _ Hk2) as L2.
  assert (Ek : k1 = k2).
  { apply nth_error_ext. intros n.
    destruct (Nat.lt_ge_cases n (length (head_args r))) as [Hn | Hn].
    - pose proof (project_nth _ _ _ n Hp (Hks n Hn)) as E.
      rewrite !nth_error_app1 in E by lia. exact E.
    - rewrite !(proj2 (nth_error_None _ _)) by lia. reflexivity. }
  subst k2. f_equal. f_equal. f_equal.
  apply sorted_unique; auto. intros x. rewrite I1, I2. reflexivity.
Qed.

Lemma const_clash_sound : forall ks r1 r2 s1 s2 vs1 vs2,
  const_clash ks r1 r2 = true ->
  eval_exprs s1 (head_args r1) = Some vs1 -> eval_exprs s2 (head_args r2) = Some vs2 ->
  project ks vs1 = project ks vs2 -> False.
Proof.
  intros ks r1 r2 s1 s2 vs1 vs2 Hc He1 He2 Hp. unfold const_clash in Hc.
  apply existsb_exists in Hc as [i [Hi Hc]]. unfold head_const in Hc.
  destruct (nth_error (head_args r1) i) as [[| v1 t1 | | | | | | | | | | | | | ]|] eqn:N1; try discriminate.
  destruct (nth_error (head_args r2) i) as [[| v2 t2 | | | | | | | | | | | | | ]|] eqn:N2; try discriminate.
  destruct (eval_exprs_at _ _ _ _ _ He1 N1) as [w1 [Hw1 Hn1]].
  destruct (eval_exprs_at _ _ _ _ _ He2 N2) as [w2 [Hw2 Hn2]].
  simpl in Hw1, Hw2. injection Hw1 as <-. injection Hw2 as <-.
  pose proof (project_nth _ _ _ i Hp Hi) as E. rewrite Hn1, Hn2 in E. injection E as ->.
  unfold value_eqb in Hc. destruct (value_eq_dec v2 v2); [discriminate | contradiction].
Qed.

Lemma key_pair_ok_parts : forall D I K defs R ks r1 r2,
  key_pair_ok D I K defs R ks r1 r2 = true -> head r1 = R -> head r2 = R ->
  ragg r1 = None /\ ragg r2 = None /\ (const_clash ks r1 r2 = true \/ key_pair D I K defs ks r1 r2 = None).
Proof.
  intros D I K defs R ks r1 r2 H E1 E2. unfold key_pair_ok in H.
  rewrite E1, E2, !String.eqb_refl in H. simpl in H.
  destruct (ragg r1), (ragg r2); try discriminate.
  destruct (const_clash ks r1 r2); [auto |].
  destruct (key_pair D I K defs ks r1 r2); try discriminate. auto.
Qed.

(** For two rules of [rs], one order of the pair was checked. *)
Lemma key_rules_pair : forall D I K defs R ks rs r1 r2,
  key_rules_pairs_ok D I K defs R ks rs = true -> In r1 rs -> In r2 rs -> head r1 = R -> head r2 = R ->
  ragg r1 = None /\ ragg r2 = None /\
  ((const_clash ks r1 r2 = true \/ key_pair D I K defs ks r1 r2 = None) \/
   (const_clash ks r2 r1 = true \/ key_pair D I K defs ks r2 r1 = None)).
Proof.
  intros D I K defs R ks rs r1 r2 H H1 H2 E1 E2. unfold key_rules_pairs_ok in H.
  apply andb_true_iff in H as [Hagg Hb].
  assert (Hw1 : In r1 (filter (fun r => String.eqb (head r) R) rs))
    by (apply filter_In; split; [exact H1 | apply String.eqb_eq; exact E1]).
  assert (Hw2 : In r2 (filter (fun r => String.eqb (head r) R) rs))
    by (apply filter_In; split; [exact H2 | apply String.eqb_eq; exact E2]).
  rewrite forallb_forall in Hagg.
  assert (A1 : ragg r1 = None) by (specialize (Hagg r1 Hw1); destruct (ragg r1); [discriminate | reflexivity]).
  assert (A2 : ragg r2 = None) by (specialize (Hagg r2 Hw2); destruct (ragg r2); [discriminate | reflexivity]).
  destruct (bucket_pairs_ok_pair ks _ _ r1 r2 Hb Hw1 Hw2) as [Hc | [Hp | Hp]].
  - auto.
  - destruct (key_pair_ok_parts _ _ _ _ _ _ _ _ Hp E1 E2) as [_ [_ Hk]]. auto.
  - destruct (key_pair_ok_parts _ _ _ _ _ _ _ _ Hp E2 E1) as [_ [_ Hk]]. auto.
Qed.

(** Two facts of [R], each made by one of [rs] in the facts [d], agree on
    [ks] only if they are the same. *)
Theorem key_from_rules : forall D I K defs R ks rs d ts,
  key_rules_ok D I K defs R ks rs = true ->
  cols D R = Some ts ->
  typed D (in_db d) -> (forall f, In f d -> inv_fact I (in_db d) f) ->
  (forall r k, In (r, k) K -> key_holds (in_db d) r k) ->
  (forall rq, In rq defs -> check_rule D rq = true) ->
  (forall rq f, In rq defs -> consequence (in_db d) rq f -> In f d) ->
  forall vs1 vs2, check_values vs1 ts = true -> check_values vs2 ts = true ->
  (exists r, In r rs /\ consequence (in_db d) r (R, vs1)) ->
  (exists r, In r rs /\ consequence (in_db d) r (R, vs2)) ->
  project ks vs1 = project ks vs2 -> vs1 = vs2.
Proof.
  intros D I K defs R ks rs d ts Hok Hc Hty Hall HK Hdefs Hcl vs1 vs2 Ht1 Ht2 [r1 [Hr1 Hc1]] [r2 [Hr2 Hc2]] Hp.
  pose proof (consequence_head _ _ _ Hc1) as E1. pose proof (consequence_head _ _ _ Hc2) as E2.
  simpl in E1, E2.
  unfold key_rules_ok in Hok. apply orb_true_iff in Hok as [Hagg | Hok].
  { (* one aggregate rule *)
    unfold agg_key_ok in Hagg.
    destruct (filter (fun r => String.eqb (head r) R) rs) as [|ra [|rb rest]] eqn:Hf; try discriminate.
    assert (Hone : forall r, In r rs -> head r = R -> r = ra).
    { intros r Hr Hh. assert (Hin : In r (filter (fun r => String.eqb (head r) R) rs))
        by (apply filter_In; split; [exact Hr | apply String.eqb_eq; exact Hh]).
      rewrite Hf in Hin. destruct Hin as [<- | []]. reflexivity. }
    assert (r1 = ra) as -> by exact (Hone r1 Hr1 (eq_sym E1)). assert (r2 = ra) as -> by exact (Hone r2 Hr2 (eq_sym E2)).
    unfold consequence in Hc1, Hc2. destruct (ragg ra) as [e|] eqn:Ha; try discriminate.
    rewrite forallb_forall in Hagg.
    rewrite E1 in Hc1, Hc2. eapply agg_key; [exact Hc1 | exact Hc2 | | exact Hp].
    intros i Hi. specialize (Hagg i (proj2 (in_seq _ _ _) (conj (Nat.le_0_l i) Hi))).
    apply existsb_exists in Hagg as [j [Hj Ej]]. apply Nat.eqb_eq in Ej. subst j. exact Hj. }
  destruct (key_rules_pair D I K defs R ks rs r1 r2 Hok Hr1 Hr2 (eq_sym E1) (eq_sym E2)) as [A1 [A2 Hk]].
  unfold consequence in Hc1, Hc2. rewrite A1 in Hc1. rewrite A2 in Hc2.
  destruct Hc1 as [s1 [w1 [Hb1 [He1 Hf1]]]]. destruct Hc2 as [s2 [w2 [Hb2 [He2 Hf2]]]].
  injection Hf1 as _ <-. injection Hf2 as _ <-.
  destruct Hk as [[Hk | Hk] | [Hk | Hk]].
  - exfalso. exact (const_clash_sound ks r1 r2 s1 s2 _ _ Hk He1 He2 Hp).
  - eapply key_pair_sound; eauto. rewrite <- E1. exact Hc.
  - exfalso. exact (const_clash_sound ks r2 r1 s2 s1 _ _ Hk He2 He1 (eq_sym Hp)).
  - symmetry. eapply key_pair_sound; [exact Hk | | exact Hty | exact Hall | exact HK | exact Hdefs | exact Hcl
                                     | exact Hb2 | exact Hb1 | exact He2 | exact He1 | exact Ht2 | exact Ht1 | exact (eq_sym Hp)].
    rewrite <- E2. exact Hc.
Qed.

(** ** What the platform guarantees about keys

    One event per tick: at most one [request], [boot], [ws_open], [ws_msg] or
    [ws_close] fact, and at most one fact of each message a program declares. *)

Definition single_rels : list rel := ["tick"; "request"; "boot"; "clock"; "ws_open"; "ws_msg"; "ws_close"].

(** Facts numbered by position, and form fields (the first value of each),
    have one fact per position or field name. *)
Lemma numbered_ge : forall {A} k (l : list A) n a, In (n, a) (numbered k l) -> k <= n.
Proof.
  intros A k l. revert k. induction l as [|x l IH]; intros k n a H; [contradiction |].
  destruct H as [E | H]; [injection E as E _; lia | apply IH in H; lia].
Qed.

Lemma numbered_fun : forall {A} k (l : list A) n a b, In (n, a) (numbered k l) -> In (n, b) (numbered k l) -> a = b.
Proof.
  intros A k l. revert k. induction l as [|x l IH]; intros k n a b Ha Hb; [contradiction |].
  simpl in Ha, Hb. destruct Ha as [Ea | Ha]; destruct Hb as [Eb | Hb].
  - congruence.
  - injection Ea as E1 _. subst n. apply numbered_ge in Hb. lia.
  - injection Eb as E1 _. subst n. apply numbered_ge in Ha. lia.
  - eapply IH; eauto.
Qed.

Lemma first_keys_seen : forall seen l k v, In (k, v) (first_keys seen l) -> existsb (String.eqb k) seen = false.
Proof.
  intros seen l. revert seen. induction l as [|[k0 v0] l IH]; intros seen k v H; [contradiction |].
  simpl in H. destruct (existsb (String.eqb k0) seen) eqn:E; [eapply IH; eauto |].
  destruct H as [Eq | H].
  - injection Eq as <- _. exact E.
  - apply IH in H. simpl in H. apply orb_false_iff in H as [_ H]. exact H.
Qed.

Lemma first_keys_fun : forall seen l k a b, In (k, a) (first_keys seen l) -> In (k, b) (first_keys seen l) -> a = b.
Proof.
  intros seen l. revert seen. induction l as [|[k0 v0] l IH]; intros seen k a b Ha Hb; [contradiction |].
  simpl in Ha, Hb. destruct (existsb (String.eqb k0) seen) eqn:E; [eapply IH; eauto |].
  destruct Ha as [Ea | Ha]; destruct Hb as [Eb | Hb].
  - congruence.
  - injection Ea as <- _. apply first_keys_seen in Hb. simpl in Hb. rewrite String.eqb_refl in Hb. discriminate.
  - injection Eb as <- _. apply first_keys_seen in Ha. simpl in Ha. rewrite String.eqb_refl in Ha. discriminate.
  - eapply IH; eauto.
Qed.

Lemma map_key_fun : forall {A} (r : rel) (rid : Z) (g h : A -> value) (L : list A) (vs1 vs2 : list value),
  (forall x y, In x L -> In y L -> g x = g y -> h x = h y) ->
  In (r, vs1) (map (fun x => (r, [VInt rid; g x; h x])) L) ->
  In (r, vs2) (map (fun x => (r, [VInt rid; g x; h x])) L) ->
  nth_error vs1 1 = nth_error vs2 1 -> vs1 = vs2.
Proof.
  intros A r rid g h L vs1 vs2 Hf H1 H2 E.
  apply in_map_iff in H1 as [x [E1 Hx]]. apply in_map_iff in H2 as [y [E2 Hy]].
  injection E1 as <-. injection E2 as <-. simpl in E. injection E as E.
  rewrite (Hf x y Hx Hy E), E. reflexivity.
Qed.

Definition pos_keys : list (rel * list nat) :=
  [("segment", [0; 1]); ("ws_arg", [0; 1]); ("form", [0; 1]); ("header", [0; 1]); ("cookie", [0; 1])].

Ltac not_there H :=
  match type of H with
  | False => contradiction
  | _ = _ => discriminate H
  | _ \/ _ => let H' := fresh in destruct H as [H' | H']; not_there H'
  | In _ (hdr_facts _ _ _) => unfold hdr_facts in H; not_there H
  | In _ (_ ++ _) => apply in_app_or in H; not_there H
  | In _ (map _ _) => let x := fresh in let E := fresh in let Hx := fresh in
                      apply in_map_iff in H as [x [E Hx]]; discriminate E
  | In _ (message_facts _ _ _ _) => apply message_facts_name in H; simpl in H; discriminate H
  | In _ (ext_facts _ _ _ _) => apply ext_facts_name in H; simpl in H; discriminate H
  | In _ (_ :: _) => simpl in H; not_there H
  end.

Lemma pos_keys_hold : forall D S ev r k, In (r, k) pos_keys -> key_holds (in_db (inputs_of D S ev)) r k.
Proof.
  intros D S ev r k Hin vs1 vs2 H1 H2 Hp.
  unfold in_db, inputs_of in H1, H2. apply filter_In in H1 as [H1 _]. apply filter_In in H2 as [H2 _].
  destruct H1 as [Et | H1].
  { exfalso. injection Et as Er _. subst r. simpl in Hin. destruct Hin as [E | [E | [E | [E | [E | []]]]]]; discriminate. }
  destruct H2 as [Et | H2].
  { exfalso. injection Et as Er _. subst r. simpl in Hin. destruct Hin as [E | [E | [E | [E | [E | []]]]]]; discriminate. }
  destruct H1 as [Et | H1].
  { exfalso. injection Et as Er _. subst r. simpl in Hin. destruct Hin as [E | [E | [E | [E | [E | []]]]]]; discriminate. }
  destruct H2 as [Et | H2].
  { exfalso. injection Et as Er _. subst r. simpl in Hin. destruct Hin as [E | [E | [E | [E | [E | []]]]]]; discriminate. }
  assert (E1 : nth_error vs1 1 = nth_error vs2 1).
  { simpl in Hin. destruct Hin as [E | [E | [E | [E | [E | []]]]]]; injection E as <- <-; simpl in Hp;
      injection Hp as _ Hp; exact Hp. }
  simpl in Hin. destruct Hin as [E | [E | [E | [E | [E | []]]]]]; injection E as <- <-;
    destruct ev as [rid tm m t ct b hs rnd | rid tm | rid tm | rid tm c | rid tm c t | rid tm c | rid tm t]; simpl in H1, H2;
    try (exfalso; destruct (str_cut "?"%char t); not_there H1; fail);
    try (exfalso; not_there H1; fail).
  - (* segment *)
    destruct (str_cut "?"%char t) as [rp q].
    destruct H1 as [H1 | H1]; [discriminate H1 |]. destruct H2 as [H2 | H2]; [discriminate H2 |].
    apply in_app_or in H1 as [H1 | H1]; [| exfalso; not_there H1].
    apply in_app_or in H2 as [H2 | H2]; [| exfalso; not_there H2].
    eapply (map_key_fun "segment" rid (fun ns => VInt (Z.of_nat (fst ns))) (fun ns => VStr (snd ns))
             _ vs1 vs2); [| exact H1 | exact H2 | exact E1].
    intros [n a1] [n' a2] Hx Hy Hg. simpl in Hg. injection Hg as Hg. apply Nat2Z.inj in Hg. subst n'.
    simpl. f_equal. eapply numbered_fun; eauto.
  - (* ws_arg *)
    destruct H1 as [H1 | H1]; [discriminate H1 |]. destruct H2 as [H2 | H2]; [discriminate H2 |].
    apply in_app_or in H1 as [H1 | H1]; [| exfalso; not_there H1].
    apply in_app_or in H2 as [H2 | H2]; [| exfalso; not_there H2].
    eapply (map_key_fun "ws_arg" rid (fun ns => VInt (Z.of_nat (fst ns))) (fun ns => VStr (snd ns))
             _ vs1 vs2); [| exact H1 | exact H2 | exact E1].
    intros [n a1] [n' a2] Hx Hy Hg. simpl in Hg. injection Hg as Hg. apply Nat2Z.inj in Hg. subst n'.
    simpl. f_equal. eapply numbered_fun; eauto.
  - (* form *)
    destruct (str_cut "?"%char t) as [rp q].
    destruct H1 as [H1 | H1]; [discriminate H1 |]. destruct H2 as [H2 | H2]; [discriminate H2 |].
    apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
    apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
    apply in_app_or in H1 as [H1 | H1]; [| exfalso; not_there H1].
    apply in_app_or in H2 as [H2 | H2]; [| exfalso; not_there H2].
    eapply (map_key_fun "form" rid (fun kv => VStr (fst kv)) (fun kv => VStr (snd kv)) _ vs1 vs2);
      [| exact H1 | exact H2 | exact E1].
    intros [k1 a1] [k2 a2] Hx Hy Hg. simpl in Hg. injection Hg as <-. simpl. f_equal.
    eapply first_keys_fun; eauto.
  - (* header: the first value of each name *)
    destruct (str_cut "?"%char t) as [rp q].
    destruct H1 as [H1 | H1]; [discriminate H1 |]. destruct H2 as [H2 | H2]; [discriminate H2 |].
    apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
    apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
    apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
    apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
    unfold hdr_facts in H1, H2.
    apply in_app_or in H1 as [H1 | H1]; [| exfalso; not_there H1].
    apply in_app_or in H2 as [H2 | H2]; [| exfalso; not_there H2].
    eapply (map_key_fun "header" rid (fun kv => VStr (fst kv)) (fun kv => VStr (snd kv)) _ vs1 vs2);
      [| exact H1 | exact H2 | exact E1].
    intros [k1 a1] [k2 a2] Hx Hy Hg. simpl in Hg. injection Hg as <-. simpl. f_equal.
    eapply first_keys_fun; eauto.
  - (* cookie: the first value of each name *)
    destruct (str_cut "?"%char t) as [rp q].
    destruct H1 as [H1 | H1]; [discriminate H1 |]. destruct H2 as [H2 | H2]; [discriminate H2 |].
    apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
    apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
    apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
    apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
    unfold hdr_facts in H1, H2.
    apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
    apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
    apply in_app_or in H1 as [H1 | H1]; [| exfalso; not_there H1].
    apply in_app_or in H2 as [H2 | H2]; [| exfalso; not_there H2].
    eapply (map_key_fun "cookie" rid (fun kv => VStr (fst kv)) (fun kv => VStr (snd kv)) _ vs1 vs2);
      [| exact H1 | exact H2 | exact E1].
    intros [k1 a1] [k2 a2] Hx Hy Hg. simpl in Hg. injection Hg as <-. simpl. f_equal.
    eapply first_keys_fun; eauto.
Qed.

Definition platform_keys (S : schema) : list (rel * list nat) :=
  map (fun r => (r, [])) (single_rels ++ filter (fun n => negb (mem n platform_names))
    (map fst (msgs S) ++ map fst (exts S) ++ map (fun j => fst (snd j)) (jsons S)))
  ++ pos_keys ++ [("random", []); ("time", [])].

Lemma key_nil_iff : forall P r, key_holds P r [] <-> (forall vs1 vs2, P (r, vs1) -> P (r, vs2) -> vs1 = vs2).
Proof. unfold key_holds. intros P r. split; intros H vs1 vs2 H1 H2; [apply H; auto | intros _; apply H; auto]. Qed.

(** One [random] fact per tick: an HTTP request's. *)
Lemma random_key_hold : forall D S ev, key_holds (in_db (inputs_of D S ev)) "random" [].
Proof.
  intros D S ev. apply key_nil_iff. intros vs1 vs2 H1 H2.
  unfold in_db, inputs_of in H1, H2. apply filter_In in H1 as [H1 _]. apply filter_In in H2 as [H2 _].
  destruct H1 as [E1 | [E1 | H1]]; [discriminate E1 | discriminate E1 |].
  destruct H2 as [E2 | [E2 | H2]]; [discriminate E2 | discriminate E2 |].
  destruct ev as [rid tm m t ct b hs rnd | rid tm | rid tm | rid tm c | rid tm c t | rid tm c | rid tm t]; simpl in H1, H2;
    try (exfalso; not_there H1; fail).
  destruct (str_cut "?"%char t) as [rp q].
  destruct H1 as [E1 | H1]; [discriminate E1 |]. destruct H2 as [E2 | H2]; [discriminate E2 |].
  apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
  apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
  apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
  apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
  unfold hdr_facts in H1, H2.
  apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
  apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
  apply in_app_or in H1 as [H1 | H1]; [exfalso; not_there H1 |].
  apply in_app_or in H2 as [H2 | H2]; [exfalso; not_there H2 |].
  destruct H1 as [E1 | []]; destruct H2 as [E2 | []]. inversion E1; inversion E2; subst. reflexivity.
Qed.

(** One [time] fact per tick. *)
Lemma time_key_hold : forall D S ev, key_holds (in_db (inputs_of D S ev)) "time" [].
Proof.
  intros D S ev. apply key_nil_iff. intros vs1 vs2 H1 H2.
  unfold in_db, inputs_of in H1, H2. apply filter_In in H1 as [H1 _]. apply filter_In in H2 as [H2 _].
  destruct H1 as [E1 | [E1 | H1]]; [discriminate E1 | | exfalso; exact (expand_event_no_time S ev _ H1 eq_refl)].
  destruct H2 as [E2 | [E2 | H2]]; [discriminate E2 | | exfalso; exact (expand_event_no_time S ev _ H2 eq_refl)].
  congruence.
Qed.

Lemma message_facts_one : forall S rid c text f g,
  In f (message_facts S rid c text) -> In g (message_facts S rid c text) -> f = g.
Proof.
  unfold message_facts. intros S rid c text f g Hf Hg.
  destruct (decode S text) as [[n vs]|]; [| contradiction].
  destruct (mem n platform_names); [contradiction |].
  destruct Hf as [<- | []]. destruct Hg as [<- | []]. reflexivity.
Qed.

Lemma platform_keys_hold : forall D S ev r k, In (r, k) (platform_keys S) ->
  key_holds (in_db (inputs_of D S ev)) r k.
Proof.
  intros D S ev r k Hin. unfold platform_keys in Hin.
  apply in_app_or in Hin as [Hin | Hin];
    [| apply in_app_or in Hin as [Hin | [E | [E | []]]];
       [exact (pos_keys_hold D S ev r k Hin) | injection E as <- <-; apply random_key_hold
       | injection E as <- <-; apply time_key_hold]].
  apply in_map_iff in Hin as [r' [E Hr]].
  injection E as <- <-. apply key_nil_iff. intros vs1 vs2 H1 H2.
  unfold in_db, inputs_of in H1, H2. apply filter_In in H1 as [H1 _]. apply filter_In in H2 as [H2 _].
  (* the tick and time facts: one each, and "time" is not a single relation *)
  assert (Nt : r' <> "time").
  { intros ->. simpl in Hr. repeat (destruct Hr as [Hr | Hr]; [discriminate Hr |]).
    apply filter_In in Hr as [_ Hn]. discriminate Hn. }
  destruct H1 as [E1 | [E1 | H1]]; [| exfalso; injection E1 as Er _; exact (Nt (eq_sym Er)) |];
  (destruct H2 as [E2 | [E2 | H2]]; [| exfalso; injection E2 as Er _; exact (Nt (eq_sym Er)) |]);
    [ congruence
    | exfalso; injection E1 as Er _; apply (expand_event_no_tick S ev _ H2); simpl; congruence
    | exfalso; injection E2 as Er _; apply (expand_event_no_tick S ev _ H1); simpl; congruence
    | ].
  apply in_app_or in Hr as [Hr | Hr].
  - (* one of the single relations: one fact per event *)
    destruct ev as [rid tm m t ct b hs rnd | rid tm | rid tm | rid tm c | rid tm c t | rid tm c | rid tm t]; simpl in H1, H2.
    + destruct (str_cut "?"%char t) as [rp q].
      destruct H1 as [E1 | H1]; destruct H2 as [E2 | H2].
      * inversion E1; inversion E2; subst. reflexivity.
      * exfalso. inversion E1; subst. not_there H2.
      * exfalso. inversion E2; subst. not_there H1.
      * exfalso. unfold hdr_facts in H1.
        repeat (apply in_app_or in H1; destruct H1 as [H1 | H1]);
          first [apply in_map_iff in H1 as [x [E _]] | destruct H1 as [E | []]]; inversion E; subst;
          simpl in Hr; repeat (destruct Hr as [Hr | Hr]; [discriminate Hr |]); exact Hr.
    + destruct H1 as [E1 | []]; destruct H2 as [E2 | []]. inversion E1; inversion E2; subst. reflexivity.
    + destruct H1 as [E1 | []]; destruct H2 as [E2 | []]. inversion E1; inversion E2; subst. reflexivity.
    + destruct H1 as [E1 | []]; destruct H2 as [E2 | []]. inversion E1; inversion E2; subst. reflexivity.
    + destruct H1 as [E1 | H1]; destruct H2 as [E2 | H2].
      * inversion E1; inversion E2; subst. reflexivity.
      * exfalso. inversion E1; subst. apply in_app_or in H2 as [H2 | H2].
        -- apply in_map_iff in H2 as [x [E _]]. discriminate.
        -- apply message_facts_name in H2. simpl in H2. discriminate.
      * exfalso. inversion E2; subst. apply in_app_or in H1 as [H1 | H1].
        -- apply in_map_iff in H1 as [x [E _]]. discriminate.
        -- apply message_facts_name in H1. simpl in H1. discriminate.
      * exfalso. apply in_app_or in H1 as [H1 | H1].
        -- apply in_map_iff in H1 as [x [E _]]. inversion E; subst.
           simpl in Hr; repeat (destruct Hr as [Hr | Hr]; [discriminate Hr |]); exact Hr.
        -- apply message_facts_name in H1. simpl in H1.
           simpl in Hr; repeat (destruct Hr as [Hr | Hr]; [subst; discriminate H1 |]); exact Hr.
    + destruct H1 as [E1 | []]; destruct H2 as [E2 | []]. inversion E1; inversion E2; subst. reflexivity.
    + exfalso. apply ext_facts_name in H1. simpl in H1.
      simpl in Hr; repeat (destruct Hr as [Hr | Hr]; [subst; discriminate H1 |]); exact Hr.
  - (* a declared message: at most one *)
    apply filter_In in Hr as [_ Hn]. apply negb_true_iff in Hn.
    destruct ev as [rid tm m t ct b hs rnd | rid tm | rid tm | rid tm c | rid tm c t | rid tm c | rid tm t]; simpl in H1, H2.
    + destruct (str_cut "?"%char t) as [rp q].
      exfalso. destruct H1 as [E1 | H1].
      * inversion E1; subst. discriminate Hn.
      * unfold hdr_facts in H1.
        repeat (apply in_app_or in H1; destruct H1 as [H1 | H1]);
          first [apply in_map_iff in H1 as [x [E _]] | destruct H1 as [E | []]]; inversion E; subst; discriminate Hn.
    + exfalso. destruct H1 as [E1 | []]. inversion E1; subst. discriminate Hn.
    + exfalso. destruct H1 as [E1 | []]. inversion E1; subst. discriminate Hn.
    + exfalso. destruct H1 as [E1 | []]. inversion E1; subst. discriminate Hn.
    + destruct H1 as [E1 | H1]; [exfalso; inversion E1; subst; discriminate Hn |].
      destruct H2 as [E2 | H2]; [exfalso; inversion E2; subst; discriminate Hn |].
      apply in_app_or in H1 as [H1 | H1]; [exfalso; apply in_map_iff in H1 as [x [E _]]; inversion E; subst; discriminate Hn |].
      apply in_app_or in H2 as [H2 | H2]; [exfalso; apply in_map_iff in H2 as [x [E _]]; inversion E; subst; discriminate Hn |].
      pose proof (message_facts_one _ _ _ _ _ _ H1 H2) as E. inversion E. reflexivity.
    + exfalso. destruct H1 as [E1 | []]. inversion E1; subst. discriminate Hn.
    + pose proof (ext_facts_one _ _ _ _ _ _ H1 H2 eq_refl) as E. inversion E. reflexivity.
Qed.

(** ** Seeing through a view

    A key of a view or output is proved from the rules that make it, pair by
    pair, and a fact a rule reads is opaque to [key_pair]: two rules reading
    [toggle(rid, id)] and [home(rid)] could fire for one [rid] as far as it
    knows, though both views read the request, and their rules are
    different routes. [unfold_rule] reads through the first fact of a view
    with one plain rule [rv]: the fact's literal becomes [rv]'s body, its
    names prefixed with [!u!] (no program's name starts with [!]), and
    equations between the literal's arguments and [rv]'s head. Every fact of
    such a view is one [rv] made ([strata_supported]), so a fact the rule
    makes, the unfolded rule makes too ([unfold_consequence]); keys are
    proved from the unfolded rules. *)

Definition upre : string := "!u!".

Fixpoint pre_of (pre x : string) : bool :=
  match pre, x with
  | EmptyString, _ => true
  | String a pre', String b x' => Ascii.eqb a b && pre_of pre' x'
  | String _ _, EmptyString => false
  end.

Fixpoint rn_expr (e : expr) : expr :=
  match e with
  | EVar x => EVar (String.append upre x)
  | EConst v t => EConst v t
  | EUn o a => EUn o (rn_expr a)
  | EBin o a b => EBin o (rn_expr a) (rn_expr b)
  | EPair a b => EPair (rn_expr a) (rn_expr b)
  | EFst a => EFst (rn_expr a)
  | ESnd a => ESnd (rn_expr a)
  | EInl t a => EInl t (rn_expr a)
  | EInr t a => EInr t (rn_expr a)
  | ECase a x l y r => ECase (rn_expr a) (String.append upre x) (rn_expr l) (String.append upre y) (rn_expr r)
  | EIf c a b => EIf (rn_expr c) (rn_expr a) (rn_expr b)
  | ELet x a b => ELet (String.append upre x) (rn_expr a) (rn_expr b)
  | ENil t => ENil t
  | ECons h t => ECons (rn_expr h) (rn_expr t)
  | EFold l i x acc b => EFold (rn_expr l) (rn_expr i) (String.append upre x) (String.append upre acc) (rn_expr b)
  end.

Definition rn_pat (p : pat) : pat := match p with PVar x => PVar (String.append upre x) | p => p end.

Definition rn_lit (l : literal) : literal :=
  match l with
  | LPos r ps => LPos r (map rn_pat ps)
  | LNeg r ps => LNeg r (map rn_pat ps)
  | LBind x e => LBind (String.append upre x) (rn_expr e)
  | LGuard e => LGuard (rn_expr e)
  | LIn x e => LIn (String.append upre x) (rn_expr e)
  end.

Definition rn_env (E : env) : env := map (fun p => (String.append upre (fst p), snd p)) E.

(* every name an expression, pattern or literal uses (bound ones too) meets [ok] *)
Fixpoint names_ok (ok : string -> bool) (e : expr) : bool :=
  match e with
  | EVar x => ok x
  | EConst _ _ | ENil _ => true
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => names_ok ok a
  | EBin _ a b | EPair a b | ECons a b => names_ok ok a && names_ok ok b
  | ECase a x l y r => names_ok ok a && ok x && names_ok ok l && ok y && names_ok ok r
  | EIf c a b => names_ok ok c && names_ok ok a && names_ok ok b
  | ELet x a b => ok x && names_ok ok a && names_ok ok b
  | EFold l i x acc b => names_ok ok l && names_ok ok i && ok x && ok acc && names_ok ok b
  end.

Definition pat_ok (ok : string -> bool) (p : pat) : bool := match p with PVar x => ok x | _ => true end.

Definition lit_ok (ok : string -> bool) (l : literal) : bool :=
  match l with
  | LPos _ ps | LNeg _ ps => forallb (pat_ok ok) ps
  | LBind x e | LIn x e => ok x && names_ok ok e
  | LGuard e => names_ok ok e
  end.

Definition plain_name (x : string) : bool := negb (pre_of upre x).

(* the names a literal binds, so later ones compare instead of binding *)
Definition lit_binds (l : literal) : list string :=
  match l with
  | LPos _ ps => flat_map (fun p => match p with PVar x => [x] | _ => [] end) ps
  | LBind x _ | LIn x _ => [x]
  | _ => []
  end.

(* the literal's arguments against [rv]'s head: bind a name not bound yet, compare one that is *)
Fixpoint head_eqs_lits (bound : list string) (ps : list pat) (es : list expr) (ts : list ty) : list literal :=
  match ps, es with
  | p :: ps', e :: es' =>
      let t := hd TUnit ts in
      match p with
      | PVar x =>
          if existsb (String.eqb x) bound then LGuard (EBin OEq (EVar x) (rn_expr e)) :: head_eqs_lits bound ps' es' (tl ts)
          else LBind x (rn_expr e) :: head_eqs_lits (x :: bound) ps' es' (tl ts)
      | PConst c => LGuard (EBin OEq (EConst c t) (rn_expr e)) :: head_eqs_lits bound ps' es' (tl ts)
      | PWild => head_eqs_lits bound ps' es' (tl ts)
      end
  | _, _ => []
  end.

(* the rules of [V] in [defs] *)
Definition view_rules (defs : list rule) (V : rel) : list rule := filter (fun r => String.eqb (head r) V) defs.

(* a relation only rules make (a view or an output): its facts are theirs *)
Definition derived_rel (D : list reldecl) (V : rel) : bool :=
  match find_decl D V with
  | Some d => match rrole d with Derived | Output => true | _ => false end
  | None => false
  end.

(* a fact of [V] the rule [self] can read through: [V]'s rules (all plain,
   with as many head arguments as the fact has; none, and the rule reading
   it never fires), and its columns' types *)
Definition read_through (D : list reldecl) (defs : list rule) (self V : rel) (ps : list pat)
  : option (list rule * list ty) :=
  if String.eqb V self then None
  else
    match cols D V with
    | Some ts =>
        let rvs := view_rules defs V in
        if derived_rel D V
           && forallb (fun rv => match ragg rv with None => Nat.eqb (length ps) (length (head_args rv)) | Some _ => false end) rvs
        then Some (rvs, ts) else None
    | None => None
    end.

(* the body with its first such fact read through, one body for each of the
   view's rules [rv]: before it, [rv]'s body renamed, the equations, after it *)
Fixpoint unfold_body (D : list reldecl) (defs : list rule) (self : rel) (bound : list string) (ls : list literal)
  : option (list (list literal)) :=
  match ls with
  | [] => None
  | LPos V ps :: rest =>
      match read_through D defs self V ps with
      | Some (rvs, ts) =>
          (* the fact itself stays too (so [V(x)] against [not V(x)] still clashes) *)
          Some (map (fun rv => LPos V ps :: map rn_lit (body rv)
                                ++ head_eqs_lits (lit_binds (LPos V ps) ++ bound) ps (head_args rv) ts ++ rest) rvs)
      | None => option_map (map (cons (LPos V ps))) (unfold_body D defs self (lit_binds (LPos V ps) ++ bound) rest)
      end
  | l :: rest => option_map (map (cons l)) (unfold_body D defs self (lit_binds l ++ bound) rest)
  end.

Lemma read_through_rules : forall D defs self V ps rvs ts, read_through D defs self V ps = Some (rvs, ts) ->
  rvs = view_rules defs V /\ cols D V = Some ts /\ Forall (fun rv => ragg rv = None) rvs /\ derived_rel D V = true.
Proof.
  unfold read_through. intros D defs self V ps rvs ts H.
  destruct (String.eqb V self); [discriminate |].
  destruct (cols D V) as [ts'|]; [| discriminate].
  destruct (derived_rel D V && _) eqn:Ef; [| discriminate]. injection H as <- <-.
  apply andb_true_iff in Ef as [Hd Ef].
  split; [reflexivity | split; [reflexivity | split; [| exact Hd]]].
  rewrite forallb_forall in Ef. apply Forall_forall. intros rv Hrv. specialize (Ef rv Hrv).
  destruct (ragg rv); [discriminate | reflexivity].
Qed.

(* the rule, read through the first fact of a view it reads: one rule for each of the view's *)
Definition unfold_rules (D : list reldecl) (defs : list rule) (r : rule) : list rule :=
  match ragg r with
  | Some _ => [r]
  | None =>
      if forallb (lit_ok plain_name) (body r) && forallb (names_ok plain_name) (head_args r) then
        match unfold_body D defs (head r) [] (body r) with
        | Some bs => map (fun b => mkRuleA (head r) (head_args r) (rwhen r) b None) bs
        | None => [r]
        end
      else [r]
  end.

Lemma pre_of_app : forall x, pre_of upre (String.append upre x) = true.
Proof. intros x. reflexivity. Qed.

#[local] Opaque upre.

Lemma app_eqb_cancel : forall p x y, String.eqb (String.append p x) (String.append p y) = String.eqb x y.
Proof.
  induction p as [|a p IH]; intros x y; simpl; [reflexivity |].
  rewrite Ascii.eqb_refl. apply IH.
Qed.

Lemma lookup_rn : forall E x, lookup (rn_env E) (String.append upre x) = lookup E x.
Proof.
  induction E as [|[y v] E IH]; intros x; [reflexivity |].
  change (lookup ((String.append upre y, v) :: rn_env E) (String.append upre x) = lookup ((y, v) :: E) x).
  cbn [lookup]. rewrite app_eqb_cancel. destruct (String.eqb x y); [reflexivity | apply IH].
Qed.

Lemma eval_rn : forall e E, eval (rn_env E) (rn_expr e) = eval E e.
Proof.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros E; cbn [rn_expr eval]; try reflexivity.
  - apply lookup_rn.
  - rewrite IHa. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IHa. reflexivity.
  - rewrite IHa. reflexivity.
  - rewrite IHa. reflexivity.
  - rewrite IHa. reflexivity.
  - rewrite IHa. destruct (eval E a) as [v0|]; [| reflexivity].
    destruct v0 as [ | b0 | z | s0 | p1 p2 | w | w | | h0 t0 ]; try reflexivity.
    + apply (IHl ((x, w) :: E)).
    + apply (IHr ((y, w) :: E)).
  - rewrite IHc. destruct (eval E c) as [[]|]; try reflexivity; destruct b0; auto.
  - rewrite IHa. destruct (eval E a) as [v|]; [apply (IHb ((x, v) :: E)) | reflexivity].
  - rewrite IHh, IHtl. reflexivity.
  - rewrite IHl, IHi. destruct (eval E l) as [vl|]; [| reflexivity].
    destruct (eval E i) as [vi|]; [| reflexivity].
    induction vl; try reflexivity. cbn. rewrite IHvl2.
    match goal with |- match ?g with _ => _ end = _ => destruct g as [va|] end; [| reflexivity].
    apply (IHb ((x, vl1) :: (acc, va) :: E)).
Qed.

(* two environments that agree on the names [ok] lets through evaluate such an expression alike *)
Lemma eval_agree_on : forall ok e E E', (forall y, ok y = true -> lookup E y = lookup E' y) ->
  names_ok ok e = true -> eval E e = eval E' e.
Proof.
  intros ok e.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros E E' HA Hn; cbn [names_ok] in Hn; cbn [eval]; repeat rewrite andb_true_iff in Hn.
  - apply HA, Hn.
  - reflexivity.
  - rewrite (IHa E E' HA Hn). reflexivity.
  - destruct Hn as [H1 H2]. rewrite (IHa E E' HA H1), (IHb E E' HA H2). reflexivity.
  - destruct Hn as [H1 H2]. rewrite (IHa E E' HA H1), (IHb E E' HA H2). reflexivity.
  - rewrite (IHa E E' HA Hn). reflexivity.
  - rewrite (IHa E E' HA Hn). reflexivity.
  - rewrite (IHa E E' HA Hn). reflexivity.
  - rewrite (IHa E E' HA Hn). reflexivity.
  - destruct Hn as [[[[H1 Hx] H2] Hy] H3]. rewrite (IHa E E' HA H1).
    destruct (eval E' a) as [v0|]; [| reflexivity].
    destruct v0 as [ | b0 | z0 | s0 | p1 p2 | w | w | | h0 t0 ]; try reflexivity.
    + apply IHl; [| exact H2]. intros z Hz. cbn [lookup]. destruct (String.eqb z x); [reflexivity | apply HA, Hz].
    + apply IHr; [| exact H3]. intros z Hz. cbn [lookup]. destruct (String.eqb z y); [reflexivity | apply HA, Hz].
  - destruct Hn as [[H1 H2] H3]. rewrite (IHc E E' HA H1).
    destruct (eval E' c) as [[]|]; try reflexivity; destruct b0; [apply IHa | apply IHb]; auto.
  - destruct Hn as [[Hx H1] H2]. rewrite (IHa E E' HA H1).
    destruct (eval E' a) as [v|]; [| reflexivity].
    apply IHb; [| exact H2]. intros z Hz. cbn [lookup]. destruct (String.eqb z x); [reflexivity | apply HA, Hz].
  - reflexivity.
  - destruct Hn as [H1 H2]. rewrite (IHh E E' HA H1), (IHtl E E' HA H2). reflexivity.
  - destruct Hn as [[[[H1 H2] Hx] Hacc] H3]. rewrite (IHl E E' HA H1), (IHi E E' HA H2).
    destruct (eval E' l) as [vl|]; [| reflexivity].
    destruct (eval E' i) as [vi|]; [| reflexivity].
    induction vl; try reflexivity. cbn. rewrite IHvl2.
    match goal with |- match ?g with _ => _ end = _ => destruct g as [va|] end; [| reflexivity].
    apply IHb; [| exact H3]. intros z Hz. cbn [lookup].
    destruct (String.eqb z x); [reflexivity |]. destruct (String.eqb z acc); [reflexivity | apply HA, Hz].
Qed.

Lemma pmatch_agree_on : forall ok p E E' v, (forall y, ok y = true -> lookup E y = lookup E' y) ->
  pat_ok ok p = true -> pmatch E p v <-> pmatch E' p v.
Proof.
  intros ok p E E' v HA Hp. destruct p as [x| |c]; simpl in *; [rewrite (HA x Hp) | |]; tauto.
Qed.

Lemma pmatches_agree_on : forall ok ps E E' vs, (forall y, ok y = true -> lookup E y = lookup E' y) ->
  forallb (pat_ok ok) ps = true -> Forall2 (pmatch E) ps vs -> Forall2 (pmatch E') ps vs.
Proof.
  intros ok ps E E' vs HA Hps H. induction H as [|p v ps vs Hp _ IH]; constructor.
  - simpl in Hps. apply andb_true_iff in Hps as [Hp' _]. apply (pmatch_agree_on ok p E E' v HA Hp'), Hp.
  - simpl in Hps. apply andb_true_iff in Hps as [_ Hps']. apply IH, Hps'.
Qed.

Lemma holds_agree_on : forall ok P l E E', (forall y, ok y = true -> lookup E y = lookup E' y) ->
  lit_ok ok l = true -> holds P E l -> holds P E' l.
Proof.
  intros ok P l E E' HA Hl H. destruct l as [r ps | r ps | x e | e | x e]; simpl in *.
  - destruct H as [vs [Hv Hm]]. exists vs. split; [exact Hv |]. eapply pmatches_agree_on; eauto.
  - intros [vs [Hv Hm]]. apply H. exists vs. split; [exact Hv |].
    eapply pmatches_agree_on; [| exact Hl | exact Hm]. intros y Hy. symmetry. apply HA, Hy.
  - apply andb_true_iff in Hl as [Hx He]. destruct H as [v [Hev Hlk]]. exists v.
    rewrite <- (eval_agree_on ok e E E' HA He), <- (HA x Hx). auto.
  - rewrite <- (eval_agree_on ok e E E' HA Hl). exact H.
  - apply andb_true_iff in Hl as [Hx He]. destruct H as [lv [v [Hev [Hin Hlk]]]]. exists lv, v.
    rewrite <- (eval_agree_on ok e E E' HA He), <- (HA x Hx). auto.
Qed.

Lemma names_ok_rn : forall e, names_ok (pre_of upre) (rn_expr e) = true.
Proof. induction e; simpl; repeat rewrite andb_true_iff; repeat split; auto. Qed.

Lemma lit_ok_rn : forall l, lit_ok (pre_of upre) (rn_lit l) = true.
Proof.
  intros l. destruct l as [r ps | r ps | x e | e | x e]; simpl; try rewrite names_ok_rn; auto.
  - apply forallb_forall. intros p Hp. apply in_map_iff in Hp as [q [<- _]]. destruct q; reflexivity.
  - apply forallb_forall. intros p Hp. apply in_map_iff in Hp as [q [<- _]]. destruct q; reflexivity.
Qed.

Lemma holds_rn : forall P l E, holds P E l -> holds P (rn_env E) (rn_lit l).
Proof.
  intros P l E H. destruct l as [r ps | r ps | x e | e | x e]; simpl in *.
  - destruct H as [vs [Hv Hm]]. exists vs. split; [exact Hv |].
    clear Hv. induction Hm as [|p v ps vs Hp _ IH]; simpl; constructor; auto.
    destruct p as [y| |c]; simpl in *; [rewrite lookup_rn | |]; auto.
  - intros [vs [Hv Hm]]. apply H. exists vs. split; [exact Hv |].
    clear Hv H. revert vs Hm. induction ps as [|p ps IH]; intros vs Hm; inversion Hm as [|p' v ps' vs' Hp Hps]; subst; constructor.
    + destruct p as [y| |c]; simpl in *; [rewrite lookup_rn in Hp | |]; auto.
    + apply IH, Hps.
  - destruct H as [v [Hev Hlk]]. exists v. rewrite eval_rn, lookup_rn. auto.
  - rewrite eval_rn. exact H.
  - destruct H as [lv [v [Hev [Hin Hlk]]]]. exists lv, v. rewrite eval_rn, lookup_rn. auto.
Qed.

(* [rn_env] binds only renamed names *)
Lemma lookup_rn_plain : forall E y, plain_name y = true -> lookup (rn_env E) y = None.
Proof.
  induction E as [|[z v] E IH]; intros y Hy; simpl; [reflexivity |].
  destruct (String.eqb y (String.append upre z)) eqn:E1; [| apply IH, Hy].
  apply String.eqb_eq in E1. subst. unfold plain_name in Hy. rewrite pre_of_app in Hy. discriminate.
Qed.

Definition plain_env (E : env) : env := filter (fun p => plain_name (fst p)) E.

Lemma lookup_plain_env : forall E y, lookup (plain_env E) y = if plain_name y then lookup E y else None.
Proof.
  induction E as [|[z v] E IH]; intros y; simpl; [destruct (plain_name y); reflexivity |].
  destruct (plain_name z) eqn:Ez; simpl.
  - destruct (String.eqb y z) eqn:E1; [apply String.eqb_eq in E1; subst; rewrite Ez; reflexivity | apply IH].
  - rewrite IH. destruct (String.eqb y z) eqn:E1; [| reflexivity].
    apply String.eqb_eq in E1. subst. rewrite Ez. reflexivity.
Qed.

Lemma lookup_app_env : forall (A B : env) y,
  lookup (A ++ B) y = match lookup A y with Some v => Some v | None => lookup B y end.
Proof.
  induction A as [|[z v] A IH]; intros B y; simpl; [reflexivity |].
  destruct (String.eqb y z); [reflexivity | apply IH].
Qed.

Lemma pre_plain : forall y, pre_of upre y = true -> plain_name y = false.
Proof. intros y H. unfold plain_name. rewrite H. reflexivity. Qed.

Lemma plain_not_pre : forall y, plain_name y = true -> pre_of upre y = false.
Proof. intros y H. unfold plain_name in H. apply negb_true_iff in H. exact H. Qed.

Lemma head_eqs_hold : forall P s s' ps es ts ws bound sv,
  (forall y, plain_name y = true -> lookup s' y = lookup s y) ->
  (forall e, eval s' (rn_expr e) = eval sv e) ->
  forallb (pat_ok plain_name) ps = true ->
  (forall x, In x bound -> exists v, lookup s x = Some v) ->
  Forall2 (pmatch s) ps ws -> eval_exprs sv es = Some ws ->
  Forall (holds P s') (head_eqs_lits bound ps es ts).
Proof.
  intros P s s' ps. induction ps as [|p ps IH]; intros es ts ws bound sv Hs Hrn Hps Hb Hm He; [constructor |].
  destruct es as [|e es]; [constructor |].
  inversion Hm as [|p' w ps' ws' Hp Hpm]; subst.
  simpl in He. destruct (eval sv e) as [we|] eqn:Ee; [| discriminate].
  destruct (eval_exprs sv es) as [ws1|] eqn:Ees; [| discriminate]. injection He as <- <-.
  simpl in Hps. apply andb_true_iff in Hps as [Hp' Hps'].
  destruct p as [x| |c]; simpl in Hp, Hp' |- *.
  - destruct (existsb (String.eqb x) bound).
    + constructor; [| eapply IH; eauto].
      simpl. rewrite Hrn, Ee, (Hs x Hp'), Hp. simpl. rewrite value_eqb_refl. reflexivity.
    + constructor; [| eapply IH; eauto].
      * simpl. exists we. rewrite Hrn, Ee, (Hs x Hp'). auto.
      * intros y [<- | Hy]; [exists we; exact Hp | apply Hb, Hy].
  - eapply IH; eauto.
  - constructor; [| eapply IH; eauto]. simpl. rewrite Hrn, Ee. subst. simpl. rewrite value_eqb_refl. reflexivity.
Qed.

Lemma forall2_nth_l : forall {A B} (R : A -> B -> Prop) l1 l2 i a, Forall2 R l1 l2 -> nth_error l1 i = Some a ->
  exists b, nth_error l2 i = Some b /\ R a b.
Proof.
  intros A B R l1 l2 i a H. revert i. induction H as [|x y l1 l2 Hxy _ IH]; intros [|i] Hi; simpl in Hi; try discriminate.
  - injection Hi as <-. exists y. auto.
  - apply IH, Hi.
Qed.

Lemma lit_binds_bound : forall P s l, holds P s l -> forall x, In x (lit_binds l) -> exists v, lookup s x = Some v.
Proof.
  intros P s l H x Hx. destruct l as [r ps | r ps | y e | e | y e]; simpl in *; try contradiction.
  - destruct H as [vs [_ Hm]]. apply in_flat_map in Hx as [p [Hp Hx]].
    destruct p as [z| |c]; [| contradiction | contradiction]. destruct Hx as [<- | []].
    apply In_nth_error in Hp as [i Hi]. destruct (forall2_nth_l _ _ _ _ _ Hm Hi) as [v [_ Hv]].
    exists v. exact Hv.
  - destruct Hx as [<- | []]. destruct H as [v [_ Hv]]. eauto.
  - destruct Hx as [<- | []]. destruct H as [lv [v [_ [_ Hv]]]]. eauto.
Qed.

Lemma eval_exprs_on : forall ok es E E', (forall y, ok y = true -> lookup E y = lookup E' y) ->
  forallb (names_ok ok) es = true -> eval_exprs E es = eval_exprs E' es.
Proof.
  intros ok es E E' HA. induction es as [|e es IH]; intros H; simpl; [reflexivity |].
  simpl in H. apply andb_true_iff in H as [He Hes].
  rewrite (eval_agree_on ok e E E' HA He), (IH Hes). reflexivity.
Qed.

Theorem unfold_consequence : forall D defs d r f,
  (forall V ws, In (V, ws) d -> derived_rel D V = true ->
     exists rv, In rv (view_rules defs V) /\ consequence (in_db d) rv (V, ws)) ->
  consequence (in_db d) r f -> exists r', In r' (unfold_rules D defs r) /\ consequence (in_db d) r' f.
Proof.
  intros D defs d r f Hsup Hc. unfold unfold_rules.
  destruct (ragg r) as [e|] eqn:Hagg; [exists r; split; [left; reflexivity | exact Hc] |].
  destruct (forallb (lit_ok plain_name) (body r) && forallb (names_ok plain_name) (head_args r)) eqn:Hok;
    [| exists r; split; [left; reflexivity | exact Hc]].
  apply andb_true_iff in Hok as [Hlok Hhok].
  destruct (unfold_body D defs (head r) [] (body r)) as [bs|] eqn:Hu; [| exists r; split; [left; reflexivity | exact Hc]].
  unfold consequence in Hc. rewrite Hagg in Hc.
  destruct Hc as [s [vs [Hall [Hvs ->]]]].
  (* one of the unfolded bodies holds, by induction over the literals before the fact read through *)
  assert (Hgen : forall ls bound bs,
            unfold_body D defs (head r) bound ls = Some bs ->
            forallb (lit_ok plain_name) ls = true ->
            Forall (holds (in_db d) s) ls ->
            (forall x, In x bound -> exists v, lookup s x = Some v) ->
            exists b s', In b bs /\ (forall y, plain_name y = true -> lookup s' y = lookup s y) /\ Forall (holds (in_db d) s') b).
  { induction ls as [|l ls IH]; intros bound b0 Hb0 Hlo Hal Hbd; simpl in Hb0; [discriminate |].
    inversion Hal as [|l' ls' Hl Hls]; subst. simpl in Hlo. apply andb_true_iff in Hlo as [Hl1 Hlo].
    (* the rest, under an environment that agrees with s on the program's names *)
    assert (Hkeep : forall s', (forall y, plain_name y = true -> lookup s' y = lookup s y) ->
              forall ls0, forallb (lit_ok plain_name) ls0 = true -> Forall (holds (in_db d) s) ls0 -> Forall (holds (in_db d) s') ls0).
    { intros s' Hs' ls0 Hlo0 Hal0. induction Hal0 as [|l0 ls1 Hl0 _ IH0]; constructor.
      - simpl in Hlo0. apply andb_true_iff in Hlo0 as [H0 _]. eapply holds_agree_on; [| exact H0 | exact Hl0].
        intros y Hy. symmetry. apply Hs', Hy.
      - simpl in Hlo0. apply andb_true_iff in Hlo0 as [_ H0]. apply IH0, H0. }
    (* a literal kept: the rest's bodies, each after it *)
    assert (Hcons : forall bs1, unfold_body D defs (head r) (lit_binds l ++ bound) ls = Some bs1 ->
              exists b s', In b (map (cons l) bs1) /\ (forall y, plain_name y = true -> lookup s' y = lookup s y)
                           /\ Forall (holds (in_db d) s') b).
    { intros bs1 Hb1. destruct (IH _ _ Hb1 Hlo Hls) as [b [s' [Hb [Hs' Hb']]]].
      { intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [eapply lit_binds_bound; eauto | apply Hbd, Hx]. }
      exists (l :: b), s'. split; [apply in_map, Hb |]. split; [exact Hs' |]. constructor; [| exact Hb'].
      eapply holds_agree_on; [| exact Hl1 | exact Hl]. intros y Hy. symmetry. apply Hs', Hy. }
    destruct l as [V ps | V ps | x e0 | e0 | x e0].
    2-5: destruct (unfold_body D defs (head r) _ ls) as [bs1|] eqn:Hb1; simpl in Hb0; [| discriminate].
    2-5: injection Hb0 as <-; first [exact (Hcons bs1 Hb1) | exact (Hcons bs1 eq_refl)].
    destruct (read_through D defs (head r) V ps) as [[rvs ts]|] eqn:Hor.
    - injection Hb0 as <-.
      destruct (read_through_rules _ _ _ _ _ _ _ Hor) as [Hrvs [Hts [Hplainr Hder]]].
      destruct Hl as [ws [Hws Hpm]].
      destruct (Hsup V ws Hws Hder) as [rv [Hrv Hcv]].
      rewrite <- Hrvs in Hrv.
      assert (Hrvagg : ragg rv = None) by (rewrite Forall_forall in Hplainr; apply Hplainr, Hrv).
      unfold consequence in Hcv. rewrite Hrvagg in Hcv. destruct Hcv as [sv [ws' [Hbv [Hev E]]]].
      injection E as Ews. subst ws'.
      set (s' := rn_env sv ++ plain_env s).
      assert (Hplain : forall y, plain_name y = true -> lookup s' y = lookup s y).
      { intros y Hy. unfold s'. rewrite lookup_app_env, lookup_rn_plain by exact Hy.
        rewrite lookup_plain_env, Hy. reflexivity. }
      assert (Hpre : forall y, pre_of upre y = true -> lookup s' y = lookup (rn_env sv) y).
      { intros y Hy. unfold s'. rewrite lookup_app_env. destruct (lookup (rn_env sv) y); [reflexivity |].
        rewrite lookup_plain_env, (pre_plain y Hy). reflexivity. }
      assert (Hrn : forall e1, eval s' (rn_expr e1) = eval sv e1).
      { intros e1. rewrite <- (eval_rn e1 sv). apply eval_agree_on with (ok := pre_of upre); [| apply names_ok_rn].
        exact Hpre. }
      assert (HlV : holds (in_db d) s (LPos V ps)) by (exists ws; split; [exact Hws | exact Hpm]).
      exists (LPos V ps :: map rn_lit (body rv) ++ head_eqs_lits (lit_binds (LPos V ps) ++ bound) ps (head_args rv) ts ++ ls), s'.
      split; [apply in_map_iff; exists rv; split; [reflexivity | exact Hrv] |].
      split; [exact Hplain |].
      constructor.
      { eapply holds_agree_on; [| exact Hl1 | exact HlV]. intros y Hy. symmetry. apply Hplain, Hy. }
      apply Forall_app. split; [| apply Forall_app; split].
      + apply Forall_forall. intros l0 Hl0. apply in_map_iff in Hl0 as [l1 [<- Hl9]].
        rewrite Forall_forall in Hbv. pose proof (holds_rn _ _ _ (Hbv l1 Hl9)) as H1.
        eapply holds_agree_on; [| apply lit_ok_rn | exact H1]. intros y Hy. symmetry. apply Hpre, Hy.
      + eapply head_eqs_hold; eauto.
        intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [eapply lit_binds_bound; eauto | apply Hbd, Hx].
      + apply Hkeep; [exact Hplain | exact Hlo | exact Hls].
    - (* not a view read through: the literal stays *)
      destruct (unfold_body D defs (head r) _ ls) as [bs1|] eqn:Hb1; simpl in Hb0; [| discriminate].
      injection Hb0 as <-. first [exact (Hcons bs1 Hb1) | exact (Hcons bs1 eq_refl)].
  }
  destruct (Hgen (body r) [] bs Hu Hlok Hall (fun x H => match H with end)) as [b [s' [Hb [Hs' Hb']]]].
  exists (mkRuleA (head r) (head_args r) (rwhen r) b None). split; [apply in_map_iff; exists b; split; [reflexivity | exact Hb] |].
  unfold consequence, plain_consequence. cbn [ragg head_args body head]. exists s', vs. split; [exact Hb' |]. split; [| reflexivity].
  rewrite (eval_exprs_on plain_name (head_args r) s' s Hs' Hhok). exact Hvs.
Qed.

(** ** Keys for a whole tick

    The keys a program states are proved in this order: those of the
    platform's inputs ([KI], from [platform_keys]) and of the old state
    ([Ks]) hold at the tick's start; keys of views and outputs ([Kd]) one
    after another, each allowed to use the ones before; and the state's
    keys for the next state ([Ks] again), using all of them. *)

Definition role_of (D : list reldecl) (r : rel) : option role := option_map rrole (find_decl D r).

(* the program's rules, each read through a view it reads (unfold_rules) *)
Definition unfolded (p : prog) : list rule := flat_map (unfold_rules (decls p) (concat (strata p))) (concat (strata p)).

Fixpoint derived_keys_ok (p : prog) (I : props) (K0 Kd : list (rel * list nat)) : bool :=
  match Kd with
  | [] => true
  | (R, ks) :: rest =>
      match role_of (decls p) R with Some Derived | Some Output => true | _ => false end
      (* from the rules as written, or else read through the views they read *)
      && (key_rules_ok (decls p) I K0 (concat (strata p)) R ks (concat (strata p))
          || key_rules_ok (decls p) I K0 (concat (strata p)) R ks (unfolded p))
      && derived_keys_ok p I (K0 ++ [(R, ks)]) rest
  end.

Definition state_keys_ok (p : prog) (I : props) (K Ks : list (rel * list nat)) : bool :=
  forallb (fun rk =>
    match role_of (decls p) (fst rk) with Some State => true | _ => false end
    && key_rules_ok (decls p) I K (concat (strata p)) (fst rk) (snd rk) (next_rules p)) Ks.

Lemma now_rule_role : forall p r, wf_prog p = true -> In r (concat (strata p)) ->
  role_of (decls p) (head r) = Some Derived \/ role_of (decls p) (head r) = Some Output.
Proof.
  intros p r Hwf Hr. unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf.
  destruct Hwf as [[[[Hc Hw] _] _] _]. rewrite forallb_forall in Hc, Hw.
  specialize (Hc r Hr). specialize (Hw r Hr). unfold check_rule in Hc.
  unfold role_of. destruct (find_decl (decls p) (head r)) as [dcl|]; try discriminate.
  destruct (check_body (decls p) [] (body r)); try discriminate.
  apply andb_true_iff in Hc as [Hro _]. destruct (rwhen r); try discriminate. simpl.
  destruct (rrole dcl); simpl in Hro; try discriminate; auto.
Qed.

Lemma has_role_of : forall D f ro, has_role D ro f = true -> role_of D (fst f) = Some ro.
Proof.
  unfold has_role, role_of. intros D f ro H. destruct (find_decl D (fst f)) as [d|]; try discriminate.
  simpl. f_equal. destruct (rrole d), ro; simpl in H; congruence.
Qed.

(** A fact of an input relation in the tick is an input; of a state
    relation, an old state fact. *)
Lemma tick_fact_source : forall p st inp d f,
  wf_prog p = true ->
  strata_model (strata p) (in_db (add_facts inp st)) (in_db d) ->
  (forall g, In g inp -> has_role (decls p) Input g = true) ->
  (forall g, In g st -> has_role (decls p) State g = true) ->
  In f d ->
  (role_of (decls p) (fst f) = Some Input -> In f inp) /\
  (role_of (decls p) (fst f) = Some State -> In f st).
Proof.
  intros p st inp d f Hwf Hm Hin Hst Hf.
  assert (Hok : strat_ok (strata p) = true).
  { unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf. tauto. }
  destruct (strata_supported _ _ _ Hm Hok (strata_frozen _ _ (wf_strata_ok p Hwf)) f Hf) as [Hb | [r [Hr Hc]]].
  - apply in_add_facts in Hb as [Hb | Hb].
    + pose proof (has_role_of _ _ _ (Hin f Hb)) as R.
      split; [auto | intros R'; rewrite R in R'; discriminate].
    + pose proof (has_role_of _ _ _ (Hst f Hb)) as R.
      split; [intros R'; rewrite R in R'; discriminate | auto].
  - pose proof (consequence_head _ _ _ Hc) as Eh. rewrite Eh.
    destruct (now_rule_role p r Hwf Hr) as [R | R]; rewrite R; split; intros R'; discriminate.
Qed.

Lemma keys_transfer : forall D (src d : db) r k ro,
  key_holds (in_db src) r k -> role_of D r = Some ro ->
  (forall f, In f d -> role_of D (fst f) = Some ro -> In f src) ->
  key_holds (in_db d) r k.
Proof.
  intros D src d r k ro Hk Hr Hsrc vs1 vs2 H1 H2 Hp.
  apply Hk; [apply Hsrc; [exact H1 | exact Hr] | apply Hsrc; [exact H2 | exact Hr] | exact Hp].
Qed.

Lemma wf_defs : forall p, wf_prog p = true ->
  forall rq, In rq (concat (strata p)) -> check_rule (decls p) rq = true.
Proof.
  intros p Hwf rq Hrq. unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf.
  destruct Hwf as [[[[Hc _] _] _] _]. rewrite forallb_forall in Hc. auto.
Qed.

Lemma wf_strat : forall p, wf_prog p = true -> strat_ok (strata p) = true.
Proof. intros p Hwf. unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf. tauto. Qed.

Lemma derived_keys_hold : forall p I d B Kd K0,
  wf_prog p = true -> strata_model (strata p) B (in_db d) ->
  (forall f, B f -> role_of (decls p) (fst f) <> Some Derived /\ role_of (decls p) (fst f) <> Some Output) ->
  typed (decls p) (in_db d) -> (forall f, In f d -> inv_fact I (in_db d) f) ->
  (forall r k, In (r, k) K0 -> key_holds (in_db d) r k) ->
  derived_keys_ok p I K0 Kd = true ->
  forall r k, In (r, k) Kd -> key_holds (in_db d) r k.
Proof.
  intros p I d B Kd. induction Kd as [|[R ks] Kd IH]; intros K0 Hwf Hm HB Hty Hall HK Hok r k Hin;
    [contradiction |].
  simpl in Hok. apply andb_true_iff in Hok as [Hok Hrest]. apply andb_true_iff in Hok as [Hrole Hrules].
  pose proof (wf_strat p Hwf) as Hok'.
  assert (Hcl : forall rq f, In rq (concat (strata p)) -> consequence (in_db d) rq f -> In f d)
    by (intros rq f Hrq Hc; exact (strata_closed _ _ _ Hm Hok' rq f Hrq Hc)).
  assert (HR : key_holds (in_db d) R ks).
  { intros vs1 vs2 H1 H2 Hp.
    destruct (Hty _ H1) as [ts [Hc1 Hv1]]. destruct (Hty _ H2) as [ts2 [Hc2 Hv2]].
    simpl in Hc1, Hc2, Hv1, Hv2. rewrite Hc1 in Hc2. inversion Hc2; subst ts2.
    (* every derived fact is one a rule made *)
    assert (Hsup : forall f, In f d -> (role_of (decls p) (fst f) = Some Derived \/ role_of (decls p) (fst f) = Some Output) ->
              exists r, In r (concat (strata p)) /\ consequence (in_db d) r f).
    { intros f Hv Hro.
      destruct (strata_supported _ _ _ Hm Hok' (strata_frozen _ _ (wf_strata_ok p Hwf)) _ Hv) as [Hb | Hx];
        [| exact Hx].
      exfalso. destruct (HB _ Hb) as [N1 N2]. destruct Hro as [Hr | Hr]; contradiction. }
    assert (Hsrc : forall vs, In (R, vs) d -> exists r, In r (unfolded p) /\ consequence (in_db d) r (R, vs)).
    { intros vs Hv.
      destruct (Hsup (R, vs) Hv) as [ru [Hru Hcu]].
      { simpl. destruct (role_of (decls p) R) as [[]|]; try discriminate; auto. }
      destruct (unfold_consequence (decls p) (concat (strata p)) d ru (R, vs)) as [ru' [Hru' Hcu']]; [| exact Hcu |].
      { intros V ws Hws Hder.
        destruct (Hsup (V, ws) Hws) as [rw [Hrw Hcw]].
        { simpl. unfold derived_rel in Hder. unfold role_of.
          destruct (find_decl (decls p) V) as [dv|]; [| discriminate]. simpl.
          destruct (rrole dv); try discriminate; auto. }
        exists rw. split; [| exact Hcw]. unfold view_rules. apply filter_In.
        split; [exact Hrw |]. apply String.eqb_eq. symmetry. exact (consequence_head _ _ _ Hcw). }
      exists ru'. split; [| exact Hcu']. apply in_flat_map. exists ru. split; [exact Hru | exact Hru']. }
    assert (Hsrc0 : forall vs, In (R, vs) d -> exists r, In r (concat (strata p)) /\ consequence (in_db d) r (R, vs)).
    { intros vs Hv. apply (Hsup (R, vs) Hv). simpl. destruct (role_of (decls p) R) as [[]|]; try discriminate; auto. }
    apply orb_true_iff in Hrules as [Hrules0 | Hrules1].
    - clear Hsrc. eapply key_from_rules; eauto. apply wf_defs, Hwf.
    - clear Hsrc0. eapply key_from_rules; eauto. apply wf_defs, Hwf. }
  destruct Hin as [E | Hin]; [inversion E; subst; exact HR |].
  eapply (IH (K0 ++ [(R, ks)])); eauto.
  intros r' k' Hr'. apply in_app_or in Hr' as [Hr' | [E | []]]; [auto | inversion E; subst; exact HR].
Qed.

Lemma state_keys_role : forall p I K Ks r k, state_keys_ok p I K Ks = true -> In (r, k) Ks ->
  role_of (decls p) r = Some State /\ key_rules_ok (decls p) I K (concat (strata p)) r k (next_rules p) = true.
Proof.
  intros p I K Ks r k H Hin. unfold state_keys_ok in H. rewrite forallb_forall in H.
  specialize (H _ Hin). simpl in H. apply andb_true_iff in H as [Hr Hk].
  destruct (role_of (decls p) r) as [[]|]; try discriminate. auto.
Qed.

(** One tick keeps the keys: if the old state has its keys and the inputs
    the platform's, the tick's facts [d] (what [run_strata] computes: its
    views, and the outputs it sends, which are exactly [d]'s output facts)
    have the keys of views and outputs, and the next state has the state's
    keys again. *)
Theorem tick_keys : forall fuel p I st inp st' out KI Ks Kd,
  wf_prog p = true -> props_ok p I = true ->
  db_ok (decls p) st -> db_ok (decls p) inp ->
  (forall f, In f st -> inv_fact I (in_db st) f) ->
  (forall f, In f inp -> inv_fact I (in_db inp) f) ->
  (forall f, In f inp -> has_role (decls p) Input f = true) ->
  (forall f, In f st -> has_role (decls p) State f = true) ->
  (forall r k, In (r, k) KI -> key_holds (in_db inp) r k /\ role_of (decls p) r = Some Input) ->
  (forall r k, In (r, k) Ks -> key_holds (in_db st) r k) ->
  derived_keys_ok p I (KI ++ Ks) Kd = true ->
  state_keys_ok p I (KI ++ Ks ++ Kd) Ks = true ->
  tick fuel p st inp = Some (st', out) ->
  exists d, run_strata fuel (strata p) (add_facts inp st) = Some d /\
    (forall f, In f out <-> In f d /\ has_role (decls p) Output f = true) /\
    (forall r k, In (r, k) Kd -> key_holds (in_db d) r k) /\
    (forall r k, In (r, k) Ks -> key_holds (in_db st') r k).
Proof.
  intros fuel p I st inp st' out KI Ks Kd Hwf Hok Hst Hinp Hist Hiinp Hri Hrs HKI HKs Hdk Hsk Ht.
  destruct (tick_sound fuel p st inp st' out Hwf Hst Hinp Ht) as [Hst' _].
  pose proof Hwf as Hwf'. unfold wf_prog in Hwf'. repeat rewrite andb_true_iff in Hwf'.
  destruct Hwf' as [[[[_ _] Hnextc] _] _]. rewrite forallb_forall in Hnextc.
  rewrite tick_eq in Ht.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|] eqn:Hr; try discriminate.
  injection Ht as Hst'e Hout.
  destruct (tick_model_inv fuel p I st inp d Hwf Hok Hst Hinp Hist Hiinp Hr) as [Hd Hall].
  assert (Hm : strata_model (strata p) (in_db (add_facts inp st)) (in_db d))
    by (eapply run_strata_model; eauto using wf_strata_ok).
  assert (HB : forall f, in_db (add_facts inp st) f ->
            role_of (decls p) (fst f) <> Some Derived /\ role_of (decls p) (fst f) <> Some Output).
  { intros f Hf. apply in_add_facts in Hf as [Hf | Hf];
      [rewrite (has_role_of _ _ _ (Hri f Hf)) | rewrite (has_role_of _ _ _ (Hrs f Hf))];
      split; discriminate. }
  assert (Hsrc : forall f, In f d ->
            (role_of (decls p) (fst f) = Some Input -> In f inp) /\
            (role_of (decls p) (fst f) = Some State -> In f st))
    by (intros f Hf; eapply tick_fact_source; eauto).
  assert (HK0 : forall r k, In (r, k) (KI ++ Ks) -> key_holds (in_db d) r k).
  { intros r k Hin. apply in_app_or in Hin as [Hin | Hin].
    - destruct (HKI r k Hin) as [Hk Hro]. eapply keys_transfer; [exact Hk | exact Hro |].
      intros f Hf Hrf. apply (proj1 (Hsrc f Hf) Hrf).
    - destruct (state_keys_role p I _ Ks r k Hsk Hin) as [Hro _].
      eapply keys_transfer; [exact (HKs r k Hin) | exact Hro |].
      intros f Hf Hrf. apply (proj2 (Hsrc f Hf) Hrf). }
  assert (HKd : forall r k, In (r, k) Kd -> key_holds (in_db d) r k)
    by (eapply derived_keys_hold; eauto; apply typed_db, Hd).
  exists d. split; [reflexivity | split; [| split; [exact HKd |]]].
  - intros f. rewrite <- Hout, outputs_eq. apply filter_In.
  - intros r k Hin. destruct (state_keys_role p I _ Ks r k Hsk Hin) as [_ Hrules].
    assert (HK : forall r' k', In (r', k') (KI ++ Ks ++ Kd) -> key_holds (in_db d) r' k').
    { intros r' k' H. rewrite app_assoc in H. apply in_app_or in H as [H | H]; auto. }
    intros vs1 vs2 H1 H2 Hp.
    assert (Hmade : forall vs, In (r, vs) st' -> exists rr, In rr (next_rules p) /\ consequence (in_db d) rr (r, vs)).
    { intros vs Hv. rewrite <- Hst'e in Hv.
      apply (proj1 (apply_all_spec d (next_rules p) [])) in Hv as [[] | Hv].
      apply in_flat_map in Hv as [rr [Hrr Hv]]. exists rr. split; [exact Hrr |].
      apply (apply_rule_iff (decls p)) in Hv; [exact Hv | apply Hnextc, Hrr]. }
    destruct (Hst' _ H1) as [ts [Hc1 Hv1]]. destruct (Hst' _ H2) as [ts2 [Hc2 Hv2]].
    simpl in Hc1, Hc2, Hv1, Hv2. rewrite Hc1 in Hc2. inversion Hc2; subst ts2.
    exact (key_from_rules (decls p) I (KI ++ Ks ++ Kd) (concat (strata p)) r k (next_rules p) d ts
             Hrules Hc1 (typed_db _ _ Hd) Hall HK (wf_defs p Hwf)
             (fun rq f Hrq Hc => strata_closed _ _ _ Hm (wf_strat p Hwf) rq f Hrq Hc)
             vs1 vs2 Hv1 Hv2 (Hmade vs1 H1) (Hmade vs2 H2) Hp).
Qed.

(** ** Keys for a whole run

    Over every run of the platform ([Platform.reach_ev]: any sequence of
    events from [init]), with the hypotheses the compiler discharges: the
    program checks ([wf_prog], [props_ok], [no_input_props]), the initial
    facts (well typed, of state relations, meeting the properties, and
    meeting the state's keys: [key_check] on each), and the two key checks
    ([derived_keys_ok], [state_keys_ok], through [Cache]'s
    [derived_keys_ok_c_sound] and [state_keys_ok_c_sound]). The keys [KI] of
    inputs are ones that hold of every event's input facts:
    [platform_keys_hold] gives them for [platform_keys]. *)

Lemma inputs_of_roles : forall D S ev f, In f (inputs_of D S ev) -> has_role D Input f = true.
Proof.
  intros D S ev f Hf. unfold inputs_of in Hf. apply filter_In in Hf as [_ Hf].
  apply andb_true_iff in Hf as [Hf _]. unfold input_ok in Hf. unfold has_role.
  destruct (find_decl D (fst f)) as [dcl|]; try discriminate.
  repeat (apply andb_true_iff in Hf as [Hf _]). exact Hf.
Qed.

Lemma reach_ev_db_ok : forall fuel p S init st, wf_prog p = true ->
  db_okb (decls p) init = true -> reach_ev fuel p S init st -> db_ok (decls p) st.
Proof.
  intros fuel p S init st Hwf Hdb Hr. induction Hr as [| st ev st' out Hr IH Ht]; [apply db_okb_ok; exact Hdb |].
  destruct (tick_sound fuel p st _ st' out Hwf IH (inputs_db_ok _ S ev) Ht) as [H _]. exact H.
Qed.

Lemma reach_ev_state_roles : forall fuel p S init st, wf_prog p = true ->
  db_okb (decls p) init = true -> forallb (has_role (decls p) State) init = true ->
  reach_ev fuel p S init st -> forall f, In f st -> has_role (decls p) State f = true.
Proof.
  intros fuel p S init st Hwf Hdb Hro Hr. induction Hr as [| st ev st' out Hr IH Ht].
  - intros f Hf. rewrite forallb_forall in Hro. auto.
  - destruct (tick_sound fuel p st _ st' out Hwf (reach_ev_db_ok fuel p S init st Hwf Hdb Hr)
                (inputs_db_ok _ S ev) Ht) as [_ [_ [H _]]]. exact H.
Qed.

(** Every reachable state has the state's keys, and every tick taken from
    one has the keys of views and outputs on its facts [d] (whose output
    facts are exactly what it sends), and of state on its next state. *)
Theorem reach_keys : forall fuel p S U init KI Ks Kd,
  let I := (platform_props_for (decls p) ++ contract S ++ U)%list in
  wf_prog p = true -> props_ok p I = true -> no_input_props (decls p) U = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  forallb (has_role (decls p) State) init = true ->
  forallb (fun rk => key_check init (fst rk) (snd rk)) Ks = true ->
  (forall r k, In (r, k) KI ->
     role_of (decls p) r = Some Input /\ forall ev, key_holds (in_db (inputs_of (decls p) S ev)) r k) ->
  derived_keys_ok p I (KI ++ Ks) Kd = true ->
  state_keys_ok p I (KI ++ Ks ++ Kd) Ks = true ->
  (forall st, reach_ev fuel p S init st -> forall r k, In (r, k) Ks -> key_holds (in_db st) r k) /\
  (forall st ev st' out, reach_ev fuel p S init st ->
     tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
     exists d, run_strata fuel (strata p) (add_facts (inputs_of (decls p) S ev) st) = Some d /\
       (forall f, In f out <-> In f d /\ has_role (decls p) Output f = true) /\
       (forall r k, In (r, k) Kd -> key_holds (in_db d) r k) /\
       (forall r k, In (r, k) Ks -> key_holds (in_db st') r k)).
Proof.
  intros fuel p S U init KI Ks Kd I Hwf Hok HU Hdb Hinit Hro Hkinit HKI Hdk Hsk.
  assert (Hstep : forall st ev st' out, reach_ev fuel p S init st ->
     (forall r k, In (r, k) Ks -> key_holds (in_db st) r k) ->
     tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
     exists d, run_strata fuel (strata p) (add_facts (inputs_of (decls p) S ev) st) = Some d /\
       (forall f, In f out <-> In f d /\ has_role (decls p) Output f = true) /\
       (forall r k, In (r, k) Kd -> key_holds (in_db d) r k) /\
       (forall r k, In (r, k) Ks -> key_holds (in_db st') r k)).
  { intros st ev st' out Hr HKs Ht.
    destruct (reach_ev_props fuel p S U init st Hwf Hok HU Hdb Hinit Hr) as [Hst Hinv].
    apply (tick_keys fuel p I st _ st' out KI Ks Kd Hwf Hok Hst (inputs_db_ok _ S ev) Hinv
             (fun f Hf => inputs_inv _ S U ev f HU Hf) (inputs_of_roles _ S ev)
             (reach_ev_state_roles fuel p S init st Hwf Hdb Hro Hr)); try assumption.
    intros r k Hin. destruct (HKI r k Hin) as [Hrole Hk]. exact (conj (Hk ev) Hrole). }
  assert (Hst : forall st, reach_ev fuel p S init st -> forall r k, In (r, k) Ks -> key_holds (in_db st) r k).
  { intros st Hr. induction Hr as [| st ev st' out Hr IH Ht].
    - intros r k Hin. rewrite forallb_forall in Hkinit.
      apply key_check_correct. exact (Hkinit (r, k) Hin).
    - destruct (Hstep st ev st' out Hr IH Ht) as [d [_ [_ [_ H]]]]. exact H. }
  split; [exact Hst |].
  intros st ev st' out Hr Ht. exact (Hstep st ev st' out Hr (Hst st Hr) Ht).
Qed.
