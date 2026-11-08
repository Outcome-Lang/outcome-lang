(** * Every request is answered, proved at compile time.

    [answers request(rid) by response(rid)] says every [request] fact of a
    tick has a [response] fact with the same [rid]. The checker shows that
    for any request, one of the response rules fires: it builds each rule's
    firing condition (its pattern matched against the request, its guards,
    its [not] literals as facts that must be absent, and at most one other
    fact it reads as one that must exist) and proves their disjunction.

    Main results: [answer_sound]; [tick_answers] for one tick; and
    [reach_answers] for every tick of every run of the platform. *)

From Stdlib Require Import ZArith String List Bool Lia Arith Sorting.Permutation.
From OC Require Import Types Expr Rules Safety Semantics Props Outcomes Protocol Platform Temporal Static.
Import ListNotations.
Open Scope list_scope.

(** ** Which terms are booleans *)

Definition value_ty (v : value) : option ty :=
  match v with
  | VUnit => Some TUnit | VBool _ => Some TBool | VInt _ => Some TInt | VStr _ => Some TStr
  | _ => None
  end.

Fixpoint tdef (G : aenv) (t : tm) : option ty :=
  match t with
  | TA a => G a
  | TC v => value_ty v
  | TUn o a => match tdef G a with Some ta => unop_ty o ta | None => None end
  | TBin o a b =>
      match tdef G a, tdef G b with
      | Some ta, Some tb => binop_ty o ta tb
      | _, _ => None
      end
  | TIf c a b =>
      match tdef G c, tdef G a, tdef G b with
      | Some TBool, Some ta, Some tb => if ty_eqb ta tb then Some ta else None
      | _, _, _ => None
      end
  end.

Lemma tdef_sound : forall G V t ty, vtyped G V -> tdef G t = Some ty ->
  exists v, tsem V t = Some v /\ check_value v ty = true.
Proof.
  intros G V t. induction t as [a | c | o a IHa | o a IHa b IHb | c IHc a IHa b IHb]; intros ty HV H; simpl in *.
  - exists (V a). split; [reflexivity | apply HV, H].
  - exists c. split; [reflexivity |]. destruct c; simpl in H; inversion H; reflexivity.
  - destruct (tdef G a) as [ta|] eqn:Ea; try discriminate.
    destruct (IHa ta HV eq_refl) as [va [-> Hva]]. eapply unop_sound; eauto.
  - destruct (tdef G a) as [ta|] eqn:Ea; try discriminate.
    destruct (tdef G b) as [tb|] eqn:Eb; try discriminate.
    destruct (IHa ta HV eq_refl) as [va [-> Hva]]. destruct (IHb tb HV eq_refl) as [vb [-> Hvb]].
    eapply binop_sound; eauto.
  - destruct (tdef G c) as [[]|] eqn:Ec; try discriminate.
    destruct (tdef G a) as [ta|] eqn:Ea; try discriminate.
    destruct (tdef G b) as [tb|] eqn:Eb; try discriminate.
    destruct (ty_eqb ta tb) eqn:Et; try discriminate. injection H as <-. apply ty_eqb_eq in Et. subst tb.
    destruct (IHc TBool HV eq_refl) as [vc [-> Hvc]]. destruct (canon_bool vc Hvc) as [[|] ->].
    + exact (IHa ta HV eq_refl).
    + exact (IHb ta HV eq_refl).
Qed.


(** ** Queries, numbered once *)

Fixpoint args_eqb (a b : list (option tm)) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' =>
      match x, y with
      | Some t, Some u => tm_eqb t u
      | None, None => true
      | _, _ => false
      end && args_eqb a' b'
  | _, _ => false
  end.

Definition q_eqb (q q' : query) : bool := String.eqb (fst q) (fst q') && args_eqb (snd q) (snd q').

Lemma args_eqb_eq : forall a b, args_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; simpl in H; try discriminate; auto.
  apply andb_true_iff in H as [Hx H]. f_equal; [| auto].
  destruct x, y; try discriminate; auto. apply tm_eqb_eq in Hx. subst. reflexivity.
Qed.

Lemma q_eqb_eq : forall q q', q_eqb q q' = true -> q = q'.
Proof.
  intros [r a] [r' b] H. unfold q_eqb in H. simpl in H. apply andb_true_iff in H as [Hr Ha].
  apply String.eqb_eq in Hr. apply args_eqb_eq in Ha. subst. reflexivity.
Qed.

Fixpoint qfind (Qs : list query) (q : query) (i : nat) : option nat :=
  match Qs with
  | [] => None
  | x :: r => if q_eqb x q then Some i else qfind r q (S i)
  end.

Definition qadd (Qs : list query) (q : query) : nat * list query :=
  match qfind Qs q 0 with
  | Some i => (i, Qs)
  | None => (length Qs, Qs ++ [q])
  end.

Lemma qfind_spec : forall Qs q i k, qfind Qs q i = Some k -> i <= k /\ nth_error Qs (k - i) = Some q.
Proof.
  induction Qs as [|x r IH]; intros q i k H; simpl in H; [discriminate |].
  destruct (q_eqb x q) eqn:E.
  - injection H as <-. apply q_eqb_eq in E. subst. rewrite Nat.sub_diag. auto.
  - destruct (IH q (S i) k H) as [H1 H2]. split; [lia |].
    replace (k - i) with (S (k - S i)) by lia. exact H2.
Qed.

(** The query's number, and the list now holding it; earlier numbers keep
    their queries. *)
Lemma qadd_spec : forall Qs q k Qs', qadd Qs q = (k, Qs') ->
  nth_error Qs' k = Some q /\ (forall j x, nth_error Qs j = Some x -> nth_error Qs' j = Some x).
Proof.
  unfold qadd. intros Qs q k Qs' H. destruct (qfind Qs q 0) as [i|] eqn:E.
  - injection H as <- <-. destruct (qfind_spec _ _ _ _ E) as [_ H]. rewrite Nat.sub_0_r in H. auto.
  - injection H as <- <-. split.
    + rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
    + intros j x Hj. rewrite nth_error_app1; [exact Hj |]. apply nth_error_Some. congruence.
Qed.

(** ** Witnesses: the columns of the fact a query found

    A rule that reads [room(name, cap, n)], with [name] the request's, asks
    whether a [room] fact with that name exists; its conditions may also
    speak of [cap] and [n]. For each query [k] the checker picks one fact
    that answers it (the first in the tick's facts) and calls its column
    [i] the atom [AF (S k) i]. A rule whose conditions hold of that fact
    fires (with that fact), so its firing condition may use those columns.
    Only columns of base types are given types (a missing fact's columns
    then have some value of the type). *)

Definition base_ty (t : ty) : bool :=
  match t with TUnit | TBool | TInt | TStr => true | _ => false end.

Definition ty_default (t : ty) : value :=
  match t with TBool => VBool false | TInt => VInt 0 | TStr => VStr "" | _ => VUnit end.

Lemma ty_default_ok : forall t, base_ty t = true -> check_value (ty_default t) t = true.
Proof. intros [] H; try discriminate; reflexivity. Qed.

Definition qmatch (V : valuation) (q : query) (f : fact) : bool :=
  String.eqb (fst f) (fst q) && args_ok V (snd q) (snd f).

(** The fact query [q] finds: the first that answers it. *)
Definition qwit (V : valuation) (d : db) (q : query) : option fact := find (qmatch V q) d.

Lemma existsb_find : forall {A} (f : A -> bool) l, existsb f l = true -> exists x, find f l = Some x.
Proof.
  intros A f l. induction l as [|a l IH]; simpl; intros H; [discriminate |].
  destruct (f a); [eauto | apply IH; exact H].
Qed.

Lemma qwit_some : forall V d q, q_holds V d q = true ->
  exists wv, qwit V d q = Some (fst q, wv) /\ In (fst q, wv) d /\ args_ok V (snd q) wv = true.
Proof.
  intros V d q H. assert (Hq : existsb (qmatch V q) d = true) by exact H.
  destruct (existsb_find _ _ Hq) as [[x wv] Hf].
  unfold qwit. rewrite Hf. apply find_some in Hf as [Hin Hm]. unfold qmatch in Hm.
  apply andb_true_iff in Hm as [Hx Ho]. simpl in Hx, Ho. apply String.eqb_eq in Hx. subst x.
  exists wv. auto.
Qed.

Lemma qwit_in : forall V d q f, qwit V d q = Some f -> In f d /\ fst f = fst q.
Proof.
  intros V d q f H. unfold qwit in H. apply find_some in H as [Hin Hm]. unfold qmatch in Hm.
  apply andb_true_iff in Hm as [Hx _]. apply String.eqb_eq in Hx. auto.
Qed.

(** The first position of a variable in a pattern. *)
Fixpoint pos_of (y : string) (ps : list pat) (j : nat) : option nat :=
  match ps with
  | [] => None
  | PVar x :: ps' => if String.eqb x y then Some j else pos_of y ps' (S j)
  | _ :: ps' => pos_of y ps' (S j)
  end.

Lemma pos_of_spec : forall y ps j i, pos_of y ps j = Some i -> j <= i /\ nth_error ps (i - j) = Some (PVar y).
Proof.
  intros y ps. induction ps as [|p ps IH]; intros j i H; simpl in H; [discriminate |].
  destruct p as [x| |c].
  - destruct (String.eqb x y) eqn:E.
    + injection H as <-. apply String.eqb_eq in E. subst. rewrite Nat.sub_diag. auto.
    + destruct (IH (S j) i H) as [H1 H2]. split; [lia |]. replace (i - j) with (S (i - S j)) by lia. exact H2.
  - destruct (IH (S j) i H) as [H1 H2]. split; [lia |]. replace (i - j) with (S (i - S j)) by lia. exact H2.
  - destruct (IH (S j) i H) as [H1 H2]. split; [lia |]. replace (i - j) with (S (i - S j)) by lia. exact H2.
Qed.

(** After a fact asked about as query [k], its variables are its columns
    (a variable already given a column keeps it). *)
Definition wext (ps : list pat) (k : nat) (w : tmap) : tmap :=
  fun y => match w y with
           | Some t => Some t
           | None => match pos_of y ps 0 with Some i => Some (TA (AF (S k) i)) | None => None end
           end.

(** What the request determines, then the witnesses' columns. *)
Definition mw (m w : tmap) : tmap := fun y => match m y with Some t => Some t | None => w y end.

Lemma tr_mono : forall e m1 m2 t, (forall y u, m1 y = Some u -> m2 y = Some u) ->
  tr m1 e = Some t -> tr m2 e = Some t.
Proof.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros m1 m2 t Hs H; simpl in *; try discriminate.
  - apply Hs. exact H.
  - exact H.
  - destruct (tr m1 a) as [ta|] eqn:E; try discriminate. rewrite (IHa m1 m2 ta Hs E). exact H.
  - destruct (tr m1 a) as [ta|] eqn:E1; try discriminate. destruct (tr m1 b) as [tb|] eqn:E2; try discriminate.
    rewrite (IHa m1 m2 ta Hs E1), (IHb m1 m2 tb Hs E2). exact H.
  - destruct (tr m1 c) as [tc|] eqn:E1; try discriminate. destruct (tr m1 a) as [ta|] eqn:E2; try discriminate.
    destruct (tr m1 b) as [tb|] eqn:E3; try discriminate.
    rewrite (IHc m1 m2 tc Hs E1), (IHa m1 m2 ta Hs E2), (IHb m1 m2 tb Hs E3). exact H.
  - destruct (tr m1 a) as [ta|] eqn:E1; try discriminate. rewrite (IHa m1 m2 ta Hs E1).
    eapply IHb; [| exact H]. intros y u Hy. cbv beta in Hy |- *. destruct (String.eqb y x); [exact Hy | apply Hs, Hy].
Qed.

(** ** One rule's firing condition *)

(** The first literal reading the request's relation, and the others. *)
Fixpoint src_split (src : rel) (ls : list literal) : option (list pat * list literal) :=
  match ls with
  | [] => None
  | LPos x ps :: ls' =>
      if String.eqb x src then Some (ps, ls')
      else match src_split src ls' with
           | Some (ps0, rest) => Some (ps0, LPos x ps :: rest)
           | None => None
           end
  | l :: ls' =>
      match src_split src ls' with
      | Some (ps0, rest) => Some (ps0, l :: rest)
      | None => None
      end
  end.

Lemma src_split_perm : forall src ls ps0 rest, src_split src ls = Some (ps0, rest) ->
  Permutation ls (LPos src ps0 :: rest).
Proof.
  intros src ls. induction ls as [|l ls IH]; intros ps0 rest H; simpl in H; [discriminate |].
  destruct l as [x ps | x ps | y e | e | y e].
  - destruct (String.eqb x src) eqn:E.
    + injection H as <- <-. apply String.eqb_eq in E. subst. reflexivity.
    + destruct (src_split src ls) as [[p r]|] eqn:Es; try discriminate. injection H as <- <-.
      eapply perm_trans; [apply perm_skip, IH; reflexivity | apply perm_swap].
  - destruct (src_split src ls) as [[p r]|] eqn:Es; try discriminate. injection H as <- <-.
    eapply perm_trans; [apply perm_skip, IH; reflexivity | apply perm_swap].
  - destruct (src_split src ls) as [[p r]|] eqn:Es; try discriminate. injection H as <- <-.
    eapply perm_trans; [apply perm_skip, IH; reflexivity | apply perm_swap].
  - destruct (src_split src ls) as [[p r]|] eqn:Es; try discriminate. injection H as <- <-.
    eapply perm_trans; [apply perm_skip, IH; reflexivity | apply perm_swap].
  - destruct (src_split src ls) as [[p r]|] eqn:Es; try discriminate. injection H as <- <-.
    eapply perm_trans; [apply perm_skip, IH; reflexivity | apply perm_swap].
Qed.

Definition is_pos (l : literal) : bool := match l with LPos _ _ => true | _ => false end.
Definition is_bind (l : literal) : bool := match l with LBind _ _ | LIn _ _ => true | _ => false end.

Fixpoint pvar_count (y : string) (ps : list pat) : nat :=
  match ps with
  | [] => 0
  | PVar x :: ps' => (if String.eqb x y then 1 else 0) + pvar_count y ps'
  | _ :: ps' => pvar_count y ps'
  end.

(** An argument of a fact asked about: what the request determines, a
    constant, or anything (for a variable used nowhere else). *)
Definition ex_arg (m : tmap) (ps : list pat) (p : pat) : option (option tm) :=
  match p with
  | PVar y =>
      match m y with
      | Some t => Some (Some t)
      | None => if Nat.eqb (pvar_count y ps) 1 then Some None else None
      end
  | PConst c => Some (Some (TC c))
  | PWild => Some None
  end.

(** A [not] literal's arguments must all be determined. *)
Definition neg_arg (m : tmap) (p : pat) : option (option tm) :=
  match p with
  | PVar y => match m y with Some t => Some (Some t) | None => None end
  | PConst c => Some (Some (TC c))
  | PWild => Some None
  end.

(** The patterns of the facts read. *)
Fixpoint pos_pats (ls : list literal) : list pat :=
  match ls with
  | [] => []
  | LPos _ ps :: ls' => ps ++ pos_pats ls'
  | _ :: ls' => pos_pats ls'
  end.

(** Positive literals first, so conditions see the witnesses' columns. *)
Definition pos_first (ls : list literal) : list literal :=
  filter is_pos ls ++ filter (fun l => negb (is_pos l)) ls.

Lemma pos_first_perm : forall ls, Permutation ls (pos_first ls).
Proof.
  unfold pos_first. induction ls as [|l ls IH]; simpl; [reflexivity |].
  destruct (is_pos l); simpl; [apply perm_skip, IH | apply Permutation_cons_app, IH].
Qed.

(** The conditions of the literals other than the request's, threading the
    numbered queries. A variable the request does not determine may appear
    once in all the facts read ([allps]), so each fact is found on its own;
    after its fact, it is that fact's witness column ([w]), which conditions
    may use. *)
Fixpoint fire_rest (m w : tmap) (allps : list pat) (ls : list literal) (Qs : list query)
  : option (list tm * list query) :=
  match ls with
  | [] => Some ([], Qs)
  | LPos x ps :: ls' =>
      match all_some (map (ex_arg m allps) ps) with
      | Some args =>
          let (k, Qs1) := qadd Qs (x, args) in
          match fire_rest m (wext ps k w) allps ls' Qs1 with
          | Some (cs, Qs2) => Some (TA (AE k) :: cs, Qs2)
          | None => None
          end
      | None => None
      end
  | LNeg x ps :: ls' =>
      match all_some (map (neg_arg m) ps) with
      | Some args =>
          let (k, Qs1) := qadd Qs (x, args) in
          match fire_rest m w allps ls' Qs1 with
          | Some (cs, Qs2) => Some (TUn ONot (TA (AE k)) :: cs, Qs2)
          | None => None
          end
      | None => None
      end
  | LGuard e :: ls' =>
      match tr (mw m w) e, fire_rest m w allps ls' Qs with
      | Some t, Some (cs, Qs2) => Some (t :: cs, Qs2)
      | _, _ => None
      end
  | LBind _ _ :: _ | LIn _ _ :: _ => None
  end.

(** How a target rule meets the request: by reading it (the first literal of
    the request's relation, matched against fact 0), or, if it does not read
    the request's relation, through its head's key variable alone, which
    must then equal the request's column [kr]. The variables it knows (with
    their columns), the conditions of the match, and the other literals. *)
Definition fire_src (src : rel) (kr : nat) (ek : expr) (ls : list literal)
  : option (list (string * nat) * list (tm * tm) * list literal) :=
  match src_split src ls with
  | Some (ps0, rest) => Some (first_vars ps0, match_conds 0 0 (first_vars ps0) ps0, rest)
  | None => match ek with EVar x => Some ([(x, kr)], [], ls) | _ => None end
  end.

(** When does rule [ra] (of a target relation, whose column [ko] must equal
    the request's column [kr]) fire for the request (fact 0)? *)
Definition fire (src : rel) (kr ko : nat) (ra : rule) (Qs : list query) : option (list tm * list query) :=
  match ragg ra, nth_error (head_args ra) ko with
  | None, Some ek =>
      match fire_src src kr ek (body ra) with
      | Some (fvs, eqs, rest) =>
          match fire_rest (fv_map 0 fvs) (fun _ => None) (pos_pats (pos_first rest)) (pos_first rest) Qs,
                tr (fv_map 0 fvs) ek with
          | Some (cs, Qs1), Some tk =>
              Some (map (fun ab => TBin OEq (fst ab) (snd ab)) eqs ++ cs ++ [TBin OEq tk (TA (AF 0 kr))], Qs1)
          | _, _ => None
          end
      | None => None
      end
  | _, _ => None
  end.

(** All target rules' conditions. *)
Fixpoint fires (src : rel) (kr : nat) (targets : list (rel * nat)) (rs : list rule) (Qs : list query)
  : list (rule * nat * list tm) * list query :=
  match rs with
  | [] => ([], Qs)
  | ra :: rs' =>
      match find (fun t => String.eqb (fst t) (head ra)) targets with
      | Some (_, ko) =>
          match fire src kr ko ra Qs with
          | Some (cs, Qs1) =>
              let (fs, Qs2) := fires src kr targets rs' Qs1 in ((ra, ko, cs) :: fs, Qs2)
          | None => fires src kr targets rs' Qs
          end
      | None => fires src kr targets rs' Qs
      end
  end.

(** ** The checker *)

(** The type of the witness column [AF (S k) i], from the columns of query
    [k]'s relation ([qcs]). *)
Definition wit_ty (qcs : list (option (list ty))) (k i : nat) : option ty :=
  match nth_error qcs k with
  | Some (Some ts) => match nth_error ts i with Some t => if base_ty t then Some t else None | None => None end
  | _ => None
  end.

Definition ans_aenv (ts : list ty) (qcs : list (option (list ty))) (n : nat) : aenv :=
  fun a =>
    match a with
    | AF 0 i => nth_error ts i
    | AF (S k) i => wit_ty qcs k i
    | AE k => if Nat.ltb k n then Some TBool else None
    | _ => None
    end.

Definition gconds (G : aenv) (cs : list tm) : gf :=
  if forallb (fun c => match tdef G c with Some TBool => true | _ => false end) cs
  then fold_right (fun c acc => GA (GL c) acc) GT cs
  else GF.

Definition answer_goal (G : aenv) (fs : list (rule * nat * list tm)) : gf :=
  fold_right (fun f acc => GO (gconds G (snd f)) acc) GF fs.

(** [answers src(kr) by o(ko), ...]: for every [src] fact of a tick, a fact
    of one of the targets agrees with it on those columns. *)
Definition answer_ok (D : list reldecl) (I : props) (src : rel) (kr : nat) (targets : list (rel * nat))
    (defs : list rule) : bool :=
  match cols D src with
  | Some ts =>
      Nat.ltb kr (length ts) &&
      (let (fs, Qs) := fires src kr targets defs [] in
       let G := ans_aenv ts (map (fun q : query => cols D (fst q)) Qs) (length Qs) in
       match refute refute_fuel G []
               ((map (fun pr => pf_hyp (col_map (AF 0) (pvars pr)) (pbody pr)) (props_of I src)
                 ++ inst_query_hyps [(src, map (fun _ => PWild) ts)] Qs ++ cover_hyps Qs)
                ++ [neg_goal (answer_goal G fs)]) with
       | None => true
       | Some _ => false
       end)
  | None => false
  end.

(** For messages only (no proof depends on it): a case the checker could
    not rule out, with the queries its [AE] atoms stand for. *)
Definition answer_case (D : list reldecl) (I : props) (src : rel) (kr : nat) (targets : list (rel * nat))
    (defs : list rule) : option (list lit * list query) :=
  match cols D src with
  | Some ts =>
      let (fs, Qs) := fires src kr targets defs [] in
      let G := ans_aenv ts (map (fun q : query => cols D (fst q)) Qs) (length Qs) in
      match refute refute_fuel G []
              ((map (fun pr => pf_hyp (col_map (AF 0) (pvars pr)) (pbody pr)) (props_of I src)
                ++ inst_query_hyps [(src, map (fun _ => PWild) ts)] Qs ++ cover_hyps Qs)
               ++ [neg_goal (answer_goal G fs)]) with
      | None => None
      | Some lits => Some (lits, Qs)
      end
  | None => None
  end.

(** ** Why a firing condition that holds means the rule fires *)

Lemma check_pats_length : forall ps ts G G', check_pats G ps ts = Some G' -> length ps = length ts.
Proof.
  induction ps as [|p ps IH]; intros [|t ts] G G' H; simpl in H; try discriminate; auto.
  destruct p as [x| |c].
  - destruct (lookup G x); [destruct (ty_eqb t0 t) |]; try discriminate; simpl; f_equal; eauto.
  - simpl. f_equal. eauto.
  - destruct (check_value c t); try discriminate. simpl. f_equal. eauto.
Qed.

Lemma lookup_app_notin : forall (l1 l2 : env) y, (forall v, ~ In (y, v) l1) -> lookup (l1 ++ l2) y = lookup l2 y.
Proof.
  induction l1 as [|[x v] l1 IH]; intros l2 y H; simpl; [reflexivity |].
  destruct (String.eqb y x) eqn:E.
  - apply String.eqb_eq in E. subst. exfalso. apply (H v). left. reflexivity.
  - apply IH. intros w Hw. apply (H w). right. exact Hw.
Qed.

Lemma lookup_app_some : forall (l1 l2 : env) y v, lookup l1 y = Some v -> lookup (l1 ++ l2) y = Some v.
Proof.
  induction l1 as [|[x w] l1 IH]; intros l2 y v H; simpl in *; [discriminate |].
  destruct (String.eqb y x); auto.
Qed.

(** The variables the fact asked about binds (those the request does not). *)
Fixpoint fresh_env (m : tmap) (ps : list pat) (wv : list value) : env :=
  match ps, wv with
  | PVar y :: ps', w :: wv' => (match m y with None => [(y, w)] | Some _ => [] end) ++ fresh_env m ps' wv'
  | _ :: ps', _ :: wv' => fresh_env m ps' wv'
  | _, _ => []
  end.

Lemma fresh_env_mapped : forall m ps wv y t, m y = Some t -> forall v, ~ In (y, v) (fresh_env m ps wv).
Proof.
  intros m ps. induction ps as [|p ps IH]; intros wv y t Hm v Hin.
  - destruct wv; simpl in Hin; contradiction.
  - destruct wv as [|w wv]; [destruct p; simpl in Hin; contradiction |].
    destruct p as [x| |c]; cbn [fresh_env] in Hin.
    + apply in_app_or in Hin as [Hin | Hin]; [| eapply IH; eauto].
      destruct (m x) eqn:Ex; [contradiction |]. destruct Hin as [E | []]. injection E as -> _. congruence.
    + eapply IH; eauto.
    + eapply IH; eauto.
Qed.

Lemma fresh_env_unique : forall m ps wv y p,
  pvar_count y ps = 1 -> m y = None -> nth_error ps p = Some (PVar y) -> length ps = length wv ->
  lookup (fresh_env m ps wv) y = Some (nth p wv VUnit).
Proof.
  intros m ps. induction ps as [|q ps IH]; intros wv y p Hc Hm Hp Hl; [destruct p; discriminate |].
  destruct wv as [|w wv]; [discriminate |]. simpl in Hl. injection Hl as Hl.
  assert (Hnot : forall ps' p', pvar_count y ps' = 0 -> nth_error ps' p' <> Some (PVar y)).
  { induction ps' as [|q' ps' IH']; intros p' H0 Hq; [destruct p'; discriminate |].
    destruct p' as [|p']; simpl in Hq.
    - injection Hq as ->. simpl in H0. rewrite String.eqb_refl in H0. discriminate.
    - destruct q' as [x'| |c']; simpl in H0; [destruct (String.eqb x' y); [discriminate |] |  |];
        eapply IH'; eauto. }
  destruct q as [x| |c]; simpl in Hc |- *.
  - destruct (String.eqb x y) eqn:E.
    + apply String.eqb_eq in E. subst x. rewrite Hm. simpl. rewrite String.eqb_refl.
      destruct p as [|p]; [reflexivity |]. exfalso. simpl in Hp. eapply (Hnot ps p); [lia | exact Hp].
    + destruct p as [|p]; simpl in Hp; [injection Hp as ->; rewrite String.eqb_refl in E; discriminate |].
      destruct (m x) eqn:Ex.
      * simpl. apply IH; auto.
      * simpl. rewrite String.eqb_sym, E. apply IH; auto.
  - destruct p as [|p]; simpl in Hp; [discriminate |]. apply IH; auto.
  - destruct p as [|p]; simpl in Hp; [discriminate |]. apply IH; auto.
Qed.

(** Typing facts about rule bodies. *)
Lemma guard_typed : forall ls D G0 G e, check_body D G0 ls = Some G -> In (LGuard e) ls ->
  exists G', typeof G' e = Some TBool /\ (forall x t, lookup G' x = Some t -> lookup G x = Some t).
Proof.
  induction ls as [|l ls IH]; intros D G0 G e Hc Hin; [contradiction |]. simpl in Hc.
  destruct Hin as [-> | Hin].
  - destruct (typeof G0 e) as [[]|] eqn:Ht; try discriminate.
    exists G0. split; [exact Ht |]. intros x t H. eapply check_body_keeps; eauto.
  - destruct l as [r ps | r ps | y e' | e' | y e'].
    + destruct (cols D r); try discriminate. destruct (check_pats G0 ps l); try discriminate. eauto.
    + destruct (cols D r); try discriminate. destruct (check_neg_pats G0 ps l); try discriminate. eauto.
    + destruct (lookup G0 y); try discriminate. destruct (typeof G0 e'); try discriminate. eauto.
    + destruct (typeof G0 e') as [[]|]; try discriminate. eauto.
    + destruct (lookup G0 y); try discriminate.
      destruct (typeof G0 e') as [[| | | | ? ? | ? ? | ?]|]; try discriminate. eauto.
Qed.

Lemma check_body_pos : forall ls D G0 G, check_body D G0 ls = Some G -> forallb (fun l => negb (is_bind l)) ls = true ->
  check_body D G0 (filter is_pos ls) = Some G.
Proof.
  induction ls as [|l ls IH]; intros D G0 G Hc Hb; simpl in *; [exact Hc |].
  apply andb_true_iff in Hb as [Hb Hbs].
  destruct l as [r ps | r ps | y e | e | y e]; simpl in *; try discriminate.
  - destruct (cols D r); try discriminate. destruct (check_pats G0 ps l); try discriminate. eauto.
  - destruct (cols D r); try discriminate. destruct (check_neg_pats G0 ps l); try discriminate. eauto.
  - destruct (typeof G0 e) as [[]|]; try discriminate. eauto.
  all: match goal with |- ?g => idtac "OPEN" g end.
Qed.

Lemma holds_filter : forall P s ls, Forall (holds P s) ls -> Forall (holds P s) (filter is_pos ls).
Proof.
  intros P s ls H. apply Forall_forall. intros l Hl. apply filter_In in Hl as [Hl _].
  rewrite Forall_forall in H. auto.
Qed.

(** What [fire_rest] means, literal by literal ([W]: every witness column it named). *)
Inductive rest_cond (m W : tmap) (allps : list pat) (Qs : list query) : literal -> tm -> Prop :=
| rc_pos : forall x ps args k,
    all_some (map (ex_arg m allps) ps) = Some args -> nth_error Qs k = Some (x, args) ->
    rest_cond m W allps Qs (LPos x ps) (TA (AE k))
| rc_neg : forall x ps args k,
    all_some (map (neg_arg m) ps) = Some args -> nth_error Qs k = Some (x, args) ->
    rest_cond m W allps Qs (LNeg x ps) (TUn ONot (TA (AE k)))
| rc_guard : forall e t, tr (mw m W) e = Some t -> rest_cond m W allps Qs (LGuard e) t.

Lemma rest_cond_mono : forall m W allps Qs Qs' l c,
  (forall j x, nth_error Qs j = Some x -> nth_error Qs' j = Some x) ->
  rest_cond m W allps Qs l c -> rest_cond m W allps Qs' l c.
Proof. intros m W allps Qs Qs' l c Hm H. inversion H; subst; econstructor; eauto. Qed.

Lemma fire_rest_spec : forall m allps ls w Qs cs Qs', fire_rest m w allps ls Qs = Some (cs, Qs') ->
  exists W, (forall y t, w y = Some t -> W y = Some t) /\
    (forall y t, W y = Some t -> w y = Some t \/
       exists x ps args k i, In (LPos x ps) ls /\ all_some (map (ex_arg m allps) ps) = Some args /\
         nth_error Qs' k = Some (x, args) /\ pos_of y ps 0 = Some i /\ t = TA (AF (S k) i)) /\
    Forall2 (rest_cond m W allps Qs') ls cs /\ (forall j x, nth_error Qs j = Some x -> nth_error Qs' j = Some x) /\
    forallb (fun l => negb (is_bind l)) ls = true.
Proof.
  intros m allps ls. induction ls as [|l ls IH]; intros w Qs cs Qs' H; simpl in H.
  - injection H as <- <-. exists w. split; [auto | split; [auto | split; [constructor | split; auto]]].
  - destruct l as [x ps | x ps | y e | e | y e].
    + destruct (all_some (map (ex_arg m allps) ps)) as [args|] eqn:Ea; try discriminate.
      destruct (qadd Qs (x, args)) as [k Qs1] eqn:Eq.
      destruct (fire_rest m (wext ps k w) allps ls Qs1) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as <- <-.
      destruct (qadd_spec _ _ _ _ Eq) as [Hk Hmono].
      destruct (IH _ _ _ _ Er) as [W [Hsub [Hext [Hf [Hm2 Hb]]]]].
      exists W. split; [| split; [| split; [| split]]].
      * intros y t Hy. apply Hsub. unfold wext. rewrite Hy. reflexivity.
      * intros y t HW. destruct (Hext y t HW) as [Hw | [x' [ps' [args' [k' [i [Hin Hrest]]]]]]].
        -- unfold wext in Hw. destruct (w y) as [t0|] eqn:Hwy; [left; exact Hw |].
           destruct (pos_of y ps 0) as [i|] eqn:Hp; [| discriminate]. injection Hw as <-.
           right. exists x, ps, args, k, i. split; [left; reflexivity |]. split; [exact Ea |].
           split; [apply Hm2, Hk | split; [exact Hp | reflexivity]].
        -- right. exists x', ps', args', k', i. split; [right; exact Hin | exact Hrest].
      * constructor; [econstructor; [exact Ea | apply Hm2, Hk] | exact Hf].
      * intros j z Hj. apply Hm2, Hmono, Hj.
      * exact Hb.
    + destruct (all_some (map (neg_arg m) ps)) as [args|] eqn:Ea; try discriminate.
      destruct (qadd Qs (x, args)) as [k Qs1] eqn:Eq.
      destruct (fire_rest m w allps ls Qs1) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as <- <-.
      destruct (qadd_spec _ _ _ _ Eq) as [Hk Hmono].
      destruct (IH _ _ _ _ Er) as [W [Hsub [Hext [Hf [Hm2 Hb]]]]].
      exists W. split; [exact Hsub | split; [| split; [| split]]].
      * intros y t HW. destruct (Hext y t HW) as [Hw | [x' [ps' [args' [k' [i [Hin Hrest]]]]]]]; [left; exact Hw |].
        right. exists x', ps', args', k', i. split; [right; exact Hin | exact Hrest].
      * constructor; [econstructor; [exact Ea | apply Hm2, Hk] | exact Hf].
      * intros j z Hj. apply Hm2, Hmono, Hj.
      * exact Hb.
    + discriminate.
    + destruct (tr (mw m w) e) as [t|] eqn:Et; try discriminate.
      destruct (fire_rest m w allps ls Qs) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as <- <-.
      destruct (IH _ _ _ _ Er) as [W [Hsub [Hext [Hf [Hm2 Hb]]]]].
      exists W. split; [exact Hsub | split; [| split; [| split; [exact Hm2 | exact Hb]]]].
      * intros y t' HW. destruct (Hext y t' HW) as [Hw | [x' [ps' [args' [k' [i [Hin Hrest]]]]]]]; [left; exact Hw |].
        right. exists x', ps', args', k', i. split; [right; exact Hin | exact Hrest].
      * constructor; [| exact Hf]. constructor. eapply tr_mono; [| exact Et].
        intros y u Hy. unfold mw in *. destruct (m y); [exact Hy | apply Hsub, Hy].
    + discriminate.
Qed.

Lemma pos_typed : forall ls D G0 G r ps, check_body D G0 ls = Some G -> In (LPos r ps) ls ->
  exists ts G1 G2, cols D r = Some ts /\ check_pats G1 ps ts = Some G2.
Proof.
  induction ls as [|l ls IH]; intros D G0 G r ps Hc Hin; [contradiction |]. simpl in Hc.
  destruct Hin as [-> | Hin].
  - simpl in Hc. destruct (cols D r) as [ts|]; try discriminate.
    destruct (check_pats G0 ps ts) as [G1|] eqn:Hp; try discriminate. eauto.
  - destruct l as [r' ps' | r' ps' | y e | e | y e].
    + destruct (cols D r'); try discriminate. destruct (check_pats G0 ps' l); try discriminate. eauto.
    + destruct (cols D r'); try discriminate. destruct (check_neg_pats G0 ps' l); try discriminate. eauto.
    + destruct (lookup G0 y); try discriminate. destruct (typeof G0 e); try discriminate. eauto.
    + destruct (typeof G0 e) as [[]|]; try discriminate. eauto.
    + destruct (lookup G0 y); try discriminate.
      destruct (typeof G0 e) as [[| | | | ? ? | ? ? | ?]|]; try discriminate. eauto.
Qed.

Lemma oeq_true : forall V a b, tsem V (TBin OEq a b) = Some (VBool true) -> tsem V a = tsem V b.
Proof.
  intros V a b H. apply tsem_bin in H as [va [vb [Ha [Hb Hv]]]]. simpl in Hv. injection Hv as Hv.
  apply value_eqb_eq in Hv. subst. congruence.
Qed.

Lemma all_some_nth : forall {A B} (f : A -> option B) l r p a,
  all_some (map f l) = Some r -> nth_error l p = Some a -> exists b, f a = Some b /\ nth_error r p = Some b.
Proof.
  intros A B f l. induction l as [|x l IH]; intros r p a H Hp; [destruct p; discriminate |].
  simpl in H. destruct (f x) as [b|] eqn:Ex; try discriminate.
  destruct (all_some (map f l)) as [r'|] eqn:E; try discriminate. injection H as <-.
  destruct p as [|p]; simpl in Hp.
  - injection Hp as <-. exists b. auto.
  - simpl. eapply IH; eauto.
Qed.

Lemma all_some_length : forall {A B} (f : A -> option B) l r, all_some (map f l) = Some r -> length r = length l.
Proof.
  intros A B f l. induction l as [|x l IH]; intros r H; simpl in H; [injection H as <-; reflexivity |].
  destruct (f x); try discriminate. destruct (all_some (map f l)) eqn:E; try discriminate.
  injection H as <-. simpl. f_equal. eauto.
Qed.

Lemma args_ok_nth : forall V args vs p a, args_ok V args vs = true -> nth_error args p = Some a ->
  arg_ok V a (nth p vs VUnit) = true.
Proof.
  intros V args. induction args as [|x args IH]; intros [|v vs] p a H Hp; simpl in H; try discriminate;
    [destruct p; discriminate |].
  apply andb_true_iff in H as [Hx H]. destruct p as [|p]; simpl in Hp.
  - injection Hp as <-. exact Hx.
  - simpl. eapply IH; eauto.
Qed.

Lemma args_ok_length : forall V args vs, args_ok V args vs = true -> length args = length vs.
Proof.
  intros V args. induction args as [|x args IH]; intros [|v vs] H; simpl in H; try discriminate; auto.
  apply andb_true_iff in H as [_ H]. simpl. f_equal. eauto.
Qed.

Lemma Forall2_nth : forall {A B} (P : A -> B -> Prop) (l : list A) (vs : list B) (d : B),
  length l = length vs -> (forall p a, nth_error l p = Some a -> P a (nth p vs d)) -> Forall2 P l vs.
Proof.
  intros A B P l. induction l as [|a l IH]; intros [|v vs] d Hl H; simpl in Hl; try discriminate; [constructor |].
  constructor.
  - exact (H 0 a eq_refl).
  - apply (IH vs d); [lia |]. intros p x Hp. exact (H (S p) x Hp).
Qed.

Lemma Forall2_in_l : forall {A B} (R : A -> B -> Prop) (P : B -> Prop) l cs a,
  Forall2 R l cs -> Forall P cs -> In a l -> exists c, R a c /\ P c.
Proof.
  intros A B R P l cs a H. induction H as [|x c l cs Hr _ IH]; intros Hp Hin; [contradiction |].
  apply Forall_cons_iff in Hp as [Hc Hcs].
  destruct Hin as [<- | Hin]; eauto.
Qed.

Lemma eval_exprs_nth : forall s es vs p e, eval_exprs s es = Some vs -> nth_error es p = Some e ->
  exists v, eval s e = Some v /\ nth_error vs p = Some v.
Proof.
  intros s es. induction es as [|e0 es IH]; intros vs p e H Hp; [destruct p; discriminate |].
  simpl in H. destruct (eval s e0) as [v|] eqn:E; try discriminate.
  destruct (eval_exprs s es) as [vs'|] eqn:E'; try discriminate. injection H as <-.
  destruct p as [|p]; simpl in Hp.
  - injection Hp as <-. exists v. auto.
  - simpl. eauto.
Qed.

Lemma rest_cond_guard : forall m W allps Qs e c, rest_cond m W allps Qs (LGuard e) c -> tr (mw m W) e = Some c.
Proof. intros m W allps Qs e c H. inversion H; subst; assumption. Qed.

Lemma rest_cond_pos : forall m W allps Qs x ps c, rest_cond m W allps Qs (LPos x ps) c ->
  exists args k, all_some (map (ex_arg m allps) ps) = Some args /\ nth_error Qs k = Some (x, args) /\
                 c = TA (AE k).
Proof. intros m W allps Qs x ps c H. inversion H; subst. eauto. Qed.

Lemma rest_cond_neg : forall m W allps Qs x ps c, rest_cond m W allps Qs (LNeg x ps) c ->
  exists args k, all_some (map (neg_arg m) ps) = Some args /\ nth_error Qs k = Some (x, args) /\
                 c = TUn ONot (TA (AE k)).
Proof. intros m W allps Qs x ps c H. inversion H; subst. eauto. Qed.

(** A fact matching a [not] literal would answer its query. *)
Lemma neg_args_ok : forall m V0 s ps args vs,
  all_some (map (neg_arg m) ps) = Some args ->
  (forall y t, m y = Some t -> lookup s y = tsem V0 t) ->
  Forall2 (pmatch s) ps vs -> args_ok V0 args vs = true.
Proof.
  intros m V0 s ps. induction ps as [|p ps IH]; intros args vs Ha Hm Hpm; simpl in Ha.
  - injection Ha as <-. inversion Hpm. reflexivity.
  - inversion Hpm as [|p' v ps' vs' Hp Hps]; subst.
    destruct (neg_arg m p) as [a|] eqn:Ea; try discriminate.
    destruct (all_some (map (neg_arg m) ps)) as [r|] eqn:Er; try discriminate. injection Ha as <-.
    simpl. rewrite (IH r vs' eq_refl Hm Hps), andb_true_r.
    destruct p as [y| |c]; simpl in Ea, Hp.
    + destruct (m y) as [t|] eqn:Hy; try discriminate. injection Ea as <-. simpl.
      rewrite <- (Hm y t Hy), Hp. apply value_eqb_refl.
    + injection Ea as <-. reflexivity.
    + injection Ea as <-. simpl. subst. apply value_eqb_refl.
Qed.

Lemma pvar_count_in : forall y ps, In (PVar y) ps -> 1 <= pvar_count y ps.
Proof.
  intros y ps. induction ps as [|p ps IH]; intros H; [contradiction |].
  destruct H as [-> | H]; simpl.
  - rewrite String.eqb_refl. lia.
  - specialize (IH H). destruct p as [x| |c]; simpl; try destruct (String.eqb x y); lia.
Qed.

Lemma pvar_count_app : forall y a b, pvar_count y (a ++ b) = pvar_count y a + pvar_count y b.
Proof.
  intros y a b. induction a as [|p a IH]; simpl; [reflexivity |].
  destruct p as [x| |c]; simpl; rewrite IH; lia.
Qed.

Lemma pos_pats_in : forall ls x ps y, In (LPos x ps) ls -> In (PVar y) ps -> 1 <= pvar_count y (pos_pats ls).
Proof.
  induction ls as [|l ls IH]; intros x ps y Hl Hy; [contradiction |].
  destruct Hl as [-> | Hl].
  - simpl. rewrite pvar_count_app. pose proof (pvar_count_in y ps Hy). lia.
  - specialize (IH x ps y Hl Hy). destruct l as [x' ps' | | | |]; simpl; try rewrite pvar_count_app; lia.
Qed.

Lemma fresh_env_binds : forall m ps wv y v, In (y, v) (fresh_env m ps wv) -> m y = None /\ In (PVar y) ps.
Proof.
  intros m ps. induction ps as [|p ps IH]; intros [|w wv] y v Hin; [contradiction | contradiction | |].
  { destruct p; contradiction. }
  destruct p as [x| |c]; simpl in Hin.
  - apply in_app_or in Hin as [Hin | Hin].
    + destruct (m x) eqn:Ex; [contradiction |]. destruct Hin as [E | []]. injection E as <- _.
      split; [exact Ex | left; reflexivity].
    + destruct (IH _ _ _ Hin) as [H1 H2]. split; [exact H1 | right; exact H2].
  - destruct (IH _ _ _ Hin) as [H1 H2]. split; [exact H1 | right; exact H2].
  - destruct (IH _ _ _ Hin) as [H1 H2]. split; [exact H1 | right; exact H2].
Qed.

Lemma ex_arg_unique : forall m allps ps args y, all_some (map (ex_arg m allps) ps) = Some args ->
  In (PVar y) ps -> m y = None -> pvar_count y allps = 1.
Proof.
  intros m allps ps args y Ha Hy Hm. apply In_nth_error in Hy as [p Hp].
  destruct (all_some_nth _ _ _ _ _ Ha Hp) as [b [Hb _]]. simpl in Hb. rewrite Hm in Hb.
  destruct (Nat.eqb (pvar_count y allps) 1) eqn:E; try discriminate. apply Nat.eqb_eq. exact E.
Qed.

Lemma Forall2_impl_in : forall {A B} (R1 R2 : A -> B -> Prop) l1 l2,
  (forall a b, In a l1 -> R1 a b -> R2 a b) -> Forall2 R1 l1 l2 -> Forall2 R2 l1 l2.
Proof.
  intros A B R1 R2 l1 l2 H HF. revert H. induction HF as [|a b l1 l2 Hab _ IH]; intros H; constructor.
  - apply H; [left; reflexivity | exact Hab].
  - apply IH. intros a' b' Ha' Hr. apply H; [right; exact Ha' | exact Hr].
Qed.

(** The fact an existence query found matches its literal, binding the
    literal's own variables. *)
Lemma ex_args_match : forall m V0 s0 allps ps args wv,
  all_some (map (ex_arg m allps) ps) = Some args -> args_ok V0 args wv = true ->
  (forall y, pvar_count y ps <= pvar_count y allps) ->
  (forall y t, m y = Some t -> lookup s0 y = tsem V0 t) ->
  Forall2 (pmatch (fresh_env m ps wv ++ s0)) ps wv.
Proof.
  intros m V0 s0 allps ps args wv Ha Ho Hle Hs.
  assert (Hl : length ps = length wv).
  { rewrite <- (all_some_length _ _ _ Ha). exact (args_ok_length _ _ _ Ho). }
  apply (Forall2_nth _ _ _ VUnit Hl). intros p a Hp.
  destruct (all_some_nth _ _ _ _ _ Ha Hp) as [b [Hb Hbp]].
  pose proof (args_ok_nth _ _ _ _ _ Ho Hbp) as Hok.
  destruct a as [y| |c]; simpl in Hb |- *.
  - destruct (m y) as [t|] eqn:Hy.
    + injection Hb as <-. simpl in Hok. destruct (tsem V0 t) as [w|] eqn:Ht; try discriminate.
      apply value_eqb_eq in Hok. subst w.
      rewrite lookup_app_notin by exact (fresh_env_mapped m ps wv y t Hy).
      rewrite (Hs y t Hy). exact Ht.
    + destruct (Nat.eqb (pvar_count y allps) 1) eqn:Hc; try discriminate.
      apply Nat.eqb_eq in Hc. apply lookup_app_some. apply fresh_env_unique; [| exact Hy | exact Hp | exact Hl].
      pose proof (Hle y). pose proof (pvar_count_in y ps (nth_error_In _ _ Hp)). lia.
  - exact I.
  - injection Hb as <-. simpl in Hok. apply value_eqb_eq in Hok. exact Hok.
Qed.

(** Facts found for each existence query together bind the literals'
    variables, since each such variable belongs to one literal only. [Wf]
    names the fact found for each literal. *)
Lemma witness_env : forall m V0 d s0 allps ls (Wf : rel -> list pat -> list value),
  (forall y t, m y = Some t -> lookup s0 y = tsem V0 t) ->
  (forall y, pvar_count y (pos_pats ls) <= pvar_count y allps) ->
  (forall x ps, In (LPos x ps) ls -> exists args, all_some (map (ex_arg m allps) ps) = Some args /\
       In (x, Wf x ps) d /\ args_ok V0 args (Wf x ps) = true) ->
  exists wenv : env,
    (forall y v, In (y, v) wenv -> m y = None /\ 1 <= pvar_count y (pos_pats ls)) /\
    forall x ps, In (LPos x ps) ls -> In (x, Wf x ps) d /\ Forall2 (pmatch (wenv ++ s0)) ps (Wf x ps).
Proof.
  intros m V0 d s0 allps ls Wf Hs. induction ls as [|l ls IH]; intros Hle Hq.
  - exists []. split; [intros y v [] | intros x ps []].
  - assert (Hq' : forall x ps, In (LPos x ps) ls -> exists args, all_some (map (ex_arg m allps) ps) = Some args /\
                    In (x, Wf x ps) d /\ args_ok V0 args (Wf x ps) = true)
      by (intros x ps Hin; apply Hq; right; exact Hin).
    destruct l as [x ps | x ps | y e | e | y e]; simpl in Hle |- *.
    2-5: destruct (IH Hle Hq') as [wenv [Hw1 Hw2]]; exists wenv; split; [exact Hw1 |];
         intros x' ps' [E | Hin]; [discriminate | exact (Hw2 x' ps' Hin)].
    assert (Hle' : forall y, pvar_count y (pos_pats ls) <= pvar_count y allps).
    { intros y. specialize (Hle y). rewrite pvar_count_app in Hle. lia. }
    destruct (IH Hle' Hq') as [wenv [Hw1 Hw2]].
    destruct (Hq x ps (or_introl eq_refl)) as [args [Ha [Hwv Ho]]].
    exists (fresh_env m ps (Wf x ps) ++ wenv). split.
    + intros y v H. rewrite pvar_count_app. apply in_app_or in H as [H | H].
      * destruct (fresh_env_binds _ _ _ _ _ H) as [H1 H2]. split; [exact H1 |].
        pose proof (pvar_count_in y ps H2). lia.
      * destruct (Hw1 y v H) as [H1 H2]. split; [exact H1 | lia].
    + (* a variable this fact binds is its own, read by no other fact *)
      assert (Hown : forall y v, In (y, v) (fresh_env m ps (Wf x ps)) -> pvar_count y (pos_pats ls) = 0).
      { intros y v Hv. destruct (fresh_env_binds _ _ _ _ _ Hv) as [H1 H2].
        pose proof (ex_arg_unique _ _ _ _ _ Ha H2 H1) as H3. specialize (Hle y). rewrite pvar_count_app in Hle.
        pose proof (pvar_count_in y ps H2). lia. }
      intros x' ps' [Ex | Hin].
      * injection Ex as <- <-. split; [exact Hwv |]. rewrite <- app_assoc.
        eapply ex_args_match; [exact Ha | exact Ho | |].
        -- intros y. specialize (Hle y). rewrite pvar_count_app in Hle. lia.
        -- intros y t Hy. rewrite lookup_app_notin; [exact (Hs y t Hy) |].
           intros v Hv. destruct (Hw1 y v Hv) as [H1 _]. congruence.
      * destruct (Hw2 x' ps' Hin) as [Hwv' Hm]. split; [exact Hwv' |].
        rewrite <- app_assoc.
        apply (Forall2_impl_in (pmatch (wenv ++ s0))); [| exact Hm].
        intros p v Hp Hpv. destruct p as [y| |c]; [| exact I | exact Hpv].
        simpl in Hpv |- *. rewrite lookup_app_notin; [exact Hpv |].
        intros v' Hv'. pose proof (Hown y v' Hv') as H0.
        pose proof (pos_pats_in ls x' ps' y Hin Hp). lia.
Qed.

Lemma Forall2_nth_l : forall {A B} (R : A -> B -> Prop) l1 l2 i a,
  Forall2 R l1 l2 -> nth_error l1 i = Some a -> exists b, nth_error l2 i = Some b /\ R a b.
Proof.
  intros A B R l1 l2 i a H. revert i. induction H as [|x y l1 l2 Hxy _ IH]; intros i Hi; [destruct i; discriminate |].
  destruct i as [|i]; simpl in Hi |- *; [injection Hi as <-; eauto | apply IH; exact Hi].
Qed.

(** The core of firing: the rule's other literals [rest] (beside [pre],
    which hold whenever the variables [fvs] have the request's values) are
    met, so the rule fires, and its head's key column is the request's. *)
Lemma fire_core : forall D ra ko ek kr fvs pre rest Qa cs' Qb' tk Qs d qv V0,
  ragg ra = None -> nth_error (head_args ra) ko = Some ek ->
  check_rule D ra = true -> Permutation (body ra) (pre ++ rest) -> forallb is_pos pre = true ->
  fire_rest (fv_map 0 fvs) (fun _ => None) (pos_pats rest) rest Qa = Some (cs', Qb') -> tr (fv_map 0 fvs) ek = Some tk ->
  (forall j x, nth_error Qb' j = Some x -> nth_error Qs j = Some x) ->
  (forall f, consequence (in_db d) ra f -> In f d) -> typed D (in_db d) ->
  kr < length qv -> (forall i, V0 (AF 0 i) = nth i qv VUnit) ->
  (forall k q wv i, nth_error Qs k = Some q -> qwit V0 d q = Some (fst q, wv) -> V0 (AF (S k) i) = nth i wv VUnit) ->
  (forall wenv : env, (forall y i, lookup fvs y = Some i -> forall v, ~ In (y, v) wenv) ->
     Forall (holds (in_db d) (wenv ++ fire_env fvs qv)) pre) ->
  Forall (fun c => tsem (with_ex V0 d Qs) c = Some (VBool true)) cs' ->
  tsem (with_ex V0 d Qs) (TBin OEq tk (TA (AF 0 kr))) = Some (VBool true) ->
  exists hv, In (head ra, hv) d /\ nth_error hv ko = nth_error qv kr.
Proof.
  intros D ra ko ek kr fvs pre rest Qa cs' Qb' tk Qs d qv V0 Hagg Hek Hc Hperm Hpre Hrest Htk HQ
    Hcl Hty Hkr HV0 HVW Hpreh Hrest_true Hkey.
  set (V := with_ex V0 d Qs) in *. set (m := fv_map 0 fvs) in *.
  assert (HVf : forall i, V (AF 0 i) = nth i qv VUnit) by (intros i; apply HV0).
  assert (HVe : forall k q, nth_error Qs k = Some q -> V (AE k) = VBool (q_holds V0 d q)).
  { intros k q Hk. unfold V, with_ex. rewrite Hk. reflexivity. }
  destruct (fire_rest_spec _ _ _ _ _ _ _ Hrest) as [W [_ [Hext [Hconds [_ Hnbr]]]]].
  (* typing of the rule *)
  unfold check_rule in Hc. destruct (find_decl D (head ra)) as [dcl|] eqn:Hd; try discriminate.
  destruct (check_body D [] (body ra)) as [G|] eqn:Hb; try discriminate.
  apply andb_true_iff in Hc as [_ Hhead]. unfold check_head in Hhead. rewrite Hagg in Hhead.
  assert (Hs0 : forall y t, m y = Some t -> lookup (fire_env fvs qv) y = tsem V0 t).
  { intros y t Hy. unfold m, fv_map in Hy. rewrite lookup_fire_env.
    destruct (lookup fvs y) as [i|]; try discriminate. injection Hy as <-. simpl. rewrite HV0. reflexivity. }
  (* the fact each positive literal asks about: its query's witness *)
  set (Wf := fun (x : rel) (ps : list pat) =>
               match all_some (map (ex_arg m (pos_pats rest)) ps) with
               | Some args => match qwit V0 d (x, args) with Some (_, wv) => wv | None => [] end
               | None => []
               end).
  assert (Hq2 : forall x ps, In (LPos x ps) rest -> exists args k,
              all_some (map (ex_arg m (pos_pats rest)) ps) = Some args /\ nth_error Qs k = Some (x, args) /\
              qwit V0 d (x, args) = Some (x, Wf x ps) /\ In (x, Wf x ps) d /\ args_ok V0 args (Wf x ps) = true).
  { intros x ps Hl1.
    destruct (Forall2_in_l _ _ _ _ _ Hconds Hrest_true Hl1) as [c [Hrc Hct]].
    destruct (rest_cond_pos _ _ _ _ _ _ _ Hrc) as [args [k [Ha [Hk ->]]]].
    apply HQ in Hk.
    assert (Hqh : q_holds V0 d (x, args) = true).
    { change (Some (V (AE k)) = Some (VBool true)) in Hct. rewrite (HVe k _ Hk) in Hct.
      injection Hct as Hct. exact Hct. }
    destruct (qwit_some _ _ _ Hqh) as [wv [Hw [Hin Ho]]]. simpl in Hw, Hin, Ho.
    assert (HWf : Wf x ps = wv) by (unfold Wf; cbv beta; rewrite Ha, Hw; reflexivity).
    exists args, k. rewrite HWf. auto. }
  assert (Hwit : exists wenv : env,
            (forall y i, lookup fvs y = Some i -> forall v, ~ In (y, v) wenv) /\
            forall x ps, In (LPos x ps) rest ->
              In (x, Wf x ps) d /\ Forall2 (pmatch (wenv ++ fire_env fvs qv)) ps (Wf x ps)).
  { assert (Hq : forall x ps, In (LPos x ps) rest -> exists args,
              all_some (map (ex_arg m (pos_pats rest)) ps) = Some args /\ In (x, Wf x ps) d /\
              args_ok V0 args (Wf x ps) = true).
    { intros x ps Hl1. destruct (Hq2 x ps Hl1) as [args [k [Ha [_ [_ [Hin Ho]]]]]]. eauto. }
    destruct (witness_env m V0 d (fire_env fvs qv) (pos_pats rest) rest Wf Hs0 (fun y => le_n _) Hq)
      as [wenv [Hw1 Hw2]].
    exists wenv. split; [| exact Hw2].
    intros y i Hi v Hv. destruct (Hw1 y v Hv) as [Hn _]. unfold m, fv_map in Hn. rewrite Hi in Hn. discriminate. }
  destruct Hwit as [wenv [Hw1 Hw2]].
  set (s := wenv ++ fire_env fvs qv).
  pose proof (Hpreh wenv Hw1) as Hpre_holds. fold s in Hpre_holds. rewrite Forall_forall in Hpre_holds.
  assert (Hms : forall y t, m y = Some t -> lookup s y = tsem V0 t).
  { intros y t Hy. rewrite <- (Hs0 y t Hy). unfold s. apply lookup_app_notin.
    unfold m, fv_map in Hy. destruct (lookup fvs y) as [i|] eqn:Hi; try discriminate. exact (Hw1 y i Hi). }
  assert (HA : agrees m s V).
  { intros y v t Hy Hm. rewrite (Hms y t Hm) in Hy.
    unfold m, fv_map in Hm. destruct (lookup fvs y) as [i|]; try discriminate. injection Hm as <-. exact Hy. }
  (* the witnesses' columns: the facts [Wf] found *)
  assert (HAW : agrees (mw m W) s V).
  { intros y v t Hy Hm. unfold mw in Hm. destruct (m y) as [t0|] eqn:Hmy.
    - injection Hm as <-. exact (HA y v t0 Hy Hmy).
    - destruct (Hext y t Hm) as [Hn | [x [ps [args [k [i [Hin [Ha [Hk [Hp ->]]]]]]]]]];
        [simpl in Hn; discriminate |].
      destruct (Hq2 x ps Hin) as [args' [k' [Ha' [_ [Hw _]]]]].
      rewrite Ha in Ha'. injection Ha' as <-.
      destruct (Hw2 x ps Hin) as [_ Hpm].
      destruct (pos_of_spec _ _ _ _ Hp) as [_ Hpi]. rewrite Nat.sub_0_r in Hpi.
      destruct (Forall2_nth_l _ _ _ _ _ Hpm Hpi) as [b [Hbn Hpb]]. simpl in Hpb.
      unfold s in Hy. rewrite Hpb in Hy. injection Hy as <-.
      apply HQ in Hk. simpl. unfold V, with_ex. cbv beta iota.
      rewrite (HVW k (x, args) (Wf x ps) i Hk Hw). f_equal. apply nth_error_nth. exact Hbn. }
  assert (Hin_body : forall l, In l (body ra) -> In l pre \/ In l rest).
  { intros l Hl. apply in_app_or. exact (Permutation_in _ Hperm Hl). }
  assert (Hin_rest : forall l, In l rest -> In l (body ra)).
  { intros l Hl. apply (Permutation_in _ (Permutation_sym Hperm)). apply in_or_app. right. exact Hl. }
  (* every literal of the body holds under [s] *)
  assert (Hposh : forall x ps, In (LPos x ps) (body ra) -> holds (in_db d) s (LPos x ps)).
  { intros x ps Hin. destruct (Hin_body _ Hin) as [Hin' | Hin']; [exact (Hpre_holds _ Hin') |].
    destruct (Hw2 x ps Hin') as [Hwv Hm]. simpl. exists (Wf x ps). split; [exact Hwv | exact Hm]. }
  assert (Hnb : forallb (fun l => negb (is_bind l)) (body ra) = true).
  { apply forallb_forall. intros l Hl. destruct (Hin_body _ Hl) as [Hl' | Hl'].
    - rewrite forallb_forall in Hpre. specialize (Hpre _ Hl'). destruct l; try discriminate. reflexivity.
    - rewrite forallb_forall in Hnbr. apply Hnbr. exact Hl'. }
  assert (HE : env_ok G s).
  { eapply holds_env_ok; [apply (check_body_pos _ _ _ _ Hb Hnb) | intros y t Hy; simpl in Hy; discriminate
                         | exact Hty |].
    apply Forall_forall. intros l Hl. apply filter_In in Hl as [Hl Hp].
    destruct l as [x ps | | | |]; try discriminate. apply Hposh. exact Hl. }
  assert (Hguard : forall e, In (LGuard e) rest -> eval s e = Some (VBool true)).
  { intros e Hin. destruct (Forall2_in_l _ _ _ _ _ Hconds Hrest_true Hin) as [c [Hrc Hct]].
    pose proof (rest_cond_guard _ _ _ _ _ _ Hrc) as Htr.
    destruct (guard_typed _ _ _ _ _ Hb (Hin_rest _ Hin)) as [G' [Hte Hsub]].
    assert (HE' : env_ok G' s) by (intros y t' Hy; apply HE, Hsub, Hy).
    destruct (eval_sound e G' s TBool Hte HE') as [v [Hev _]].
    pose proof (tr_sound e (mw m W) s V c v HAW Htr Hev) as E. rewrite Hct in E. injection E as E. subst v. exact Hev. }
  assert (Hneg : forall x ps, In (LNeg x ps) rest -> holds (in_db d) s (LNeg x ps)).
  { intros x ps Hin. destruct (Forall2_in_l _ _ _ _ _ Hconds Hrest_true Hin) as [c [Hrc Hct]].
    destruct (rest_cond_neg _ _ _ _ _ _ _ Hrc) as [args [k [Ha [Hk ->]]]].
    apply HQ in Hk.
    change (eval_unop ONot (V (AE k)) = Some (VBool true)) in Hct. rewrite (HVe k _ Hk) in Hct.
    simpl in Hct. injection Hct as Hct.
    simpl. intros [vs [Hvs Hm]].
    assert (Hqh : q_holds V0 d (x, args) = true).
    { apply existsb_exists. exists (x, vs). split; [exact Hvs |]. simpl. rewrite String.eqb_refl.
      exact (neg_args_ok _ _ _ _ _ _ Ha Hms Hm). }
    rewrite Hqh in Hct. discriminate. }
  assert (Hbody : Forall (holds (in_db d) s) (body ra)).
  { apply Forall_forall. intros l Hl. destruct (Hin_body _ Hl) as [Hl' | Hl']; [exact (Hpre_holds _ Hl') |].
    destruct l as [x ps | x ps | y e | e | y e].
    - apply Hposh. exact Hl.
    - apply Hneg. exact Hl'.
    - exfalso. rewrite forallb_forall in Hnbr. specialize (Hnbr _ Hl'). simpl in Hnbr. discriminate.
    - simpl. apply Hguard. exact Hl'.
    - exfalso. rewrite forallb_forall in Hnbr. specialize (Hnbr _ Hl'). simpl in Hnbr. discriminate. }
  (* the head *)
  destruct (eval_exprs_ok _ _ _ _ Hhead HE) as [hv [Hev _]].
  exists hv. split.
  - apply Hcl. unfold consequence. rewrite Hagg. exists s, hv. auto.
  - destruct (eval_exprs_nth _ _ _ _ _ Hev Hek) as [v [Hv Hvk]]. rewrite Hvk.
    pose proof (tr_sound _ _ _ _ _ _ HA Htk Hv) as E1.
    apply oeq_true in Hkey. rewrite E1 in Hkey.
    assert (E2 : tsem V (TA (AF 0 kr)) = Some (nth kr qv VUnit)) by exact (f_equal Some (HVf kr)).
    rewrite E2 in Hkey. rewrite Hkey. symmetry. apply nth_error_nth'. exact Hkr.
Qed.

(** When its firing condition holds, a target rule makes a fact that
    answers the request [qv]. *)
Theorem fire_sound : forall D src kr ko ra Qa cs Qb Qs d qv V0 ts,
  fire src kr ko ra Qa = Some (cs, Qb) ->
  (forall j x, nth_error Qb j = Some x -> nth_error Qs j = Some x) ->
  check_rule D ra = true -> cols D src = Some ts -> kr < length ts ->
  (forall f, consequence (in_db d) ra f -> In f d) -> typed D (in_db d) ->
  In (src, qv) d -> check_values qv ts = true ->
  (forall i, V0 (AF 0 i) = nth i qv VUnit) ->
  (forall k q wv i, nth_error Qs k = Some q -> qwit V0 d q = Some (fst q, wv) -> V0 (AF (S k) i) = nth i wv VUnit) ->
  Forall (fun c => tsem (with_ex V0 d Qs) c = Some (VBool true)) cs ->
  exists hv, In (head ra, hv) d /\ nth_error hv ko = nth_error qv kr.
Proof.
  intros D src kr ko ra Qa cs Qb Qs d qv V0 ts Hf HQ Hc Hcs Hkr Hcl Hty Hq Hqt HV0 HVW Hcs_true.
  unfold fire in Hf.
  destruct (ragg ra) eqn:Hagg; try discriminate.
  destruct (nth_error (head_args ra) ko) as [ek|] eqn:Hek; try discriminate.
  destruct (fire_src src kr ek (body ra)) as [[[fvs eqs] rest]|] eqn:Hsrc'; try discriminate.
  destruct (fire_rest (fv_map 0 fvs) (fun _ => None) (pos_pats (pos_first rest)) (pos_first rest) Qa)
    as [[cs' Qb']|] eqn:Hrest; try discriminate.
  destruct (tr (fv_map 0 fvs) ek) as [tk|] eqn:Htk; try discriminate.
  injection Hf as <- <-.
  apply Forall_app in Hcs_true as [Hsrc Hcs_true]. apply Forall_app in Hcs_true as [Hrest_true Hkey].
  apply Forall_cons_iff in Hkey as [Hkey _].
  assert (Hkr' : kr < length qv) by (rewrite (check_values_length _ _ Hqt); exact Hkr).
  unfold fire_src in Hsrc'.
  destruct (src_split src (body ra)) as [[ps0 rest0]|] eqn:Hsplit.
  - (* the rule reads the request *)
    injection Hsrc' as <- <- <-.
    pose proof (src_split_perm _ _ _ _ Hsplit) as Hperm.
    assert (Hlen0 : length ps0 = length qv).
    { pose proof Hc as Hc0. unfold check_rule in Hc0. destruct (find_decl D (head ra)); try discriminate.
      destruct (check_body D [] (body ra)) as [G|] eqn:Hb; try discriminate.
      destruct (pos_typed _ _ _ _ _ _ Hb (Permutation_in _ (Permutation_sym Hperm) (or_introl eq_refl)))
        as [ts' [G1 [G2 [Hc' Hp']]]].
      rewrite Hcs in Hc'. injection Hc' as <-.
      rewrite (check_pats_length _ _ _ _ Hp'). symmetry. apply check_values_length. exact Hqt. }
    set (fvs := first_vars ps0) in *.
    assert (Hpm0 : Forall2 (pmatch (fire_env fvs qv)) ps0 qv).
    { apply (match_conds_pmatch (with_ex V0 d Qs) 0 fvs qv ps0 0 qv HV0);
        [intros k x Hk; eapply first_vars_has; eauto | exact Hlen0 | intros k; reflexivity |].
      apply Forall_forall. intros ab Hab. rewrite Forall_forall in Hsrc.
      apply oeq_true. apply Hsrc. apply (in_map (fun ab => TBin OEq (fst ab) (snd ab))). exact Hab. }
    apply (fire_core D ra ko ek kr fvs [LPos src ps0] (pos_first rest0) Qa cs' Qb' tk Qs d qv V0
             Hagg Hek Hc (perm_trans Hperm (perm_skip _ (pos_first_perm rest0))) eq_refl Hrest Htk HQ Hcl Hty Hkr'
             HV0 HVW); [| exact Hrest_true | exact Hkey].
    intros wenv Hw1. constructor; [| constructor]. simpl. exists qv. split; [exact Hq |].
    eapply Forall2_impl; [| exact Hpm0]. intros p v Hp. destruct p as [y| |c]; simpl in *; auto.
    rewrite lookup_app_notin; [exact Hp |].
    rewrite lookup_fire_env in Hp. destruct (lookup fvs y) as [i|] eqn:Hi; try discriminate. exact (Hw1 y i Hi).
  - (* the rule meets it through its key variable *)
    assert (Hx : exists x, ek = EVar x /\ fvs = [(x, kr)] /\ rest = body ra).
    { destruct ek; try discriminate. injection Hsrc' as <- <- <-. eexists; repeat split. }
    destruct Hx as [x [-> [-> ->]]].
    apply (fire_core D ra ko (EVar x) kr [(x, kr)] [] (pos_first (body ra)) Qa cs' Qb' tk Qs d qv V0
             Hagg Hek Hc (pos_first_perm (body ra)) eq_refl Hrest Htk HQ Hcl Hty Hkr' HV0 HVW);
      [| exact Hrest_true | exact Hkey].
    intros wenv _. constructor.
Qed.

(** ** The checker's queries, numbered across all rules *)

Lemma fire_mono : forall src kr ko ra Qa cs Qb, fire src kr ko ra Qa = Some (cs, Qb) ->
  forall j x, nth_error Qa j = Some x -> nth_error Qb j = Some x.
Proof.
  intros src kr ko ra Qa cs Qb H. unfold fire in H.
  destruct (ragg ra); try discriminate.
  destruct (nth_error (head_args ra) ko) as [ek|]; try discriminate.
  destruct (fire_src src kr ek (body ra)) as [[[fvs eqs] rest]|]; try discriminate.
  set (m := fv_map 0 fvs) in *.
  destruct (fire_rest m (fun _ => None) (pos_pats (pos_first rest)) (pos_first rest) Qa) as [[cs' Qb']|] eqn:Hr;
    try discriminate.
  destruct (tr m ek); try discriminate.
  injection H as _ <-. destruct (fire_rest_spec _ _ _ _ _ _ _ Hr) as [_ [_ [_ [_ [Hm _]]]]]. exact Hm.
Qed.

Lemma fires_spec : forall src kr targets rs Q0 fs Qs, fires src kr targets rs Q0 = (fs, Qs) ->
  (forall j x, nth_error Q0 j = Some x -> nth_error Qs j = Some x) /\
  forall ra ko cs, In (ra, ko, cs) fs -> In ra rs /\ In (head ra, ko) targets /\
    exists Qa Qb, fire src kr ko ra Qa = Some (cs, Qb) /\
                  (forall j x, nth_error Qb j = Some x -> nth_error Qs j = Some x).
Proof.
  intros src kr targets rs. induction rs as [|ra rs IH]; intros Q0 fs Qs H; simpl in H.
  - injection H as <- <-. split; [auto | intros ? ? ? []].
  - destruct (find (fun t => String.eqb (fst t) (head ra)) targets) as [[t0 ko]|] eqn:Hfind.
    + destruct (fire src kr ko ra Q0) as [[cs Q1]|] eqn:Hfire.
      * destruct (fires src kr targets rs Q1) as [fs' Q2] eqn:Hr. injection H as <- <-.
        destruct (IH _ _ _ Hr) as [Hm Hin].
        pose proof (fire_mono _ _ _ _ _ _ _ Hfire) as Hm0.
        apply find_some in Hfind as [Ht Heq]. simpl in Heq. apply String.eqb_eq in Heq. subst t0.
        split; [intros j x Hj; apply Hm, Hm0, Hj |].
        intros ra' ko' cs' [E | Hin'].
        -- injection E as <- <- <-. split; [left; reflexivity | split; [exact Ht |]].
           exists Q0, Q1. split; [exact Hfire | exact Hm].
        -- destruct (Hin _ _ _ Hin') as [H1 H2]. split; [right; exact H1 | exact H2].
      * destruct (IH _ _ _ H) as [Hm Hin]. split; [exact Hm |].
        intros ra' ko' cs' Hin'. destruct (Hin _ _ _ Hin') as [H1 H2]. split; [right; exact H1 | exact H2].
    + destruct (IH _ _ _ H) as [Hm Hin]. split; [exact Hm |].
      intros ra' ko' cs' Hin'. destruct (Hin _ _ _ Hin') as [H1 H2]. split; [right; exact H1 | exact H2].
Qed.

Lemma all_some_simple : forall {A} (f : A -> option (option tm)) l args,
  (forall p a, f p = Some a -> match a with Some t => simple t | None => true end = true) ->
  all_some (map f l) = Some args ->
  forallb (fun a => match a with Some t => simple t | None => true end) args = true.
Proof.
  intros A f l. induction l as [|p l IH]; intros args Hf H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct (f p) as [a|] eqn:Ep; try discriminate.
    destruct (all_some (map f l)) as [r|] eqn:Er; try discriminate. injection H as <-.
    simpl. rewrite (Hf p a Ep). simpl. eapply IH; eauto.
Qed.

Lemma ex_arg_simple : forall m ps p a, (forall y t, m y = Some t -> simple t = true) ->
  ex_arg m ps p = Some a -> match a with Some t => simple t | None => true end = true.
Proof.
  intros m ps p a Hm H. destruct p as [y| |c]; simpl in H.
  - destruct (m y) as [t|] eqn:Hy.
    + injection H as <-. exact (Hm y t Hy).
    + destruct (Nat.eqb (pvar_count y ps) 1); [injection H as <-; reflexivity | discriminate].
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
Qed.

Lemma neg_arg_simple : forall m p a, (forall y t, m y = Some t -> simple t = true) ->
  neg_arg m p = Some a -> match a with Some t => simple t | None => true end = true.
Proof.
  intros m p a Hm H. destruct p as [y| |c]; simpl in H.
  - destruct (m y) as [t|] eqn:Hy; [injection H as <-; exact (Hm y t Hy) | discriminate].
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
Qed.

Lemma qadd_simple : forall Qs q k Qs', qadd Qs q = (k, Qs') ->
  forallb q_simple Qs = true -> q_simple q = true -> forallb q_simple Qs' = true.
Proof.
  unfold qadd. intros Qs q k Qs' H Hs Hq. destruct (qfind Qs q 0); injection H as <- <-; [exact Hs |].
  rewrite forallb_app. simpl. rewrite Hs, Hq. reflexivity.
Qed.

Lemma fire_rest_simple : forall m allps ls w Qs cs Qs', (forall y t, m y = Some t -> simple t = true) ->
  fire_rest m w allps ls Qs = Some (cs, Qs') -> forallb q_simple Qs = true -> forallb q_simple Qs' = true.
Proof.
  intros m allps ls. induction ls as [|l ls IH]; intros w Qs cs Qs' Hm H Hs; simpl in H.
  - injection H as _ <-. exact Hs.
  - destruct l as [x ps | x ps | y e | e | y e].
    + destruct (all_some (map (ex_arg m allps) ps)) as [args|] eqn:Ea; try discriminate.
      destruct (qadd Qs (x, args)) as [k Qs1] eqn:Eq.
      destruct (fire_rest m (wext ps k w) allps ls Qs1) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as _ <-.
      eapply IH; [exact Hm | exact Er |]. eapply qadd_simple; [exact Eq | exact Hs |].
      unfold q_simple. simpl. eapply all_some_simple; [| exact Ea].
      intros p a Hp. exact (ex_arg_simple _ _ _ _ Hm Hp).
    + destruct (all_some (map (neg_arg m) ps)) as [args|] eqn:Ea; try discriminate.
      destruct (qadd Qs (x, args)) as [k Qs1] eqn:Eq.
      destruct (fire_rest m w allps ls Qs1) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as _ <-.
      eapply IH; [exact Hm | exact Er |]. eapply qadd_simple; [exact Eq | exact Hs |].
      unfold q_simple. simpl. eapply all_some_simple; [| exact Ea].
      intros p a Hp. exact (neg_arg_simple _ _ _ Hm Hp).
    + discriminate.
    + destruct (tr (mw m w) e) as [t|]; try discriminate.
      destruct (fire_rest m w allps ls Qs) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as _ <-. eauto.
    + discriminate.
Qed.

Lemma fire_simple : forall src kr ko ra Qa cs Qb, fire src kr ko ra Qa = Some (cs, Qb) ->
  forallb q_simple Qa = true -> forallb q_simple Qb = true.
Proof.
  intros src kr ko ra Qa cs Qb H Hs. unfold fire in H.
  destruct (ragg ra); try discriminate.
  destruct (nth_error (head_args ra) ko) as [ek|]; try discriminate.
  destruct (fire_src src kr ek (body ra)) as [[[fvs eqs] rest]|]; try discriminate.
  set (m := fv_map 0 fvs) in *.
  destruct (fire_rest m (fun _ => None) (pos_pats (pos_first rest)) (pos_first rest) Qa) as [[cs' Qb']|] eqn:Hr;
    try discriminate.
  destruct (tr m ek); try discriminate.
  injection H as _ <-. eapply fire_rest_simple; [| exact Hr | exact Hs].
  intros y u Hy. unfold m, fv_map in Hy. destruct (lookup fvs y); try discriminate.
  injection Hy as <-. reflexivity.
Qed.

Lemma fires_simple : forall src kr targets rs Q0 fs Qs, fires src kr targets rs Q0 = (fs, Qs) ->
  forallb q_simple Q0 = true -> forallb q_simple Qs = true.
Proof.
  intros src kr targets rs. induction rs as [|ra rs IH]; intros Q0 fs Qs H Hs; simpl in H.
  - injection H as _ <-. exact Hs.
  - destruct (find (fun t => String.eqb (fst t) (head ra)) targets) as [[t0 ko]|].
    + destruct (fire src kr ko ra Q0) as [[cs Q1]|] eqn:Hfire.
      * destruct (fires src kr targets rs Q1) as [fs' Q2] eqn:Hr. injection H as _ <-.
        eapply IH; [exact Hr |]. eapply fire_simple; eauto.
      * eapply IH; eauto.
    + eapply IH; eauto.
Qed.

(** *** Query arguments come from the request *)

(** A query's arguments are the request's columns or constants, so which
    fact answers it does not depend on the witnesses' columns. *)
Definition src_arg (a : option tm) : bool :=
  match a with Some (TA (AF 0 _)) | Some (TC _) | None => true | _ => false end.

Definition q_src (q : query) : bool := forallb src_arg (snd q).

Lemma all_some_pred : forall {A} (P : option tm -> bool) (f : A -> option (option tm)) l args,
  (forall p a, f p = Some a -> P a = true) -> all_some (map f l) = Some args -> forallb P args = true.
Proof.
  intros A P f l. induction l as [|p l IH]; intros args Hf H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct (f p) as [a|] eqn:Ep; try discriminate.
    destruct (all_some (map f l)) as [r|] eqn:Er; try discriminate. injection H as <-.
    simpl. rewrite (Hf p a Ep). simpl. eapply IH; eauto.
Qed.

Definition m_src (m : tmap) : Prop := forall y t, m y = Some t -> src_arg (Some t) = true.

Lemma ex_arg_src : forall m ps p a, m_src m -> ex_arg m ps p = Some a -> src_arg a = true.
Proof.
  intros m ps p a Hm H. destruct p as [y| |c]; simpl in H.
  - destruct (m y) as [t|] eqn:Hy.
    + injection H as <-. exact (Hm y t Hy).
    + destruct (Nat.eqb (pvar_count y ps) 1); [injection H as <-; reflexivity | discriminate].
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
Qed.

Lemma neg_arg_src : forall m p a, m_src m -> neg_arg m p = Some a -> src_arg a = true.
Proof.
  intros m p a Hm H. destruct p as [y| |c]; simpl in H.
  - destruct (m y) as [t|] eqn:Hy; [injection H as <-; exact (Hm y t Hy) | discriminate].
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
Qed.

Lemma qadd_src : forall Qs q k Qs', qadd Qs q = (k, Qs') ->
  forallb q_src Qs = true -> q_src q = true -> forallb q_src Qs' = true.
Proof.
  unfold qadd. intros Qs q k Qs' H Hs Hq. destruct (qfind Qs q 0); injection H as <- <-; [exact Hs |].
  rewrite forallb_app. simpl. rewrite Hs, Hq. reflexivity.
Qed.

Lemma fire_rest_src : forall m allps ls w Qs cs Qs', m_src m ->
  fire_rest m w allps ls Qs = Some (cs, Qs') -> forallb q_src Qs = true -> forallb q_src Qs' = true.
Proof.
  intros m allps ls. induction ls as [|l ls IH]; intros w Qs cs Qs' Hm H Hs; simpl in H.
  - injection H as _ <-. exact Hs.
  - destruct l as [x ps | x ps | y e | e | y e].
    + destruct (all_some (map (ex_arg m allps) ps)) as [args|] eqn:Ea; try discriminate.
      destruct (qadd Qs (x, args)) as [k Qs1] eqn:Eq.
      destruct (fire_rest m (wext ps k w) allps ls Qs1) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as _ <-.
      eapply IH; [exact Hm | exact Er |]. eapply qadd_src; [exact Eq | exact Hs |].
      unfold q_src. simpl. eapply all_some_pred; [| exact Ea].
      intros p a Hp. exact (ex_arg_src _ _ _ _ Hm Hp).
    + destruct (all_some (map (neg_arg m) ps)) as [args|] eqn:Ea; try discriminate.
      destruct (qadd Qs (x, args)) as [k Qs1] eqn:Eq.
      destruct (fire_rest m w allps ls Qs1) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as _ <-.
      eapply IH; [exact Hm | exact Er |]. eapply qadd_src; [exact Eq | exact Hs |].
      unfold q_src. simpl. eapply all_some_pred; [| exact Ea].
      intros p a Hp. exact (neg_arg_src _ _ _ Hm Hp).
    + discriminate.
    + destruct (tr (mw m w) e) as [t|]; try discriminate.
      destruct (fire_rest m w allps ls Qs) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as _ <-. eauto.
    + discriminate.
Qed.

Lemma fire_qsrc : forall src kr ko ra Qa cs Qb, fire src kr ko ra Qa = Some (cs, Qb) ->
  forallb q_src Qa = true -> forallb q_src Qb = true.
Proof.
  intros src kr ko ra Qa cs Qb H Hs. unfold fire in H.
  destruct (ragg ra); try discriminate.
  destruct (nth_error (head_args ra) ko) as [ek|]; try discriminate.
  destruct (fire_src src kr ek (body ra)) as [[[fvs eqs] rest]|]; try discriminate.
  set (m := fv_map 0 fvs) in *.
  destruct (fire_rest m (fun _ => None) (pos_pats (pos_first rest)) (pos_first rest) Qa) as [[cs' Qb']|] eqn:Hr;
    try discriminate.
  destruct (tr m ek); try discriminate.
  injection H as _ <-. eapply fire_rest_src; [| exact Hr | exact Hs].
  intros y u Hy. unfold m, fv_map in Hy. destruct (lookup fvs y); try discriminate.
  injection Hy as <-. reflexivity.
Qed.

Lemma fires_qsrc : forall src kr targets rs Q0 fs Qs, fires src kr targets rs Q0 = (fs, Qs) ->
  forallb q_src Q0 = true -> forallb q_src Qs = true.
Proof.
  intros src kr targets rs. induction rs as [|ra rs IH]; intros Q0 fs Qs H Hs; simpl in H.
  - injection H as _ <-. exact Hs.
  - destruct (find (fun t => String.eqb (fst t) (head ra)) targets) as [[t0 ko]|].
    + destruct (fire src kr ko ra Q0) as [[cs Q1]|] eqn:Hfire.
      * destruct (fires src kr targets rs Q1) as [fs' Q2] eqn:Hr. injection H as _ <-.
        eapply IH; [exact Hr |]. eapply fire_qsrc; eauto.
      * eapply IH; eauto.
    + eapply IH; eauto.
Qed.

Lemma args_ok_src : forall V V' args vs, forallb src_arg args = true ->
  (forall i, V (AF 0 i) = V' (AF 0 i)) -> args_ok V args vs = args_ok V' args vs.
Proof.
  intros V V' args. induction args as [|a args IH]; intros vs Hs HV; destruct vs; simpl in *; auto.
  apply andb_true_iff in Hs as [Ha Hs]. rewrite (IH vs Hs HV). f_equal.
  destruct a as [t|]; [| reflexivity].
  unfold arg_ok. destruct t as [a | c | o t | o t1 t2 | c t1 t2]; simpl in Ha; try discriminate; [| reflexivity].
  destruct a as [x | j i | i | x | k]; simpl in Ha; try discriminate.
  destruct j; [| discriminate]. simpl. rewrite HV. reflexivity.
Qed.

Lemma qwit_src : forall V V' d q, q_src q = true -> (forall i, V (AF 0 i) = V' (AF 0 i)) ->
  qwit V d q = qwit V' d q.
Proof.
  intros V V' d q Hq HV. unfold q_src in Hq. unfold qwit, qmatch. induction d as [|f d IH]; [reflexivity |].
  simpl. rewrite (args_ok_src V V' (snd q) (snd f) Hq HV). rewrite IH. reflexivity.
Qed.

(** *** The relations queries ask about: those the target rules name *)

Definition qlit_rel (l : literal) : option rel := match l with LPos r _ | LNeg r _ => Some r | _ => None end.

Lemma qadd_in : forall Qs q k Qs', qadd Qs q = (k, Qs') -> forall q', In q' Qs' -> In q' Qs \/ q' = q.
Proof.
  unfold qadd. intros Qs q k Qs' H q' Hin. destruct (qfind Qs q 0); injection H as <- <-; [auto |].
  apply in_app_or in Hin as [Hin | [<- | []]]; auto.
Qed.

Lemma fire_rest_rels : forall m allps ls w Qs cs Qs', fire_rest m w allps ls Qs = Some (cs, Qs') ->
  forall q, In q Qs' -> In q Qs \/ exists l, In l ls /\ qlit_rel l = Some (fst q).
Proof.
  intros m allps ls. induction ls as [|l ls IH]; intros w Qs cs Qs' H q Hq; simpl in H.
  - injection H as _ <-. auto.
  - destruct l as [x ps | x ps | y e | e | y e].
    + destruct (all_some (map (ex_arg m allps) ps)) as [args|]; try discriminate.
      destruct (qadd Qs (x, args)) as [k Qs1] eqn:Eq.
      destruct (fire_rest m (wext ps k w) allps ls Qs1) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as _ <-.
      destruct (IH _ _ _ _ Er q Hq) as [H1 | [l [Hl Hr]]].
      * destruct (qadd_in _ _ _ _ Eq q H1) as [H2 | ->]; [left; exact H2 |].
        right. exists (LPos x ps). split; [left; reflexivity | reflexivity].
      * right. exists l. split; [right; exact Hl | exact Hr].
    + destruct (all_some (map (neg_arg m) ps)) as [args|]; try discriminate.
      destruct (qadd Qs (x, args)) as [k Qs1] eqn:Eq.
      destruct (fire_rest m w allps ls Qs1) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as _ <-.
      destruct (IH _ _ _ _ Er q Hq) as [H1 | [l [Hl Hr]]].
      * destruct (qadd_in _ _ _ _ Eq q H1) as [H2 | ->]; [left; exact H2 |].
        right. exists (LNeg x ps). split; [left; reflexivity | reflexivity].
      * right. exists l. split; [right; exact Hl | exact Hr].
    + discriminate.
    + destruct (tr (mw m w) e); try discriminate.
      destruct (fire_rest m w allps ls Qs) as [[cs' Qs2]|] eqn:Er; try discriminate. injection H as _ <-.
      destruct (IH _ _ _ _ Er q Hq) as [H1 | [l [Hl Hr]]]; [left; exact H1 |].
      right. exists l. split; [right; exact Hl | exact Hr].
    + discriminate.
Qed.

Lemma fire_rels : forall src kr ko ra Qa cs Qb, fire src kr ko ra Qa = Some (cs, Qb) ->
  forall q, In q Qb -> In q Qa \/ exists l, In l (body ra) /\ qlit_rel l = Some (fst q).
Proof.
  intros src kr ko ra Qa cs Qb H q Hq. unfold fire in H.
  destruct (ragg ra); try discriminate.
  destruct (nth_error (head_args ra) ko) as [ek|]; try discriminate.
  destruct (fire_src src kr ek (body ra)) as [[[fvs eqs] rest]|] eqn:Hs; try discriminate.
  destruct (fire_rest (fv_map 0 fvs) (fun _ => None) (pos_pats (pos_first rest)) (pos_first rest) Qa)
    as [[cs' Qb']|] eqn:Hr; try discriminate.
  destruct (tr (fv_map 0 fvs) ek); try discriminate. injection H as _ <-.
  destruct (fire_rest_rels _ _ _ _ _ _ _ Hr q Hq) as [H1 | [l [Hl Hrl]]]; [left; exact H1 |].
  right. exists l. split; [| exact Hrl].
  assert (Hin : In l rest) by exact (Permutation_in _ (Permutation_sym (pos_first_perm rest)) Hl).
  unfold fire_src in Hs. destruct (src_split src (body ra)) as [[ps0 rest0]|] eqn:Hsp.
  - injection Hs as _ _ <-. apply (Permutation_in _ (Permutation_sym (src_split_perm _ _ _ _ Hsp))).
    right. exact Hin.
  - destruct ek; try discriminate. injection Hs as _ _ <-. exact Hin.
Qed.

Lemma fires_rels : forall src kr targets rs Q0 fs Qs, fires src kr targets rs Q0 = (fs, Qs) ->
  forall q, In q Qs -> In q Q0 \/ exists ra l, In ra rs /\ (exists t, In t targets /\ fst t = head ra) /\
                                               In l (body ra) /\ qlit_rel l = Some (fst q).
Proof.
  intros src kr targets rs. induction rs as [|ra rs IH]; intros Q0 fs Qs H q Hq; simpl in H.
  - injection H as _ <-. auto.
  - destruct (find (fun t => String.eqb (fst t) (head ra)) targets) as [[t0 ko]|] eqn:Hf.
    + destruct (fire src kr ko ra Q0) as [[cs Q1]|] eqn:Hfire.
      * destruct (fires src kr targets rs Q1) as [fs' Q2] eqn:Hr. injection H as _ <-.
        destruct (IH _ _ _ Hr q Hq) as [H1 | [ra' [l [Hra Hrest]]]].
        -- destruct (fire_rels _ _ _ _ _ _ _ Hfire q H1) as [H2 | [l [Hl Hrl]]]; [left; exact H2 |].
           right. exists ra, l. apply find_some in Hf as [Hin Heq]. simpl in Heq. apply String.eqb_eq in Heq.
           split; [left; reflexivity |]. split; [exists (t0, ko); split; [exact Hin | exact Heq] |].
           split; [exact Hl | exact Hrl].
        -- right. exists ra', l. split; [right; exact Hra | exact Hrest].
      * destruct (IH _ _ _ H q Hq) as [H1 | [ra' [l [Hra Hrest]]]]; [left; exact H1 |].
        right. exists ra', l. split; [right; exact Hra | exact Hrest].
    + destruct (IH _ _ _ H q Hq) as [H1 | [ra' [l [Hra Hrest]]]]; [left; exact H1 |].
      right. exists ra', l. split; [right; exact Hra | exact Hrest].
Qed.

(** ** The goal *)

Lemma gconds_def : forall G V cs, vtyped G V -> gf_def V (gconds G cs).
Proof.
  intros G V cs HV. unfold gconds.
  destruct (forallb (fun c => match tdef G c with Some TBool => true | _ => false end) cs) eqn:E;
    [| exact I].
  rewrite forallb_forall in E. revert E. induction cs as [|c cs IH]; intros E; cbn [fold_right gf_def];
    [exact I |]. split.
  - specialize (E c (or_introl eq_refl)). destruct (tdef G c) as [[]|] eqn:Ec; try discriminate.
    destruct (tdef_sound _ _ _ _ HV Ec) as [v [Hv Hvt]]. destruct (canon_bool v Hvt) as [b ->]. eauto.
  - apply IH. intros x Hx. apply E. right. exact Hx.
Qed.

Lemma gconds_holds : forall G V cs, gf_holds V (gconds G cs) ->
  Forall (fun c => tsem V c = Some (VBool true)) cs.
Proof.
  intros G V cs. unfold gconds.
  destruct (forallb (fun c => match tdef G c with Some TBool => true | _ => false end) cs);
    [| simpl; intros []].
  induction cs as [|c cs IH]; cbn [fold_right gf_holds]; intros H; [constructor |].
  destruct H as [Hc H]. constructor; auto.
Qed.

Lemma answer_goal_def : forall G V fs, vtyped G V -> gf_def V (answer_goal G fs).
Proof.
  intros G V fs HV. unfold answer_goal.
  induction fs as [|f fs IH]; cbn [fold_right gf_def]; [exact I | split; [apply gconds_def; exact HV | exact IH]].
Qed.

Lemma answer_goal_holds : forall G V fs, gf_holds V (answer_goal G fs) ->
  exists f, In f fs /\ gf_holds V (gconds G (snd f)).
Proof.
  intros G V fs. unfold answer_goal.
  induction fs as [|f fs IH]; cbn [fold_right gf_holds]; [intros [] |].
  intros [H | H].
  - exists f. split; [left; reflexivity | exact H].
  - destruct (IH H) as [f' [Hin Hf]]. exists f'. split; [right; exact Hin | exact Hf].
Qed.

(** ** Soundness

    If [answer_ok] accepts, then in every tick's model [d] (closed under the
    target rules, well typed, keeping the declared properties) every [src]
    fact has a target fact agreeing with it on the named columns. *)
Theorem answer_sound : forall D I src kr targets defs d qv,
  answer_ok D I src kr targets defs = true ->
  typed D (in_db d) -> (forall f, In f d -> inv_fact I (in_db d) f) ->
  (forall rq, In rq defs -> check_rule D rq = true) ->
  (forall rq f, In rq defs -> consequence (in_db d) rq f -> In f d) ->
  In (src, qv) d ->
  exists t ko hv, In (t, ko) targets /\ In (t, hv) d /\ nth_error hv ko = nth_error qv kr.
Proof.
  intros D I src kr targets defs d qv Hok Hty Hall Hdefs Hcl Hq.
  unfold answer_ok in Hok. destruct (cols D src) as [ts|] eqn:Hcs; try discriminate.
  apply andb_true_iff in Hok as [Hkr Hok]. apply Nat.ltb_lt in Hkr.
  destruct (fires src kr targets defs []) as [fs Qs] eqn:Hfires.
  cbv beta iota zeta in Hok.
  match type of Hok with
  | context [refute ?f ?G ?l ?t] => destruct (refute f G l t) eqn:Hr; try discriminate
  end.
  clear Hok.
  set (G := ans_aenv ts (map (fun q : query => cols D (fst q)) Qs) (length Qs)) in *.
  destruct (Hty _ Hq) as [ts' [Hc' Hqt]]. simpl in Hc', Hqt. rewrite Hcs in Hc'. injection Hc' as <-.
  assert (Hqs : forallb q_simple Qs = true) by (eapply fires_simple; [exact Hfires | reflexivity]).
  assert (Hqsrc : forallb q_src Qs = true) by (eapply fires_qsrc; [exact Hfires | reflexivity]).
  set (V00 := fun a : atom => match a with AF 0 i => nth i qv VUnit | _ => VUnit end).
  (* query [k]'s witness: the first fact that answers it (a value of the column's type if none does) *)
  set (V0 := fun a : atom =>
              match a with
              | AF 0 i => nth i qv VUnit
              | AF (S k) i =>
                  match nth_error Qs k with
                  | Some q => match qwit V00 d q with
                              | Some (_, wv) => nth i wv VUnit
                              | None => match G (AF (S k) i) with Some t => ty_default t | None => VUnit end
                              end
                  | None => VUnit
                  end
              | _ => VUnit
              end).
  set (V := with_ex V0 d Qs).
  assert (HV0 : forall i, V0 (AF 0 i) = nth i qv VUnit) by reflexivity.
  assert (HVW : forall k q wv i, nth_error Qs k = Some q -> qwit V0 d q = Some (fst q, wv) ->
                  V0 (AF (S k) i) = nth i wv VUnit).
  { intros k q wv i Hk Hw. rewrite forallb_forall in Hqsrc.
    rewrite (qwit_src V0 V00 d q (Hqsrc q (nth_error_In _ _ Hk)) (fun i => eq_refl)) in Hw.
    unfold V0. cbv beta iota. rewrite Hk. cbv beta iota. rewrite Hw. reflexivity. }
  assert (HVt : vtyped G V).
  { intros a t Ha. pose proof Ha as Ha0. unfold G, ans_aenv in Ha.
    destruct a as [x | j i | i | x | k]; try discriminate.
    - destruct j as [|k]; simpl in Ha.
      + unfold V, with_ex, V0. eapply check_values_nth; eauto.
      + unfold V, with_ex. cbv beta iota. unfold V0. cbv beta iota.
        unfold wit_ty in Ha. rewrite nth_error_map in Ha.
        destruct (nth_error Qs k) as [[x args]|] eqn:Hk; simpl in Ha; [| discriminate].
        destruct (cols D x) as [cs|] eqn:Hc; rewrite ?Hc in Ha; [| discriminate].
        destruct (nth_error cs i) as [t'|] eqn:Hi; rewrite ?Hi in Ha; [| discriminate].
        destruct (base_ty t') eqn:Hb; rewrite ?Hb in Ha; [| discriminate]. injection Ha as <-.
        destruct (qwit V00 d (x, args)) as [[x' wv]|] eqn:Hw.
        * destruct (qwit_in _ _ _ _ Hw) as [Hin Hx]. simpl in Hx. subst x'.
          destruct (Hty _ Hin) as [ts' [Hc' Hcv]]. simpl in Hc', Hcv. rewrite Hc in Hc'. injection Hc' as <-.
          eapply check_values_nth; eauto.
        * rewrite Ha0. apply ty_default_ok. exact Hb.
    - destruct (Nat.ltb k (length Qs)) eqn:Ek; try discriminate. injection Ha as <-.
      apply Nat.ltb_lt in Ek. unfold V, with_ex.
      destruct (nth_error Qs k) eqn:Eq; [reflexivity | apply nth_error_None in Eq; lia]. }
  destruct (gf_dec V (answer_goal G fs) (answer_goal_def G V fs HVt)) as [Hg | Hng].
  - destruct (answer_goal_holds _ _ _ Hg) as [[[ra ko] cs] [Hin Hgc]]. simpl in Hgc.
    apply gconds_holds in Hgc.
    destruct (fires_spec _ _ _ _ _ _ _ Hfires) as [_ Hfs].
    destruct (Hfs _ _ _ Hin) as [Hra [Ht [Qa [Qb [Hfire HQ]]]]].
    destruct (fire_sound D src kr ko ra Qa cs Qb Qs d qv V0 ts Hfire HQ (Hdefs _ Hra) Hcs Hkr
                (fun f => Hcl ra f Hra) Hty Hq Hqt HV0 HVW Hgc) as [hv [Hhv Hk]].
    exists (head ra), ko, hv. split; [exact Ht | split; [exact Hhv | exact Hk]].
  - exfalso. apply (refute_sound _ _ V [] _ HVt Hr); [constructor |].
    apply Forall_app. split; [| constructor; [exact Hng | constructor]].
    apply Forall_app. split; [| apply Forall_app; split].
    + apply Forall_forall. intros h Hh. apply in_map_iff in Hh as [pr [<- Hpr]].
      apply props_of_In in Hpr.
      eapply pf_hyp_sound; [| exact (Hall _ Hq pr Hpr)].
      apply (col_agrees V (AF 0) (pvars pr) qv 0). intros i. reflexivity.
    + apply (inst_query_hyps_hold V0 d _ [qv] Qs); [| exact Hqs].
      intros j r ps Hj. destruct j as [|j]; simpl in Hj; [| destruct j; discriminate].
      injection Hj as <- <-. simpl. split; [exact Hq |].
      split; [rewrite length_map; apply check_values_length; exact Hqt | intros i; reflexivity].
    + apply cover_hyps_hold. exact Hqs.
Qed.

(** ** Every tick *)

Definition answers_ok (p : prog) (I : props) (A : list (rel * nat * list (rel * nat))) : bool :=
  forallb (fun a => match a with (src, kr, targets) => answer_ok (decls p) I src kr targets (concat (strata p)) end) A.

(** In a tick that runs, every declared [answers src(k) by ...] holds: each
    [src] fact of the tick's facts [d] (what [run_strata] computes; inputs
    included) has a target fact of the same tick agreeing on the named
    columns. Output facts of the tick are exactly the [out] the tick sends. *)
Theorem tick_answers : forall fuel p I st inp st' out A,
  wf_prog p = true -> props_ok p I = true ->
  db_ok (decls p) st -> db_ok (decls p) inp ->
  (forall f, In f st -> inv_fact I (in_db st) f) ->
  (forall f, In f inp -> inv_fact I (in_db inp) f) ->
  answers_ok p I A = true ->
  tick fuel p st inp = Some (st', out) ->
  exists d, run_strata fuel (strata p) (add_facts inp st) = Some d /\
            (forall f, In f inp -> In f d) /\
            (forall f, In f out <-> In f d /\ has_role (decls p) Output f = true) /\
            forall src kr targets qv, In (src, kr, targets) A -> In (src, qv) d ->
              exists t ko hv, In (t, ko) targets /\ In (t, hv) d /\ nth_error hv ko = nth_error qv kr.
Proof.
  intros fuel p I st inp st' out A Hwf Hok Hst Hinp Hist Hiinp HA Ht.
  rewrite tick_eq in Ht.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|] eqn:Hr; try discriminate.
  injection Ht as _ Hout.
  destruct (tick_model_inv fuel p I st inp d Hwf Hok Hst Hinp Hist Hiinp Hr) as [Hd Hall].
  assert (Hm : strata_model (strata p) (in_db (add_facts inp st)) (in_db d))
    by (eapply run_strata_model; eauto using wf_strata_ok).
  exists d. split; [reflexivity | split; [| split]].
  - intros f Hf. apply (strata_model_sub _ _ _ Hm). apply add_facts_in. exact Hf.
  - intros f. rewrite <- Hout, outputs_eq. apply filter_In.
  - intros src kr targets qv Hin Hq.
    unfold answers_ok in HA. rewrite forallb_forall in HA. specialize (HA _ Hin). simpl in HA.
    eapply answer_sound; [exact HA | apply typed_db, Hd | exact Hall | apply wf_defs, Hwf | | exact Hq].
    intros rq f Hrq Hc. exact (strata_closed _ _ _ Hm (wf_strat p Hwf) rq f Hrq Hc).
Qed.

(** Every tick of every run ([Platform.reach_ev]: any sequence of events
    from [init]), with the hypotheses the compiler discharges: the program
    checks, the initial facts (well typed, meeting the properties), and
    [answers_ok] (through [Cache.answers_ok_c_sound]). *)
Theorem reach_answers : forall fuel p S U init A st ev st' out,
  let I := (platform_props_for (decls p) ++ contract S ++ U)%list in
  wf_prog p = true -> props_ok p I = true -> no_input_props (decls p) U = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  answers_ok p I A = true ->
  reach_ev fuel p S init st -> tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
  exists d, run_strata fuel (strata p) (add_facts (inputs_of (decls p) S ev) st) = Some d /\
            (forall f, In f (inputs_of (decls p) S ev) -> In f d) /\
            (forall f, In f out <-> In f d /\ has_role (decls p) Output f = true) /\
            forall src kr targets qv, In (src, kr, targets) A -> In (src, qv) d ->
              exists t ko hv, In (t, ko) targets /\ In (t, hv) d /\ nth_error hv ko = nth_error qv kr.
Proof.
  intros fuel p S U init A st ev st' out I Hwf Hok HU Hdb Hinit HA Hr Ht.
  destruct (reach_ev_props fuel p S U init st Hwf Hok HU Hdb Hinit Hr) as [Hst Hinv].
  exact (tick_answers fuel p I st _ st' out A Hwf Hok Hst (inputs_db_ok _ S ev) Hinv
           (fun f Hf => inputs_inv _ S U ev f HU Hf) HA Ht).
Qed.
