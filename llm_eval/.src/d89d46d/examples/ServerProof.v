(** * Proving an outcome for all inputs.

    The static server in [Examples.v] leaves a POST to an existing page
    unanswered. The runtime monitor catches that on a concrete run. We then fix
    the server with a 405 rule and prove, for every state and every input batch
    (and so for every run), that each request gets exactly one response. *)

From Stdlib Require Import ZArith String List Bool.
From OC Require Import Types Expr Rules Safety Semantics Outcomes.
From OC.Examples Require Import Examples.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

(** The monitor flags the bug on the run from [Examples.v]. *)
Example monitor_catches_missing_response :
  match tick 10 server pages server_inputs with
  | Some (_, out) => answers_check server_inputs out "request" [0] "response" [0]
  | None => true
  end = false
  := eq_refl.

(* response(id, 405, "") :- request(id, m, p), guard not (m == "GET"), has_page(p). *)
Definition r_405 :=
  mkRule "response" [var "id"; int 405; str ""] Now
    [ LPos "request" [PVar "id"; PVar "m"; PVar "p"];
      LGuard (EUn ONot (EBin OEq (var "m") (str "GET")));
      LPos "has_page" [PVar "p"] ].

Definition server2 : prog :=
  mkProg server_decls [[r_has_page]; [r_ok; r_404; r_405]] [r_keep_pages].

Example server2_wf : wf_prog server2 = true := eq_refl.

Example server2_run :
  match tick 10 server2 pages server_inputs with
  | Some (_, out) => answers_check server_inputs out "request" [0] "response" [0]
                     && key_check out "response" [0]
  | None => false
  end = true
  := eq_refl.

(** ** What each rule means *)

Lemma value_eqb_false : forall a b, value_eqb a b = false -> a <> b.
Proof. intros a b H ->. rewrite value_eqb_refl in H. discriminate. Qed.

Lemma value_eqb_neq : forall a b, a <> b -> value_eqb a b = false.
Proof. intros a b H. unfold value_eqb. destruct (value_eq_dec a b); congruence. Qed.

Ltac decomp :=
  repeat match goal with
  | H : holds _ _ _ |- _ => simpl in H
  | H : pmatch _ _ _ |- _ => simpl in H
  | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
  | H : Forall _ [] |- _ => clear H
  | H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H
  | H : Forall2 _ [] _ |- _ => inversion H; subst; clear H
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  | H : True |- _ => clear H
  end.

Ltac use_lookups :=
  repeat match goal with
  | H : Some _ = Some _ |- _ => injection H as H; subst
  | H : lookup ?s ?x = Some _, H' : lookup ?s ?x = Some _ |- _ =>
      tryif constr_eq H H' then fail else rewrite H in H'
  | H : lookup ?s ?x = Some _, H' : context [lookup ?s ?x] |- _ =>
      tryif constr_eq H H' then fail else (rewrite H in H'; simpl in H')
  | H : value_eqb _ _ = true |- _ => apply value_eqb_eq in H; subst
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : value_eqb _ _ = false |- _ => apply value_eqb_false in H
  end.

Ltac build_body :=
  repeat match goal with
  | |- Forall _ (_ :: _) => constructor
  | |- Forall _ [] => constructor
  | |- Forall2 _ (_ :: _) _ => constructor
  | |- Forall2 _ [] _ => constructor
  | |- holds _ _ (LPos _ _) => cbn -[value_eqb]; eexists; split; [eassumption |]
  | |- pmatch _ _ _ => cbn -[value_eqb]; first [reflexivity | exact I]
  end.

Lemma cons_has_page : forall P f, consequence P r_has_page f <->
  exists p b, P ("page", [p; b]) /\ f = ("has_page", [p]).
Proof.
  intros P f. split.
  - intros [s [vs [Hall [Hvs ->]]]]. unfold r_has_page, mkRule, consequence, plain_consequence, var in *. simpl in *.
    decomp. use_lookups. eauto.
  - intros (p & b & Hp & ->).
    exists [("p", p)], [p]. unfold r_has_page, mkRule, consequence, plain_consequence, var. repeat split; cbn [body head_args]; build_body.
Qed.

Lemma cons_ok : forall P f, consequence P r_ok f <->
  exists id m p b, P ("request", [id; m; p]) /\ m = VStr "GET" /\
                   P ("page", [p; b]) /\ f = ("response", [id; VInt 200; b]).
Proof.
  intros P f. split.
  - intros [s [vs [Hall [Hvs ->]]]]. unfold r_ok, mkRule, consequence, plain_consequence, var, int, str in *. simpl in *.
    decomp. use_lookups. do 4 eexists. eauto.
  - intros (id & m & p & b & Hq & -> & Hp & ->).
    exists [("id", id); ("m", VStr "GET"); ("p", p); ("b", b)], [id; VInt 200; b].
    unfold r_ok, mkRule, consequence, plain_consequence, var, int, str. repeat split; cbn [body head_args]; build_body.
    cbn -[value_eqb]. rewrite value_eqb_refl. reflexivity.
Qed.

Lemma cons_404 : forall P f, consequence P r_404 f <->
  exists id m p, P ("request", [id; m; p]) /\ ~ P ("has_page", [p]) /\
                 f = ("response", [id; VInt 404; VStr ""]).
Proof.
  intros P f. split.
  - intros [s [vs [Hall [Hvs ->]]]]. unfold r_404, mkRule, consequence, plain_consequence, var, int, str in *. simpl in *.
    decomp. use_lookups. do 3 eexists. split; [eassumption |]. split; [| reflexivity].
    intros Hp.
    match goal with
    | Hn : ~ (exists vs, _ /\ Forall2 _ [PVar "p"] vs), Hl : lookup _ "p" = Some _ |- _ =>
        apply Hn; eexists; split; [exact Hp | constructor; [exact Hl | constructor]]
    end.
  - intros (id & m & p & Hq & Hn & ->).
    exists [("id", id); ("m", m); ("p", p)], [id; VInt 404; VStr ""].
    unfold r_404, mkRule, consequence, plain_consequence, var, int, str. repeat split; cbn [body head_args]; build_body.
    cbn. intros [vs [Hv Hm]]. decomp. cbn in *. use_lookups. contradiction.
Qed.

Lemma cons_405 : forall P f, consequence P r_405 f <->
  exists id m p, P ("request", [id; m; p]) /\ m <> VStr "GET" /\
                 P ("has_page", [p]) /\ f = ("response", [id; VInt 405; VStr ""]).
Proof.
  intros P f. split.
  - intros [s [vs [Hall [Hvs ->]]]]. unfold r_405, mkRule, consequence, plain_consequence, var, int, str in *. simpl in *.
    decomp. use_lookups. do 3 eexists. eauto.
  - intros (id & m & p & Hq & Hm & Hp & ->).
    exists [("id", id); ("m", m); ("p", p)], [id; VInt 405; VStr ""].
    unfold r_405, mkRule, consequence, plain_consequence, var, int, str. repeat split; cbn [body head_args]; build_body.
    cbn -[value_eqb]. rewrite (value_eqb_neq _ _ Hm). reflexivity.
Qed.

Lemma cons_keep : forall P f, consequence P r_keep_pages f <->
  exists p b, P ("page", [p; b]) /\ f = ("page", [p; b]).
Proof.
  intros P f. split.
  - intros [s [vs [Hall [Hvs ->]]]]. unfold r_keep_pages, mkRule, consequence, plain_consequence, var in *. simpl in *.
    decomp. use_lookups. eauto.
  - intros (p & b & Hp & ->).
    exists [("p", p); ("b", b)], [p; b]. unfold r_keep_pages, mkRule, consequence, plain_consequence, var. repeat split; cbn [body head_args]; build_body.
Qed.

(** ** The model of one tick *)

Lemma input_rel : forall f, has_role server_decls Input f = true -> fst f = "request".
Proof.
  intros [r vs] H. unfold has_role, find_decl in H. cbn -[String.eqb] in H. simpl.
  destruct (String.eqb "request" r) eqn:E1; [apply String.eqb_eq in E1; auto |].
  destruct (String.eqb "page" r); cbn -[String.eqb] in H; [discriminate H |].
  destruct (String.eqb "has_page" r); cbn -[String.eqb] in H; [discriminate H |].
  destruct (String.eqb "response" r); cbn -[String.eqb] in H; discriminate H.
Qed.

Lemma state_rel : forall f, has_role server_decls State f = true -> fst f = "page".
Proof.
  intros [r vs] H. unfold has_role, find_decl in H. cbn -[String.eqb] in H. simpl.
  destruct (String.eqb "request" r); cbn -[String.eqb] in H; [discriminate H |].
  destruct (String.eqb "page" r) eqn:E2; [apply String.eqb_eq in E2; auto |].
  destruct (String.eqb "has_page" r); cbn -[String.eqb] in H; [discriminate H |].
  destruct (String.eqb "response" r); cbn -[String.eqb] in H; discriminate H.
Qed.

Definition input_ok (inp : db) : Prop :=
  (forall f, In f inp -> has_role server_decls Input f = true) /\
  db_ok server_decls inp /\ key_holds (in_db inp) "request" [0].

Definition state_ok (st : db) : Prop :=
  (forall f, In f st -> has_role server_decls State f = true) /\
  db_ok server_decls st /\ key_holds (in_db st) "page" [0].

Lemma server2_model : forall st inp st' out,
  (forall f, In f inp -> has_role server_decls Input f = true) ->
  (forall f, In f st -> has_role server_decls State f = true) ->
  tick_spec server2 st inp st' out ->
  exists M2,
    (forall vs, M2 ("request", vs) <-> In ("request", vs) inp) /\
    (forall vs, M2 ("page", vs) <-> In ("page", vs) st) /\
    (forall p, M2 ("has_page", [p]) <-> exists b, In ("page", [p; b]) st) /\
    (forall vs, In ("response", vs) out <->
                exists r, In r [r_ok; r_404; r_405] /\ consequence M2 r ("response", vs)) /\
    (forall f, In f st' <-> consequence M2 r_keep_pages f).
Proof.
  intros st inp st' out Hir Hsr [M [Hm [Hout Hnext]]].
  inversion Hm as [| s1 ss1 B1 M1 M' Hlm1 Hm2]; subst.
  inversion Hm2 as [| s2 ss2 B2 M2 M'' Hlm2 Hm3]; subst.
  inversion Hm3 as [B3 M3 Hsame |]; subst.
  pose proof (wf_strata_ok server2 eq_refl) as Hs.
  inversion Hs as [| x1 y1 [_ Hfz1] Hs']; inversion Hs' as [| x2 y2 [_ Hfz2] _]; subst.
  assert (HB_req : forall vs, In ("request", vs) inp \/ In ("request", vs) st ->
                              In ("request", vs) inp).
  { intros vs [H | H]; auto. apply Hsr, state_rel in H. discriminate. }
  assert (HB_page : forall vs, In ("page", vs) inp \/ In ("page", vs) st ->
                               In ("page", vs) st).
  { intros vs [H | H]; auto. apply Hir, input_rel in H. discriminate. }
  assert (HB_other : forall r vs, r <> "request" -> r <> "page" ->
                                  ~ (In (r, vs) inp \/ In (r, vs) st)).
  { intros r vs H1 H2 [H | H].
    - apply Hir, input_rel in H. auto.
    - apply Hsr, state_rel in H. auto. }
  assert (HM1 : forall f, fst f <> "has_page" ->
                          (M1 f <-> In f inp \/ In f st)).
  { intros f Hf. apply (lm_frame [r_has_page] (fun f => In f inp \/ In f st) M1 f Hlm1).
    simpl. intros [H | []]. auto. }
  assert (HM2 : forall f, fst f <> "response" -> (M2 f <-> M1 f)).
  { intros f Hf. apply (lm_frame [r_ok; r_404; r_405] M1 M2 f Hlm2).
    simpl. intros [H | [H | [H | []]]]; auto. }
  exists M2. repeat split.
  - intros H. apply HB_req. apply (HM1 ("request", vs)); [discriminate |].
    apply (HM2 ("request", vs)); [discriminate | auto].
  - intros H. apply (HM2 ("request", vs)); [discriminate |].
    apply (HM1 ("request", vs)); [discriminate | auto].
  - intros H. apply HB_page. apply (HM1 ("page", vs)); [discriminate |].
    apply (HM2 ("page", vs)); [discriminate | auto].
  - intros H. apply (HM2 ("page", vs)); [discriminate |].
    apply (HM1 ("page", vs)); [discriminate | auto].
  - intros H. apply (HM2 ("has_page", [p])) in H; [| discriminate].
    apply (lm_derived _ _ _ _ Hfz1 Hlm1) in H; [| apply HB_other; discriminate].
    destruct H as [r [[<- | []] Hc]].
    apply cons_has_page in Hc as (p' & b & Hp & Heq). injection Heq as Heq. subst p'.
    exists b. apply HB_page. apply (HM1 ("page", [p; b])); [discriminate | auto].
  - intros [b Hb]. apply (HM2 ("has_page", [p])); [discriminate |].
    apply (lm_derived _ _ _ _ Hfz1 Hlm1); [apply HB_other; discriminate |].
    exists r_has_page. split; [left; auto |]. apply cons_has_page.
    exists p, b. split; auto. apply (HM1 ("page", [p; b])); [discriminate | auto].
  - intros H. apply Hout in H as [H _]. apply (Hsame ("response", vs)) in H.
    apply (lm_derived _ _ _ _ Hfz2 Hlm2) in H; auto.
    rewrite (HM1 ("response", vs)) by discriminate. apply HB_other; discriminate.
  - intros H. apply Hout. split; [| reflexivity]. apply (Hsame ("response", vs)).
    apply (lm_derived _ _ _ _ Hfz2 Hlm2); auto.
    rewrite (HM1 ("response", vs)) by discriminate. apply HB_other; discriminate.
  - intros H. apply Hnext in H as [r [[<- | []] Hc]].
    eapply consequence_transfer; [| | | exact Hc]; intros; try apply Hsame; auto; symmetry; apply Hsame.
  - intros Hc. apply Hnext. exists r_keep_pages. split; [left; auto |].
    eapply consequence_transfer; [| | | exact Hc]; intros; try apply Hsame; auto; symmetry; apply Hsame.
Qed.

Lemma page_dec : forall (st : db) p,
  {exists b, In ("page", [p; b]) st} + {~ exists b, In ("page", [p; b]) st}.
Proof.
  intros st p.
  destruct (existsb (fun f => match f with
                              | (r, [p'; _]) => String.eqb r "page" && value_eqb p' p
                              | _ => false
                              end) st) eqn:E.
  - left. apply existsb_exists in E as [[r vs] [Hin Hm]].
    destruct vs as [|p' [|b [|x vs]]]; try discriminate.
    apply andb_true_iff in Hm as [Hr Hp].
    apply String.eqb_eq in Hr. apply value_eqb_eq in Hp. subst. eauto.
  - right. intros [b Hb].
    assert (existsb (fun f => match f with
                              | (r, [p'; _]) => String.eqb r "page" && value_eqb p' p
                              | _ => false
                              end) st = true).
    { apply existsb_exists. exists ("page", [p; b]). split; auto.
      simpl. rewrite value_eqb_refl. reflexivity. }
    congruence.
Qed.

(** ** The theorem: every request is answered exactly once *)

Theorem server2_exactly_one : forall st inp st' out,
  input_ok inp -> state_ok st -> tick_spec server2 st inp st' out ->
  answers_holds (in_db inp) (in_db out) "request" [0] "response" [0] /\
  key_holds (in_db out) "response" [0].
Proof.
  intros st inp st' out [Hir [Hok Hrk]] [Hsr [_ Hpk]] Hspec.
  destruct (server2_model st inp st' out Hir Hsr Hspec)
    as [M2 [Hreq [Hpage [Hhp [Hresp _]]]]].
  unfold in_db in *. split.
  - (* every request gets a response *)
    intros vs Hvs.
    destruct (Hok _ Hvs) as [ts [Hcols Hcv]]. simpl in Hcols.
    injection Hcols as <-.
    destruct vs as [|id [|m [|p [|x rest]]]]; simpl in Hcv;
      repeat rewrite andb_false_r in Hcv; try discriminate.
    destruct (page_dec st p) as [[b Hb] | Hnb].
    + destruct (value_eq_dec m (VStr "GET")) as [-> | Hm].
      * exists [id; VInt 200; b]. split; [| reflexivity].
        apply Hresp. exists r_ok. split; [simpl; auto |].
        apply cons_ok. exists id, (VStr "GET"), p, b.
        repeat split; [apply Hreq | apply Hpage]; auto.
      * exists [id; VInt 405; VStr ""]. split; [| reflexivity].
        apply Hresp. exists r_405. split; [simpl; auto |].
        apply cons_405. exists id, m, p.
        repeat split; auto; [apply Hreq | apply Hhp]; eauto.
    + exists [id; VInt 404; VStr ""]. split; [| reflexivity].
      apply Hresp. exists r_404. split; [simpl; auto |].
      apply cons_404. exists id, m, p.
      split; [apply Hreq; auto |]. split; [| reflexivity].
      intros H. apply Hhp in H. contradiction.
  - (* and at most one *)
    assert (Hc : forall vs, In ("response", vs) out ->
      exists id m p, In ("request", [id; m; p]) inp /\
        ((m = VStr "GET" /\ exists b, In ("page", [p; b]) st /\ vs = [id; VInt 200; b]) \/
         ((~ exists b, In ("page", [p; b]) st) /\ vs = [id; VInt 404; VStr ""]) \/
         (m <> VStr "GET" /\ (exists b, In ("page", [p; b]) st) /\
          vs = [id; VInt 405; VStr ""]))).
    { intros vs H. apply Hresp in H as [r [Hr Hcons]].
      destruct Hr as [<- | [<- | [<- | []]]].
      - apply cons_ok in Hcons as (id & m & p & b & Hq & Hm & Hp & Heq).
        injection Heq as ->. exists id, m, p.
        split; [apply Hreq; auto |]. left. split; auto. exists b. split; auto.
        apply Hpage; auto.
      - apply cons_404 in Hcons as (id & m & p & Hq & Hn & Heq).
        injection Heq as ->. exists id, m, p.
        split; [apply Hreq; auto |]. right. left. split; auto.
        intros Hb. apply Hn, Hhp, Hb.
      - apply cons_405 in Hcons as (id & m & p & Hq & Hm & Hp & Heq).
        injection Heq as ->. exists id, m, p.
        split; [apply Hreq; auto |]. right. right. split; auto. split; auto.
        apply Hhp; auto. }
    intros vs1 vs2 H1 H2 Hp.
    destruct (Hc vs1 H1) as (id1 & m1 & p1 & Hq1 &
      [[Hm1 [b1 [Hb1 ->]]] | [[Hn1 ->] | [Hm1 [[b1 Hb1] ->]]]]);
    destruct (Hc vs2 H2) as (id2 & m2 & p2 & Hq2 &
      [[Hm2 [b2 [Hb2 ->]]] | [[Hn2 ->] | [Hm2 [[b2 Hb2] ->]]]]);
    simpl in Hp; injection Hp as Hid; subst id2;
    assert (Hrq : [id1; m1; p1] = [id1; m2; p2]) by (apply Hrk; auto);
    injection Hrq as Hm Hpp; subst m2 p2;
    try reflexivity; try congruence; try (exfalso; eauto; fail).
    assert (Hbb : [p1; b1] = [p1; b2]) by (apply Hpk; auto).
    injection Hbb as Hbb. subst. reflexivity.
Qed.

(** ** ... on every run *)

Lemma server2_state_stable : forall st inp st' out,
  input_ok inp -> state_ok st -> tick_spec server2 st inp st' out ->
  forall f, In f st' <-> In f st.
Proof.
  intros st inp st' out [Hir _] [Hsr [Hst _]] Hspec f.
  destruct (server2_model st inp st' out Hir Hsr Hspec)
    as [M2 [_ [Hpage [_ [_ Hnext]]]]].
  rewrite Hnext, cons_keep. split.
  - intros (p & b & Hp & ->). apply Hpage. auto.
  - intros Hf. pose proof (state_rel f (Hsr f Hf)) as Hr.
    destruct (Hst f Hf) as [ts [Hcols Hcv]]. destruct f as [r vs].
    simpl in Hr. subst r. simpl in Hcols. injection Hcols as <-.
    destruct vs as [|p [|b [|x rest]]]; simpl in Hcv;
      repeat rewrite andb_false_r in Hcv; try discriminate.
    exists p, b. split; auto. apply Hpage. auto.
Qed.

Theorem server2_always_answers : forall init st,
  state_ok init -> reachable server2 input_ok init st ->
  forall inp st' out, input_ok inp -> tick_spec server2 st inp st' out ->
  answers_holds (in_db inp) (in_db out) "request" [0] "response" [0] /\
  key_holds (in_db out) "response" [0].
Proof.
  intros init st Hinit Hreach.
  assert (Hst : state_ok st).
  { apply (invariant_principle server2 input_ok init state_ok Hinit); auto.
    intros s i s' o Hs Hi Ht.
    pose proof (server2_state_stable s i s' o Hi Hs Ht) as Heq.
    destruct Hs as [Hr [Hok Hk]]. repeat split.
    - intros f Hf. apply Hr, Heq, Hf.
    - intros f Hf. apply Hok, Heq, Hf.
    - intros vs1 vs2 H1 H2 Hp. apply Hk; auto; apply Heq; auto. }
  intros inp st' out Hinp Ht. eapply server2_exactly_one; eauto.
Qed.
