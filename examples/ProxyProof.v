(** * Across-tick provenance for the reverse proxy.
    Every response belongs to a previously forwarded request, for any
    sequence of typed input batches. No fairness, clock or upstream response
    assumption is needed for this safety property. *)
From Stdlib Require Import String List.
From OC Require Import Types Expr Rules Safety Semantics Props Temporal Static.
From OC.Examples Require Import Examples.
Import ListNotations.
Open Scope string_scope.

Definition proxy_inv : props :=
  [("response", mkProp ["id"; "status"; "body"]
      (PfAtom "pending" [PVar "id"]))].

Definition proxy_next_prop : prop :=
  mkProp ["id"]
      (PfOr (PfAtom "pending" [PVar "id"])
            (PfAtom "forward" [PWild; PVar "id"; PWild; PWild])).

Definition proxy_next : props := [("pending", proxy_next_prop)].

Example proxy_inv_checked : props_ok proxy proxy_inv = true.
Proof. vm_compute. reflexivity. Qed.

Example proxy_next_checked : next_ok proxy proxy_inv proxy_next = true.
Proof. vm_compute. reflexivity. Qed.

Definition was_forwarded (history : list db) (id : value) : Prop :=
  exists out u m path, In out history /\ In ("forward", [u; id; m; path]) out.

Definition proxy_inputs (inp : db) : Prop :=
  db_ok proxy_decls inp /\ forall f, In f inp -> has_role proxy_decls Input f = true.

Lemma proxy_base_inv : forall d role,
  (role = Input \/ role = State) ->
  (forall f, In f d -> has_role proxy_decls role f = true) ->
  forall f, In f d -> inv_fact proxy_inv (in_db d) f.
Proof.
  intros d ro Hro Hrole [r vs] Hf pr Hpr.
  destruct Hpr as [Hpr|[]]. inversion Hpr; subst r pr.
  specialize (Hrole ("response", vs) Hf).
  destruct Hro as [-> | ->]; discriminate.
Qed.

Lemma id_match : forall E id vs,
  lookup E "id" = Some id -> Forall2 (pmatch E) [PVar "id"] vs -> vs = [id].
Proof.
  intros E id vs HE Hm.
  inversion Hm as [|p v ps tail Hp Htail]; subst.
  inversion Htail; subst. cbn [pmatch] in Hp.
  rewrite HE in Hp. injection Hp as <-. reflexivity.
Qed.

Lemma forward_match : forall E id vs,
  lookup E "id" = Some id ->
  Forall2 (pmatch E) [PWild; PVar "id"; PWild; PWild] vs ->
  exists u m path, vs = [u; id; m; path].
Proof.
  intros E id vs HE Hm.
  inversion Hm as [|p u ps tail Hu H1]; subst.
  inversion H1 as [|p j ps tail' Hj H2]; subst.
  inversion H2 as [|p m ps tail'' Hm' H3]; subst.
  inversion H3 as [|p path ps tail''' Hp H4]; subst.
  inversion H4; subst. cbn [pmatch] in Hj.
  rewrite HE in Hj. injection Hj as <-. do 3 eexists. reflexivity.
Qed.

Lemma proxy_tick_provenance : forall fuel st inp st' out,
  db_ok proxy_decls st ->
  (forall f, In f st -> has_role proxy_decls State f = true) ->
  proxy_inputs inp ->
  tick fuel proxy st inp = Some (st', out) ->
  (forall id, In ("pending", [id]) st' ->
    In ("pending", [id]) st \/ exists u m path, In ("forward", [u; id; m; path]) out) /\
  (forall id status body, In ("response", [id; status; body]) out ->
    In ("pending", [id]) st).
Proof.
  intros fuel st inp st' out Hst Hroles [Hi Hiroles] Ht.
  pose proof (proxy_base_inv st State (or_intror eq_refl) Hroles) as Hist.
  pose proof (proxy_base_inv inp Input (or_introl eq_refl) Hiroles) as Hiinp.
  destruct (tick_next fuel proxy proxy_inv proxy_next st inp st' out
    proxy_wf proxy_inv_checked proxy_next_checked Hst Hi Hist Hiinp Ht)
    as [d [Hd [_ [_ Hnext]]]].
  assert (Hmodel : strata_model (strata proxy) (in_db (add_facts inp st)) (in_db d)).
  { eapply run_strata_model; [apply wf_strata_ok, proxy_wf|exact Hd]. }
  assert (Hpending : forall vs, In ("pending", vs) d -> In ("pending", vs) st).
  { intros vs Hv. apply (proj2 (tick_fact_source proxy st inp d ("pending", vs)
      proxy_wf Hmodel Hiroles Hroles Hv)). reflexivity. }
  assert (Hout : forall f, In f out <-> In f d /\ has_role proxy_decls Output f = true).
  { pose proof Ht as T. rewrite tick_eq, Hd in T. injection T as _ E.
    rewrite <- E, outputs_eq. intros f. apply filter_In. }
  split.
  - intros id Hin.
    specialize (Hnext ("pending", [id]) Hin proxy_next_prop (or_introl eq_refl)).
    cbn [proxy_next_prop snd prop_holds pvars pbody combine pf_holds] in Hnext.
    destruct Hnext as [[vs [Hv Hm]]|[vs [Hv Hm]]].
    + apply (id_match [("id", id)] id vs eq_refl) in Hm. subst vs. left. apply Hpending, Hv.
    + destruct (forward_match [("id", id)] id vs eq_refl Hm) as [u [m [path ->]]].
      right. exists u, m, path. apply Hout. split; [exact Hv|reflexivity].
  - intros id status body Hin.
    destruct (tick_props fuel proxy proxy_inv st inp st' out proxy_wf proxy_inv_checked
      Hst Hi Hist Hiinp Ht) as [_ [d' [Hd' [Ho Hall]]]].
    rewrite Hd in Hd'. injection Hd' as <-.
    specialize (Hall ("response", [id; status; body]) (Ho _ Hin)
      (mkProp ["id"; "status"; "body"] (PfAtom "pending" [PVar "id"])) (or_introl eq_refl)).
    cbn [inv_fact prop_holds pvars pbody combine pf_holds] in Hall.
    destruct Hall as [vs [Hv Hm]].
    apply (id_match [("id", id); ("status", status); ("body", body)] id vs eq_refl) in Hm.
    subst vs. apply Hpending, Hv.
Qed.

Inductive proxy_run (fuel : nat) : list db -> db -> Prop :=
| proxy_start : proxy_run fuel [] []
| proxy_step : forall history st inp st' out,
    proxy_run fuel history st -> proxy_inputs inp ->
    tick fuel proxy st inp = Some (st', out) ->
    proxy_run fuel (out :: history) st'.

Theorem proxy_run_pending : forall fuel history st,
  proxy_run fuel history st ->
  db_ok proxy_decls st /\
  (forall f, In f st -> has_role proxy_decls State f = true) /\
  (forall id, In ("pending", [id]) st -> was_forwarded history id).
Proof.
  intros fuel history st Hr. induction Hr as [|history st inp st' out Hr IH Hi Ht].
  - split; [intros f H; inversion H|].
    split; intros f H; inversion H.
  - destruct IH as [Hs [Hroles Hpast]].
    destruct (tick_sound fuel proxy st inp st' out proxy_wf Hs (proj1 Hi) Ht)
      as [Hs' [_ [Hroles' _]]].
    split; [exact Hs'|]. split; [exact Hroles'|].
    intros id Hid.
    destruct (proj1 (proxy_tick_provenance fuel st inp st' out Hs Hroles Hi Ht) id Hid)
      as [Hold|[u [m [path Hforward]]]].
    + destruct (Hpast id Hold) as [old [u [m [path [Hhist Hforward]]]]].
      exists old, u, m, path. split; [right; exact Hhist|exact Hforward].
    + exists out, u, m, path. split; [left; reflexivity|exact Hforward].
Qed.

Theorem proxy_response_was_forwarded : forall fuel history st inp st' out id status body,
  proxy_run fuel history st -> proxy_inputs inp ->
  tick fuel proxy st inp = Some (st', out) ->
  In ("response", [id; status; body]) out -> was_forwarded history id.
Proof.
  intros fuel history st inp st' out id status body Hr Hi Ht Hresp.
  destruct (proxy_run_pending fuel history st Hr) as [Hs [Hroles Hpast]].
  apply Hpast.
  exact (proj2 (proxy_tick_provenance fuel st inp st' out Hs Hroles Hi Ht) id status body Hresp).
Qed.
