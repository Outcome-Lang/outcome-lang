(** * Demand: views evaluated only for the keys a tick asks about

    A view of the state (who is still playing in each lobby) is evaluated
    for every key whenever anything it reads changed, though a tick asks
    about one or two keys: the rules that read it are driven by the tick's
    events. [dm_prog] rewrites the program (a magic-set rewrite). A group
    [g] ([dgrp]) has
    - a relation [$m] of the keys asked about, with rules ([dg_asks]) from
      positive atoms of the rules that read the views;
    - copies [$n] of the views [h], each rule of [h] with [$m(k)] added,
      [k] the head's first argument, reading the group's copies of other
      views at the same key;
    and a rule that reads the views reads the group's copies instead, when
    each such atom's key is asked about under any solution of the rule's
    other positive atoms ([usable]). Views nothing reads any more are
    dropped.

    Which groups, where, and with which questions is a plan that no theorem
    trusts: [dm_ok] checks it. [tick_dm]: a checked plan's program has the
    program's ticks, on the same states and inputs. *)
From Stdlib Require Import ZArith String Ascii List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Incr GirGen GirIndex.
Import ListNotations.

(** ** The rewrite *)

(** The new relations' names start with ['$'], which no declared name does. *)
Definition dmname (x : rel) : bool :=
  match x with String c _ => Ascii.eqb c "$"%char | EmptyString => false end.

Record dgrp : Type := mk_dgrp {
  dg_m : rel;                    (* the keys asked about *)
  dg_ty : ty;
  dg_asks : list rule;
  dg_views : list (rel * rel)    (* each view and its copy, in the strata's order *)
}.

Definition dg_names (g : dgrp) : list rel := dg_m g :: map snd (dg_views g).

Definition latom (l : literal) : option (rel * list pat) :=
  match l with LPos x ps | LNeg x ps => Some (x, ps) | _ => None end.

Definition adom (V : list (rel * rel)) (x : rel) : bool := match lookup V x with Some _ => true | None => false end.
Definition sub_rel (V : list (rel * rel)) (x : rel) : rel := match lookup V x with Some y => y | None => x end.
Definition sub_lit (V : list (rel * rel)) (l : literal) : literal :=
  match l with LPos x ps => LPos (sub_rel V x) ps | LNeg x ps => LNeg (sub_rel V x) ps | _ => l end.

(** A view's rule in a group, with the copies [V] of the views before it. *)
Definition vkey (r : rule) : pat := match head_args r with EVar k :: _ => PVar k | _ => PWild end.
Definition vrule (m n : rel) (V : list (rel * rel)) (r : rule) : rule :=
  mkRuleA n (head_args r) (rwhen r) (LPos m [vkey r] :: map (sub_lit V) (body r)) (ragg r).

Definition vrules (ss : list (list rule)) (h : rel) : list rule := filter (fun r => String.eqb (head r) h) (concat ss).

Fixpoint vblock (ss0 : list (list rule)) (m : rel) (V vs : list (rel * rel)) : list (list rule) :=
  match vs with
  | [] => []
  | (h, n) :: vs' => map (vrule m n V) (vrules ss0 h) :: vblock ss0 m (V ++ [(h, n)]) vs'
  end.

Definition block (ss0 : list (list rule)) (g : dgrp) : list (list rule) :=
  dg_asks g :: vblock ss0 (dg_m g) [] (dg_views g).

(** The relations a rewritten rule may read as they are: not new, not dropped. *)
Definition rd_ok (Dr : list rel) (x : rel) : bool := negb (dmname x) && negb (mem x Dr).

(** An ask rule's pattern list covers an atom's, its variables renamed. *)
Fixpoint cov_pats (th : string -> string) (qs ps : list pat) : bool :=
  match qs, ps with
  | [], [] => true
  | q :: qs', p :: ps' =>
      match q, p with
      | PWild, _ => true
      | PVar v, PVar w => String.eqb (th v) w
      | PConst c, PConst c' => value_eqb c c'
      | _, _ => false
      end && cov_pats th qs' ps'
  | _, _ => false
  end.

Definition lit_cov (V : list (rel * rel)) (ls : list literal) (th : string -> string) (l : literal) : bool :=
  match l with
  | LPos x qs => negb (adom V x) &&
      existsb (fun l' => match l' with LPos y ps => String.eqb y x && cov_pats th qs ps | _ => false end) ls
  | _ => false
  end.

(** Under any solution of the body [ls], ask rule [a] derives the key that
    pattern [p] stands for. *)
Definition covers (V : list (rel * rel)) (a : rule) (ls : list literal) (p : pat) : bool :=
  match head_args a, p with
  | [EVar hv], PVar y => forallb (lit_cov V ls (fun v => if String.eqb v hv then y else v)) (body a)
  | [EConst c _], PConst c' => value_eqb c c' && forallb (lit_cov V ls (fun v => v)) (body a)
  | _, _ => false
  end.

Definition asked (g : dgrp) (ls : list literal) (ps : list pat) : bool :=
  match ps with p :: _ => existsb (fun a => covers (dg_views g) a ls p) (dg_asks g) | [] => false end.

Definition usable (Dr : list rel) (r : rule) (g : dgrp) : bool :=
  existsb (fun l => match latom l with Some (x, _) => adom (dg_views g) x | None => false end) (body r) &&
  forallb (fun l => match latom l with
                    | Some (x, ps) => if adom (dg_views g) x then asked g (body r) ps else rd_ok Dr x
                    | None => true end) (body r).

Definition osub (g : dgrp) (r : rule) : rule :=
  mkRuleA (head r) (head_args r) (rwhen r) (map (sub_lit (dg_views g)) (body r)) (ragg r).

(** A rule outside the groups, with the groups [pl] placed before it. *)
Definition drw (Dr : list rel) (pl : list dgrp) (r : rule) : rule :=
  match find (usable Dr r) pl with Some g => osub g r | None => r end.

Definition dropped (Dr : list rel) (s : list rule) : bool := forallb (fun r => mem (head r) Dr) s.

Definition pushg (pl gs : list dgrp) : list dgrp := fold_left (fun l g => g :: l) gs pl.

(** The strata: the plan's groups for each place, then the stratum there. *)
Fixpoint dm_strata (ss0 : list (list rule)) (Dr : list rel) (pl : list dgrp) (plan : list (list dgrp)) (ss : list (list rule))
    : list (list rule) :=
  let gs := hd [] plan in
  let pl' := pushg pl gs in
  flat_map (block ss0) gs ++
  match ss with
  | [] => []
  | s :: ss' => (if dropped Dr s then [] else [map (drw Dr pl') s]) ++ dm_strata ss0 Dr pl' (tl plan) ss'
  end.

(** All the groups, as the next rules see them. *)
Fixpoint dm_pl (pl : list dgrp) (plan : list (list dgrp)) (ss : list (list rule)) : list dgrp :=
  let pl' := pushg pl (hd [] plan) in
  match ss with [] => pl' | _ :: ss' => dm_pl pl' (tl plan) ss' end.

Definition dg_decls (D : list reldecl) (g : dgrp) : list reldecl :=
  mkDecl (dg_m g) [dg_ty g] Derived ::
  map (fun hn => mkDecl (snd hn) (match cols D (fst hn) with Some ts => ts | None => [] end) Derived) (dg_views g).

Definition dm_prog (p : prog) (Dr : list rel) (plan : list (list dgrp)) : prog :=
  let G := dm_pl [] plan (strata p) in
  mkProg (filter (fun d => negb (mem (rname d) Dr)) (decls p) ++ flat_map (dg_decls (decls p)) G)
         (dm_strata (strata p) Dr [] plan (strata p))
         (map (drw Dr G) (next_rules p)).

(** ** The check *)

Fixpoint nodupb (l : list rel) : bool := match l with [] => true | x :: l' => negb (mem x l') && nodupb l' end.

Definition ask_ok (Dr later : list rel) (m : rel) (a : rule) : bool :=
  String.eqb (head a) m && match ragg a with None => true | Some _ => false end &&
  forallb (fun x => rd_ok Dr x && negb (mem x later)) (body_rels (body a)).

Definition vrule_ok (Dr : list rel) (V : list (rel * rel)) (r : rule) : bool :=
  match head_args r with
  | EVar k :: _ =>
      forallb (fun l => match latom l with
                        | Some (x, ps) => if adom V x then match ps with PVar y :: _ => String.eqb y k | _ => false end
                                          else rd_ok Dr x
                        | None => true end) (body r)
  | _ => false
  end.

Fixpoint views_ok (ss0 : list (list rule)) (Dr pre later : list rel) (V vs : list (rel * rel)) : bool :=
  match vs with
  | [] => true
  | (h, n) :: vs' =>
      mem h pre && negb (mem h later) && negb (adom V h) &&
      forallb (fun s => negb (mem h (heads s)) || negb (reads_own s)) ss0 &&
      forallb (vrule_ok Dr V) (vrules ss0 h) && views_ok ss0 Dr pre later (V ++ [(h, n)]) vs'
  end.

Definition grp_ok (ss0 : list (list rule)) (Dr pre later : list rel) (pl : list dgrp) (g : dgrp) : bool :=
  forallb (ask_ok Dr later (dg_m g)) (dg_asks g) && views_ok ss0 Dr pre later [] (dg_views g) &&
  forallb dmname (dg_names g) && nodupb (dg_names g) &&
  forallb (fun n => negb (mem n (flat_map dg_names pl))) (dg_names g).

Fixpoint grps_ok (ss0 : list (list rule)) (Dr pre later : list rel) (pl gs : list dgrp) : bool :=
  match gs with [] => true | g :: gs' => grp_ok ss0 Dr pre later pl g && grps_ok ss0 Dr pre later (g :: pl) gs' end.

Definition orule_ok (Dr : list rel) (pl : list dgrp) (r : rule) : bool :=
  match find (usable Dr r) pl with Some _ => true | None => forallb (rd_ok Dr) (body_rels (body r)) end.

Definition stratum_ok (Dr : list rel) (pl : list dgrp) (s : list rule) : bool :=
  if dropped Dr s then negb (reads_own s)
  else forallb (fun r => negb (mem (head r) Dr) && orule_ok Dr pl r) s.

Fixpoint dm_ss_ok (ss0 : list (list rule)) (Dr : list rel) (pl : list dgrp) (plan : list (list dgrp)) (pre : list rel)
    (ss : list (list rule)) : bool :=
  let gs := hd [] plan in
  let pl' := pushg pl gs in
  grps_ok ss0 Dr pre (flat_map heads ss) pl gs &&
  match ss with
  | [] => true
  | s :: ss' => stratum_ok Dr pl' s && dm_ss_ok ss0 Dr pl' (tl plan) (pre ++ heads s) ss'
  end.

Definition dm_ok (p : prog) (Dr : list rel) (plan : list (list dgrp)) : bool :=
  wf_prog p && forallb (fun d => negb (dmname (rname d))) (decls p) &&
  forallb (fun x => negb (dmname x)) (flat_map heads (strata p)) && strata_sep (strata p) [] &&
  wf_prog (dm_prog p Dr plan) && dm_ss_ok (strata p) Dr [] plan [] (strata p) &&
  forallb (orule_ok Dr (dm_pl [] plan (strata p))) (next_rules p) &&
  forallb (fun x => match grole_of (decls p) x with Some Derived => true | _ => false end) Dr.

(** ** Literals and rules under the rewrite *)

(** The relations that are there as they were have the same facts. *)
Definition srel (Dr : list rel) (d' d : db) : Prop := forall f, rd_ok Dr (fst f) = true -> (In f d' <-> In f d).

(** The copies [V] hold their views' rows at the keys in [m]. *)
Definition vrel_ok (m : rel) (V : list (rel * rel)) (d' d : db) : Prop :=
  forall h n, lookup V h = Some n -> forall vs,
    In (n, vs) d' <-> In (h, vs) d /\ exists k r, vs = k :: r /\ In (m, [k]) d'.

Lemma lit_iff : forall Dr m V d' d s l, srel Dr d' d -> vrel_ok m V d' d ->
  (forall x ps, latom l = Some (x, ps) ->
     if adom V x then forall ws, Forall2 (pmatch s) ps ws -> exists k r, ws = k :: r /\ In (m, [k]) d'
     else rd_ok Dr x = true) ->
  (holds (in_db d') s (sub_lit V l) <-> holds (in_db d) s l).
Proof.
  intros Dr m V d' d s l HS HV Hl.
  assert (A : forall x ps, latom l = Some (x, ps) ->
    ((exists vs, in_db d' (sub_rel V x, vs) /\ Forall2 (pmatch s) ps vs) <->
     (exists vs, in_db d (x, vs) /\ Forall2 (pmatch s) ps vs))).
  { intros x ps Ha. specialize (Hl x ps Ha). unfold adom in Hl. unfold sub_rel, in_db.
    destruct (lookup V x) as [n|] eqn:E.
    - split; intros [ws [Hw Hm]]; exists ws; (split; [| exact Hm]).
      + exact (proj1 (proj1 (HV x n E ws) Hw)).
      + apply (HV x n E ws). split; [exact Hw | exact (Hl ws Hm)].
    - split; intros [ws [Hw Hm]]; exists ws; (split; [| exact Hm]); apply (HS (x, ws) Hl); exact Hw. }
  destruct l as [x ps | x ps | x e | e | x e]; cbn [sub_lit holds]; try reflexivity.
  - exact (A x ps eq_refl).
  - specialize (A x ps eq_refl). tauto.
Qed.

(** Rules with the same head and equivalent bodies derive the same facts. *)
Lemma consequence_env : forall P Q r r', head r = head r' -> head_args r = head_args r' -> ragg r = ragg r' ->
  (forall s, Forall (holds P s) (body r) <-> Forall (holds Q s) (body r')) ->
  forall f, consequence P r f <-> consequence Q r' f.
Proof.
  intros P Q r r' Hh Ha Hg Hb f. unfold consequence. rewrite <- Hg. destruct (ragg r) as [e|].
  - assert (G : forall k v, agg_group P r e k v <-> agg_group Q r' e k v).
    { intros k v. unfold agg_group. rewrite <- Ha. split; intros [s [H R]]; exists s; (split; [apply Hb; exact H | exact R]). }
    unfold agg_consequence. rewrite <- Hh.
    split; intros [k [l [[v Hv] [Hs [Hm Hf]]]]]; exists k, l;
      (split; [exists v; apply G; exact Hv |]); (split; [exact Hs |]); (split; [| exact Hf]);
      intros w; rewrite (Hm w); [| symmetry]; apply G.
  - unfold plain_consequence. rewrite <- Hh, <- Ha.
    split; intros [s [vs [H R]]]; exists s, vs; (split; [apply Hb; exact H | exact R]).
Qed.

Lemma Forall_map_iff : forall {A} (P Q : A -> Prop) (f : A -> A) l, (forall x, In x l -> (P (f x) <-> Q x)) ->
  (Forall P (map f l) <-> Forall Q l).
Proof.
  intros A P Q f l H. rewrite !Forall_forall. split; intros F x Hx.
  - apply (H x Hx), F, in_map, Hx.
  - apply in_map_iff in Hx as [y [<- Hy]]. apply (H y Hy), F, Hy.
Qed.

(** *** A view's rule in a group *)

Lemma vrule_body : forall Dr m n V d' d r k args s, srel Dr d' d -> vrel_ok m V d' d -> vrule_ok Dr V r = true ->
  head_args r = EVar k :: args ->
  (Forall (holds (in_db d') s) (body (vrule m n V r)) <->
   (exists kv, lookup s k = Some kv /\ In (m, [kv]) d') /\ Forall (holds (in_db d) s) (body r)).
Proof.
  intros Dr m n V d' d r k args s HS HV Hok Hk. unfold vrule_ok in Hok. rewrite Hk in Hok.
  cbn [vrule body]. unfold vkey. rewrite Hk, Forall_cons_iff.
  assert (M : holds (in_db d') s (LPos m [PVar k]) <-> exists kv, lookup s k = Some kv /\ In (m, [kv]) d').
  { cbn [holds]. split.
    - intros [vs [Hv Hm]]. inversion Hm as [|p v ps vs' Hp Hr]; subst. inversion Hr; subst. exists v. split; [exact Hp | exact Hv].
    - intros [kv [Hl Hin]]. exists [kv]. split; [exact Hin |]. constructor; [exact Hl | constructor]. }
  rewrite M.
  assert (B : (exists kv, lookup s k = Some kv /\ In (m, [kv]) d') ->
              (Forall (holds (in_db d') s) (map (sub_lit V) (body r)) <-> Forall (holds (in_db d) s) (body r))).
  { intros [kv [Hl Hin]]. apply Forall_map_iff. intros l Hlin. apply (lit_iff Dr m V d' d s l HS HV).
    intros x ps Ha. rewrite forallb_forall in Hok. specialize (Hok l Hlin). rewrite Ha in Hok.
    destruct (adom V x); [| exact Hok]. intros ws Hm.
    destruct ps as [|[y| |c] ps']; try discriminate. apply String.eqb_eq in Hok. subst y.
    inversion Hm as [|p v ps vs' Hp Hr]; subst. cbn in Hp. rewrite Hl in Hp. injection Hp as <-. eauto. }
  tauto.
Qed.

Lemma vrule_iff : forall Dr m n V d' d r h vs, srel Dr d' d -> vrel_ok m V d' d -> vrule_ok Dr V r = true -> head r = h ->
  (consequence (in_db d') (vrule m n V r) (n, vs) <->
   consequence (in_db d) r (h, vs) /\ exists k t, vs = k :: t /\ In (m, [k]) d').
Proof.
  intros Dr m n V d' d r h vs HS HV Hok Hh.
  destruct (head_args r) as [|[k| | | | | | | | | | | | | |] args] eqn:Hk;
    try (unfold vrule_ok in Hok; rewrite Hk in Hok; discriminate).
  pose proof (fun s => vrule_body Dr m n V d' d r k args s HS HV Hok Hk) as B.
  assert (EV : forall s us, eval_exprs s (EVar k :: args) = Some us -> exists kv t, lookup s k = Some kv /\ us = kv :: t).
  { intros s us E. cbn in E. destruct (lookup s k) as [kv|]; [| discriminate].
    destruct (eval_exprs s args) as [t|]; [| discriminate]. injection E as <-. eauto. }
  unfold consequence. change (ragg (vrule m n V r)) with (ragg r). destruct (ragg r) as [e|].
  - assert (G : forall K v, agg_group (in_db d') (vrule m n V r) e K v <->
                  agg_group (in_db d) r e K v /\ exists k0 t, K = k0 :: t /\ In (m, [k0]) d').
    { intros K v. unfold agg_group. change (head_args (vrule m n V r)) with (head_args r). rewrite Hk. split.
      - intros [s [Hb [He Hv]]]. apply B in Hb as [[kv [Hl Hin]] Hb]. split; [exists s; auto |].
        destruct (EV s K He) as [kv' [t [Hl' ->]]]. rewrite Hl in Hl'. injection Hl' as <-. eauto.
      - intros [[s [Hb [He Hv]]] [k0 [t [-> Hin]]]]. exists s. split; [| split; assumption]. apply B. split; [| exact Hb].
        destruct (EV s _ He) as [kv' [t' [Hl' E]]]. injection E as <- <-. eauto. }
    unfold agg_consequence. cbn [vrule head]. split.
    + intros [K [l [[v Hv] [Hs [Hm Hf]]]]]. injection Hf as ->.
      pose proof (proj1 (G K v) Hv) as [Hv1 [k0 [t [-> Hin]]]]. split; [| exists k0, (t ++ [list_to_value l]); auto].
      exists (k0 :: t), l. split; [eauto |]. split; [exact Hs |]. split; [| rewrite Hh; reflexivity].
      intros w. rewrite (Hm w), (G (k0 :: t) w). split; [tauto |]. intros H. split; [exact H | eauto].
    + intros [[K [l [[v Hv] [Hs [Hm Hf]]]]] [k0 [t [E Hin]]]]. injection Hf as _ ->.
      assert (HK : exists t', K = k0 :: t').
      { destruct Hv as [s [_ [He _]]]. rewrite Hk in He. destruct (EV s K He) as [kv [t' [_ ->]]]. cbn in E. injection E as -> _. eauto. }
      destruct HK as [t' ->]. exists (k0 :: t'), l.
      split; [exists v; apply G; split; [exact Hv | eauto] |]. split; [exact Hs |]. split; [| reflexivity].
      intros w. rewrite (Hm w), (G (k0 :: t') w). split; [intros H; split; [exact H | eauto] | tauto].
  - unfold plain_consequence. change (head_args (vrule m n V r)) with (head_args r). cbn [vrule head]. rewrite Hk. split.
    + intros [s [us [Hb [He Hf]]]]. injection Hf as ->. apply B in Hb as [[kv [Hl Hin]] Hb].
      destruct (EV s us He) as [kv' [t [Hl' ->]]]. rewrite Hl in Hl'. injection Hl' as <-.
      split; [exists s, (kv :: t); rewrite Hh; auto | eauto].
    + intros [[s [us [Hb [He Hf]]]] [k0 [t [E Hin]]]]. injection Hf as _ ->. exists s, us. split; [| auto].
      apply B. split; [| exact Hb]. destruct (EV s us He) as [kv' [t' [Hl' E']]]. rewrite E' in E. injection E as -> _. eauto.
Qed.

(** *** A rule that reads a group's copies *)

Lemma cov_pats_ok : forall th s s', (forall v, lookup s' v = lookup s (th v)) ->
  forall qs ps ws, cov_pats th qs ps = true -> Forall2 (pmatch s) ps ws -> Forall2 (pmatch s') qs ws.
Proof.
  intros th s s' Hs. induction qs as [|q qs IH]; intros ps ws Hc Hm; destruct ps as [|p ps]; try discriminate.
  - inversion Hm; subst. constructor.
  - cbn in Hc. apply andb_true_iff in Hc as [H1 H2]. inversion Hm as [|p0 w ps0 ws' Hp Hr]; subst.
    constructor; [| exact (IH ps ws' H2 Hr)].
    destruct q as [v| |c]; [| exact I |]; destruct p as [y| |c']; try discriminate; cbn in *.
    + apply String.eqb_eq in H1. rewrite Hs, H1. exact Hp.
    + apply value_eqb_eq in H1. congruence.
Qed.

Lemma covers_ok : forall V a ls p d s kv, covers V a ls p = true -> ragg a = None ->
  (forall x ps, In (LPos x ps) ls -> adom V x = false -> holds (in_db d) s (LPos x ps)) ->
  pmatch s p kv -> consequence (in_db d) a (head a, [kv]).
Proof.
  intros V a ls p d s kv Hc Hg Hls Hp. unfold covers in Hc.
  assert (B : forall th s', (forall v, lookup s' v = lookup s (th v)) -> forallb (lit_cov V ls th) (body a) = true ->
                Forall (holds (in_db d) s') (body a)).
  { intros th s' Hs H. rewrite forallb_forall in H. apply Forall_forall. intros l Hl. specialize (H l Hl).
    destruct l as [x qs | | | |]; try discriminate. cbn [lit_cov] in H. apply andb_true_iff in H as [Hx H].
    apply negb_true_iff in Hx. apply existsb_exists in H as [l' [Hl' H]]. destruct l' as [y ps | | | |]; try discriminate.
    apply andb_true_iff in H as [Hy H]. apply String.eqb_eq in Hy. subst y.
    destruct (Hls x ps Hl' Hx) as [ws [Hw Hm]]. exists ws. split; [exact Hw | exact (cov_pats_ok th s s' Hs qs ps ws H Hm)]. }
  unfold consequence. rewrite Hg. unfold plain_consequence.
  destruct (head_args a) as [|[hv|c t| | | | | | | | | | | | |] [|? ?]]; try discriminate.
  - destruct p as [y| |]; try discriminate. cbn in Hp.
    exists ((hv, kv) :: s), [kv]. split; [| split; [cbn; rewrite String.eqb_refl; reflexivity | reflexivity]].
    refine (B _ _ _ Hc). intros v. cbn. destruct (String.eqb v hv); [symmetry; exact Hp | reflexivity].
  - destruct p as [| |c']; try discriminate. cbn in Hp. subst c'. apply andb_true_iff in Hc as [Hv Hc].
    apply value_eqb_eq in Hv. subst c.
    exists s, [kv]. split; [| split; reflexivity]. refine (B _ _ _ Hc). reflexivity.
Qed.

(** What a placed group's relations hold. *)
Definition grp_rel (g : dgrp) (d' d : db) : Prop :=
  (forall a, In a (dg_asks g) -> head a = dg_m g /\ ragg a = None /\ forall f, consequence (in_db d) a f -> In f d') /\
  vrel_ok (dg_m g) (dg_views g) d' d.

Lemma osub_iff : forall Dr g d' d r f, srel Dr d' d -> grp_rel g d' d -> usable Dr r g = true ->
  (consequence (in_db d') (osub g r) f <-> consequence (in_db d) r f).
Proof.
  intros Dr g d' d r f HS [HA HV] Hu. unfold usable in Hu. apply andb_true_iff in Hu as [_ Hu]. rewrite forallb_forall in Hu.
  apply consequence_env; try reflexivity. intros s. cbn [osub body].
  (* the asked keys, once the rule's other positive atoms hold *)
  assert (K : (forall x ps, In (LPos x ps) (body r) -> adom (dg_views g) x = false -> holds (in_db d) s (LPos x ps)) ->
              (Forall (holds (in_db d') s) (map (sub_lit (dg_views g)) (body r)) <-> Forall (holds (in_db d) s) (body r))).
  { intros Hpos. apply Forall_map_iff. intros l Hl. apply (lit_iff Dr (dg_m g) (dg_views g) d' d s l HS HV).
    intros x ps Ha. specialize (Hu l Hl). rewrite Ha in Hu. destruct (adom (dg_views g) x); [| exact Hu].
    intros ws Hm. unfold asked in Hu. destruct ps as [|p ps']; [discriminate |].
    apply existsb_exists in Hu as [a [Hain Hc]]. destruct (HA a Hain) as [Hh [Hg Hf]].
    inversion Hm as [|p0 kv ps0 ws' Hp Hr]; subst. exists kv, ws'. split; [reflexivity |].
    rewrite <- Hh. apply Hf. exact (covers_ok _ a (body r) p d s kv Hc Hg Hpos Hp). }
  split; intros H; apply K; try exact H; intros x ps Hin Hx.
  - rewrite Forall_forall in H. specialize (H _ (in_map (sub_lit (dg_views g)) _ _ Hin)). cbn [sub_lit] in H.
    unfold sub_rel in H. unfold adom in Hx. destruct (lookup (dg_views g) x) eqn:El; [discriminate |].
    specialize (Hu _ Hin). cbn [latom] in Hu. unfold adom in Hu. rewrite El in Hu.
    destruct H as [ws [Hw Hm]]. exists ws. split; [apply (HS (x, ws) Hu); exact Hw | exact Hm].
  - rewrite Forall_forall in H. exact (H _ Hin).
Qed.

Lemma body_rels_atom : forall ls x, In x (body_rels ls) <-> exists ps, In (LPos x ps) ls \/ In (LNeg x ps) ls.
Proof.
  induction ls as [|l ls IH]; intros x; [cbn; split; [intros [] | intros [ps [[] | []]]] |].
  destruct l as [y ps | y ps | y e | e | y e]; cbn [body_rels In]; rewrite (IH x).
  1, 2: split;
    [ intros [<- | [qs H]]; [exists ps; auto | exists qs; tauto]
    | intros [qs [[H | H] | [H | H]]]; try discriminate; try (injection H as <- _; auto); right; exists qs; auto ].
  all: split; intros [qs H]; exists qs; [tauto | destruct H as [[H | H] | [H | H]]; try discriminate; tauto].
Qed.

Lemma plain_iff : forall Dr d' d r f, srel Dr d' d -> forallb (rd_ok Dr) (body_rels (body r)) = true ->
  (consequence (in_db d') r f <-> consequence (in_db d) r f).
Proof.
  intros Dr d' d r f HS H. rewrite forallb_forall in H.
  assert (E : forall x ps vs, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> (in_db d' (x, vs) <-> in_db d (x, vs))).
  { intros x ps vs Hl. apply (HS (x, vs)). apply H. apply body_rels_atom. exists ps. exact Hl. }
  split; apply consequence_transfer; intros x ps vs;
    first [ intros Hl Hx; apply (E x ps vs); auto | intros Hg y; idtac ]; try (intros Hl; specialize (E x ps vs)); firstorder.
Qed.

Lemma drw_iff : forall Dr pl d' d r f, srel Dr d' d -> (forall g, In g pl -> grp_rel g d' d) -> orule_ok Dr pl r = true ->
  (consequence (in_db d') (drw Dr pl r) f <-> consequence (in_db d) r f).
Proof.
  intros Dr pl d' d r f HS HG H. unfold orule_ok in H. unfold drw. destruct (find (usable Dr r) pl) as [g|] eqn:E.
  - apply find_some in E as [Hin Hu]. exact (osub_iff Dr g d' d r f HS (HG g Hin) Hu).
  - exact (plain_iff Dr d' d r f HS H).
Qed.

(** ** The databases side by side *)

Record dx (Dr : list rel) (pl : list dgrp) (d' d : db) : Prop := mk_dx {
  dx_s : srel Dr d' d;
  dx_g : forall g, In g pl -> grp_rel g d' d;
  dx_n : forall g x, In g pl -> In x (dg_names g) -> dmname x = true;
  dx_f : forall f, In f d' -> dmname (fst f) = true -> In (fst f) (flat_map dg_names pl)
}.

(** Relations whose facts still change are none that a group was made from. *)
Definition gstable (pl : list dgrp) (hs : list rel) : Prop := forall g, In g pl ->
  (forall a x, In a (dg_asks g) -> In x (body_rels (body a)) -> ~ In x hs) /\
  (forall h n, lookup (dg_views g) h = Some n -> ~ In h hs).

Lemma lookup_pair_in : forall (V : list (rel * rel)) h n, lookup V h = Some n -> In (h, n) V.
Proof.
  induction V as [|[a b] V IH]; intros h n H; cbn in H; [discriminate |].
  destruct (String.eqb h a) eqn:E; [apply String.eqb_eq in E; subst a; injection H as ->; left; reflexivity | right; exact (IH h n H)].
Qed.

Lemma consequence_db : forall d1 d2 r f,
  (forall x vs, In x (body_rels (body r)) -> (In (x, vs) d1 <-> In (x, vs) d2)) ->
  consequence (in_db d1) r f -> consequence (in_db d2) r f.
Proof.
  intros d1 d2 r f H. apply consequence_transfer.
  - intros x ps vs Hl. apply H, body_rels_atom. eauto.
  - intros x ps vs Hl. apply H, body_rels_atom. eauto.
  - intros _ x ps vs Hl. apply H, body_rels_atom. eauto.
Qed.

(** Facts of relations the groups are not made from may come on both sides. *)
Lemma dx_grow : forall Dr pl hs d' d d1' d1, dx Dr pl d' d -> gstable pl hs -> (forall x, In x hs -> dmname x = false) ->
  (forall f, In f d -> In f d1) -> (forall f, In f d1 -> In f d \/ In (fst f) hs) ->
  (forall f, In f d' -> In f d1') -> (forall f, In f d1' -> In f d' \/ In (fst f) hs) ->
  srel Dr d1' d1 -> dx Dr pl d1' d1.
Proof.
  intros Dr pl hs d' d d1' d1 [_ G N F] St Hhs I1 F1 I1' F1' S. split; [exact S | | exact N |].
  - intros g Hg. destruct (G g Hg) as [HA HV]. destruct (St g Hg) as [SA SV].
    assert (K : forall x vs, In x (dg_names g) -> (In (x, vs) d1' <-> In (x, vs) d')).
    { intros x vs Hx. split; [| apply I1']. intros H. destruct (F1' _ H) as [H' | H']; [exact H' |].
      cbn in H'. pose proof (N g x Hg Hx) as Q. rewrite (Hhs x H') in Q. discriminate. }
    split.
    + intros a Ha. destruct (HA a Ha) as [Hh [Hr Hf]]. split; [exact Hh |]. split; [exact Hr |]. intros f Hc. apply I1', Hf.
      refine (consequence_db d1 d a f _ Hc). intros x vs Hx. split; [| apply I1]. intros H.
      destruct (F1 _ H) as [H' | H']; [exact H' | exfalso; exact (SA a x Ha Hx H')].
    + intros h n Hl vs. rewrite (K n vs); [| right; apply (in_map snd _ _ (lookup_pair_in _ _ _ Hl))].
      rewrite (HV h n Hl vs).
      assert (H1 : In (h, vs) d1 <-> In (h, vs) d).
      { split; [| apply I1]. intros H. destruct (F1 _ H) as [H' | H']; [exact H' | exfalso; exact (SV h n Hl H')]. }
      rewrite H1. split; intros [Hi [k [r [E Hm]]]]; (split; [exact Hi |]); exists k, r; (split; [exact E |]);
        apply (K (dg_m g) [k]); auto; left; reflexivity.
  - intros f Hf Hd. destruct (F1' f Hf) as [H | H]; [exact (F f H Hd) |]. rewrite (Hhs _ H) in Hd. discriminate.
Qed.

(** ** One stratum on its database *)

Lemma flat_apply_head : forall d rs x, In x (flat_map (apply_rule d) rs) -> In (fst x) (heads rs).
Proof. intros d rs x H. destruct (ix_outs_head d rs x H) as [r [Hr ->]]. apply in_map, Hr. Qed.

Lemma flat_apply_iff : forall D rs d x, rules_ok D rs ->
  (In x (flat_map (apply_rule d) rs) <-> exists r, In r rs /\ consequence (in_db d) r x).
Proof.
  intros D rs d x H. rewrite in_flat_map. split; intros [r [Hr Hx]]; exists r; (split; [exact Hr |]);
    apply (apply_rule_iff D r d x (H r Hr)); exact Hx.
Qed.

Lemma sat_frame : forall n rs d d1, saturate_ref n rs d = Some d1 ->
  (forall f, In f d -> In f d1) /\ (forall f, In f d1 -> In f d \/ In (fst f) (heads rs)) /\
  (StronglySorted flt d -> StronglySorted flt d1).
Proof.
  induction n as [|n IH]; intros rs d d1 H; [discriminate |]. cbn [saturate_ref] in H.
  destruct (apply_all_spec d rs d) as [I [_ [So _]]]. destruct (apply_all d rs d) as [l ch]. cbn [fst] in I, So.
  assert (A : (forall f, In f d -> In f l) /\ (forall f, In f l -> In f d \/ In (fst f) (heads rs))).
  { split; intros f Hf; [apply I; auto |]. apply I in Hf as [Hf | Hf]; [auto | right; exact (flat_apply_head _ _ _ Hf)]. }
  destruct (negb (reads_own rs)); [injection H as <-; tauto |].
  destruct ch; [| injection H as <-; auto].
  destruct (IH rs l d1 H) as [B1 [B2 B3]]. destruct A as [A1 A2]. split; [auto |]. split; [| auto].
  intros f Hf. destruct (B2 f Hf) as [Hf' | Hf']; [exact (A2 f Hf') | auto].
Qed.

(** A stratum that does not read itself: one round. *)
Lemma sat_once : forall n rs d, reads_own rs = false -> saturate_ref (S n) rs d = Some (fst (apply_all d rs d)).
Proof. intros n rs d H. cbn [saturate_ref]. rewrite H. destruct (apply_all d rs d). reflexivity. Qed.

Lemma reads_own_false : forall rs, (forall r x, In r rs -> In x (body_rels (body r)) -> ~ In x (heads rs)) -> reads_own rs = false.
Proof.
  intros rs H. destruct (reads_own rs) eqn:E; [| reflexivity]. exfalso. unfold reads_own in E.
  apply existsb_exists in E as [r [Hr E]]. apply existsb_exists in E as [l [Hl E]].
  destruct l as [x ps | x ps | | |]; try discriminate; apply mem_iff in E;
    (apply (H r x Hr); [| exact E]); apply body_rels_atom; eauto.
Qed.

Lemma drw_head : forall Dr pl r, head (drw Dr pl r) = head r.
Proof. intros Dr pl r. unfold drw. destruct (find _ pl); reflexivity. Qed.

Lemma drw_heads : forall Dr pl s, heads (map (drw Dr pl) s) = heads s.
Proof. intros Dr pl s. unfold heads. rewrite map_map. apply map_ext. intros r. apply drw_head. Qed.

Lemma existsb_map' : forall {A B} (f : A -> B) p l, existsb p (map f l) = existsb (fun x => p (f x)) l.
Proof. intros A B f p l. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma existsb_ext_in : forall {A} (p q : A -> bool) l, (forall x, In x l -> p x = q x) -> existsb p l = existsb q l.
Proof.
  intros A p q l H. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite (H x (or_introl eq_refl)), IH; [reflexivity |].
  intros y Hy. apply H. right. exact Hy.
Qed.

Lemma drw_reads_own : forall Dr pl s, gstable pl (heads s) -> (forall g x, In g pl -> In x (dg_names g) -> dmname x = true) ->
  (forall x, In x (heads s) -> dmname x = false) -> reads_own (map (drw Dr pl) s) = reads_own s.
Proof.
  intros Dr pl s St N Hh. unfold reads_own. rewrite drw_heads, existsb_map'. apply existsb_ext_in. intros r _.
  unfold drw. destruct (find (usable Dr r) pl) as [g|] eqn:E; [| reflexivity].
  apply find_some in E as [Hg _]. cbn [osub body]. rewrite existsb_map'. apply existsb_ext_in. intros l _.
  assert (K : forall x, mem (sub_rel (dg_views g) x) (heads s) = mem x (heads s)).
  { intros x. unfold sub_rel. destruct (lookup (dg_views g) x) as [n|] eqn:El; [| reflexivity].
    destruct (mem n (heads s)) eqn:M1.
    - apply mem_iff in M1. specialize (Hh n M1).
      rewrite (N g n Hg (or_intror (in_map snd _ _ (lookup_pair_in _ _ _ El)))) in Hh. discriminate.
    - destruct (mem x (heads s)) eqn:M2; [| reflexivity]. apply mem_iff in M2. exfalso. exact (proj2 (St g Hg) x n El M2). }
  destruct l; cbn [sub_lit]; try reflexivity; apply K.
Qed.

(** A stratum outside the groups, on both sides, round by round. *)
Lemma sat_sim : forall Dr pl D D' s, rules_ok D s -> rules_ok D' (map (drw Dr pl) s) ->
  gstable pl (heads s) -> (forall x, In x (heads s) -> dmname x = false) ->
  (forall r, In r s -> mem (head r) Dr = false /\ orule_ok Dr pl r = true) ->
  forall n d' d, dx Dr pl d' d -> StronglySorted flt d' -> StronglySorted flt d ->
  match saturate_ref n (map (drw Dr pl) s) d', saturate_ref n s d with
  | Some a, Some b => dx Dr pl a b /\ StronglySorted flt a /\ StronglySorted flt b
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros Dr pl D D' s Hr Hr' St Hh Hs. induction n as [|n IH]; intros d' d Hx S' Sd; [exact I |].
  cbn [saturate_ref]. rewrite (drw_reads_own Dr pl s St (dx_n _ _ _ _ Hx) Hh).
  assert (O : forall x, In x (flat_map (apply_rule d') (map (drw Dr pl) s)) <-> In x (flat_map (apply_rule d) s)).
  { intros x. rewrite (flat_apply_iff D' _ d' x Hr'), (flat_apply_iff D _ d x Hr). split.
    - intros [r' [Hin Hc]]. apply in_map_iff in Hin as [r [<- Hin]]. exists r. split; [exact Hin |].
      exact (proj1 (drw_iff Dr pl d' d r x (dx_s _ _ _ _ Hx) (dx_g _ _ _ _ Hx) (proj2 (Hs r Hin))) Hc).
    - intros [r [Hin Hc]]. exists (drw Dr pl r). split; [apply in_map, Hin |].
      exact (proj2 (drw_iff Dr pl d' d r x (dx_s _ _ _ _ Hx) (dx_g _ _ _ _ Hx) (proj2 (Hs r Hin))) Hc). }
  assert (Hhd : forall x, In x (flat_map (apply_rule d) s) -> rd_ok Dr (fst x) = true).
  { intros x Hin. destruct (ix_outs_head _ _ _ Hin) as [r [Hrin E]]. rewrite E. unfold rd_ok.
    rewrite (proj1 (Hs r Hrin)), (Hh (head r) (in_map head _ _ Hrin)). reflexivity. }
  destruct (apply_all_spec d' (map (drw Dr pl) s) d') as [I' [_ [So' _]]].
  destruct (apply_all_spec d s d) as [I0 [_ [So _]]].
  assert (C : snd (apply_all d' (map (drw Dr pl) s) d') = snd (apply_all d s d)).
  { apply ix_bool_iff. rewrite (ix_apply_all_ch _ _ _ S'), (ix_apply_all_ch _ _ _ Sd). split.
    - intros [x [Hin Hn]]. apply O in Hin. exists x. split; [exact Hin |]. intros Hd. apply Hn.
      apply (dx_s _ _ _ _ Hx x (Hhd x Hin)). exact Hd.
    - intros [x [Hin Hn]]. exists x. split; [apply O; exact Hin |]. intros Hd. apply Hn.
      apply (dx_s _ _ _ _ Hx x (Hhd x Hin)). exact Hd. }
  assert (R : dx Dr pl (fst (apply_all d' (map (drw Dr pl) s) d')) (fst (apply_all d s d))).
  { apply (dx_grow Dr pl (heads s) d' d); auto.
    - intros f Hf. apply I0. auto.
    - intros f Hf. apply I0 in Hf as [Hf | Hf]; [auto | right; exact (flat_apply_head _ _ _ Hf)].
    - intros f Hf. apply I'. auto.
    - intros f Hf. apply I' in Hf as [Hf | Hf]; [auto | right; apply O in Hf; exact (flat_apply_head _ _ _ Hf)].
    - intros f Hf. rewrite I', I0, (O f), (dx_s _ _ _ _ Hx f Hf). reflexivity. }
  specialize (So' S'). specialize (So Sd).
  destruct (apply_all d' (map (drw Dr pl) s) d') as [l' ch']. destruct (apply_all d s d) as [l ch].
  cbn [fst snd] in *. subst ch'.
  destruct (negb (reads_own s)); [auto |]. destruct ch; [apply IH; assumption | auto].
Qed.

(** ** A group's strata *)

(** Facts of one new relation [n] on the rewritten side. *)
Lemma dx_new : forall Dr pl d' d d1' n, dx Dr pl d' d -> dmname n = true -> ~ In n (flat_map dg_names pl) ->
  (forall f, In f d' -> In f d1') -> (forall f, In f d1' -> In f d' \/ fst f = n) ->
  srel Dr d1' d /\ (forall g, In g pl -> grp_rel g d1' d).
Proof.
  intros Dr pl d' d d1' n [S G N F] Hn Hfr I1 F1. split.
  - intros f Hf. rewrite <- (S f Hf). split; [| apply I1]. intros H. destruct (F1 f H) as [H' | H']; [exact H' |].
    unfold rd_ok in Hf. rewrite H', Hn in Hf. discriminate.
  - intros g Hg. destruct (G g Hg) as [HA HV].
    assert (K : forall x vs, In x (dg_names g) -> (In (x, vs) d1' <-> In (x, vs) d')).
    { intros x vs Hx. split; [| apply I1]. intros H. destruct (F1 _ H) as [H' | H']; [exact H' |]. exfalso. apply Hfr.
      cbn in H'. subst x. apply in_flat_map. eauto. }
    split.
    + intros a Ha. destruct (HA a Ha) as [Hh [Hr Hf]]. split; [exact Hh |]. split; [exact Hr |]. intros f Hc. apply I1, Hf, Hc.
    + intros h m Hl vs. rewrite (K m vs); [| right; apply (in_map snd _ _ (lookup_pair_in _ _ _ Hl))]. rewrite (HV h m Hl vs).
      split; intros [Hi [k [r [E Hm]]]]; (split; [exact Hi |]); exists k, r; (split; [exact E |]);
        apply (K (dg_m g) [k]); auto; left; reflexivity.
Qed.

(** The views finished before a place, as their rules define them. *)
Definition nonrec (ss0 : list (list rule)) (h : rel) : bool := forallb (fun s => negb (mem h (heads s)) || negb (reads_own s)) ss0.
Definition viewdef (ss0 : list (list rule)) (pre : list rel) (d : db) : Prop :=
  forall h, mem h pre = true -> nonrec ss0 h = true -> forall vs,
    In (h, vs) d <-> exists r, In r (vrules ss0 h) /\ consequence (in_db d) r (h, vs).

Lemma lookup_snoc : forall (V : list (rel * rel)) h n x y, lookup (V ++ [(h, n)]) x = Some y ->
  lookup V x = Some y \/ (lookup V x = None /\ x = h /\ y = n).
Proof.
  induction V as [|[a b] V IH]; intros h n x y H; cbn in *.
  - destruct (String.eqb x h) eqn:E; [| discriminate]. apply String.eqb_eq in E. injection H as <-. auto.
  - destruct (String.eqb x a); [auto | exact (IH h n x y H)].
Qed.

Lemma vblock_run : forall ss0 Dr pre later D' pl d m ty asks, viewdef ss0 pre d ->
  forall vs V d' n0,
  dx Dr (mk_dgrp m ty asks V :: pl) d' d -> StronglySorted flt d' -> views_ok ss0 Dr pre later V vs = true ->
  NoDup (m :: map snd (V ++ vs)) ->
  (forall x, In x (m :: map snd (V ++ vs)) -> dmname x = true /\ ~ In x (flat_map dg_names pl)) ->
  Forall (rules_ok D') (vblock ss0 m V vs) ->
  exists d1', run_strata (S n0) (vblock ss0 m V vs) d' = Some d1' /\ StronglySorted flt d1' /\
    dx Dr (mk_dgrp m ty asks (V ++ vs) :: pl) d1' d.
Proof.
  intros ss0 Dr pre later D' pl d m ty asks HD. induction vs as [|[h n] vs IH]; intros V d' n0 Hx S' Hok Hnd Hnm Hr.
  - exists d'. rewrite app_nil_r. cbn. auto.
  - cbn [views_ok] in Hok. repeat rewrite andb_true_iff in Hok. destruct Hok as [[[[[Hpre _] HaV] Hnr] Hvr] Hok].
    cbn [vblock] in *. inversion Hr as [|rs rss Hr1 Hr2]; subst. set (rs := map (vrule m n V) (vrules ss0 h)) in *.
    rewrite forallb_forall in Hvr. apply negb_true_iff in HaV.
    assert (Hmid : forall x, In x (m :: map snd V) -> x <> n).
    { intros x Hin ->. rewrite map_app in Hnd. cbn [map snd] in Hnd.
      change (m :: map snd V ++ n :: map snd vs) with ((m :: map snd V) ++ n :: map snd vs) in Hnd.
      apply NoDup_remove_2 in Hnd. apply Hnd, in_or_app. left. exact Hin. }
    destruct (Hnm n) as [Hdn Hfn]; [right; rewrite map_app; apply in_or_app; right; left; reflexivity |].
    assert (Hheads : forall x, In x (heads rs) -> x = n).
    { intros x Hin. unfold rs, heads in Hin. rewrite map_map in Hin. apply in_map_iff in Hin as [r [<- _]]. reflexivity. }
    assert (Hro : reads_own rs = false).
    { apply reads_own_false. intros r' x Hin Hb Hx'. apply Hheads in Hx'. subst x.
      unfold rs in Hin. apply in_map_iff in Hin as [r [<- Hin]]. specialize (Hvr r Hin).
      apply body_rels_atom in Hb as [ps Hb]. cbn [vrule body] in Hb.
      assert (Hb' : exists x qs, (In (LPos x qs) (body r) \/ In (LNeg x qs) (body r)) /\ sub_rel V x = n).
      { destruct Hb as [[E | Hb] | [E | Hb]]; try discriminate.
        - injection E as E _. exfalso. exact (Hmid m (or_introl eq_refl) E).
        - apply in_map_iff in Hb as [l [E Hl]]. destruct l; try discriminate. cbn in E. injection E as E _. eauto.
        - apply in_map_iff in Hb as [l [E Hl]]. destruct l; try discriminate. cbn in E. injection E as E _. eauto. }
      destruct Hb' as [x [qs [Hl E]]]. unfold sub_rel in E. destruct (lookup V x) as [y|] eqn:El.
      - subst y. exact (Hmid n (or_intror (in_map snd _ _ (lookup_pair_in _ _ _ El))) eq_refl).
      - subst x. unfold vrule_ok in Hvr. destruct (head_args r) as [|[k| | | | | | | | | | | | | |] args]; try discriminate.
        rewrite forallb_forall in Hvr.
        assert (Q : (if adom V n then match qs with PVar y :: _ => String.eqb y k | _ => false end else rd_ok Dr n) = true).
        { destruct Hl as [Hl | Hl]; exact (Hvr _ Hl). }
        unfold adom in Q. rewrite El in Q. unfold rd_ok in Q. rewrite Hdn in Q. discriminate. }
    cbn [run_strata]. rewrite saturate_eq, (sat_once n0 rs d' Hro).
    destruct (apply_all_spec d' rs d') as [Iff [_ [So _]]]. set (d1' := fst (apply_all d' rs d')) in *.
    assert (F1 : forall f, In f d1' -> In f d' \/ fst f = n).
    { intros f Hf. apply Iff in Hf as [Hf | Hf]; [auto | right; apply Hheads; exact (flat_apply_head _ _ _ Hf)]. }
    assert (I1 : forall f, In f d' -> In f d1') by (intros f Hf; apply Iff; auto).
    assert (Hfn' : ~ In n (flat_map dg_names (mk_dgrp m ty asks V :: pl))).
    { cbn [flat_map]. intros H. apply in_app_or in H as [H | H]; [exact (Hmid n H eq_refl) | exact (Hfn H)]. }
    destruct (dx_new Dr _ d' d d1' n Hx Hdn Hfn' I1 F1) as [S1 G1].
    assert (Hm1 : forall k, In (m, [k]) d1' <-> In (m, [k]) d').
    { intros k. split; [| apply I1]. intros H. destruct (F1 _ H) as [H' | H']; [exact H' |]. exfalso. exact (Hmid m (or_introl eq_refl) H'). }
    assert (Hx1 : dx Dr (mk_dgrp m ty asks (V ++ [(h, n)]) :: pl) d1' d).
    { split; [exact S1 | | |].
      - intros g [<- | Hg]; [| apply G1; right; exact Hg].
        destruct (G1 _ (or_introl eq_refl)) as [HA HV]. split; [exact HA |]. cbn [dg_m dg_views] in *.
        intros x y Hl us. destruct (lookup_snoc V h n x y Hl) as [Hl' | [_ [-> ->]]]; [exact (HV x y Hl' us) |].
        rewrite (Iff (n, us)), (flat_apply_iff D' rs d' (n, us) Hr1), (HD h Hpre Hnr us).
        destruct (dx_g _ _ _ _ Hx _ (or_introl eq_refl)) as [_ HV0]. cbn [dg_m dg_views] in HV0.
        assert (E : forall r, In r (vrules ss0 h) ->
                  (consequence (in_db d') (vrule m n V r) (n, us) <->
                   consequence (in_db d) r (h, us) /\ exists k t, us = k :: t /\ In (m, [k]) d')).
        { intros r Hin. apply (vrule_iff Dr m n V d' d r h us (dx_s _ _ _ _ Hx) HV0 (Hvr r Hin)).
          unfold vrules in Hin. apply filter_In in Hin as [_ Hin]. apply String.eqb_eq. exact Hin. }
        split.
        + intros [H | [r' [Hin Hc]]].
          * exfalso. apply Hfn'. exact (dx_f _ _ _ _ Hx _ H Hdn).
          * unfold rs in Hin. apply in_map_iff in Hin as [r [<- Hin]]. apply (E r Hin) in Hc as [Hc [k [t [Eu Hm]]]].
            split; [eauto |]. exists k, t. split; [exact Eu | apply Hm1; exact Hm].
        + intros [[r [Hin Hc]] [k [t [Eu Hm]]]]. right. exists (vrule m n V r). split; [apply in_map, Hin |].
          apply (E r Hin). split; [exact Hc |]. exists k, t. split; [exact Eu | apply Hm1; exact Hm].
      - intros g x [<- | Hg] Hin; [| exact (dx_n _ _ _ _ Hx g x (or_intror Hg) Hin)].
        apply Hnm. unfold dg_names in Hin. cbn [dg_m dg_views] in Hin. rewrite map_app in *.
        destruct Hin as [<- | Hin]; [left; reflexivity | right]. apply in_app_or in Hin as [Hin | Hin]; apply in_or_app; [auto |].
        destruct Hin as [<- | []]. right. left. reflexivity.
      - intros f Hf Hd. cbn [flat_map]. apply in_or_app. unfold dg_names. cbn [dg_m dg_views]. rewrite map_app.
        destruct (F1 f Hf) as [H | ->].
        + pose proof (dx_f _ _ _ _ Hx f H Hd) as Q. cbn [flat_map] in Q. apply in_app_or in Q as [Q | Q]; [left | auto].
          destruct Q as [Q | Q]; [left; exact Q | right; apply in_or_app; auto].
        + left. right. apply in_or_app. right. left. reflexivity. }
    destruct (IH (V ++ [(h, n)]) d1' n0 Hx1 (So S') Hok) as [d2' [E2 [S2 X2]]].
    + rewrite <- app_assoc. exact Hnd.
    + rewrite <- app_assoc. exact Hnm.
    + exact Hr2.
    + exists d2'. split; [exact E2 |]. split; [exact S2 |]. rewrite <- app_assoc in X2. exact X2.
Qed.

(** The ask stratum: every key its rules derive from the program's facts. *)
Lemma asks_run : forall Dr later D' pl d m ty asks d' n0, dx Dr pl d' d -> StronglySorted flt d' ->
  forallb (ask_ok Dr later m) asks = true -> dmname m = true -> ~ In m (flat_map dg_names pl) -> rules_ok D' asks ->
  exists d1', saturate (S n0) asks d' = Some d1' /\ StronglySorted flt d1' /\ dx Dr (mk_dgrp m ty asks [] :: pl) d1' d.
Proof.
  intros Dr later D' pl d m ty asks d' n0 Hx S' Hok Hm Hfr Hr. rewrite forallb_forall in Hok.
  assert (Ho : forall a, In a asks -> head a = m /\ ragg a = None /\ forallb (rd_ok Dr) (body_rels (body a)) = true).
  { intros a Ha. specialize (Hok a Ha). unfold ask_ok in Hok. apply andb_true_iff in Hok as [Hok H3].
    apply andb_true_iff in Hok as [H1 H2]. apply String.eqb_eq in H1. split; [exact H1 |].
    split; [destruct (ragg a); [discriminate | reflexivity] |]. rewrite forallb_forall in H3 |- *.
    intros x Hin. specialize (H3 x Hin). apply andb_true_iff in H3 as [H3 _]. exact H3. }
  assert (Hheads : forall x, In x (heads asks) -> x = m).
  { intros x Hin. unfold heads in Hin. apply in_map_iff in Hin as [a [<- Ha]]. exact (proj1 (Ho a Ha)). }
  assert (Hro : reads_own asks = false).
  { apply reads_own_false. intros a x Ha Hb Hh. apply Hheads in Hh. subst x. destruct (Ho a Ha) as [_ [_ H]].
    rewrite forallb_forall in H. specialize (H m Hb). unfold rd_ok in H. rewrite Hm in H. discriminate. }
  rewrite saturate_eq, (sat_once n0 asks d' Hro). eexists. split; [reflexivity |].
  destruct (apply_all_spec d' asks d') as [Iff [_ [So _]]]. set (d1' := fst (apply_all d' asks d')) in *.
  split; [exact (So S') |].
  assert (F1 : forall f, In f d1' -> In f d' \/ fst f = m).
  { intros f Hf. apply Iff in Hf as [Hf | Hf]; [auto | right; apply Hheads; exact (flat_apply_head _ _ _ Hf)]. }
  assert (I1 : forall f, In f d' -> In f d1') by (intros f Hf; apply Iff; auto).
  destruct (dx_new Dr pl d' d d1' m Hx Hm Hfr I1 F1) as [S1 G1]. split; [exact S1 | | |].
  - intros g [<- | Hg]; [| exact (G1 g Hg)]. split; cbn [dg_asks dg_m dg_views]; [| intros h n Hl; discriminate].
    intros a Ha. destruct (Ho a Ha) as [Hh [Hg Hb]]. split; [exact Hh |]. split; [exact Hg |]. intros f Hc.
    apply Iff. right. apply (flat_apply_iff D' asks d' f Hr). exists a. split; [exact Ha |].
    apply (plain_iff Dr d' d a f (dx_s _ _ _ _ Hx) Hb). exact Hc.
  - intros g x [<- | Hg] Hin; [| exact (dx_n _ _ _ _ Hx g x Hg Hin)]. destruct Hin as [<- | []]. exact Hm.
  - intros f Hf Hd. cbn [flat_map]. apply in_or_app. destruct (F1 f Hf) as [H | ->].
    + right. exact (dx_f _ _ _ _ Hx f H Hd).
    + left. left. reflexivity.
Qed.

Lemma nodupb_ok : forall l, nodupb l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; intros H; [constructor |]. cbn in H. apply andb_true_iff in H as [H1 H2].
  constructor; [| exact (IH H2)]. intros Hin. apply mem_iff in Hin. rewrite Hin in H1. discriminate.
Qed.

Lemma views_ok_later : forall ss0 Dr pre later vs V, views_ok ss0 Dr pre later V vs = true ->
  forall h n, In (h, n) vs -> ~ In h later.
Proof.
  intros ss0 Dr pre later. induction vs as [|[h n] vs IH]; intros V H h' n' Hin; [destruct Hin |].
  cbn [views_ok] in H. repeat rewrite andb_true_iff in H. destruct H as [[[[[_ Hl] _] _] _] H].
  destruct Hin as [E | Hin]; [| exact (IH _ H h' n' Hin)]. injection E as <- <-. intros Hc. apply mem_iff in Hc.
  rewrite Hc in Hl. discriminate.
Qed.

Lemma group_run : forall ss0 Dr pre later D' pl d g d' n0, viewdef ss0 pre d -> dx Dr pl d' d -> StronglySorted flt d' ->
  grp_ok ss0 Dr pre later pl g = true -> Forall (rules_ok D') (block ss0 g) ->
  exists d1', run_strata (S n0) (block ss0 g) d' = Some d1' /\ StronglySorted flt d1' /\ dx Dr (g :: pl) d1' d.
Proof.
  intros ss0 Dr pre later D' pl d [m ty asks vs] d' n0 HD Hx S' Hok Hr. unfold grp_ok in Hok. cbn [dg_m dg_asks dg_views] in Hok.
  repeat rewrite andb_true_iff in Hok. destruct Hok as [[[[Ha Hv] Hn] Hnd] Hfr].
  rewrite forallb_forall in Hn, Hfr. apply nodupb_ok in Hnd.
  change (NoDup (m :: map snd vs)) in Hnd.
  change (forall x, In x (m :: map snd vs) -> dmname x = true) in Hn.
  change (forall x, In x (m :: map snd vs) -> negb (mem x (flat_map dg_names pl)) = true) in Hfr.
  assert (Hnm : forall x, In x (m :: map snd vs) -> dmname x = true /\ ~ In x (flat_map dg_names pl)).
  { intros x Hin. split; [exact (Hn x Hin) |]. intros Hc. apply mem_iff in Hc. specialize (Hfr x Hin). rewrite Hc in Hfr. discriminate. }
  unfold block in *. cbn [dg_m dg_asks dg_views] in *. inversion Hr as [|rs rss Hr1 Hr2]; subst.
  destruct (Hnm m (or_introl eq_refl)) as [Hm Hmf].
  destruct (asks_run Dr later D' pl d m ty asks d' n0 Hx S' Ha Hm Hmf Hr1) as [d1' [E1 [S1 X1]]].
  cbn [run_strata]. rewrite E1.
  destruct (vblock_run ss0 Dr pre later D' pl d m ty asks HD vs [] d1' n0 X1 S1 Hv Hnd Hnm Hr2) as [d2' [E2 [S2 X2]]].
  exists d2'. split; [exact E2 |]. split; [exact S2 | exact X2].
Qed.

Lemma grp_gstable : forall ss0 Dr pre later pl g, grp_ok ss0 Dr pre later pl g = true -> gstable pl later -> gstable (g :: pl) later.
Proof.
  intros ss0 Dr pre later pl g Hok St g' [<- | Hg]; [| exact (St g' Hg)]. unfold grp_ok in Hok.
  repeat rewrite andb_true_iff in Hok. destruct Hok as [[[[Ha Hv] _] _] _]. split.
  - intros a x Hain Hx Hc. rewrite forallb_forall in Ha. specialize (Ha a Hain). unfold ask_ok in Ha.
    apply andb_true_iff in Ha as [_ Ha]. rewrite forallb_forall in Ha. specialize (Ha x Hx). apply andb_true_iff in Ha as [_ Ha].
    apply mem_iff in Hc. rewrite Hc in Ha. discriminate.
  - intros h n Hl. exact (views_ok_later _ _ _ _ _ _ Hv h n (lookup_pair_in _ _ _ Hl)).
Qed.

Lemma groups_run : forall ss0 Dr pre later D' d n0 gs pl d', viewdef ss0 pre d -> dx Dr pl d' d -> StronglySorted flt d' ->
  grps_ok ss0 Dr pre later pl gs = true -> Forall (rules_ok D') (flat_map (block ss0) gs) -> gstable pl later ->
  exists d1', run_strata (S n0) (flat_map (block ss0) gs) d' = Some d1' /\ StronglySorted flt d1' /\
    dx Dr (pushg pl gs) d1' d /\ gstable (pushg pl gs) later.
Proof.
  intros ss0 Dr pre later D' d n0. induction gs as [|g gs IH]; intros pl d' HD Hx S' Hok Hr St.
  - exists d'. cbn. auto.
  - cbn [grps_ok] in Hok. apply andb_true_iff in Hok as [Hg Hok]. cbn [flat_map] in Hr |- *. apply Forall_app in Hr as [Hr1 Hr2].
    destruct (group_run ss0 Dr pre later D' pl d g d' n0 HD Hx S' Hg Hr1) as [d1' [E1 [S1 X1]]].
    destruct (IH (g :: pl) d1' HD X1 S1 Hok Hr2 (grp_gstable _ _ _ _ _ _ Hg St)) as [d2' [E2 R]].
    exists d2'. rewrite ix_run_strata_app, E1. split; [exact E2 | exact R].
Qed.

(** ** All strata *)

Lemma sep_app : forall a b nh, strata_sep (a ++ b) nh = true ->
  (forall h, In h (flat_map heads a) -> ~ In h (flat_map heads b)) /\
  (forall r x, In r (concat a) -> In x (body_rels (body r)) -> ~ In x (flat_map heads b)).
Proof.
  induction a as [|s a IH]; intros b nh H; [split; [intros h [] | intros r x []] |].
  cbn [app strata_sep] in H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  destruct (IH b nh H3) as [A B]. rewrite forallb_forall in H1, H2.
  assert (K : forall x, mem x (flat_map heads (a ++ b)) = false -> ~ In x (flat_map heads b)).
  { intros x Hm Hc. assert (Q : mem x (flat_map heads (a ++ b)) = true) by (apply mem_iff; rewrite flat_map_app; apply in_or_app; auto).
    congruence. }
  split.
  - intros h Hh. cbn [flat_map] in Hh. apply in_app_or in Hh as [Hh | Hh]; [| exact (A h Hh)].
    apply K. specialize (H1 h Hh). apply andb_true_iff in H1 as [H1 _]. apply negb_true_iff. exact H1.
  - intros r x Hr Hx. cbn [concat] in Hr. apply in_app_or in Hr as [Hr | Hr]; [| exact (B r x Hr Hx)].
    apply K. apply negb_true_iff, H2, in_flat_map. eauto.
Qed.

Lemma in_heads_concat : forall ss h, In h (flat_map heads ss) <-> exists r, In r (concat ss) /\ head r = h.
Proof.
  induction ss as [|s ss IH]; intros h; cbn [flat_map concat].
  - split; [intros [] | intros [r [[] _]]].
  - rewrite in_app_iff, IH. unfold heads. rewrite in_map_iff. split.
    + intros [[r [E H]] | [r [H E]]]; exists r; (split; [apply in_or_app; auto | exact E]).
    + intros [r [H E]]. apply in_app_or in H as [H | H]; [left | right]; eauto.
Qed.

Lemma reads_own_no : forall s r x, reads_own s = false -> In r s -> In x (body_rels (body r)) -> ~ In x (heads s).
Proof.
  intros s r x H Hr Hx Hc. assert (T : reads_own s = true); [| congruence]. unfold reads_own.
  apply existsb_exists. exists r. split; [exact Hr |]. apply body_rels_atom in Hx as [ps [Hl | Hl]];
    apply existsb_exists; eexists; (split; [exact Hl |]); apply mem_iff; exact Hc.
Qed.

(** One stratum more is finished. *)
Lemma viewdef_step : forall D a s b d d1 n0, strata_sep ((a ++ [s]) ++ b) [] = true -> rules_ok D s ->
  viewdef ((a ++ [s]) ++ b) (flat_map heads a) d ->
  (forall f, In f d -> ~ In (fst f) (heads s)) -> saturate_ref (S n0) s d = Some d1 ->
  viewdef ((a ++ [s]) ++ b) (flat_map heads (a ++ [s])) d1.
Proof.
  intros D a s b d d1 n0 Hsep Hr HD Hfr E h Hh Hnr vs. destruct (sat_frame _ _ _ _ E) as [I1 [F1 _]].
  destruct (sep_app (a ++ [s]) b [] Hsep) as [A1 _].
  pose proof Hsep as Hsep'. rewrite <- app_assoc in Hsep'. destruct (sep_app a ([s] ++ b) [] Hsep') as [A2 B2].
  apply mem_iff in Hh. pose proof Hh as Hh0. rewrite flat_map_app in Hh. cbn [flat_map] in Hh. rewrite app_nil_r in Hh.
  assert (NB : forall r, In r (concat b) -> head r <> h).
  { intros r Hin Eh. apply (A1 h Hh0). apply in_heads_concat. eauto. }
  assert (VR : forall r, In r (vrules ((a ++ [s]) ++ b) h) <-> head r = h /\ (In r (concat a) \/ In r s)).
  { intros r. unfold vrules. rewrite filter_In, String.eqb_eq, !concat_app, !in_app_iff. cbn [concat]. rewrite app_nil_r.
    split; [| tauto]. intros [[H | H] Eh]; [tauto |]. exfalso. exact (NB r H Eh). }
  apply in_app_or in Hh as [Hh | Hh].
  - (* a view finished before *)
    assert (Hs : ~ In h (heads s)).
    { intros Hc. apply (A2 h Hh). cbn [app flat_map]. apply in_or_app. auto. }
    assert (Ed : In (h, vs) d1 <-> In (h, vs) d).
    { split; [| apply I1]. intros H. destruct (F1 _ H) as [H' | H']; [exact H' | exfalso; exact (Hs H')]. }
    rewrite Ed, (HD h (proj2 (mem_iff _ _) Hh) Hnr vs).
    assert (Eq : forall r, In r (vrules ((a ++ [s]) ++ b) h) ->
              forall x us, In x (body_rels (body r)) -> (In (x, us) d <-> In (x, us) d1)).
    { intros r Hin x us Hx. split; [apply I1 |]. intros H. destruct (F1 _ H) as [H' | H']; [exact H' |]. exfalso.
      apply VR in Hin as [Eh [Hin | Hin]].
      - apply (B2 r x Hin Hx). cbn [app flat_map]. apply in_or_app. left. exact H'.
      - apply Hs. rewrite <- Eh. apply in_map, Hin. }
    split; intros [r [Hin Hc]]; exists r; (split; [exact Hin |]);
      (refine (consequence_db _ _ r _ _ Hc); intros x us Hx; pose proof (Eq r Hin x us Hx); tauto).
  - (* a view of this stratum *)
    assert (Hro : reads_own s = false).
    { unfold nonrec in Hnr. rewrite forallb_forall in Hnr.
      specialize (Hnr s ltac:(apply in_or_app; left; apply in_or_app; right; left; reflexivity)).
      rewrite (proj2 (mem_iff _ _) Hh) in Hnr. cbn in Hnr. apply negb_true_iff. exact Hnr. }
    rewrite (sat_once n0 s d Hro) in E. injection E as E.
    destruct (apply_all_spec d s d) as [Iff _]. rewrite E in Iff.
    rewrite (Iff (h, vs)), (flat_apply_iff D s d (h, vs) Hr).
    assert (Eq : forall r, In r s -> forall x us, In x (body_rels (body r)) -> (In (x, us) d <-> In (x, us) d1)).
    { intros r Hin x us Hx. split; [apply I1 |]. intros H. destruct (F1 _ H) as [H' | H']; [exact H' |]. exfalso.
      exact (reads_own_no s r x Hro Hin Hx H'). }
    split.
    + intros [H | [r [Hin Hc]]]; [exfalso; exact (Hfr _ H Hh) |]. exists r.
      split; [apply VR; split; [symmetry; exact (consequence_head _ _ _ Hc) | auto] |].
      refine (consequence_db _ _ r _ _ Hc). intros x us Hx. exact (Eq r Hin x us Hx).
    + intros [r [Hin Hc]]. right. apply VR in Hin as [Eh [Hin | Hin]].
      * exfalso. apply (A2 h).
        -- apply in_heads_concat. eauto.
        -- cbn [app flat_map]. apply in_or_app. auto.
      * exists r. split; [exact Hin |]. refine (consequence_db _ _ r _ _ Hc). intros x us Hx. symmetry. exact (Eq r Hin x us Hx).
Qed.

Lemma gstable_incl : forall pl hs hs', (forall x, In x hs' -> In x hs) -> gstable pl hs -> gstable pl hs'.
Proof.
  intros pl hs hs' H St g Hg. destruct (St g Hg) as [A B]. split.
  - intros a x Ha Hx Hc. exact (A a x Ha Hx (H x Hc)).
  - intros h n Hl Hc. exact (B h n Hl (H h Hc)).
Qed.

Lemma dm_run : forall Dr D D' n0 ss0, strata_sep ss0 [] = true -> (forall x, In x (flat_map heads ss0) -> dmname x = false) ->
  Forall (rules_ok D) ss0 ->
  forall ss a plan pl d' d, ss0 = a ++ ss -> viewdef ss0 (flat_map heads a) d ->
  (forall f, In f d -> ~ In (fst f) (flat_map heads ss)) ->
  dx Dr pl d' d -> StronglySorted flt d' -> StronglySorted flt d -> gstable pl (flat_map heads ss) ->
  dm_ss_ok ss0 Dr pl plan (flat_map heads a) ss = true ->
  Forall (rules_ok D') (dm_strata ss0 Dr pl plan ss) ->
  match run_strata (S n0) (dm_strata ss0 Dr pl plan ss) d', run_strata (S n0) ss d with
  | Some x, Some y => dx Dr (dm_pl pl plan ss) x y /\ StronglySorted flt x /\ StronglySorted flt y
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros Dr D D' n0 ss0 Hsep Hnd Hr0. induction ss as [|s ss IH]; intros a plan pl d' d Ess HD Hfr Hx S' Sd St Hok Hr;
    cbn [dm_ss_ok dm_strata dm_pl] in *; apply andb_true_iff in Hok as [Hgs Hok]; apply Forall_app in Hr as [Hr1 Hr2];
    rewrite ix_run_strata_app;
    destruct (groups_run ss0 Dr _ _ D' d n0 (hd [] plan) pl d' HD Hx S' Hgs Hr1 St) as [e' [Ee [Se [Xe Ste]]]]; rewrite Ee.
  - cbn. auto.
  - apply andb_true_iff in Hok as [Hs Hok]. apply Forall_app in Hr2 as [Hr2 Hr3]. rewrite ix_run_strata_app.
    set (pl' := pushg pl (hd [] plan)) in *. cbn [flat_map] in Hfr, Ste.
    assert (Hin : In s ss0) by (rewrite Ess; apply in_or_app; right; left; reflexivity).
    pose proof (proj1 (Forall_forall _ _) Hr0 s Hin) as Hrs.
    assert (Hhs : forall x, In x (heads s) -> dmname x = false).
    { intros x Hxin. apply Hnd, in_flat_map. eauto. }
    pose proof (gstable_incl _ _ (heads s) (fun x H => in_or_app _ _ x (or_introl H)) Ste) as St1.
    pose proof (gstable_incl _ _ (flat_map heads ss) (fun x H => in_or_app _ _ x (or_intror H)) Ste) as St2.
    assert (Ess' : ss0 = (a ++ [s]) ++ ss) by (rewrite <- app_assoc; exact Ess).
    (* what the program's stratum leaves *)
    assert (Step : forall d1, saturate_ref (S n0) s d = Some d1 ->
              viewdef ss0 (flat_map heads (a ++ [s])) d1 /\ (forall f, In f d1 -> ~ In (fst f) (flat_map heads ss))).
    { intros d1 E1. split.
      - rewrite Ess'. apply (viewdef_step D a s ss d d1 n0); [rewrite <- Ess'; exact Hsep | exact Hrs | rewrite <- Ess'; exact HD | | exact E1].
        intros f Hf Hc. apply (Hfr f Hf), in_or_app. auto.
      - intros f Hf Hc. destruct (sat_frame _ _ _ _ E1) as [_ [F1 _]]. destruct (F1 f Hf) as [H | H].
        + apply (Hfr f H), in_or_app. auto.
        + rewrite Ess' in Hsep. destruct (sep_app (a ++ [s]) ss [] Hsep) as [A _]. apply (A (fst f)); [| exact Hc].
          rewrite flat_map_app. apply in_or_app. right. cbn [flat_map]. rewrite app_nil_r. exact H. }
    replace (flat_map heads a ++ heads s) with (flat_map heads (a ++ [s])) in Hok
      by (rewrite flat_map_app; cbn [flat_map]; rewrite app_nil_r; reflexivity).
    cbn [run_strata]. rewrite (saturate_eq (S n0) s d). unfold stratum_ok in Hs. destruct (dropped Dr s) eqn:Edr.
    + (* the stratum is gone *)
      cbn [run_strata]. apply negb_true_iff in Hs. rewrite (sat_once n0 s d Hs).
      pose proof (sat_once n0 s d Hs) as E1. destruct (Step _ E1) as [V1 F1]. destruct (sat_frame _ _ _ _ E1) as [I1 [G1 So1]].
      apply (IH (a ++ [s]) (tl plan) pl' e' _ Ess' V1 F1); auto.
      apply (dx_grow Dr pl' (heads s) e' d e' _ Xe St1 Hhs I1 G1); auto.
      intros f Hf. rewrite (dx_s _ _ _ _ Xe f Hf). split; [apply I1 |]. intros H. destruct (G1 f H) as [H' | H']; [exact H' |].
      exfalso. unfold heads in H'. apply in_map_iff in H' as [r [Eh Hrin]]. unfold dropped in Edr. rewrite forallb_forall in Edr.
      specialize (Edr r Hrin). rewrite Eh in Edr. unfold rd_ok in Hf. rewrite Edr, andb_false_r in Hf. discriminate.
    + cbn [run_strata]. rewrite (saturate_eq (S n0) (map (drw Dr pl') s) e'). inversion Hr2 as [|q qs Hr2' _]; subst q qs.
      assert (Hs' : forall r, In r s -> mem (head r) Dr = false /\ orule_ok Dr pl' r = true).
      { intros r Hrin. rewrite forallb_forall in Hs. specialize (Hs r Hrin). apply andb_true_iff in Hs as [H1 H2].
        apply negb_true_iff in H1. auto. }
      pose proof (sat_sim Dr pl' D D' s Hrs Hr2' St1 Hhs Hs' (S n0) e' d Xe Se Sd) as Sim.
      destruct (saturate_ref (S n0) (map (drw Dr pl') s) e') as [x|]; destruct (saturate_ref (S n0) s d) as [y|] eqn:E1;
        try contradiction; [| exact I].
      destruct Sim as [X1 [Sx Sy]]. destruct (Step y eq_refl) as [V1 F1].
      exact (IH (a ++ [s]) (tl plan) pl' x y Ess' V1 F1 X1 Sx Sy St2 Hok Hr3).
Qed.

(** ** The tick *)

(** States and inputs hold no fact the program derives, nor a new one. *)
Definition dm_facts_ok (p : prog) (d : db) : bool :=
  forallb (fun f => negb (dmname (fst f)) && negb (mem (fst f) (flat_map heads (strata p)))) d.

Lemma wf_rules : forall p, wf_prog p = true -> Forall (rules_ok (decls p)) (strata p) /\ rules_ok (decls p) (next_rules p).
Proof.
  intros p H. unfold wf_prog in H. repeat rewrite andb_true_iff in H. destruct H as [[[[H1 _] H2] _] _].
  rewrite forallb_forall in H1, H2. split; [| exact H2]. apply Forall_forall. intros s Hs r Hr. apply H1, in_concat. eauto.
Qed.

Lemma find_decl_filter : forall D Dr x, find_decl (filter (fun d => negb (mem (rname d) Dr)) D) x =
  if mem x Dr then None else find_decl D x.
Proof.
  induction D as [|d D IH]; intros Dr x; cbn [filter]; [destruct (mem x Dr); reflexivity |].
  destruct (mem (rname d) Dr) eqn:E; cbn [negb]; [| cbn [find_decl]];
    try (rewrite IH; cbn [find_decl]); destruct (String.eqb (rname d) x) eqn:En; try reflexivity;
    try (apply String.eqb_eq in En; subst x; rewrite E; reflexivity).
Qed.

Lemma dg_decls_role : forall D g d, In d (dg_decls D g) -> rrole d = Derived /\ In (rname d) (dg_names g).
Proof.
  intros D g d [<- | H]; [split; [reflexivity | left; reflexivity] |]. apply in_map_iff in H as [hn [<- H]].
  split; [reflexivity | right; exact (in_map snd _ _ H)].
Qed.

Lemma has_role_dm : forall p Dr G f,
  (forall d, In d (decls p) -> dmname (rname d) = false) ->
  (forall g x, In g G -> In x (dg_names g) -> dmname x = true) ->
  (forall x, In x Dr -> grole_of (decls p) x = Some Derived) ->
  has_role (filter (fun d => negb (mem (rname d) Dr)) (decls p) ++ flat_map (dg_decls (decls p)) G) Output f =
  if rd_ok Dr (fst f) then has_role (decls p) Output f else false.
Proof.
  intros p Dr G f HD HG HDr. unfold has_role. rewrite ix_find_decl_app, find_decl_filter.
  assert (N : forall d, find_decl (flat_map (dg_decls (decls p)) G) (fst f) = Some d -> rrole d = Derived /\ dmname (fst f) = true).
  { intros d E. destruct (ix_find_decl_name _ _ d E) as [En I]. apply in_flat_map in I as [g [Hg I]].
    destruct (dg_decls_role _ _ _ I) as [R M]. split; [exact R |]. rewrite <- En. exact (HG g _ Hg M). }
  unfold rd_ok. destruct (mem (fst f) Dr) eqn:Em.
  - rewrite andb_false_r. destruct (find_decl (flat_map (dg_decls (decls p)) G) (fst f)) as [d|] eqn:E; [| reflexivity].
    destruct (N d eq_refl) as [-> _]. reflexivity.
  - rewrite andb_true_r. destruct (find_decl (decls p) (fst f)) as [d|] eqn:E.
    + destruct (ix_find_decl_name _ _ d E) as [En I]. rewrite <- En, (HD d I). reflexivity.
    + destruct (find_decl (flat_map (dg_decls (decls p)) G) (fst f)) as [d|] eqn:E2.
      * destruct (N d eq_refl) as [-> ->]. reflexivity.
      * destruct (dmname (fst f)); reflexivity.
Qed.

Lemma dm_pl_names : forall Dr pl d' d, dx Dr pl d' d -> forall g x, In g pl -> In x (dg_names g) -> dmname x = true.
Proof. intros Dr pl d' d H. exact (dx_n _ _ _ _ H). Qed.

Theorem tick_dm : forall fuel p Dr plan s i, 0 < fuel -> dm_ok p Dr plan = true -> StronglySorted flt s ->
  dm_facts_ok p s = true -> dm_facts_ok p i = true ->
  tick fuel (dm_prog p Dr plan) s i = tick fuel p s i.
Proof.
  intros fuel p Dr plan s i Hf Hok Ss Hs Hi. destruct fuel as [|n0]; [lia |]. unfold dm_ok in Hok.
  repeat rewrite andb_true_iff in Hok. destruct Hok as [[[[[[[Hw Hd] Hh] Hsep] Hw'] Hss] Hnx] HDr].
  destruct (wf_rules p Hw) as [Hr Hrn]. destruct (wf_rules _ Hw') as [Hr' Hrn']. cbn [dm_prog strata decls next_rules] in Hr', Hrn'.
  rewrite forallb_forall in Hd, Hh, Hnx, HDr. unfold dm_facts_ok in Hs, Hi. rewrite forallb_forall in Hs, Hi.
  assert (Hd' : forall d, In d (decls p) -> dmname (rname d) = false) by (intros d H; apply negb_true_iff, Hd, H).
  assert (Hh' : forall x, In x (flat_map heads (strata p)) -> dmname x = false) by (intros x H; apply negb_true_iff, Hh, H).
  assert (HDr' : forall x, In x Dr -> grole_of (decls p) x = Some Derived).
  { intros x H. specialize (HDr x H). destruct (grole_of (decls p) x) as [[]|]; try discriminate. reflexivity. }
  rewrite !tick_eq. cbn [dm_prog strata decls next_rules]. set (d0 := add_facts i s).
  assert (F0 : forall f, In f d0 -> dmname (fst f) = false /\ ~ In (fst f) (flat_map heads (strata p))).
  { intros f Hin. assert (Q : negb (dmname (fst f)) && negb (mem (fst f) (flat_map heads (strata p))) = true).
    { apply in_add_facts in Hin as [Hin | Hin]; [exact (Hi f Hin) | exact (Hs f Hin)]. }
    apply andb_true_iff in Q as [Q1 Q2]. apply negb_true_iff in Q1, Q2. split; [exact Q1 |]. intros Hc. apply mem_iff in Hc. congruence. }
  assert (S0 : StronglySorted flt d0) by (apply add_facts_sorted; exact Ss).
  assert (X0 : dx Dr [] d0 d0).
  { split; [intros f _; reflexivity | intros g [] | intros g x [] |]. intros f Hin Hc. rewrite (proj1 (F0 f Hin)) in Hc. discriminate. }
  assert (V0 : viewdef (strata p) (flat_map heads (@nil (list rule))) d0) by (intros h H; discriminate).
  assert (G0 : gstable [] (flat_map heads (strata p))) by (intros g []).
  pose proof (dm_run Dr (decls p) _ n0 (strata p) Hsep Hh' Hr (strata p) [] plan [] d0 d0 eq_refl V0 (fun f H => proj2 (F0 f H))
                X0 S0 S0 G0 Hss Hr') as R.
  destruct (run_strata (S n0) (dm_strata (strata p) Dr [] plan (strata p)) d0) as [a|];
    destruct (run_strata (S n0) (strata p) d0) as [b|]; try contradiction; [| reflexivity].
  destruct R as [X [Sa Sb]]. cbv zeta. f_equal. f_equal.
  - apply fsorted_unique.
    + apply (proj1 (proj2 (proj2 (apply_all_spec a _ [])))). constructor.
    + apply (proj1 (proj2 (proj2 (apply_all_spec b _ [])))). constructor.
    + intros x. rewrite (proj1 (apply_all_spec a _ [])), (proj1 (apply_all_spec b _ [])).
      rewrite (flat_apply_iff _ _ a x Hrn'), (flat_apply_iff _ _ b x Hrn).
      assert (E : (exists r, In r (map (drw Dr (dm_pl [] plan (strata p))) (next_rules p)) /\ consequence (in_db a) r x) <->
                  (exists r, In r (next_rules p) /\ consequence (in_db b) r x)); [| tauto].
      split.
      * intros [r' [Hin Hc]]. apply in_map_iff in Hin as [r [<- Hin]]. exists r. split; [exact Hin |].
        exact (proj1 (drw_iff Dr _ a b r x (dx_s _ _ _ _ X) (dx_g _ _ _ _ X) (Hnx r Hin)) Hc).
      * intros [r [Hin Hc]]. eexists. split; [apply in_map, Hin |].
        exact (proj2 (drw_iff Dr _ a b r x (dx_s _ _ _ _ X) (dx_g _ _ _ _ X) (Hnx r Hin)) Hc).
  - rewrite !outputs_eq. apply fsorted_unique; [apply sorted_filter; exact Sa | apply sorted_filter; exact Sb |].
    intros f. rewrite !filter_In, (has_role_dm p Dr _ f Hd' (dx_n _ _ _ _ X) HDr').
    destruct (rd_ok Dr (fst f)) eqn:E; [rewrite (dx_s _ _ _ _ X f E); reflexivity |].
    split; intros [Hin C]; [discriminate |]. exfalso. unfold rd_ok in E. unfold has_role in C.
    destruct (mem (fst f) Dr) eqn:Em.
    + apply mem_iff in Em. specialize (HDr' _ Em). unfold grole_of in HDr'.
      destruct (find_decl (decls p) (fst f)) as [dd|]; [| discriminate]. cbn in HDr'. injection HDr' as HDr'. rewrite HDr' in C. discriminate.
    + rewrite andb_true_r in E. apply negb_false_iff in E.
      destruct (find_decl (decls p) (fst f)) as [dd|] eqn:Ed; [| discriminate].
      destruct (ix_find_decl_name _ _ dd Ed) as [En I]. rewrite <- En, (Hd' dd I) in E. discriminate.
Qed.

(** ** Whole runs

    What the host needs: states that hold only facts of declared states and
    inputs that hold only facts of declared inputs meet [dm_facts_ok], and a
    tick's next state is again such a state. So a server may run the
    rewritten program in the program's place from the first tick on. *)

Definition only_role (p : prog) (ro : role) (d : db) : Prop := forall f, In f d -> grole_of (decls p) (fst f) = Some ro.

Lemma strata_head_role : forall p x, wf_prog p = true -> In x (flat_map heads (strata p)) ->
  grole_of (decls p) x = Some Derived \/ grole_of (decls p) x = Some Output.
Proof.
  intros p x Hw Hx. apply in_heads_concat in Hx as [r [Hr <-]]. unfold wf_prog in Hw. repeat rewrite andb_true_iff in Hw.
  destruct Hw as [[[[H1 H2] _] _] _]. rewrite forallb_forall in H1, H2. specialize (H1 r Hr). specialize (H2 r Hr).
  unfold check_rule in H1. unfold grole_of. destruct (find_decl (decls p) (head r)) as [d|]; [| discriminate].
  destruct (check_body (decls p) [] (body r)) as [G|]; [| discriminate]. apply andb_true_iff in H1 as [H1 _].
  destruct (rwhen r); [| discriminate]. cbn [option_map]. destruct (rrole d); try discriminate; auto.
Qed.

Lemma facts_ok_role : forall p Dr plan ro d, dm_ok p Dr plan = true -> ro = State \/ ro = Input -> only_role p ro d ->
  dm_facts_ok p d = true.
Proof.
  intros p Dr plan ro d Hok Hro H. unfold dm_ok in Hok. repeat rewrite andb_true_iff in Hok.
  destruct Hok as [[[[[[[Hw Hd] _] _] _] _] _] _]. rewrite forallb_forall in Hd. unfold dm_facts_ok. apply forallb_forall.
  intros f Hf. specialize (H f Hf). apply andb_true_iff. split; apply negb_true_iff.
  - unfold grole_of in H. destruct (find_decl (decls p) (fst f)) as [dd|] eqn:E; [| discriminate].
    destruct (ix_find_decl_name _ _ dd E) as [En I]. rewrite <- En. apply negb_true_iff, Hd, I.
  - destruct (mem (fst f) (flat_map heads (strata p))) eqn:E; [| reflexivity]. exfalso. apply mem_iff in E.
    destruct (strata_head_role p (fst f) Hw E) as [Q | Q]; rewrite Q in H; destruct Hro as [-> | ->]; discriminate.
Qed.

Lemma tick_state_role : forall fuel p s i s' o, wf_prog p = true -> tick fuel p s i = Some (s', o) ->
  only_role p State s' /\ StronglySorted flt s'.
Proof.
  intros fuel p s i s' o Hw H. rewrite tick_eq in H. destruct (run_strata fuel (strata p) (add_facts i s)) as [d|]; [| discriminate].
  cbv zeta in H. injection H as <- _. destruct (apply_all_spec d (next_rules p) []) as [Iff [_ [So _]]].
  split; [| apply So; constructor]. intros f Hf. apply Iff in Hf as [[] | Hf]. destruct (ix_outs_head _ _ _ Hf) as [r [Hr ->]].
  unfold wf_prog in Hw. repeat rewrite andb_true_iff in Hw. destruct Hw as [[[_ H1] H2] _]. rewrite forallb_forall in H1, H2.
  specialize (H1 r Hr). specialize (H2 r Hr). unfold check_rule in H1. unfold grole_of.
  destruct (find_decl (decls p) (head r)) as [dd|]; [| discriminate].
  destruct (check_body (decls p) [] (body r)) as [G|]; [| discriminate]. apply andb_true_iff in H1 as [H1 _].
  destruct (rwhen r); [discriminate |]. cbn [option_map]. destruct (rrole dd); try discriminate; reflexivity.
Qed.

(** Every tick's outputs, and the last state. *)
Fixpoint ticks (fuel : nat) (p : prog) (s : db) (ins : list db) : option (db * list db) :=
  match ins with
  | [] => Some (s, [])
  | i :: ins' => match tick fuel p s i with
                 | Some (s1, o) => match ticks fuel p s1 ins' with Some (s2, os) => Some (s2, o :: os) | None => None end
                 | None => None end
  end.

Theorem ticks_dm : forall fuel p Dr plan, 0 < fuel -> dm_ok p Dr plan = true ->
  forall ins s, StronglySorted flt s -> only_role p State s -> Forall (only_role p Input) ins ->
  ticks fuel (dm_prog p Dr plan) s ins = ticks fuel p s ins.
Proof.
  intros fuel p Dr plan Hf Hok. induction ins as [|i ins IH]; intros s Ss Hs Hi; [reflexivity |].
  inversion Hi as [|i' ins' Hi1 Hi2]; subst. cbn [ticks].
  rewrite (tick_dm fuel p Dr plan s i Hf Hok Ss (facts_ok_role _ _ _ State s Hok (or_introl eq_refl) Hs)
             (facts_ok_role _ _ _ Input i Hok (or_intror eq_refl) Hi1)).
  destruct (tick fuel p s i) as [[s1 o]|] eqn:E; [| reflexivity].
  assert (Hw : wf_prog p = true) by (unfold dm_ok in Hok; repeat rewrite andb_true_iff in Hok; tauto).
  destruct (tick_state_role fuel p s i s1 o Hw E) as [R1 S1]. rewrite (IH s1 S1 R1 Hi2). reflexivity.
Qed.

Print Assumptions tick_dm.
Print Assumptions ticks_dm.
