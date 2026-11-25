(** * Aggregate stores for gend: [genda_by]'s tick refines [tick]

    The proofs are over any base generator [bgen] whose carried tables
    start with gend's and stand for the state as [brep] says (section
    [Base]: [bshape], [bproj], [btick], [bload], [bsorted]); they are
    instantiated for [gendo] ([genda_tick_spec], [genda_load_spec]) and for
    [gendkb] (gendko's kept page lists, else gendo: [gendak_tick_spec],
    [gendak_load_spec]).

    [crepa]: what [genda_by]'s carried tables stand for: the base's carried
    tables for the program without its served aggregates ([brep] on
    [strip l p]), then each aggregate's two stores ([sinv]:
    [S] counts and sums the collect rule's pairs per group, [H] is the fold
    head's facts encoded at its columns).

    [genda_tick_spec]: when [genda]'s step returns, the program's tick
    does too, with the same outputs, and the next tables stand for the
    next state. The proof runs the step in three parts:
    - the input check ([ne_any_ok]): the inputs have no facts of the
      served aggregates' relations;
    - gendo's code, with every global at or above the stores moved up and
      each fold head's input rows read off its [H] ([run_vsh], [vrel]):
      this is gendo's step on the inputs with the fold heads' facts, so
      [gendo_tick_spec] gives the stripped program's tick, which is the
      program's ([tick_strip]);
    - each aggregate's suffix ([sgen_ok]), from the state's delta and the
      negated relations' tables at the tick's start and end, which gendo's
      carried tables and step results give ([crepd_tab']).

    [genda_load_spec]: the load builds tables that stand for the state:
    gendo's load with its globals moved up (gendo_load_spec), then for each
    aggregate [lgen_ok]: [A]'s table by the collect rule's code over [P]'s
    and the negated relations' tables ([cg_head_ok]), one [S] row per group
    with its count and sum ([srows_fold]), sorted, and [H] from [S] ([hb_ok]). *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Plan Incr IncrProof AggMaint Gir GirFacts GirGen GirProof GirCarried
  GirSkip GirSkipW GirIndex GirFuse GirFuseView GirDeltaSub GirDelta GirDeltaOrder GirDeltaPage GirDeltaPageTick GirDeltaAggSem GirDeltaAggCode GirDeltaAgg GirDeltaAggProof.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** gendo's codec *)

Lemma gend_rels : forall fuel p g, gend fuel p = Some g -> 0 < fuel /\ gk_rels g = rsort (map rname (decls p)).
Proof.
  intros fuel p g Hg. unfold gend in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate].
  cbn [negb] in Hg. apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [_ Hf]. apply PeanoNat.Nat.ltb_lt in Hf.
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))))
    as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  match type of Hg with context [rstrict ?K] =>
    match K with _ ++ _ => destruct (rstrict K) eqn:HK; [| discriminate] end end.
  cbn [negb] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|] eqn:Hstys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [htys|] eqn:Hhtys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|]; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [wstrata ?f ?D ?s0 ?ss] => destruct (wstrata f D s0 ss) as [ms1|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [dnext ?C ?gv ?F ?rs ?D ?hs ?od ?s ?a] =>
    destruct (dnext C gv F rs D hs od s a) as [[s2 nexts]|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [hT|]; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-. split; [exact Hf | reflexivity].
Qed.

Lemma gendo_shape : forall fuel p g, gendo fuel p = Some g ->
  0 < fuel /\ gk_rels g = rsort (map rname (decls (gendo_prog p))) /\ rstrict (gk_rels g) = true /\
  gk_states g = states_of (gendo_prog p) ++ wnames (S (length (wheads (gendo_prog p))) + 2 * length (delta_states (gendo_prog p))) /\
  rstrict (gk_states g) = true.
Proof.
  intros fuel p g Hg. unfold gendo, gendx in Hg. destruct (ix_hyg (iord_prog p)); [| discriminate].
  destruct (gend_rels _ _ _ Hg) as [Hf Hr].
  destruct (gend_shape _ _ _ Hg) as [tys [stys [htys [_ [_ [_ [Hst [HK [HR _]]]]]]]]].
  unfold gendo_prog. rewrite Hr, Hst. auto.
Qed.

(** ** Lists *)

Lemma lk0_in : forall (l : list rel) a r, In r l -> nth_error l (lk0 (combine l (seq a (length l))) r - a) = Some r /\
  a <= lk0 (combine l (seq a (length l))) r.
Proof.
  induction l as [|x l IH]; intros a r H; [destruct H |]. unfold lk0. cbn [length seq combine lookup].
  destruct (String.eqb r x) eqn:E.
  - apply String.eqb_eq in E. subst. rewrite PeanoNat.Nat.sub_diag. split; [reflexivity | lia].
  - destruct H as [-> | H]; [rewrite String.eqb_refl in E; discriminate |].
    destruct (IH (S a) r H) as [H1 H2]. unfold lk0 in H1, H2.
    destruct (lookup (combine l (seq (S a) (length l))) r) as [i|]; [| lia].
    replace (i - a) with (S (i - S a)) by lia. split; [exact H1 | lia].
Qed.

Lemma lk0_in0 : forall (l : list rel) r, In r l -> nth_error l (lk0 (combine l (seq 0 (length l))) r) = Some r.
Proof. intros l r H. destruct (lk0_in l 0 r H) as [H1 _]. rewrite PeanoNat.Nat.sub_0_r in H1. exact H1. Qed.

Lemma facts_of_app_nil : forall K X rows, length rows = length K ->
  facts_of (K ++ X) (rows ++ repeat [] (length X)) = facts_of K rows.
Proof.
  induction K as [|r K IH]; intros X rows L.
  - destruct rows; [| discriminate]. cbn [app]. induction X as [|x X IHX]; [reflexivity |]. cbn. exact IHX.
  - destruct rows as [|vs rows]; [discriminate |]. cbn [app facts_of]. injection L as L. rewrite (IH X rows L). reflexivity.
Qed.

Lemma in_facts_of : forall K rows f, In f (facts_of K rows) <->
  exists j r vs, nth_error K j = Some r /\ nth_error rows j = Some vs /\ fst f = r /\ In (snd f) vs.
Proof.
  induction K as [|r K IH]; intros rows f; [cbn; split; [intros [] | intros [j [r [vs [H _]]]]; destruct j; discriminate] |].
  destruct rows as [|vs rows]; cbn [facts_of]; [split; [intros [] | intros [j [r' [vs [_ [H _]]]]]; destruct j; discriminate] |].
  rewrite in_app_iff, IH. split.
  - intros [Hf | [j [r' [vs' [H1 [H2 H3]]]]]].
    + apply in_map_iff in Hf as [x [<- Hx]]. exists 0, r, vs. auto.
    + exists (S j), r', vs'. auto.
  - intros [[|j] [r' [vs' [H1 [H2 [H3 H4]]]]]]; cbn in H1, H2.
    + injection H1 as <-. injection H2 as <-. left. apply in_map_iff. exists (snd f). destruct f; cbn in *; subst; auto.
    + right. exists j, r', vs'. auto.
Qed.


Lemma rel_args_map : forall r x vs, rel_args r (map (fun a => (x, a)) vs) = if String.eqb x r then vs else [].
Proof.
  intros r x vs. unfold rel_args. induction vs as [|v vs IH]; cbn; [destruct (String.eqb x r); reflexivity |].
  destruct (String.eqb x r) eqn:E; cbn; rewrite IH; reflexivity.
Qed.

Lemma rel_args_app : forall r a b, rel_args r (a ++ b) = rel_args r a ++ rel_args r b.
Proof. intros r a b. unfold rel_args. rewrite filter_app, map_app. reflexivity. Qed.

Lemma rel_args_facts_none : forall K rows r, ~ In r K -> rel_args r (facts_of K rows) = [].
Proof.
  induction K as [|x K IH]; intros rows r N; [reflexivity |]. destruct rows as [|vs rows]; [reflexivity |].
  cbn [facts_of]. rewrite rel_args_app, rel_args_map, IH by (intros H; apply N; right; exact H).
  destruct (String.eqb x r) eqn:E; [apply String.eqb_eq in E; subst; exfalso; apply N; left; reflexivity | reflexivity].
Qed.

Lemma rel_args_facts_of : forall K rows j r vs, NoDup K -> length rows = length K ->
  nth_error K j = Some r -> nth_error rows j = Some vs -> rel_args r (facts_of K rows) = vs.
Proof.
  induction K as [|x K IH]; intros rows j r vs Nd L Hj Hv; [destruct j; discriminate |].
  inversion Nd as [| ? ? Nx NdK]; subst.
  destruct rows as [|vs0 rows]; [discriminate |]. injection L as L. cbn [facts_of]. rewrite rel_args_app, rel_args_map.
  destruct j as [|j]; cbn in Hj, Hv.
  - injection Hj as <-. injection Hv as <-. rewrite String.eqb_refl, rel_args_facts_none by exact Nx. apply app_nil_r.
  - destruct (String.eqb x r) eqn:E.
    + apply String.eqb_eq in E. subst. exfalso. apply Nx. apply (nth_error_In _ _ Hj).
    + cbn [app]. exact (IH rows j r vs NdK L Hj Hv).
Qed.

(** ** What the carried tables of gendo's program give *)

Lemma crepd_tab : forall fuel q t s Pre Post j r, NoDup (states_of q) -> crepd fuel q t s -> nth_error (states_of q) j = Some r ->
  tab_at (Pre ++ t ++ Post) (length Pre + j)
         (if mem r (delta_states q)
          then Some (length Pre + (length (states_of q) + length (wheads q) + 1 + 2 * dindex (delta_states q) r),
                     S (length Pre + (length (states_of q) + length (wheads q) + 1 + 2 * dindex (delta_states q) r)))
          else None)
         (rel_args r s).
Proof.
  intros fuel q t s Pre Post j r NdS [Lt [Hd Hw]] Hj.
  destruct Hw as [Lmv [[Lc [Ss [Hsr Hst]]] _]].
  destruct (Hst j r Hj) as [gs [ts [Hgs [_ [Hrows _]]]]].
  assert (Hjk : j < length (states_of q)) by (apply nth_error_Some_length' in Hj; exact Hj).
  rewrite nth_error_firstn, (proj2 (PeanoNat.Nat.ltb_lt _ _) Hjk) in Hgs.
  unfold mview in Hgs. rewrite nth_error_map, (nth_error_seq' 0 (length (states_of q) + length (wheads q) + 1) j ltac:(lia)) in Hgs. cbn [option_map] in Hgs.
  rewrite PeanoNat.Nat.add_0_l, Hj in Hgs.
  assert (Gat : forall i x, nth_error t i = Some x -> nth_error (Pre ++ t ++ Post) (length Pre + i) = Some x).
  { intros i x Hi. rewrite nth_error_app2 by lia. replace (length Pre + i - length Pre) with i by lia. apply nth_error_app_l, Hi. }
  destruct (mem r (delta_states q)) eqn:Em.
  - destruct (Hd r (proj1 (mem_in r _) Em)) as [j' [B [P [M [Hj' [HB [HP [HM Hinv]]]]]]]].
    assert (Ej : j' = j).
    { apply (proj1 (NoDup_nth_error (states_of q)) NdS); [apply nth_error_Some_length' in Hj'; exact Hj' | rewrite Hj', Hj; reflexivity]. }
    subst j'.
    rewrite HB, HP, HM in Hgs. injection Hgs as <-. cbn [tab_at].
    exists B, P, M. split; [exact (Gat _ _ HB) |]. split; [exact (Gat _ _ HP) |]. split; [rewrite <- PeanoNat.Nat.add_succ_r; exact (Gat _ _ HM) |].
    split; [exact Hinv | exact Hrows].
  - cbn [tab_at]. exists gs. split; [| exact Hrows].
    destruct (nth_error t j) as [x|] eqn:Ex; [| discriminate]. rewrite Hgs in Ex. exact (Gat _ _ Ex).
Qed.

(** ** Code built by a fold, piece by piece *)

Lemma fold_steps : forall {A} (step : option (list ge) -> A -> option (list ge)) (len : A -> nat) (Pr : A -> nat -> list ge -> Prop) L acc0 sfx,
  (forall x, step None x = None) ->
  (forall sb x r, step (Some sb) x = Some r -> exists c, r = sb ++ c /\ length c = len x /\ Pr x (length sb) c) ->
  fold_left step L (Some acc0) = Some sfx ->
  exists codes, sfx = acc0 ++ concat codes /\ length codes = length L /\
    forall i x, nth_error L i = Some x -> exists c, nth_error codes i = Some c /\
      Pr x (fold_left (fun acc y => acc + len y) (firstn i L) (length acc0)) c.
Proof.
  intros A step len Pr L. induction L as [|x L IH]; intros acc0 sfx Hn Hs Hf.
  - cbn in Hf. injection Hf as <-. exists []. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    intros i y Hi. destruct i; discriminate.
  - cbn [fold_left] in Hf. destruct (step (Some acc0) x) as [r|] eqn:E.
    + destruct (Hs acc0 x r E) as [c [-> [Lc Pc]]].
      destruct (IH (acc0 ++ c) sfx Hn Hs Hf) as [codes [-> [Lcs Hcs]]].
      exists (c :: codes). split; [cbn [concat]; rewrite app_assoc; reflexivity |]. split; [cbn; rewrite Lcs; reflexivity |].
      intros [|i] y Hi; cbn in Hi.
      * injection Hi as <-. exists c. split; [reflexivity |]. exact Pc.
      * destruct (Hcs i y Hi) as [c' [H1 H2]]. exists c'. split; [exact H1 |]. cbn [firstn fold_left].
        rewrite length_app, Lc in H2. exact H2.
    + exfalso. clear IH Hs. revert Hf. induction L as [|y L IHL]; intros Hf; [discriminate |]. cbn [fold_left] in Hf. rewrite Hn in Hf. exact (IHL Hf).
Qed.

Lemma fold_add_const : forall {A} (L : list A) c b, fold_left (fun acc _ => acc + c) L b = b + c * length L.
Proof. intros A L. induction L as [|x L IH]; intros c b; cbn [fold_left length]; [lia | rewrite IH; lia]. Qed.

(** ** The input check, and an input's emptiness read off [H] *)

Lemma nlookup_some : forall {A} (f : A -> nat) (g : A -> ge) L j e,
  nlookup (map (fun x => (f x, g x)) L) j = Some e -> exists x, In x L /\ f x = j /\ e = g x.
Proof.
  intros A f g L j e H. unfold nlookup in H.
  destruct (find (fun qe => Nat.eqb (fst qe) j) (map (fun x => (f x, g x)) L)) as [qe|] eqn:F; [| discriminate].
  injection H as <-. apply find_some in F as [Hin Ej]. apply in_map_iff in Hin as [x [<- Hx]].
  cbn [fst snd] in *. apply PeanoNat.Nat.eqb_eq in Ej. exists x. auto.
Qed.

Lemma nlookup_none : forall {A} (f : A -> nat) (g : A -> ge) L j,
  nlookup (map (fun x => (f x, g x)) L) j = None -> forall x, In x L -> f x <> j.
Proof.
  intros A f g L j H x Hx E. unfold nlookup in H.
  destruct (find (fun qe => Nat.eqb (fst qe) j) (map (fun x => (f x, g x)) L)) as [qe|] eqn:F; [discriminate |].
  pose proof (find_none _ _ F (f x, g x) (in_map (fun x => (f x, g x)) L x Hx)) as N. cbn [fst] in N.
  rewrite E, PeanoNat.Nat.eqb_refl in N. discriminate.
Qed.

Lemma ne_tab_matchl : forall G rho g Hl G' rho' j rows, nth_error G g = Some (GA Hl) -> in_range (Z.of_nat (length Hl)) = true ->
  nth_error G' j = Some (raw_rows rows) -> length Hl = length rows ->
  geval G rho (ne_tab g) = geval G' rho' (XMatchL (XGlob j) (XConst (GB false)) (XConst (GB true))).
Proof.
  intros G rho g Hl G' rho' j rows H1 Hr H2 L. unfold ne_tab, gfalse, gtrue. rewrite geval_if, geval_prim. cbn [gevals].
  rewrite geval_prim. cbn [gevals]. rewrite gv_glob, H1. cbn [prim_sem]. rewrite Hr. rewrite gv_matchl, gv_glob, H2.
  unfold raw_rows. destruct rows as [|r rows]; destruct Hl as [|h Hl]; cbn in L; try discriminate; reflexivity.
Qed.

Lemma rel_args_norm : forall r X vs, In vs (rel_args r (norm X)) <-> In (r, vs) X.
Proof. intros r X vs. rewrite in_rel_args. apply norm_spec. Qed.

Lemma apart_b_spec : forall ngs, apart_b ngs = true -> negs_apart ngs.
Proof.
  intros ngs H x y Hx Hy. unfold apart_b in H. rewrite forallb_forall in H. specialize (H x Hx). rewrite forallb_forall in H.
  specialize (H y Hy). apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  assert (Oe : forall a b, oeqb a b = true -> a = b).
  { intros [[a1 a2]|] [[b1 b2]|] E; cbn in E; try discriminate; [| reflexivity].
    apply andb_true_iff in E as [E1 E2]. apply PeanoNat.Nat.eqb_eq in E1, E2. subst. reflexivity. }
  split; [| split].
  - intros E. rewrite E, PeanoNat.Nat.eqb_refl in H1. cbn [negb orb] in H1. apply andb_true_iff in H1 as [A1 A2].
    split; [apply String.eqb_eq, A1 | apply Oe, A2].
  - intros E. rewrite E, PeanoNat.Nat.eqb_refl in H2. cbn [negb orb] in H2. apply andb_true_iff in H2 as [A1 A2].
    split; [apply String.eqb_eq, A1 | apply Oe, A2].
  - intros E. rewrite E, String.eqb_refl in H3. cbn [negb orb] in H3. apply andb_true_iff in H3 as [A1 A3].
    apply andb_true_iff in A1 as [A1 A2]. apply PeanoNat.Nat.eqb_eq in A1, A2.
    destruct (list_eq_dec ty_eq_dec (ng_ts x) (ng_ts y)) as [E3 |]; [| discriminate]. auto.
Qed.

(** A state relation's table in the carried tables, wherever the code reads them. *)
Lemma crepd_tab' : forall fuel q t s G g o j r, NoDup (states_of q) -> crepd fuel q t s -> nth_error (states_of q) j = Some r ->
  nth_error G g = nth_error t j ->
  (if mem r (delta_states q)
   then exists pp mm, o = Some (pp, mm) /\
          nth_error G pp = nth_error t (length (states_of q) + length (wheads q) + 1 + 2 * dindex (delta_states q) r) /\
          nth_error G mm = nth_error t (S (length (states_of q) + length (wheads q) + 1 + 2 * dindex (delta_states q) r))
   else o = None) ->
  tab_at G g o (rel_args r s).
Proof.
  intros fuel q t s G g o j r NdS [Lt [Hd Hw]] Hj Hg Ho.
  destruct Hw as [Lmv [[Lc [Ss [Hsr Hst]]] _]].
  destruct (Hst j r Hj) as [gs [ts [Hgs [_ [Hrows _]]]]].
  assert (Hjk : j < length (states_of q)) by (apply nth_error_Some_length' in Hj; exact Hj).
  rewrite nth_error_firstn, (proj2 (PeanoNat.Nat.ltb_lt _ _) Hjk) in Hgs.
  unfold mview in Hgs. rewrite nth_error_map, (nth_error_seq' 0 (length (states_of q) + length (wheads q) + 1) j ltac:(lia)) in Hgs.
  cbn [option_map] in Hgs. rewrite PeanoNat.Nat.add_0_l, Hj in Hgs.
  destruct (mem r (delta_states q)) eqn:Em.
  - destruct (Hd r (proj1 (mem_in r _) Em)) as [j' [B [P [M [Hj' [HB [HP [HM Hinv]]]]]]]].
    assert (Ej : j' = j).
    { apply (proj1 (NoDup_nth_error (states_of q)) NdS); [apply nth_error_Some_length' in Hj'; exact Hj' | rewrite Hj', Hj; reflexivity]. }
    subst j'. destruct Ho as [pp [mm [-> [Hpp Hmm]]]].
    rewrite HB, HP, HM in Hgs. injection Hgs as <-. cbn [tab_at].
    exists B, P, M. rewrite Hg, HB, Hpp, HP, Hmm, HM. auto.
  - subst o. cbn [tab_at]. exists gs. split; [| exact Hrows].
    rewrite Hg. destruct (nth_error t j) as [x|] eqn:Ex; [| discriminate]. rewrite Hgs. reflexivity.
Qed.

Lemma crepd_arity : forall fuel q t s r ts vs, crepd fuel q t s -> In r (states_of q) -> cols (decls q) r = Some ts ->
  In vs (rel_args r s) -> length vs = length ts.
Proof.
  intros fuel q t s r ts vs [_ [_ [_ [[_ [_ [_ Hst]]] _]]]] Hr Hc Hv.
  destruct (In_nth_error _ _ Hr) as [j Hj]. destruct (Hst j r Hj) as [gs [ts' [_ [Hc' [_ F]]]]].
  rewrite Hc in Hc'. injection Hc' as <-. rewrite Forall_forall in F. exact (F vs Hv).
Qed.

(** ** Runs of concatenated code *)

Lemma run_concat : forall codes Gp G' (Post : nat -> list gv -> Prop),
  (forall i c G0 G1, nth_error codes i = Some c -> (exists pre, G0 = Gp ++ pre /\ length pre = sgen_len * i) ->
     run_defs G0 c = Some G1 -> exists vs, G1 = G0 ++ vs /\ length vs = sgen_len /\ Post i vs) ->
  run_defs Gp (concat codes) = Some G' ->
  exists vss, G' = Gp ++ concat vss /\ length vss = length codes /\
    forall i vs, nth_error vss i = Some vs -> length vs = sgen_len /\ Post i vs.
Proof.
  induction codes as [|c codes IH]; intros Gp G' Post H Hr.
  - cbn in Hr. injection Hr as <-. exists []. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    intros i vs Hi. destruct i; discriminate.
  - cbn [concat] in Hr. rewrite run_defs_app in Hr. destruct (run_defs Gp c) as [G1|] eqn:H1; [| discriminate].
    destruct (H 0 c Gp G1 eq_refl ltac:(exists []; rewrite app_nil_r; split; [reflexivity | cbn; lia]) H1) as [vs0 [-> [L0 P0]]].
    assert (H' : forall i c' G0 G2, nth_error codes i = Some c' -> (exists pre, G0 = (Gp ++ vs0) ++ pre /\ length pre = sgen_len * i) ->
                   run_defs G0 c' = Some G2 -> exists vs, G2 = G0 ++ vs /\ length vs = sgen_len /\ Post (S i) vs).
    { intros i c' G0 G2 Hi [pre [-> Lp]] Hr'. rewrite <- app_assoc in Hr' |- *.
      exact (H (S i) c' (Gp ++ vs0 ++ pre) G2 Hi ltac:(eexists; split; [reflexivity | rewrite length_app, L0, Lp; lia]) Hr'). }
    destruct (IH (Gp ++ vs0) G' (fun i vs => Post (S i) vs) H' Hr) as [vss [-> [Lv Hv]]].
    exists (vs0 :: vss). split; [cbn [concat]; rewrite app_assoc; reflexivity |]. split; [cbn; rewrite Lv; reflexivity |].
    intros [|i] vs Hi; cbn in Hi; [injection Hi as <-; auto | exact (Hv i vs Hi)].
Qed.

(** ** Reading gend's items in genda's globals *)

Lemma geval_items : forall Q c Bi Bi' X Bd E rho e, vrel Q c Bi Bi' X -> vok Q e = true ->
  GirFuseView.gok (fun j => Nat.ltb j (length (Bi ++ Bd))) e = true ->
  geval (Bi' ++ X ++ Bd ++ E) rho (vsh Q c (length X) e) = geval (Bi ++ Bd) rho e.
Proof.
  intros Q c Bi Bi' X Bd E rho e V Vk Gk. rewrite (geval_vsh e Q c Bi Bi' X (Bd ++ E) rho V Vk).
  rewrite app_assoc. rewrite <- (gren_id e _ Gk) at 1. apply (geval_gren e (fun j => Nat.ltb j (length (Bi ++ Bd))) (fun j => j) (Bi ++ Bd)); [exact Gk |].
  intros j Hj. apply PeanoNat.Nat.ltb_lt in Hj. apply nth_error_app1, Hj.
Qed.

Lemma gevals_items : forall Q c Bi Bi' X Bd E rho es, vrel Q c Bi Bi' X -> forallb (vok Q) es = true ->
  forallb (GirFuseView.gok (fun j => Nat.ltb j (length (Bi ++ Bd)))) es = true ->
  gevals (Bi' ++ X ++ Bd ++ E) rho (map (vsh Q c (length X)) es) = gevals (Bi ++ Bd) rho es.
Proof.
  intros Q c Bi Bi' X Bd E rho es V. induction es as [|e es IH]; intros Vk Gk; [reflexivity |].
  cbn [forallb] in Vk, Gk. apply andb_true_iff in Vk as [V1 V2]. apply andb_true_iff in Gk as [G1 G2].
  cbn [map gevals]. rewrite (geval_items Q c Bi Bi' X Bd E rho e V V1 G1), (IH V2 G2). reflexivity.
Qed.

Lemma Forall2_impl_in : forall {A B} (R R' : A -> B -> Prop) l1 l2,
  (forall a b, In a l1 -> R a b -> R' a b) -> Forall2 R l1 l2 -> Forall2 R' l1 l2.
Proof.
  intros A B R R' l1 l2 H F. induction F as [|x y l1 l2 Hxy F IH]; constructor.
  - apply H; [left; reflexivity | exact Hxy].
  - apply IH. intros a b Ha Hab. apply H; [right; exact Ha | exact Hab].
Qed.

(** ** The served aggregates *)

Lemma in_lia_gen : forall {A B} (l : list A) (ags : list B) b i a ag, In ((i, a), ag) (combine (combine (seq b (length l)) l) ags) ->
  b <= i /\ nth_error l (i - b) = Some a /\ nth_error ags (i - b) = Some ag.
Proof.
  intros A B l. induction l as [|x l IH]; intros ags b i a ag H; [destruct H |].
  destruct ags as [|y ags]; [destruct H |]. cbn [length seq combine] in H. destruct H as [E | H].
  - injection E as <- <- <-. rewrite PeanoNat.Nat.sub_diag. split; [lia | auto].
  - destruct (IH ags (S b) i a ag H) as [L [H1 H2]]. replace (i - b) with (S (i - S b)) by lia. split; [lia | auto].
Qed.

Lemma in_lia_ags : forall {A B} (l : list A) (ags : list B) i a ag, In ((i, a), ag) (combine (combine (seq 0 (length l)) l) ags) ->
  nth_error l i = Some a /\ nth_error ags i = Some ag.
Proof. intros A B l ags i a ag H. destruct (in_lia_gen l ags 0 i a ag H) as [_ H1]. rewrite PeanoNat.Nat.sub_0_r in H1. exact H1. Qed.

Lemma lia_ags_in : forall {A B} (l : list A) (ags : list B) i a ag, nth_error l i = Some a -> nth_error ags i = Some ag ->
  In ((i, a), ag) (combine (combine (seq 0 (length l)) l) ags).
Proof.
  intros A B l ags i a ag H1 H2. apply (nth_error_In _ i). apply nth_error_combine'; [| exact H2].
  apply nth_error_combine'; [| exact H1]. rewrite (nth_error_seq' 0 (length l) i ltac:(apply nth_error_Some_length' in H1; exact H1)). reflexivity.
Qed.

Lemma saggs_ok_hnodup : forall p l, saggs_ok p l = true -> NoDup (map sa_h l).
Proof.
  intros p l. induction l as [|a l IH]; intros H; cbn [map]; constructor.
  - cbn [saggs_ok] in H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H.
    intros Hin. apply in_map_iff in Hin as [b [Eb Hb]]. specialize (H b Hb). rewrite Eb in H. cbn [mem existsb] in H.
    rewrite String.eqb_refl in H. cbn in H. rewrite orb_true_r in H. discriminate.
  - cbn [saggs_ok] in H. apply andb_true_iff in H as [_ H]. exact (IH H).
Qed.

Lemma nodup_map_eq : forall {A B} (f : A -> B) l a b, NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  intros A B f l. induction l as [|x l IH]; intros a b Nd Ha Hb E; [destruct Ha |]. cbn [map] in Nd. inversion Nd as [| ? ? Nx Nd']; subst.
  destruct Ha as [<- | Ha], Hb as [<- | Hb]; [reflexivity | | | exact (IH a b Nd' Ha Hb E)].
  - exfalso. apply Nx. rewrite E. apply in_map, Hb.
  - exfalso. apply Nx. rewrite <- E. apply in_map, Ha.
Qed.

Lemma saggs_spec : forall p, saggs p <> [] -> saggs_ok p (saggs p) = true /\ forall a, In a (saggs p) -> store_ok (decls p) a = true.
Proof.
  intros p H. unfold saggs in *. destruct (saggs_ok p (filter (store_ok (decls p)) (sagg_cands (strata p)))) eqn:E; [| contradiction].
  split; [exact E |]. intros a Ha. apply filter_In in Ha as [_ Ha]. exact Ha.
Qed.

Lemma hfacts_all_in : forall l s f, In f (hfacts_all l s) <-> exists a, In a l /\ In f (hfacts a s).
Proof. intros l s f. unfold hfacts_all. rewrite in_flat_map. reflexivity. Qed.

(** ** Lists of results *)

Lemma firstn_app_len : forall {A} (a b : list A) k, length a = k -> firstn k (a ++ b) = a.
Proof. intros A a b k <-. rewrite firstn_app, PeanoNat.Nat.sub_diag, firstn_all. cbn. apply app_nil_r. Qed.

Lemma skipn_app_len : forall {A} (a b : list A) k, length a = k -> skipn k (a ++ b) = b.
Proof. intros A a b k <-. rewrite skipn_app, PeanoNat.Nat.sub_diag, skipn_all. reflexivity. Qed.

Lemma all_some_map_app : forall {A B} (f : A -> option B) a b r, all_some (map f (a ++ b)) = Some r ->
  exists ra rb, r = ra ++ rb /\ all_some (map f a) = Some ra /\ all_some (map f b) = Some rb.
Proof.
  intros A B f a b r H. rewrite map_app, all_some_app in H.
  destruct (all_some (map f a)) as [ra|]; [| discriminate]. destruct (all_some (map f b)) as [rb|]; [| discriminate].
  injection H as <-. exists ra, rb. auto.
Qed.

Lemma gevals_length : forall G rho es vs, gevals G rho es = Some vs -> length vs = length es.
Proof.
  intros G rho es. induction es as [|e es IH]; intros vs H; cbn in H; [injection H as <-; reflexivity |].
  destruct (geval G rho e); [| discriminate]. destruct (gevals G rho es) as [vs'|] eqn:E; [| discriminate].
  injection H as <-. cbn. rewrite (IH vs' eq_refl). reflexivity.
Qed.

Lemma gevals_nils : forall G rho k, gevals G rho (nils k) = Some (repeat (GL []) k).
Proof.
  intros G rho k. unfold nils. generalize 0. induction k as [|k IH]; intros b; [reflexivity |].
  cbn [seq map gevals]. rewrite gv_nil, IH. reflexivity.
Qed.

Lemma unrows_nils : forall k, all_some (map unrows (repeat (GL []) k)) = Some (repeat [] k).
Proof. induction k as [|k IH]; [reflexivity |]. cbn [repeat map all_some]. cbn [unrows map all_some]. rewrite IH. reflexivity. Qed.


Lemma facts_of_app_nil' : forall K X rows k, length rows = length K -> length X = k ->
  facts_of (K ++ X) (rows ++ repeat [] k) = facts_of K rows.
Proof. intros K X rows k L <-. apply facts_of_app_nil, L. Qed.

Lemma gevals_nth : forall G rho es vs i e, gevals G rho es = Some vs -> nth_error es i = Some e -> geval G rho e = nth_error vs i.
Proof.
  intros G rho es. induction es as [|e0 es IH]; intros vs i e H Hi; [destruct i; discriminate |]. cbn in H.
  destruct (geval G rho e0) as [v|] eqn:E0; [| discriminate]. destruct (gevals G rho es) as [vs'|] eqn:E; [| discriminate].
  injection H as <-. destruct i as [|i]; cbn in Hi |- *; [injection Hi as <-; exact E0 | exact (IH vs' i e eq_refl Hi)].
Qed.

Lemma gitem_spec : forall (mv : nat -> nat) items j x, option_map mv (glob_of (nth j items XBail)) = Some x ->
  exists g, nth_error items j = Some (XGlob g) /\ x = mv g.
Proof.
  intros mv items j x H. destruct (Compare_dec.lt_dec j (length items)) as [L | L].
  - destruct (nth_error items j) as [e|] eqn:E; [| apply nth_error_None in E; lia].
    rewrite (List.nth_error_nth items j XBail E) in H. destruct e; try discriminate. cbn in H. injection H as <-. exists i. auto.
  - rewrite nth_overflow in H by lia. discriminate.
Qed.

Lemma fold_firstn_const : forall {A} (L : list A) i c b, i <= length L -> fold_left (fun acc _ => acc + c) (firstn i L) b = b + c * i.
Proof. intros A L i c b H. rewrite fold_add_const, length_firstn. f_equal. f_equal. lia. Qed.

Lemma sgen_length : forall a tsP kts hts vt zrow ag b code, sgen a tsP kts hts vt zrow ag b = Some code -> length code = sgen_len.
Proof.
  intros a tsP kts hts vt zrow ag b code H. unfold sgen in H. cbv zeta in H.
  repeat match type of H with context [obind ?x _] => destruct x; cbn [obind] in H; [| discriminate] end.
  injection H as <-. reflexivity.
Qed.

Lemma nth_concat_fixed : forall {A} (vss : list (list A)) k i vs j, (forall i' vs', nth_error vss i' = Some vs' -> length vs' = k) ->
  nth_error vss i = Some vs -> j < k -> nth_error (concat vss) (k * i + j) = nth_error vs j.
Proof.
  intros A vss k. induction vss as [|v vss IH]; intros i vs j H Hi Hj; [destruct i; discriminate |].
  cbn [concat]. destruct i as [|i]; cbn in Hi.
  - injection Hi as <-. rewrite PeanoNat.Nat.mul_0_r, PeanoNat.Nat.add_0_l. apply nth_error_app1. rewrite (H 0 v eq_refl). exact Hj.
  - pose proof (H 0 v eq_refl) as Lv. rewrite nth_error_app2 by (rewrite Lv; lia). rewrite Lv.
    replace (k * S i + j - k) with (k * i + j) by lia. apply (IH i vs j); [| exact Hi | exact Hj].
    intros i' vs' H'. exact (H (S i') vs' H').
Qed.

Lemma nth_error_combine_inv : forall {A B} (l1 : list A) (l2 : list B) i x y,
  nth_error (combine l1 l2) i = Some (x, y) -> nth_error l1 i = Some x /\ nth_error l2 i = Some y.
Proof.
  intros A B l1. induction l1 as [|a l1 IH]; intros [|b l2] i x y H; destruct i; cbn in *; try discriminate.
  - injection H as <- <-. auto.
  - exact (IH l2 i x y H).
Qed.

Lemma lia_nth_inv : forall {A B} (l : list A) (ags : list B) i i' a ag,
  nth_error (combine (combine (seq 0 (length l)) l) ags) i = Some ((i', a), ag) ->
  i' = i /\ nth_error l i = Some a /\ nth_error ags i = Some ag.
Proof.
  intros A B l ags i i' a ag H. apply nth_error_combine_inv in H as [H1 H2]. apply nth_error_combine_inv in H1 as [H0 H1].
  assert (Li : i < length l) by (apply nth_error_Some_length' in H1; exact H1).
  rewrite (nth_error_seq' 0 (length l) i Li) in H0. injection H0 as <-. auto.
Qed.

(** ** What [genda]'s carried tables stand for *)

(** gend's carried tables: the states, the cached heads, the flags row,
    each delta state's two overlays. *)
Definition agg_nc (q : prog) : nat := length (states_of q) + length (wheads q) + 1 + 2 * length (delta_states q).

Lemma nth_firstn_lt : forall {A} (l : list A) n i, i < n -> nth_error (firstn n l) i = nth_error l i.
Proof. intros A l n i H. rewrite nth_error_firstn, (proj2 (PeanoNat.Nat.ltb_lt _ _) H). reflexivity. Qed.

(** ** The base generator *)

Section Base.

(** [bgen]: the base's code for a program (on [gendo_prog] of it, as gendo's
    and gendko's); [brep]: what its carried tables stand for. *)
Variable bgen : nat -> prog -> option gcodec.
Variable brep : nat -> prog -> ctabs -> db -> Prop.

(** Its carried tables are the states', then tables named by [wnames]. *)
Hypothesis bshape : forall fuel p g, bgen fuel p = Some g ->
  0 < fuel /\ gk_rels g = rsort (map rname (decls (gendo_prog p))) /\ rstrict (gk_rels g) = true /\
  (exists w, gk_states g = states_of (gendo_prog p) ++ wnames w) /\ rstrict (gk_states g) = true.

(** Its first [agg_nc] carried tables are gend's ([crepd]). *)
Hypothesis bproj : forall fuel p g t s, bgen fuel p = Some g -> brep fuel p t s ->
  length t = length (gk_states g) /\ agg_nc (gendo_prog p) <= length t /\
  crepd fuel (gendo_prog p) (firstn (agg_nc (gendo_prog p)) t) s.

Hypothesis btick : forall fuel p g t s inputs t' adds dels outs,
  bgen fuel p = Some g -> brep fuel p t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ brep fuel p t' s' /\ adds = fresh s' s /\ dels = fresh s s'.

Hypothesis bload : forall fuel p g s t,
  bgen fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> brep fuel p t s.

Hypothesis bsorted : forall fuel p t s, brep fuel p t s -> StronglySorted flt s.

Definition crepl (fuel : nat) (p : prog) (l : list sagg) (t : ctabs) (s : db) : Prop :=
  let p' := strip l p in let q := gendo_prog p' in
  exists nc, brep fuel p' (firstn nc t) s /\ length t = nc + 2 * length l /\
  forall i a, nth_error l i = Some a -> exists hts Sv Hv, cols (decls q) (sa_h a) = Some hts /\
     nth_error t (nc + 2 * i) = Some Sv /\ nth_error t (S (nc + 2 * i)) = Some Hv /\ sinv a hts s Sv Hv.

Definition crepa (fuel : nat) (p : prog) (t : ctabs) (s : db) : Prop :=
  match saggs p with
  | [] => brep fuel p t s
  | _ => crepl fuel p (saggs p) t s
  end.

Lemma all_some_Forall2 : forall {A B} (f : A -> option B) l ys, all_some (map f l) = Some ys -> Forall2 (fun x y => f x = Some y) l ys.
Proof.
  intros A B f l. induction l as [|x l IH]; intros ys H; cbn in H; [injection H as <-; constructor |].
  destruct (f x) as [y|] eqn:E; [| discriminate]. destruct (all_some (map f l)) as [ys'|] eqn:E'; [| discriminate].
  injection H as <-. constructor; [exact E | exact (IH ys' eq_refl)].
Qed.

Lemma match_cons : forall {A T} (l : list A) (a b : T), l <> [] -> match l with [] => a | _ :: _ => b end = b.
Proof. intros A T l a b H. destruct l; [contradiction | reflexivity]. Qed.

Theorem genda_by_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  genda_by bgen fuel p = Some g -> crepa fuel p t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepa fuel p t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros fuel p g t s inputs t' adds dels outs Hg Hc Hstep.
  unfold crepa in Hc |- *. unfold genda_by, genda_with in Hg. cbv zeta in Hg.
  set (l := saggs p) in *. assert (El : l = saggs p) by reflexivity. clearbody l.
  assert (Hl : l = [] \/ l <> []) by (destruct l; [left; reflexivity | right; discriminate]).
  destruct Hl as [Hl | Hl].
  { rewrite Hl in Hg, Hc |- *. exact (btick fuel p g t s inputs t' adds dels outs Hg Hc Hstep). }
  destruct l as [|a0 l0]; [contradiction |]. cbv iota in Hg, Hc |- *. set (l := a0 :: l0) in *. assert (Hl0 : l <> []) by discriminate. clearbody l. clear Hl. unfold crepl in Hc |- *.
  destruct (bgen fuel (strip l p)) as [g'|] eqn:Hg'; [| discriminate]. cbn [obind] in Hg.
  destruct (bshape _ _ _ Hg') as [Hfuel [HR [HRs [[w HK] HKs]]]].
  set (p' := strip l p) in *. set (q := gendo_prog p') in *. set (D := decls q) in *.
  set (R := gk_rels g') in *. set (n := length R) in *. set (K := gk_states g') in *. set (nc := length K) in *.
  set (no := length (gk_outs g')) in *.
  set (st := states_of q) in *. set (k := length st) in *. set (m := length (wheads q)) in *. set (DS := delta_states q) in *.
  set (ns := 2 * length l) in *.
  destruct (gk_step g') as [ds main] eqn:Estep. cbn [gp_defs gp_main] in Hg.
  destruct main as [| | | | | | items | | | | | | | | | | | | | ]; try discriminate.
  destruct (gk_dump g') as [dds dmain] eqn:Edump. cbn [gp_defs gp_main] in Hg.
  destruct dds; [| discriminate].
  destruct dmain as [| | | | | | ditems | | | | | | | | | | | | | ]; try discriminate.
  destruct (gk_load g') as [lds lmain] eqn:Eload.
  destruct lmain as [| | | | | | litems | | | | | | | | | | | | | ]; try discriminate.
  match type of Hg with context [if negb ?c then None else _] => destruct c eqn:Hlen; cbn [negb] in Hg; [| discriminate] end.
  apply andb_true_iff in Hlen as [Hlen Hlgok]. apply andb_true_iff in Hlen as [Hlen HKext].
  apply andb_true_iff in Hlen as [Hlen Hlitems]. apply andb_true_iff in Hlen as [Hitems Hditems].
  apply PeanoNat.Nat.eqb_eq in Hitems, Hditems, Hlitems.
  set (mv := fun j : nat => if j <? n + nc then j else j + S ns) in *.
  set (sj := lk0 (combine st (seq 0 k))) in *.
  set (ri := lk0 (combine R (seq 0 n))) in *.
  set (lia := combine (seq 0 (length l)) l) in *.
  match type of Hg with context [all_some (map ?F lia)] => set (Fag := F) in Hg end.
  destruct (all_some (map Fag lia)) as [ags|] eqn:Hags; [| discriminate]. cbn [obind] in Hg.
  set (Q := map (fun iag : nat * sagg * aglob => (ri (sa_h (snd (fst iag))), ne_tab (ag_H (snd iag)))) (combine lia ags)) in *.
  set (Rp := map (fun iag : nat * sagg * aglob => (ri (sa_h (snd (fst iag))), XGlob (ag_H (snd iag)))) (combine lia ags)) in *.
  match type of Hg with context [if negb ?c then None else _] => destruct c eqn:Hchk; cbn [negb] in Hg; [| discriminate] end.
  match type of Hg with context [fold_left ?f (combine lia ags) (Some [])] =>
    set (Fs := f) in Hg; destruct (fold_left Fs (combine lia ags) (Some [])) as [sfx|] eqn:Hsfx; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [fold_left ?f lia (Some [])] =>
    set (Fl := f) in Hg; destruct (fold_left Fl lia (Some [])) as [lsfx|] eqn:Hlsfx; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-.
  (* ---- the carried tables ---- *)
  destruct Hc as [nc' [Hb0 [Lt Hstores]]].
  destruct (bproj _ _ _ _ _ Hg' Hb0) as [Lb0 [Lnc0 Hcd]].
  assert (Enc : nc' = nc) by (rewrite length_firstn in Lb0; fold K nc in Lb0; lia). subst nc'.
  set (nc0 := agg_nc q) in *.
  assert (Lnc : nc0 <= nc) by (rewrite length_firstn, PeanoNat.Nat.min_l in Lnc0 by (rewrite Lt; lia); exact Lnc0).
  set (t0 := firstn nc t) in *. set (X0 := skipn nc t) in *.
  assert (Et : t = t0 ++ X0) by (symmetry; apply firstn_skipn).
  assert (Lt0 : length t0 = nc) by (unfold t0; rewrite length_firstn; lia).
  assert (LX0 : length X0 = ns) by (unfold X0; rewrite length_skipn; lia).
  (* ---- the step ---- *)
  unfold genc_tick in Hstep. cbn [gk_step gk_rels gk_outs gk_states gp_defs gp_main] in Hstep.
  assert (SR : StronglySorted slt R) by (apply rstrict_sorted, HRs).
  assert (NdR : NoDup R) by (apply slt_nodup, SR).
  assert (SK : StronglySorted slt K) by (apply rstrict_sorted, HKs).
  assert (NdK : NoDup K) by (apply slt_nodup, SK).
  set (I := norm (ix_strip inputs)) in *.
  assert (SI : StronglySorted flt I) by apply norm_spec.
  rewrite (split_rels_spec R I SI SR) in Hstep.
  unfold ir_step, ir_step_ref, run_prog in Hstep. cbn [gp_defs gp_main run_defs] in Hstep.
  set (Gr := map raw_rows (map (fun r => rel_args r I) R)) in *.
  assert (LGr : length Gr = n) by (unfold Gr; rewrite !length_map; reflexivity).
  destruct (geval (Gr ++ t) [] (XIf (ne_any (flat_map ag_qin ags)) XBail (XConst GU))) as [vchk|] eqn:Hchkv; [| discriminate].
  rewrite run_defs_app in Hstep.
  destruct (run_defs ((Gr ++ t) ++ [vchk]) (vmapr Q Rp (n + nc) (S ns) ds)) as [Gp|] eqn:Hp; [| discriminate].
  destruct (run_defs Gp sfx) as [Gf|] eqn:Hf; [| discriminate].
  match type of Hstep with context [geval Gf [] ?mn] => set (MAIN := mn) in Hstep end.
  destruct (geval Gf [] MAIN) as [vm|] eqn:Hmain; [| discriminate].
  destruct vm as [| | | | res | | | | | |]; try discriminate.
  match type of Hstep with context [all_some (map unrows (firstn ?nr res))] =>
    destruct (all_some (map unrows (firstn nr res))) as [rows|] eqn:Hrows; [| discriminate] end.
  injection Hstep as Et' Ea Ed Eo.
  (* ---- the checks ---- *)
  apply andb_true_iff in Hchk as [Hchk HAp]. apply andb_true_iff in Hchk as [Hchk HBl].
  apply andb_true_iff in Hchk as [Hchk HGk]. apply andb_true_iff in Hchk as [HA HVk].
  assert (Hlia : forall i a, nth_error l i = Some a -> nth_error lia i = Some (i, a)).
  { intros i a Hi. unfold lia. apply nth_error_combine'; [| exact Hi]. rewrite (nth_error_seq' 0 (length l) i ltac:(apply nth_error_Some_length' in Hi; exact Hi)). reflexivity. }
  assert (Lags : length ags = length l) by (rewrite (all_some_length' _ _ _ Hags); unfold lia; rewrite length_combine, length_seq; lia).
  assert (Hagi : forall i a ag, nth_error l i = Some a -> nth_error ags i = Some ag ->
    ag_S ag = n + nc + 2 * i /\ ag_H ag = S (n + nc + 2 * i) /\
    ag_qin ag = map ri ([sa_A a; sa_h a] ++ sa_src a) /\
    option_map mv (glob_of (nth (no + nc + sj (sh_rel (sa_sh a))) items XBail)) = Some (ag_dP ag) /\
    option_map mv (glob_of (nth (no + sj (sh_rel (sa_sh a))) items XBail)) = Some (ag_aP ag) /\
    ag_Pold ag = n + sj (sh_rel (sa_sh a)) /\
    (ag_negs ag <> [] -> mem (sh_rel (sa_sh a)) DS = false) /\
    negs_match a (ag_negs ag) /\
    forall x, In x (ag_negs ag) -> In (ng_N x) (map fst (negs (sh_rest (sa_sh a)))) /\ cols D (ng_N x) = Some (ng_ts x) /\
      option_map mv (glob_of (nth (no + sj (ng_N x)) items XBail)) = Some (ng_add x) /\
      option_map mv (glob_of (nth (no + nc + sj (ng_N x)) items XBail)) = Some (ng_del x) /\
      ng_old x = n + sj (ng_N x) /\
      ng_oldo x = (if mem (ng_N x) DS then Some (n + (k + m + 1 + 2 * dindex DS (ng_N x)), S (n + (k + m + 1 + 2 * dindex DS (ng_N x)))) else None) /\
      option_map mv (glob_of (nth (no + 2 * nc + sj (ng_N x)) items XBail)) = Some (ng_new x) /\
      (if mem (ng_N x) DS
       then exists pp mm, ng_newo x = Some (pp, mm) /\
              option_map mv (glob_of (nth (no + 2 * nc + (k + m + 1 + 2 * dindex DS (ng_N x))) items XBail)) = Some pp /\
              option_map mv (glob_of (nth (no + 2 * nc + S ((k + m + 1 + 2 * dindex DS (ng_N x)))) items XBail)) = Some mm
       else ng_newo x = None)).
  { intros i a ag Hi Hg. destruct (all_some_nth _ _ _ i (i, a) Hags (Hlia i a Hi)) as [ag' [HF Hn]].
    rewrite Hg in Hn. injection Hn as <-. rename HF into Hff. unfold Fag in Hff. cbn beta in Hff. cbn [fst snd] in Hff.
    destruct (option_map mv (glob_of (nth (no + nc + sj (sh_rel (sa_sh a))) items XBail))) as [dP|] eqn:HdP; [| discriminate].
    cbn [obind] in Hff.
    destruct (option_map mv (glob_of (nth (no + sj (sh_rel (sa_sh a))) items XBail))) as [aP|] eqn:HaP; [| discriminate].
    cbn [obind] in Hff.
    match type of Hff with context [obind ?x0e _] => destruct x0e as [x0|] eqn:Hx0; [| discriminate] end.
    cbn [obind] in Hff.
    match type of Hff with context [all_some (map ?Fn (negs (sh_rest (sa_sh a))))] =>
      destruct (all_some (map Fn (negs (sh_rest (sa_sh a))))) as [ngs|] eqn:Hngs; [| discriminate];
      pose proof (all_some_Forall2 _ _ _ Hngs) as F2 end.
    cbn [obind] in Hff.
    destruct (match ngs with [] => false | _ :: _ => mem (sh_rel (sa_sh a)) DS end) eqn:HPd; [discriminate |].
    injection Hff as <-. cbn [ag_S ag_H ag_qin ag_dP ag_aP ag_Pold ag_negs].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [reflexivity |].
    split; [intros Hne; destruct ngs; [contradiction | exact HPd] |].
    split.
    - assert (Hx0' : forall nps, In nps (negs (sh_rest (sa_sh a))) -> first_var (sa_sh a) = Some x0).
      { intros nps Hn. destruct (negs (sh_rest (sa_sh a))) as [|? ?]; [destruct Hn | exact Hx0]. }
      unfold negs_match. refine (Forall2_impl_in _ _ _ _ _ F2). intros nps x Hnps Hx. cbv beta in Hx.
      destruct (link x0 (snd nps)) as [c|] eqn:Hc; [| discriminate]. cbn [obind] in Hx.
      destruct (cols D (fst nps)) as [ts|]; [| discriminate]. cbn [obind] in Hx.
      repeat match type of Hx with context [obind ?e _] => destruct e; [cbn [obind] in Hx | discriminate] end.
      injection Hx as <-. cbn [ng_N ng_len ng_c]. split; [reflexivity |]. split; [reflexivity |].
      exists x0. split; [| exact Hc].
      exact (Hx0' nps Hnps).
    - intros x Hx. destruct (Forall2_in_r _ _ _ _ F2 Hx) as [nps [Hnps Hx']]. cbv beta in Hx'.
      destruct (link x0 (snd nps)) as [c|] eqn:Hc; [| discriminate]. cbn [obind] in Hx'.
      destruct (cols D (fst nps)) as [ts|] eqn:Hts; [| discriminate]. cbn [obind] in Hx'.
      destruct (option_map mv (glob_of (nth (no + sj (fst nps)) items XBail))) as [ad|] eqn:Had; [| discriminate]. cbn [obind] in Hx'.
      destruct (option_map mv (glob_of (nth (no + nc + sj (fst nps)) items XBail))) as [dl|] eqn:Hdl; [| discriminate]. cbn [obind] in Hx'.
      destruct (option_map mv (glob_of (nth (no + 2 * nc + sj (fst nps)) items XBail))) as [nw|] eqn:Hnw; [| discriminate]. cbn [obind] in Hx'.
      match type of Hx' with context [obind ?e _] => destruct e as [nwo|] eqn:Hnwo; [| discriminate] end. cbn [obind] in Hx'.
      injection Hx' as <-. cbn [ng_N ng_ts ng_add ng_del ng_old ng_oldo ng_new ng_newo].
      split; [apply in_map, Hnps |]. split; [exact Hts |]. split; [exact Had |]. split; [exact Hdl |]. split; [reflexivity |].
      split; [reflexivity |]. split; [exact Hnw |].
      destruct (mem (fst nps) DS).
      + destruct (option_map mv (glob_of (nth (no + 2 * nc + (k + m + 1 + 2 * dindex DS (fst nps))) items XBail))) as [pp|] eqn:Hpp; [| cbn in Hnwo; discriminate].
        destruct (option_map mv (glob_of (nth (no + 2 * nc + S ((k + m + 1 + 2 * dindex DS (fst nps)))) items XBail))) as [mm|] eqn:Hmm; [| cbn in Hnwo; discriminate].
        cbn in Hnwo. injection Hnwo as <-. exists pp, mm. auto.
      + cbn in Hnwo. injection Hnwo as <-. reflexivity. }
  (* ---- the served aggregates ---- *)
  destruct (saggs_spec p ltac:(rewrite <- El; exact Hl0)) as [Hsok Hstore]. rewrite <- El in Hsok, Hstore.
  pose proof (saggs_ok_hnodup p l Hsok) as Ndh.
  pose proof (ne_any_ok _ _ _ Hchkv) as Hne.
  assert (HBl' : forall a, In a l -> (forall r, In r ([sa_A a; sa_h a] ++ sa_src a) -> In r R /\ ixname r = false) /\
        In (sh_rel (sa_sh a)) st /\ ~ In (sa_A a) st /\ ~ In (sa_h a) st /\ (sh_rel (sa_sh a) =? krel)%string = false /\
        (forall nps, In nps (negs (sh_rest (sa_sh a))) -> In (fst nps) st)).
  { intros a Ha. rewrite forallb_forall in HBl. specialize (HBl a Ha).
    apply andb_true_iff in HBl as [HB1 HG]. apply andb_true_iff in HB1 as [HB1 Hk]. apply andb_true_iff in HB1 as [HB1 Hh].
    apply andb_true_iff in HB1 as [HB1 HA']. apply andb_true_iff in HB1 as [HF HP].
    split; [| split; [| split; [| split; [| split]]]].
    - intros r Hr. rewrite forallb_forall in HF. destruct (proj1 (andb_true_iff _ _) (HF r Hr)) as [H1 H2]. split; [apply mem_in, H1 | apply negb_true_iff, H2].
    - apply mem_in, HP.
    - intros H. apply negb_true_iff in HA'. rewrite (proj2 (mem_in _ _) H) in HA'. discriminate.
    - intros H. apply negb_true_iff in Hh. rewrite (proj2 (mem_in _ _) H) in Hh. discriminate.
    - apply negb_true_iff, Hk.
    - intros nps Hn. rewrite forallb_forall in HG. apply mem_in, (HG nps Hn). }
  assert (Hrl : forall a r, In a l -> In r ([sa_A a; sa_h a] ++ sa_src a) -> rel_args r I = []).
  { intros a r Ha Hr. destruct (In_nth_error _ _ Ha) as [i Hi].
    destruct (nth_error ags i) as [ag|] eqn:Hgi; [| apply nth_error_None in Hgi; apply nth_error_Some_length' in Hi; lia].
    destruct (Hagi i a ag Hi Hgi) as [_ [_ [Hq _]]].
    destruct (proj1 (HBl' a Ha) r Hr) as [HrR _].
    pose proof (lk0_in0 R r HrR) as HRr. change (nth_error R (ri r) = Some r) in HRr.
    assert (Hin : In (ri r) (flat_map ag_qin ags)).
    { apply in_flat_map. exists ag. split; [apply (nth_error_In _ i Hgi) | rewrite Hq; apply in_map, Hr]. }
    assert (Hlt : ri r < n) by (apply nth_error_Some_length' in HRr; exact HRr).
    assert (HG : nth_error (Gr ++ t) (ri r) = Some (raw_rows (rel_args r I))).
    { rewrite nth_error_app1 by lia. unfold Gr. rewrite !nth_error_map, HRr. reflexivity. }
    unfold raw_rows in HG. pose proof (Hne _ _ Hin HG) as E. destruct (rel_args r I); [reflexivity | discriminate]. }
  assert (HI : forall r vs, In vs (rel_args r I) <-> In (r, vs) inputs /\ ixname r = false).
  { intros r vs. unfold I. rewrite rel_args_norm. unfold ix_strip. rewrite filter_In. cbn [fst]. destruct (ixname r); cbn; intuition (first [discriminate | reflexivity]). }
  assert (Hnoin : forall a r f, In a l -> In r ([sa_A a; sa_h a] ++ sa_src a) -> In f inputs -> fst f <> r).
  { intros a r f Ha Hr Hfi E. destruct (proj1 (HBl' a Ha) r Hr) as [_ Hix].
    assert (Hf' : In (snd f) (rel_args r I)) by (apply HI; destruct f as [fr fv]; cbn [fst snd] in *; subst fr; auto).
    rewrite (Hrl a r Ha Hr) in Hf'. destruct Hf'. }
  set (hf := hfacts_all l s) in *.
  assert (Hhf : forall f, In f hf -> exists a, In a l /\ fst f = sa_h a /\ In f (hfacts a s)).
  { intros f Hfi. apply hfacts_all_in in Hfi as [a [Ha Hfi]]. exists a. split; [exact Ha |]. split; [| exact Hfi].
    apply (hfacts_rel a s f (saggs_heads p l a Hsok Ha) Hfi). }
  set (I2 := norm (ix_strip (inputs ++ hf))) in *.
  assert (SI2 : StronglySorted flt I2) by apply norm_spec.
  assert (HI2 : forall r vs, In vs (rel_args r I2) <-> (In (r, vs) inputs /\ ixname r = false) \/ (In (r, vs) hf /\ ixname r = false)).
  { intros r vs. unfold I2. rewrite rel_args_norm. unfold ix_strip. rewrite filter_In, in_app_iff. cbn [fst]. destruct (ixname r); cbn; intuition (first [discriminate | reflexivity]). }
  assert (Hrel_o : forall r, (forall a, In a l -> r <> sa_h a) -> rel_args r I2 = rel_args r I).
  { intros r Hr. apply rlt_unique; [apply rel_args_sorted', SI2 | apply rel_args_sorted', SI |]. intros vs. rewrite HI2, HI. split; [| tauto].
    intros [H | [H _]]; [exact H |]. exfalso. destruct (Hhf _ H) as [a [Ha [E _]]]. exact (Hr a Ha E). }
  assert (Hrel_h : forall a, In a l -> rel_args (sa_h a) I2 = rel_args (sa_h a) (hfacts a s)).
  { intros a Ha. apply rlt_unique; [apply rel_args_sorted', SI2 | apply rel_args_sorted'; unfold hfacts; apply norm_spec |]. intros vs.
    rewrite HI2, in_rel_args. destruct (proj1 (HBl' a Ha) (sa_h a) ltac:(right; left; reflexivity)) as [_ Hix]. split.
    - intros [[H _] | [H _]].
      + exfalso. exact (Hnoin a (sa_h a) (sa_h a, vs) Ha ltac:(right; left; reflexivity) H eq_refl).
      + destruct (Hhf _ H) as [b [Hb [E Hf']]]. cbn [fst] in E. pose proof (nodup_map_eq sa_h l a b Ndh Ha Hb E) as Eab. subst b. exact Hf'.
    - intros H. right. split; [| exact Hix]. apply hfacts_all_in. exists a. auto. }
  set (Gr2 := map raw_rows (map (fun r => rel_args r I2) R)) in *.
  assert (LGr2 : length Gr2 = n) by (unfold Gr2; rewrite !length_map; reflexivity).
  assert (Hcomb : forall i a ag, In ((i, a), ag) (combine lia ags) -> nth_error l i = Some a /\ nth_error ags i = Some ag)
    by (intros i a ag H; apply in_lia_ags; exact H).
  assert (Hst_i : forall i a, nth_error l i = Some a -> exists hts Sl Hl, cols D (sa_h a) = Some hts /\
             nth_error X0 (2 * i) = Some (GA Sl) /\ nth_error X0 (S (2 * i)) = Some (GA Hl) /\ sinv a hts s (GA Sl) (GA Hl)).
  { intros i a Hi. destruct (Hstores i a Hi) as [hts [Sv [Hv [Hh [HS [HH Hsv]]]]]].
    pose proof Hsv as [Sl [Hl [-> [-> _]]]]. exists hts, Sl, Hl. unfold X0. rewrite !nth_error_skipn.
    rewrite <- PeanoNat.Nat.add_succ_r in HH. auto. }
  assert (Hri : forall a, In a l -> nth_error R (ri (sa_h a)) = Some (sa_h a) /\ ri (sa_h a) < n).
  { intros a Ha. destruct (proj1 (HBl' a Ha) (sa_h a) ltac:(right; left; reflexivity)) as [HrR _].
    pose proof (lk0_in0 R _ HrR) as H. change (nth_error R (ri (sa_h a)) = Some (sa_h a)) in H. split; [exact H |].
    apply nth_error_Some_length' in H. exact H. }
  (* ---- gend's prefix, run on the inputs with the fold heads' facts ---- *)
  assert (V : vrel Q (n + nc) (Gr2 ++ t0) (Gr ++ t0) (X0 ++ [vchk])).
  { split; [rewrite length_app; lia |]. split; [rewrite length_app; lia |]. split.
    - intros j Hj. destruct (Compare_dec.lt_dec j n) as [Ljn | Ljn].
      + rewrite !nth_error_app1 by lia. unfold Gr, Gr2. rewrite !nth_error_map.
        destruct (nth_error R j) as [r|] eqn:Hr; [| reflexivity]. cbn [option_map].
        rewrite Hrel_o; [reflexivity |]. intros a Ha E. subst r.
        destruct (In_nth_error _ _ Ha) as [i Hi].
        destruct (nth_error ags i) as [ag|] eqn:Hgi; [| apply nth_error_None in Hgi; apply nth_error_Some_length' in Hi; lia].
        apply (nlookup_none (fun iag : nat * sagg * aglob => ri (sa_h (snd (fst iag)))) (fun iag => ne_tab (ag_H (snd iag))) _ _ Hj
                 ((i, a), ag) (lia_ags_in l ags i a ag Hi Hgi)). cbn [fst snd].
        exact (lk0_seq R 0 j (sa_h a) NdR Hr).
      + rewrite !nth_error_app2 by lia. rewrite LGr, LGr2. reflexivity.
    - intros j ne Hj Bd rho.
      destruct (nlookup_some (fun iag : nat * sagg * aglob => ri (sa_h (snd (fst iag)))) (fun iag => ne_tab (ag_H (snd iag))) _ _ _ Hj)
        as [[[i a] ag] [Hin [Ej ->]]]. cbn [fst snd] in Ej |- *.
      destruct (Hcomb i a ag Hin) as [Hi Hgi]. destruct (Hagi i a ag Hi Hgi) as [_ [HH _]].
      destruct (Hst_i i a Hi) as [hts [Sl [Hl [_ [_ [HXH Hsv]]]]]]. destruct Hsv as [Sl' [Hl' [ES [EH' [_ [EH [RH _]]]]]]].
      injection EH' as <-.
      assert (Ha : In a l) by (apply (nth_error_In _ i Hi)). destruct (Hri a Ha) as [HRa Lra].
      apply (ne_tab_matchl _ _ _ Hl _ _ _ (rel_args (sa_h a) (hfacts a s))).
      + rewrite HH, nth_error_app2 by (rewrite length_app, LGr, Lt0; lia).
        rewrite length_app, LGr, Lt0. replace (S (n + nc + 2 * i) - (n + nc)) with (S (2 * i)) by lia.
        rewrite <- app_assoc. apply nth_error_app_l, HXH.
      + exact RH.
      + rewrite <- Ej, <- app_assoc. apply nth_error_app_l. unfold Gr2. rewrite !nth_error_map, HRa. cbn [option_map].
        rewrite (Hrel_h a Ha). reflexivity.
      + exact (enc_tab_len _ _ _ EH). }
  (* ---- the definitions the fold heads' tables replace ---- *)
  assert (Hds : forall i0 d, nth_error ds i0 = Some d ->
     match nlookup Rp i0 with
     | Some e => forall Bd' rho, length Bd' = i0 ->
                   geval ((Gr ++ t0) ++ (X0 ++ [vchk]) ++ [] ++ Bd') rho e = geval ((Gr2 ++ t0) ++ [] ++ Bd') rho d
     | None => vok Q d = true
     end).
  { intros i0 d Hd. rewrite forallb_forall in HA.
    assert (Hin0 : In (i0, d) (combine (seq 0 (length ds)) ds)).
    { apply (nth_error_In _ i0). apply nth_error_combine'; [| exact Hd].
      rewrite (nth_error_seq' 0 (length ds) i0 ltac:(apply nth_error_Some_length' in Hd; exact Hd)). reflexivity. }
    pose proof (HA _ Hin0) as H. cbn [fst snd] in H.
    destruct (nlookup Rp i0) as [e|] eqn:He; [| exact H].
    destruct (nlookup_some (fun iag : nat * sagg * aglob => ri (sa_h (snd (fst iag)))) (fun iag => XGlob (ag_H (snd iag))) _ _ _ He)
      as [[[i a] ag] [Hin [Ej ->]]]. cbn [fst snd] in Ej |- *.
    destruct (Hcomb i a ag Hin) as [Hi Hgi]. destruct (Hagi i a ag Hi Hgi) as [_ [HH _]].
    destruct (Hst_i i a Hi) as [hts [Sl [Hl [Hhts [_ [HXH Hsv]]]]]]. destruct Hsv as [Sl' [Hl' [_ [EH' [_ [EH _]]]]]].
    injection EH' as <-.
    assert (Ha : In a l) by (apply (nth_error_In _ i Hi)). destruct (Hri a Ha) as [HRa Lra].
    assert (Hhts' : match cols D (nth i0 R ""%string) with Some ts => ts | None => [] end = hts).
    { rewrite <- Ej, (List.nth_error_nth R (ri (sa_h a)) ""%string HRa), Hhts. reflexivity. }
    rewrite Hhts' in H. apply is_enc_spec in H. subst d.
    intros Bd' rho LBd. rewrite gv_glob, HH.
    rewrite nth_error_app2 by (rewrite length_app, LGr, Lt0; lia). rewrite length_app, LGr, Lt0.
    replace (S (n + nc + 2 * i) - (n + nc)) with (S (2 * i)) by lia. rewrite <- app_assoc. rewrite (nth_error_app_l _ _ _ _ HXH).
    rewrite geval_prim. cbn [gevals].
    rewrite (enc_rows_val _ rho i0 hts (rel_args (sa_h a) (hfacts a s))).
    + rewrite EH. reflexivity.
    + rewrite <- Ej, <- app_assoc. apply nth_error_app_l. unfold Gr2. rewrite !nth_error_map, HRa. cbn [option_map].
      rewrite (Hrel_h a Ha). reflexivity. }
  assert (Hp' : run_defs ((Gr ++ t0) ++ (X0 ++ [vchk]) ++ []) (vmapr Q Rp (n + nc) (length (X0 ++ [vchk])) ds) = Some Gp).
  { rewrite app_nil_r, length_app, LX0. cbn [length]. rewrite PeanoNat.Nat.add_1_r. rewrite <- Hp. rewrite Et, <- !app_assoc. reflexivity. }
  destruct (run_vsh ds Q Rp (n + nc) (Gr2 ++ t0) (Gr ++ t0) (X0 ++ [vchk]) [] Gp V Hds Hp') as [Bd' [EGp Hrun2]].
  cbn [app] in EGp, Hrun2. rewrite app_nil_r in Hrun2.
  destruct (run_defs_nth _ _ _ Hrun2) as [Bd'' [EBd [LBd' _]]]. apply app_inv_head in EBd. subst Bd''.
  destruct (run_defs_nth _ _ _ Hf) as [svs [EGf [Lsvs _]]].
  (* ---- the step's results: gend's, then the stores ---- *)
  assert (Eit : items = firstn no items ++ firstn nc (skipn no items) ++ firstn nc (skipn (no + nc) items) ++ skipn (no + (nc + (nc + 0))) items).
  { rewrite <- (firstn_skipn no items) at 1. f_equal. rewrite <- (firstn_skipn nc (skipn no items)) at 1. f_equal.
    rewrite skipn_skipn, PeanoNat.Nat.add_comm. rewrite <- (firstn_skipn nc (skipn (no + nc) items)) at 1. f_equal.
    rewrite skipn_skipn. f_equal. lia. }
  assert (HVk' : forall es, (forall e, In e es -> In e items) -> forallb (vok Q) es = true).
  { intros es Hes. rewrite forallb_forall in HVk |- *. intros e He. apply HVk, Hes, He. }
  assert (HGk' : forall es, (forall e, In e es -> In e items) ->
            forallb (GirFuseView.gok (fun j => Nat.ltb j (length ((Gr2 ++ t0) ++ Bd')))) es = true).
  { intros es Hes. rewrite forallb_forall in HGk |- *. intros e He.
    replace (length ((Gr2 ++ t0) ++ Bd')) with (n + nc + length ds) by (rewrite !length_app, LGr2, Lt0, LBd'; lia).
    apply HGk, Hes, He. }
  assert (Hev : forall es, (forall e, In e es -> In e items) ->
      gevals Gf [] (map (vsh Q (n + nc) (S ns)) es) = gevals ((Gr2 ++ t0) ++ Bd') [] es).
  { intros es Hes.
    replace Gf with ((Gr ++ t0) ++ (X0 ++ [vchk]) ++ Bd' ++ svs) by (rewrite EGf, EGp, <- !app_assoc; reflexivity).
    replace (S ns) with (length (X0 ++ [vchk])) by (rewrite length_app, LX0; cbn; lia).
    exact (gevals_items Q (n + nc) (Gr2 ++ t0) (Gr ++ t0) (X0 ++ [vchk]) Bd' svs [] es V (HVk' es Hes) (HGk' es Hes)). }
  assert (Hin1 : forall e, In e (firstn no items) -> In e items) by (intros e He; rewrite Eit; apply in_or_app; left; exact He).
  assert (Hin2 : forall e, In e (firstn nc (skipn no items)) -> In e items) by (intros e He; rewrite Eit; apply in_or_app; right; apply in_or_app; left; exact He).
  assert (Hin4 : forall e, In e (firstn nc (skipn (no + nc) items)) -> In e items)
    by (intros e He; rewrite Eit; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact He).
  assert (Hin6 : forall e, In e (skipn (no + (nc + (nc + 0))) items) -> In e items)
    by (intros e He; rewrite Eit; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact He).
  unfold MAIN in Hmain. rewrite geval_tup in Hmain.
  match type of Hmain with match gevals Gf [] ?L with _ => _ end = _ => destruct (gevals Gf [] L) as [vs|] eqn:Hgv; [| discriminate] end.
  injection Hmain as <-.
  apply GirGen.gevals_app in Hgv as [r1 [rr1 [G1 [Hg1 [-> L1]]]]].
  apply GirGen.gevals_app in Hg1 as [r2 [rr2 [G2 [Hg2 [-> L2]]]]].
  apply GirGen.gevals_app in Hg2 as [r3 [rr3 [G3 [Hg3 [-> L3]]]]].
  apply GirGen.gevals_app in Hg3 as [r4 [rr4 [G4 [Hg4 [-> L4]]]]].
  apply GirGen.gevals_app in Hg4 as [r5 [rr5 [G5 [Hg5 [-> L5]]]]].
  apply GirGen.gevals_app in Hg5 as [r6 [r7 [G6 [G7 [-> L6]]]]].
  rewrite (Hev _ Hin1) in G1. rewrite (Hev _ Hin2) in G2. rewrite (Hev _ Hin4) in G4. rewrite (Hev _ Hin6) in G6.
  rewrite gevals_nils in G3, G5. injection G3 as <-. injection G5 as <-.
  rewrite length_map in L1, L2, L4, L6. rewrite length_firstn in L1, L2, L4. rewrite length_skipn in L2, L4, L6.
  pose proof (gevals_length _ _ _ _ G7) as L7.
  assert (Hitv : gevals ((Gr2 ++ t0) ++ Bd') [] items = Some (r1 ++ r2 ++ r4 ++ r6)).
  { rewrite Eit, !GirProof.gevals_app, G1, G2, G4, G6. reflexivity. }
  rewrite Hitems in L1, L2, L4, L6.
  replace (Init.Nat.min no (no + 3 * nc)) with no in L1 by lia.
  replace (Init.Nat.min nc (no + 3 * nc - no)) with nc in L2 by lia.
  replace (Init.Nat.min nc (no + 3 * nc - (no + nc))) with nc in L4 by lia.
  replace (no + 3 * nc - (no + (nc + (nc + 0)))) with nc in L6 by lia.
  assert (L7' : length r7 = ns).
  { rewrite L7, length_flat_map2 by reflexivity. rewrite length_combine, length_map, length_combine, Lags. unfold lia.
    rewrite length_combine, length_seq. unfold ns. lia. }
  set (rep := repeat (GL []) ns) in *.
  assert (Lrep : length rep = ns) by (unfold rep; apply repeat_length).
  assert (Eres : r1 ++ r2 ++ rep ++ r4 ++ rep ++ r6 ++ r7 = (r1 ++ r2 ++ rep ++ r4 ++ rep) ++ (r6 ++ r7)) by (rewrite <- !app_assoc; reflexivity).
  assert (Lpre : length (r1 ++ r2 ++ rep ++ r4 ++ rep) = no + nc + ns + nc + ns) by (rewrite !length_app; lia).
  assert (Enr : length (r1 ++ r2 ++ rep ++ r4 ++ rep ++ r6 ++ r7) - length t = no + nc + ns + nc + ns) by (rewrite !length_app; lia).
  rewrite Enr, Eres, (firstn_app_len _ _ _ Lpre) in Hrows. rewrite Enr, Eres, (skipn_app_len _ _ _ Lpre) in Et'. subst t'.
  apply all_some_map_app in Hrows as [rows1 [rr1 [-> [U1 Hrows]]]].
  apply all_some_map_app in Hrows as [rows2 [rr2 [-> [U2 Hrows]]]].
  apply all_some_map_app in Hrows as [rows3 [rr3 [-> [U3 Hrows]]]].
  apply all_some_map_app in Hrows as [rows4 [rows5 [-> [U4 U5]]]].
  unfold rep in U3, U5. rewrite unrows_nils in U3, U5. injection U3 as <-. injection U5 as <-.
  pose proof (all_some_length' _ _ _ U1) as Lr1. pose proof (all_some_length' _ _ _ U2) as Lr2. pose proof (all_some_length' _ _ _ U4) as Lr4.
  rewrite L1 in Lr1. rewrite L2 in Lr2. rewrite L4 in Lr4.
  (* the outputs and the delta *)
  assert (Lext : length (@map nat rel (fun j : nat => tld (nc + S j)) (seq 0 ns)) = ns) by (rewrite length_map, length_seq; reflexivity).
  rewrite length_app, length_map, length_seq in Ea. rewrite length_app, length_map, length_seq in Ed. fold no in Ea, Ed, Eo.
  change (length K) with nc in Ea, Ed.
  rewrite (skipn_app_len _ _ _ Lr1), app_assoc, (firstn_app_len (rows2 ++ repeat [] ns) _ (nc + ns) ltac:(rewrite length_app, Lr2, repeat_length; lia)) in Ea.
  erewrite (facts_of_app_nil' K _ rows2 ns) in Ea; [| rewrite Lr2; reflexivity | rewrite length_map, length_seq; reflexivity].
  replace (no + (nc + ns)) with (length (rows1 ++ rows2 ++ repeat [] ns)) in Ed by (rewrite !length_app, repeat_length; lia).
  replace (rows1 ++ rows2 ++ repeat [] ns ++ rows4 ++ repeat [] ns) with ((rows1 ++ rows2 ++ repeat [] ns) ++ (rows4 ++ repeat [] ns)) in Ed by (rewrite <- !app_assoc; reflexivity).
  rewrite (skipn_app_len _ _ _ eq_refl) in Ed.
  erewrite (facts_of_app_nil' K _ rows4 ns) in Ed; [| rewrite Lr4; reflexivity | rewrite length_map, length_seq; reflexivity].
  rewrite (firstn_app_len _ _ _ Lr1) in Eo.
  (* gend's tick on the inputs with the fold heads' facts *)
  assert (Hgt : genc_tick g' t0 (ix_strip (inputs ++ hf)) = Some (r6, adds, dels, outs)).
  { unfold genc_tick. change (norm (ix_strip (inputs ++ hf))) with I2. change (gk_rels g') with R.
    rewrite (split_rels_spec R I2 SI2 SR). unfold ir_step, ir_step_ref, run_prog. rewrite Estep. cbn [gp_defs gp_main].
    change (map raw_rows (map (fun r => rel_args r I2) R)) with Gr2. rewrite Hrun2, geval_tup, Hitv.
    replace (length (r1 ++ r2 ++ r4 ++ r6) - length t0) with (length (r1 ++ r2 ++ r4)) by (rewrite !length_app; lia).
    replace (r1 ++ r2 ++ r4 ++ r6) with ((r1 ++ r2 ++ r4) ++ r6) by (rewrite <- !app_assoc; reflexivity).
    rewrite (firstn_app_len _ _ _ eq_refl), (skipn_app_len _ _ _ eq_refl).
    rewrite map_app, all_some_app, map_app, all_some_app, U1, U2, U4.
    fold K nc no. rewrite <- Ea, <- Ed, <- Eo.
    rewrite (skipn_app_len _ _ _ Lr1), (firstn_app_len _ _ _ Lr2), (firstn_app_len _ _ _ Lr1).
    replace (no + nc) with (length (rows1 ++ rows2)) by (rewrite length_app; lia). rewrite app_assoc, (skipn_app_len _ _ _ eq_refl).
    reflexivity. }
  destruct (btick fuel p' g' t0 s (inputs ++ hf) r6 adds dels outs Hg' Hb0 Hgt) as [s' [Htk [Hb0' [Ea' Ed']]]].
  destruct (bproj _ _ _ _ _ Hg' Hb0') as [_ [_ Hcd']].
  (* ---- the program's tick ---- *)
  assert (Ss : StronglySorted flt s) by exact (crepd_sorted _ _ _ _ Hcd).
  assert (Ss' : StronglySorted flt s') by exact (crepd_sorted _ _ _ _ Hcd').
  assert (Hsst : forall f, In f s -> In (fst f) st).
  { intros f Hf'. destruct Hcd as [_ [_ [_ [[_ [_ [Hsr _]]] _]]]]. exact (Hsr f Hf'). }
  assert (Htick : tick fuel p s inputs = Some (s', outs)).
  { apply (tick_strip l fuel p s inputs s' outs Hsok Hfuel Ss).
    - intros f a Hf' Ha. destruct (HBl' a Ha) as [_ [_ [NA [Nh _]]]]. pose proof (Hsst f Hf') as Hst'.
      split; intros E; [apply NA | apply Nh]; rewrite <- E; exact Hst'.
    - intros f a Hf' Ha. split; [| split].
      + exact (Hnoin a (sa_A a) f Ha ltac:(left; reflexivity) Hf').
      + exact (Hnoin a (sa_h a) f Ha ltac:(right; left; reflexivity) Hf').
      + intros Hs. exact (Hnoin a (fst f) f Ha ltac:(right; right; exact Hs) Hf' eq_refl).
    - exact Htk. }
  exists s'. split; [exact Htick |]. split; [| split; [exact Ea' | exact Ed']].
  exists nc. rewrite (firstn_app_len _ _ _ L6). split; [exact Hb0' |]. split; [rewrite length_app, L6, L7'; reflexivity |].
  (* ---- where the suffix reads ---- *)
  assert (NdS : NoDup st) by (rewrite HK in NdK; exact (NoDup_app_remove_r _ _ NdK)).
  assert (HK_st : forall j r, nth_error st j = Some r -> nth_error K j = Some r) by (intros j r H; rewrite HK; apply nth_error_app_l, H).
  assert (Hsj : forall r, In r st -> nth_error st (sj r) = Some r /\ sj r < k).
  { intros r Hr. pose proof (lk0_in0 st r Hr) as H. change (nth_error st (sj r) = Some r) in H. split; [exact H |].
    apply nth_error_Some_length' in H. exact H. }
  assert (Lk : k <= nc) by (unfold nc, k; rewrite HK, length_app; lia).
  assert (LGp : length Gp = n + nc + S ns + length ds) by (rewrite EGp, !length_app, LGr, Lt0, LX0, LBd'; cbn; lia).
  assert (Hitem : forall j g, nth_error items j = Some (XGlob g) -> nth_error Gp (mv g) = nth_error (r1 ++ r2 ++ r4 ++ r6) j).
  { intros j g Hj. assert (Hq : nlookup Q g = None).
    { rewrite forallb_forall in HVk. pose proof (HVk _ (nth_error_In _ j Hj)) as H. cbn [vok] in H.
      destruct (nlookup Q g); [discriminate | reflexivity]. }
    rewrite EGp. unfold mv. replace (S ns) with (length (X0 ++ [vchk])) by (rewrite length_app, LX0; cbn; lia).
    rewrite (nth_vsh_glob Q (n + nc) (Gr2 ++ t0) (Gr ++ t0) (X0 ++ [vchk]) Bd' g V Hq).
    rewrite <- (gevals_nth _ _ _ _ _ _ Hitv Hj). reflexivity. }
  assert (HA2 : forall r x, In r st -> option_map mv (glob_of (nth (no + sj r) items XBail)) = Some x ->
                  nth_error Gp x = Some (raw_rows (rel_args r adds))).
  { intros r x Hr H. destruct (gitem_spec _ _ _ _ H) as [g [Hg ->]]. rewrite (Hitem _ _ Hg).
    destruct (Hsj r Hr) as [Hjr Ljr].
    rewrite nth_error_app2 by lia. rewrite L1. replace (no + sj r - no) with (sj r) by lia. rewrite nth_error_app1 by lia.
    destruct (nth_error r2 (sj r)) as [v|] eqn:Hv; [| apply nth_error_None in Hv; lia].
    destruct (all_some_nth _ _ _ _ _ U2 Hv) as [rr [Ur Hrr]]. rewrite (unrows_inv _ _ Ur).
    rewrite <- Ea, (rel_args_facts_of K rows2 (sj r) r rr NdK Lr2 (HK_st _ _ Hjr) Hrr). reflexivity. }
  assert (HD4 : forall r x, In r st -> option_map mv (glob_of (nth (no + nc + sj r) items XBail)) = Some x ->
                  nth_error Gp x = Some (raw_rows (rel_args r dels))).
  { intros r x Hr H. destruct (gitem_spec _ _ _ _ H) as [g [Hg ->]]. rewrite (Hitem _ _ Hg).
    destruct (Hsj r Hr) as [Hjr Ljr].
    rewrite nth_error_app2 by lia. rewrite L1. replace (no + nc + sj r - no) with (nc + sj r) by lia.
    rewrite nth_error_app2 by lia. rewrite L2. replace (nc + sj r - nc) with (sj r) by lia. rewrite nth_error_app1 by lia.
    destruct (nth_error r4 (sj r)) as [v|] eqn:Hv; [| apply nth_error_None in Hv; lia].
    destruct (all_some_nth _ _ _ _ _ U4 Hv) as [rr [Ur Hrr]]. rewrite (unrows_inv _ _ Ur).
    rewrite <- Ed, (rel_args_facts_of K rows4 (sj r) r rr NdK Lr4 (HK_st _ _ Hjr) Hrr). reflexivity. }
  assert (HN6 : forall j x, j < nc -> option_map mv (glob_of (nth (no + 2 * nc + j) items XBail)) = Some x ->
                  nth_error Gp x = nth_error r6 j).
  { intros j x Lj H. destruct (gitem_spec _ _ _ _ H) as [g [Hg ->]]. rewrite (Hitem _ _ Hg).
    rewrite nth_error_app2 by lia. rewrite L1. replace (no + 2 * nc + j - no) with (nc + (nc + j)) by lia.
    rewrite nth_error_app2 by lia. rewrite L2. replace (nc + (nc + j) - nc) with (nc + j) by lia.
    rewrite nth_error_app2 by lia. rewrite L4. replace (nc + j - nc) with j by lia. reflexivity. }
  assert (HT0 : forall j, j < nc -> nth_error Gp (n + j) = nth_error t0 j).
  { intros j Lj. rewrite EGp, <- app_assoc, nth_error_app2 by lia. rewrite LGr. replace (n + j - n) with j by lia.
    apply nth_error_app1. lia. }
  assert (HXs : forall i, i < ns -> nth_error Gp (n + nc + i) = nth_error X0 i).
  { intros i Li. rewrite EGp, nth_error_app2 by (rewrite length_app; lia). rewrite length_app, LGr, Lt0.
    replace (n + nc + i - (n + nc)) with i by lia. rewrite <- app_assoc. apply nth_error_app1. lia. }
  (* ---- the suffix: each aggregate's code ---- *)
  destruct (fold_steps Fs (fun _ => sgen_len)
     (fun iag b c => exists tsP kts vt hts, cols D (sh_rel (sa_sh (snd (fst iag)))) = Some tsP /\ tsP <> [] /\
         a_types D (snd (fst iag)) = Some (kts, vt) /\ cols D (sa_h (snd (fst iag))) = Some hts /\
         sgen (snd (fst iag)) tsP kts hts vt (match sa_zero (snd (fst iag)) with Some c => enc c | None => None end) (snd iag)
              (n + nc + S ns + length ds + b) = Some c)
     (combine lia ags) [] sfx) as [codes [Esfx [Lcodes Hcodes]]].
  { intros x. reflexivity. }
  { intros sb x r Hr. unfold Fs in Hr. cbn [obind] in Hr.
    destruct (cols D (sh_rel (sa_sh (snd (fst x))))) as [[|t1 ts1]|] eqn:HtsP; cbn [obind] in Hr; try discriminate.
    destruct (a_types D (snd (fst x))) as [[kts vt]|] eqn:Hat; cbn [obind] in Hr; [| discriminate].
    destruct (cols D (sa_h (snd (fst x)))) as [hts|] eqn:Hh; cbn [obind] in Hr; [| discriminate].
    match type of Hr with obind ?sg _ = _ => destruct sg as [c|] eqn:Hc; cbn [obind] in Hr; [| discriminate] end.
    injection Hr as <-. exists c. split; [reflexivity |]. split; [exact (sgen_length _ _ _ _ _ _ _ _ _ Hc) |].
    exists (t1 :: ts1), kts, vt, hts. split; [reflexivity |]. split; [discriminate |]. split; [reflexivity |]. split; [reflexivity |].
    exact Hc. }
  { exact Hsfx. }
  cbn [app] in Esfx. rewrite Esfx in Hf.
  assert (Lcombine : length (combine lia ags) = length l) by (unfold lia; rewrite !length_combine, length_seq, Lags; lia).
  assert (Hnc : nc0 = k + m + 1 + 2 * length DS) by reflexivity.
  destruct (run_concat codes Gp Gf (fun i vs => forall a hts, nth_error l i = Some a -> cols D (sa_h a) = Some hts ->
       exists S' H', nth_error vs 8 = Some S' /\ nth_error vs 9 = Some H' /\ sinv a hts s' S' H')) as [vss [EGf2 [Lvss Hvss]]];
    [| exact Hf |].
  { intros i c G0 G1x Hci [pr [EG0 Lpr]] Hr.
    assert (Li : i < length (combine lia ags)) by (rewrite <- Lcodes; apply nth_error_Some_length' in Hci; exact Hci).
    destruct (nth_error (combine lia ags) i) as [x|] eqn:Hx; [| apply nth_error_None in Hx; lia].
    destruct (Hcodes i x Hx) as [c' [Hc' Pc]]. rewrite Hci in Hc'. injection Hc' as <-.
    cbv beta in Pc. rewrite (fold_firstn_const (combine lia ags) i sgen_len (length (@nil ge)) ltac:(lia)) in Pc.
    destruct x as [[i' a] ag]. destruct (lia_nth_inv l ags i i' a ag Hx) as [-> [Hi Hg]].
    destruct Pc as [tsP [kts [vt [hts [HtsP [HtsNE [Hat [Hh Hsg]]]]]]]]. cbn [fst snd] in HtsP, Hat, Hh, Hsg.
    destruct (Hagi i a ag Hi Hg) as [HS [HH [Hq [HdP [HaP [HPo [HPd [Hm Hng]]]]]]]].
    destruct (Hst_i i a Hi) as [hts' [Sl [Hl [Hhts [HXS [HXH Hsv]]]]]]. rewrite Hh in Hhts. injection Hhts as <-.
    assert (Ha : In a l) by (apply (nth_error_In _ i Hi)).
    assert (Lil : i < length l) by (apply nth_error_Some_length' in Hi; exact Hi).
    destruct (HBl' a Ha) as [Hrs [HPst [_ [_ [HNK Hnst]]]]].
    pose proof (Hstore a Ha) as Hso. unfold store_ok in Hso. cbv zeta in Hso.
    apply andb_true_iff in Hso as [Hso Hzero]. apply andb_true_iff in Hso as [Hso _]. apply andb_true_iff in Hso as [Hso _].
    apply andb_true_iff in Hso as [Hso HnegsP]. apply andb_true_iff in Hso as [Hso _]. apply andb_true_iff in Hso as [Hso _].
    apply andb_true_iff in Hso as [Hok Hsk].
    assert (Hz : zrow_ok a (match sa_zero a with Some c => enc c | None => None end)).
    { unfold zrow_ok. destruct (sa_zero a) as [c0|]; [| exact Logic.I]. destruct (enc c0) as [gc|] eqn:Ec; [exact (enc_dec _ _ Ec) | discriminate]. }
    assert (Gat : forall x v, nth_error Gp x = Some v -> nth_error G0 x = Some v) by (intros x v H; rewrite EG0; apply nth_error_app_l, H).
    assert (Hold : forall j, j < nc -> nth_error G0 (n + j) = nth_error t0 j).
    { intros j Lj. rewrite EG0, nth_error_app1 by lia. apply HT0, Lj. }
    assert (HnstN : forall x, In x (ag_negs ag) -> In (ng_N x) st).
    { intros x Hx'. destruct (Hng x Hx') as [HinN _]. apply in_map_iff in HinN as [nps [E Hnps]]. rewrite <- E. exact (Hnst nps Hnps). }
    assert (Hdx : forall r, In r st -> mem r DS = true -> k + m + 1 + 2 * dindex DS r < nc0 /\ S (k + m + 1 + 2 * dindex DS r) < nc0).
    { intros r _ Hm'. pose proof (dindex_lt DS r (proj1 (mem_in _ _) Hm')) as L. lia. }
    edestruct (sgen_ok D a tsP kts hts vt (match sa_zero a with Some c => enc c | None => None end) ag (length G0) c G0 G1x s s' adds dels (GA Sl) (GA Hl)) as [vs [S' [H' [EG1 [Lvs [H8 [H9 Hsinv]]]]]]].
    - rewrite EG0, length_app, LGp, Lpr. exact Hsg.
    - exact Hok.
    - exact Hsk.
    - exact HNK.
    - exact HtsNE.
    - exact Hz.
    - reflexivity.
    - exact Ss.
    - exact Ss'.
    - exact Ea'.
    - exact Ed'.
    - apply Gat. rewrite HS, HXs by lia. exact HXS.
    - apply Gat. rewrite HH, <- PeanoNat.Nat.add_succ_r, HXs by lia. exact HXH.
    - exact Hsv.
    - apply Gat. exact (HD4 _ _ HPst HdP).
    - apply Gat. exact (HA2 _ _ HPst HaP).
    - intros HtsNE'. rewrite HPo. pose proof (HPd HtsNE') as HPd'. destruct (Hsj _ HPst) as [Hj Ljk].
      apply (crepd_tab' fuel q (firstn nc0 t0) s G0 _ None _ _ NdS Hcd Hj); [rewrite nth_firstn_lt by lia; apply Hold; lia | fold DS; rewrite HPd'; reflexivity].
    - intros x Hx'. destruct (Hng x Hx') as [HinN [Hcols [Had [Hdl [Hold' [Holdo [Hnw Hnwo]]]]]]].
      pose proof (HnstN x Hx') as HN. destruct (Hsj _ HN) as [Hj Ljk].
      split; [exact Hcols |]. split; [apply Gat; exact (HA2 _ _ HN Had) |]. split; [apply Gat; exact (HD4 _ _ HN Hdl) |]. split.
      + rewrite Hold'. apply (crepd_tab' fuel q (firstn nc0 t0) s G0 _ _ _ _ NdS Hcd Hj); [rewrite nth_firstn_lt by lia; apply Hold; lia |].
        fold DS st. fold k m. rewrite Holdo. destruct (mem (ng_N x) DS) eqn:Em; [| reflexivity].
        destruct (Hdx _ HN Em) as [L1' L2']. eexists _, _. split; [reflexivity |].
        rewrite !nth_firstn_lt by lia.
        split; [apply Hold; lia | rewrite <- PeanoNat.Nat.add_succ_r; apply Hold; lia].
      + apply (crepd_tab' fuel q (firstn nc0 r6) s' G0 _ _ _ _ NdS Hcd' Hj).
        * rewrite nth_firstn_lt by lia.
          destruct (nth_error r6 (sj (ng_N x))) as [v6|] eqn:Hv6; [| apply nth_error_None in Hv6; lia].
          apply Gat. rewrite (HN6 (sj (ng_N x)) _ ltac:(lia) Hnw). exact Hv6.
        * fold DS st. fold k m. destruct (mem (ng_N x) DS) eqn:Em; [| exact Hnwo].
          destruct Hnwo as [pp [mm [Eo' [Hpp Hmm]]]]. destruct (Hdx _ HN Em) as [L1' L2'].
          exists pp, mm. split; [exact Eo' |]. rewrite !nth_firstn_lt by lia.
          destruct (nth_error r6 (k + m + 1 + 2 * dindex DS (ng_N x))) as [vp|] eqn:Hvp; [| apply nth_error_None in Hvp; lia].
          destruct (nth_error r6 (S (k + m + 1 + 2 * dindex DS (ng_N x)))) as [vm|] eqn:Hvm; [| apply nth_error_None in Hvm; lia].
          split; [apply Gat; rewrite (HN6 (k + m + 1 + 2 * dindex DS (ng_N x)) _ ltac:(lia) Hpp); exact Hvp | apply Gat; rewrite (HN6 (S (k + m + 1 + 2 * dindex DS (ng_N x))) _ ltac:(lia) Hmm); exact Hvm].
    - exact Hm.
    - apply apart_b_spec. rewrite forallb_forall in HAp. apply HAp, (nth_error_In _ i Hg).
    - intros HinP. apply in_map_iff in HinP as [x [ExP Hx']]. destruct (Hng x Hx') as [HinN _].
      apply in_map_iff in HinN as [nps [E Hnps]]. rewrite forallb_forall in HnegsP. pose proof (HnegsP nps Hnps) as H1.
      apply andb_true_iff in H1 as [H1 _]. apply andb_true_iff in H1 as [_ H1]. rewrite E, ExP, String.eqb_refl in H1. discriminate.
    - intros vs0 Hvs. exact (crepd_arity fuel q _ s _ _ vs0 Hcd HPst HtsP Hvs).
    - intros vs0 Hvs. exact (crepd_arity fuel q _ s' _ _ vs0 Hcd' HPst HtsP Hvs).
    - intros x f Hx' Hf' Ef. destruct (Hng x Hx') as [_ [Hcols _]]. apply (crepd_arity fuel q _ s (ng_N x) _ _ Hcd (HnstN x Hx') Hcols).
      apply in_rel_args. rewrite <- Ef. destruct f; exact Hf'.
    - intros x f Hx' Hf' Ef. destruct (Hng x Hx') as [_ [Hcols _]]. apply (crepd_arity fuel q _ s' (ng_N x) _ _ Hcd' (HnstN x Hx') Hcols).
      apply in_rel_args. rewrite <- Ef. destruct f; exact Hf'.
    - exact Hr.
    - exists vs. split; [exact EG1 |]. split; [exact Lvs |]. intros a' hts' Hi' Hh'. rewrite Hi in Hi'. injection Hi' as <-.
      rewrite Hh in Hh'. injection Hh' as <-. exists S', H'. auto. }
  (* ---- the stores among the carried tables ---- *)
  intros i a Hi. destruct (Hst_i i a Hi) as [hts [_ [_ [Hhts _]]]]. exists hts.
  assert (Lil : i < length l) by (apply nth_error_Some_length' in Hi; exact Hi).
  destruct (nth_error vss i) as [vsi|] eqn:Hvsi; [| apply nth_error_None in Hvsi; rewrite Lvss, Lcodes, Lcombine in Hvsi; lia].
  destruct (Hvss i vsi Hvsi) as [Lvsi Pvsi]. destruct (Pvsi a hts Hi Hhts) as [S' [H' [H8 [H9 Hsinv]]]].
  destruct (nth_error ags i) as [ag|] eqn:Hg; [| apply nth_error_None in Hg; lia].
  set (bases := map (fun iag : nat * sagg * aglob => fold_left (fun (acc : nat) (_ : aglob) => acc + sgen_len) (firstn (fst (fst iag)) ags)
                      (n + nc + S ns + length ds)) (combine lia ags)) in G7.
  assert (Hb : nth_error (combine bases ags) i = Some (n + nc + S ns + length ds + sgen_len * i, ag)).
  { apply nth_error_combine'; [| exact Hg]. unfold bases. rewrite nth_error_map, (nth_error_combine' _ _ i (i, a) ag (Hlia i a Hi) Hg).
    cbn [option_map fst]. rewrite fold_firstn_const by lia. reflexivity. }
  destruct (nth_flat_map2 (fun bx : nat * aglob => [XGlob (fst bx + 8); XGlob (fst bx + 9)]) _ i _ (fun _ => eq_refl) Hb) as [E8 E9].
  match type of E8 with nth_error ?L _ = _ =>
    assert (E8x : nth_error L (2 * i) = Some (XGlob (n + nc + S ns + length ds + sgen_len * i + 8))) by (rewrite E8; reflexivity);
    assert (E9x : nth_error L (S (2 * i)) = Some (XGlob (n + nc + S ns + length ds + sgen_len * i + 9))) by (rewrite E9; reflexivity) end.
  assert (Hc8 : nth_error r7 (2 * i) = Some S').
  { rewrite <- (gevals_nth _ _ _ _ _ _ G7 E8x). rewrite gv_glob, EGf2, nth_error_app2 by lia. rewrite LGp.
    replace (n + nc + S ns + length ds + sgen_len * i + 8 - (n + nc + S ns + length ds)) with (sgen_len * i + 8) by lia.
    rewrite (nth_concat_fixed vss sgen_len i vsi 8 (fun i' vs' H' => proj1 (Hvss i' vs' H')) Hvsi ltac:(unfold sgen_len; lia)). exact H8. }
  assert (Hc9 : nth_error r7 (S (2 * i)) = Some H').
  { rewrite <- (gevals_nth _ _ _ _ _ _ G7 E9x). rewrite gv_glob, EGf2, nth_error_app2 by lia. rewrite LGp.
    replace (n + nc + S ns + length ds + sgen_len * i + 9 - (n + nc + S ns + length ds)) with (sgen_len * i + 9) by lia.
    rewrite (nth_concat_fixed vss sgen_len i vsi 9 (fun i' vs' H' => proj1 (Hvss i' vs' H')) Hvsi ltac:(unfold sgen_len; lia)). exact H9. }
  exists S', H'. split; [exact Hhts |].
  rewrite !nth_error_app2 by lia. rewrite L6. replace (nc + 2 * i - nc) with (2 * i) by lia. replace (S (nc + 2 * i) - nc) with (S (2 * i)) by lia.
  split; [exact Hc8 |]. split; [exact Hc9 | exact Hsinv].
Qed.

(** ** The load: each store from the state's facts *)

Lemma cnt_fold : forall G rho es w, foldr_go G rho (XPrim (PBin OAdd) [XVar 1; XConst (GI 1)]) (GI 0) es = Some w ->
  w = GI (Z.of_nat (length es)).
Proof.
  intros G rho es. induction es as [|e es IH]; intros w H; cbn [foldr_go] in H.
  - injection H as <-. reflexivity.
  - fold (foldr_go G rho (XPrim (PBin OAdd) [XVar 1; XConst (GI 1)]) (GI 0) es) in H.
    destruct (foldr_go G rho _ (GI 0) es) as [acc|] eqn:Ha; [| discriminate]. rewrite (IH acc eq_refl) in H.
    rewrite geval_prim in H. cbn [gevals geval nth_error] in H. pose proof (bin_int OAdd _ _ _ H) as E. cbn in E. rewrite E.
    cbn [length]. f_equal. lia.
Qed.

Lemma sum_fold : forall G rho fk es vs w, sum_kind fk = true -> all_some (map dec es) = Some vs ->
  foldr_go G rho (XPrim (PBin OAdd) [XVar 1; zc_elem fk (XVar 0)]) (GI 0) es = Some w ->
  w = GI (sumz (map (zv_of fk) vs)) /\ forall v, In v vs -> good_fk fk v.
Proof.
  intros G rho fk es. induction es as [|e es IH]; intros vs w Hk Hd H; cbn [foldr_go] in H.
  - injection H as <-. cbn in Hd. injection Hd as <-. split; [reflexivity | intros v []].
  - fold (foldr_go G rho (XPrim (PBin OAdd) [XVar 1; zc_elem fk (XVar 0)]) (GI 0) es) in H.
    cbn [map all_some] in Hd. destruct (dec e) as [v|] eqn:Ev; [| discriminate].
    destruct (all_some (map dec es)) as [vs'|] eqn:Evs; [| discriminate]. injection Hd as <-.
    destruct (foldr_go G rho _ (GI 0) es) as [acc|] eqn:Ha; [| discriminate].
    destruct (IH vs' acc Hk eq_refl eq_refl) as [-> Gd].
    rewrite geval_prim in H. cbn [gevals] in H. rewrite gv_var in H. cbn [nth_error] in H.
    destruct fk as [i c | i p | p | p]; try discriminate; cbn [zc_elem] in H.
    + cbn [geval] in H. pose proof (bin_int OAdd _ _ _ H) as E. cbn in E. rewrite E. split.
      * cbn [map sumz fold_right zv_of]. f_equal. unfold sumz in *. lia.
      * intros v0 [<- | Hv]; [exact I | exact (Gd v0 Hv)].
    + destruct p.
      * rewrite geval_proj, gv_var in H. cbn [nth_error] in H.
        destruct e as [| | | | [|a [|b [|]]] | | | | | |]; cbn [nth_error length Nat.eqb] in H; try discriminate.
        cbn [dec] in Ev. destruct (dec a) as [va|] eqn:Ea; [| discriminate]. destruct (dec b) as [vb|] eqn:Eb; [| discriminate].
        injection Ev as <-. cbn [prim_sem dec] in H. rewrite Ea in H.
        destruct va as [| | z | | | | | |]; cbn [eval_binop] in H; try discriminate.
        cbn [enc] in H. destruct (in_range (sumz (map (zv_of (FSum i true)) vs') + z)); [| discriminate]. injection H as <-.
        split; [cbn [map sumz fold_right zv_of zval fval]; f_equal; unfold sumz; lia |].
        intros v0 [<- | Hv]; [reflexivity | exact (Gd v0 Hv)].
      * rewrite gv_var in H. cbn [nth_error] in H. cbn [prim_sem dec] in H. rewrite Ev in H.
        destruct v as [| | z | | | | | |]; cbn [eval_binop] in H; try discriminate.
        cbn [enc] in H. destruct (in_range (sumz (map (zv_of (FSum i false)) vs') + z)); [| discriminate]. injection H as <-.
        split; [cbn [map sumz fold_right zv_of zval fval]; f_equal; unfold sumz; lia |].
        intros v0 [<- | Hv]; [reflexivity | exact (Gd v0 Hv)].
Qed.

Lemma dec_gl : forall es vs, dec (GL es) = Some (list_to_value vs) -> all_some (map dec es) = Some vs.
Proof.
  induction es as [|e es IH]; intros vs H.
  - destruct vs; [reflexivity | discriminate].
  - change (dec (GL (e :: es))) with (match dec e, dec (GL es) with Some x, Some y => Some (VCons x y) | _, _ => None end) in H.
    destruct (dec e) as [x|] eqn:Ex; [| discriminate]. destruct (dec (GL es)) as [y|] eqn:Ey; [| discriminate].
    destruct vs as [|v vs]; [discriminate |]. cbn [list_to_value] in H. injection H as E1 E2. subst x.
    cbn [map all_some]. rewrite Ex, (IH vs ltac:(rewrite E2; reflexivity)). reflexivity.
Qed.

(** One row [k ++ [values]] of [A] to its [S] row. *)
Lemma srow_of_ok : forall G rho nk fk kc es vs w, sum_kind fk = true -> length kc = nk -> all_some (map dec es) = Some vs ->
  geval G (GT (kc ++ [GL es]) :: rho) (srow_of nk fk (XVar 0)) = Some w ->
  w = GT (kc ++ [GI (Z.of_nat (length es)); GI (sumz (map (zv_of fk) vs))]) /\ forall v, In v vs -> good_fk fk v.
Proof.
  intros G rho nk fk kc es vs w Hk Lc Hd Hw. unfold srow_of in Hw. rewrite geval_tup, GirProof.gevals_app in Hw.
  assert (Hc : forall j m, j + m <= nk -> gevals G (GT (kc ++ [GL es]) :: rho) (map (fun i => XProj (S nk) i (XVar 0)) (seq j m)) = Some (firstn m (skipn j kc))).
  { intros j m. revert j. induction m as [|m IHm]; intros j E; [reflexivity |].
    cbn [seq map gevals]. rewrite geval_proj, gv_var. cbn [nth_error]. rewrite length_app, Lc. cbn [length].
    rewrite (proj2 (PeanoNat.Nat.eqb_eq (nk + 1) (S nk)) ltac:(lia)).
    rewrite nth_error_app1 by lia. destruct (nth_error kc j) as [c|] eqn:Ec; [| apply nth_error_None in Ec; lia].
    rewrite (IHm (S j) ltac:(lia)), (skipn_nth_cons kc j c Ec). reflexivity. }
  rewrite (Hc 0 nk ltac:(lia)), skipn_O, <- Lc, firstn_all in Hw. cbn [gevals] in Hw.
  assert (Hl : geval G (GT (kc ++ [GL es]) :: rho) (XProj (S (length kc)) (length kc) (XVar 0)) = Some (GL es)).
  { rewrite geval_proj, gv_var. cbn [nth_error]. rewrite length_app. cbn [length].
    rewrite (proj2 (PeanoNat.Nat.eqb_eq (length kc + 1) (S (length kc))) ltac:(lia)), nth_error_app2, PeanoNat.Nat.sub_diag by lia. reflexivity. }
  rewrite !geval_foldr, Hl in Hw. cbn [geval] in Hw.
  destruct (foldr_go _ _ (XPrim (PBin OAdd) [XVar 1; XConst (GI 1)]) (GI 0) es) as [wn|] eqn:Hn; [| discriminate].

  destruct (foldr_go _ _ (XPrim (PBin OAdd) [XVar 1; zc_elem fk (XVar 0)]) (GI 0) es) as [wz|] eqn:Hz; [| discriminate].
  rewrite (cnt_fold _ _ _ _ Hn) in Hw. destruct (sum_fold _ _ fk es vs wz Hk Hd Hz) as [-> Gd].
  injection Hw as <-. split; [reflexivity | exact Gd].
Qed.

Lemma dec_vlist : forall g l, dec g = Some (list_to_value l) -> exists es, g = GL es.
Proof.
  intros g l H. destruct g as [| | | | ts | ga | gb | es | | |]; cbn in H; try (destruct l; discriminate).
  - destruct ts as [|x [|y [|]]]; try discriminate. destruct (dec x), (dec y); try discriminate. injection H as E. destruct l; discriminate.
  - destruct (dec ga); [| discriminate]. injection H as E. destruct l; discriminate.
  - destruct (dec gb); [| discriminate]. injection H as E. destruct l; discriminate.
  - exists es. reflexivity.
Qed.

Lemma decs_last : forall cells k v, decs cells = Some (k ++ [v]) -> exists kc c, cells = kc ++ [c] /\ decs kc = Some k /\ dec c = Some v.
Proof.
  intros cells k v H. destruct (decs_split k [v] cells H) as [l1 [l2 [-> [H1 H2]]]].
  destruct l2 as [|c [|c' l2]]; cbn in H2; unfold decs in H2; cbn in H2; try discriminate.
  - destruct (dec c) as [w|] eqn:Ec; [| discriminate]. injection H2 as <-. exists l1, c. auto.
  - destruct (dec c); [| discriminate]. destruct (dec c'); [| discriminate]. destruct (all_some (map dec l2)); discriminate.
Qed.

Lemma app_ltv_inj : forall k1 k2 l1 l2, length k1 = length k2 -> k1 ++ [list_to_value l1] = k2 ++ [list_to_value l2] -> k1 = k2 /\ l1 = l2.
Proof.
  intros k1 k2 l1 l2 L E. apply app_inj_tail in E as [-> E]. split; [reflexivity | exact (list_to_value_inj _ _ E)].
Qed.

(** [S]'s rows from [A]'s, one by one. *)
Lemma srows_fold : forall G rho nk fk ol ovs res, sum_kind fk = true -> all_some (map row_args ol) = Some ovs ->
  (forall vs, In vs ovs -> exists k l, length k = nk /\ vs = k ++ [list_to_value l]) ->
  foldr_go G rho (XCons (srow_of nk fk (XVar 0)) (XVar 1)) (GL []) ol = Some res ->
  exists Sr, res = GL Sr /\ Forall good_row Sr /\
    (forall g, In g Sr -> exists k l, In (k ++ [list_to_value l]) ovs /\ length k = nk /\
                           row_args g = Some (srow k (Z.of_nat (length l), sumz (map (zv_of fk) l))) /\
                           forall v, In v l -> good_fk fk v) /\
    (forall k l, In (k ++ [list_to_value l]) ovs -> length k = nk ->
       exists g, In g Sr /\ row_args g = Some (srow k (Z.of_nat (length l), sumz (map (zv_of fk) l))) /\ forall v, In v l -> good_fk fk v).
Proof.
  intros G rho nk fk ol. induction ol as [|g ol IH]; intros ovs res Hk Ha Hf Hr; cbn [foldr_go] in Hr.
  - injection Hr as <-. cbn in Ha. injection Ha as <-. exists []. split; [reflexivity |]. split; [constructor |].
    split; [intros g [] | intros k l [] _].
  - fold (foldr_go G rho (XCons (srow_of nk fk (XVar 0)) (XVar 1)) (GL []) ol) in Hr.
    cbn [map all_some] in Ha. destruct (row_args g) as [vs|] eqn:Eg; [| discriminate].
    destruct (all_some (map row_args ol)) as [ovs'|] eqn:Eo; [| discriminate]. injection Ha as <-.
    destruct (foldr_go G rho _ (GL []) ol) as [acc|] eqn:Hacc; [| discriminate].
    destruct (IH ovs' acc Hk eq_refl (fun vs' H => Hf vs' (or_intror H)) eq_refl) as [Sr [-> [GSr [H1 H2]]]].
    destruct (Hf vs (or_introl eq_refl)) as [k [l [Lk ->]]].
    destruct g as [| | | | cells | | | | | |]; cbn [row_args] in Eg; try discriminate.
    destruct (decs_last cells k (list_to_value l) Eg) as [kc [c [-> [Dk Dc]]]].
    destruct (dec_vlist c l Dc) as [es ->]. pose proof (dec_gl es l Dc) as Des.
    assert (Lkc : length kc = nk) by (rewrite <- Lk; exact (decs_length _ _ Dk)).
    rewrite geval_cons, gv_var in Hr. cbn [nth_error] in Hr.
    destruct (geval G (GT (kc ++ [GL es]) :: GL Sr :: rho) (srow_of nk fk (XVar 0))) as [w|] eqn:Hw; [| discriminate].
    injection Hr as <-.
    destruct (srow_of_ok G (GL Sr :: rho) nk fk kc es l w Hk Lkc Des Hw) as [-> Gd].
    assert (Les : length es = length l) by (rewrite (all_some_length' _ _ _ Des); reflexivity).
    assert (Rw : row_args (GT (kc ++ [GI (Z.of_nat (length es)); GI (sumz (map (zv_of fk) l))])) = Some (srow k (Z.of_nat (length l), sumz (map (zv_of fk) l)))).
    { cbn [row_args]. rewrite decs_app, Dk. unfold decs. cbn. rewrite Les. reflexivity. }
    exists (GT (kc ++ [GI (Z.of_nat (length es)); GI (sumz (map (zv_of fk) l))]) :: Sr). split; [reflexivity |].
    split; [constructor; [eexists _, _; split; [reflexivity |]; cbn [row_args] in Rw; exact Rw | exact GSr] |]. split.
    + intros g [<- | Hg].
      * exists k, l. split; [left; reflexivity |]. split; [exact Lk |]. split; [exact Rw | exact Gd].
      * destruct (H1 g Hg) as [k' [l' [Hin [Lk' [Rg Gd']]]]]. exists k', l'. split; [right; exact Hin | auto].
    + intros k' l' [E | Hin] Lk'.
      * destruct (app_ltv_inj k k' l l' ltac:(lia) E) as [<- <-]. exists (GT (kc ++ [GI (Z.of_nat (length es)); GI (sumz (map (zv_of fk) l))])).
        split; [left; reflexivity | split; [exact Rw | exact Gd]].
      * destruct (H2 k' l' Hin Lk') as [g' [Hg' [Rg' Gd']]]. exists g'. split; [right; exact Hg' | split; [exact Rg' | exact Gd']].
Qed.

Lemma enc_arr_dl : forall G rho i ts rows v, nth_error G i = Some (raw_rows rows) -> StronglySorted rlt rows ->
  geval G rho (XPrim PArr [enc_rows i ts]) = Some v -> exists gs, v = GA gs /\ dl gs rows.
Proof.
  intros G rho i ts rows v Hi S Hv. rewrite geval_prim in Hv. cbn [gevals] in Hv.
  destruct (geval G rho (enc_rows i ts)) as [w|] eqn:Ew; [| discriminate].
  destruct (enc_rows_dl G rho i ts rows w Hi S Ew) as [gs [-> D]]. cbn [prim_sem] in Hv. injection Hv as <-. exists gs. auto.
Qed.

Lemma run_encs : forall (L : list (rel * list ty * nat)) G G1 s, StronglySorted flt s ->
  (forall x, In x L -> nth_error G (snd x) = Some (raw_rows (rel_args (fst (fst x)) s))) ->
  run_defs G (map (fun x => XPrim PArr [enc_rows (snd x) (snd (fst x))]) L) = Some G1 ->
  exists vs, G1 = G ++ vs /\ length vs = length L /\
    forall j x, nth_error L j = Some x -> exists gs, nth_error vs j = Some (GA gs) /\ dl gs (rel_args (fst (fst x)) s).
Proof.
  intros L. induction L as [|x L IH] using rev_ind; intros G G1 s Ss Hx Hr.
  - cbn in Hr. injection Hr as <-. exists []. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    intros j y H. destruct j; discriminate.
  - rewrite map_app, run_defs_app in Hr. destruct (run_defs G _) as [G0|] eqn:H0; [| discriminate].
    destruct (IH G G0 s Ss (fun y Hy => Hx y (in_or_app _ _ _ (or_introl Hy))) H0) as [vs [-> [Lv Hv]]].
    cbn [map run_defs] in Hr. destruct (geval (G ++ vs) [] _) as [w|] eqn:Hw; [| discriminate]. injection Hr as <-.
    assert (Hxin : In x (L ++ [x])) by (apply in_or_app; right; left; reflexivity).
    destruct (enc_arr_dl (G ++ vs) [] _ _ _ w (nth_error_app_l _ _ _ _ (Hx x Hxin)) (rel_args_sorted' _ _ Ss) Hw) as [gs [-> D]].
    exists (vs ++ [GA gs]). rewrite <- app_assoc. split; [reflexivity |]. split; [rewrite !length_app, Lv; reflexivity |].
    intros j y Hj. destruct (Compare_dec.lt_dec j (length L)) as [Lj | Lj].
    + rewrite nth_error_app1 in Hj by exact Lj. destruct (Hv j y Hj) as [gs' [E D']]. exists gs'. rewrite nth_error_app1 by lia. auto.
    + rewrite nth_error_app2 in Hj by lia. destruct (j - length L) as [|j'] eqn:Ej; cbn in Hj; [| destruct j'; discriminate].
      injection Hj as <-. exists gs. rewrite nth_error_app2 by lia. replace (j - length vs) with 0 by lia. auto.
Qed.

Lemma lookup_lgen : forall (P : rel) b (qNs : list (rel * list ty * nat)) r T,
  lookup ((P, b) :: map (fun jx => (fst (fst (snd jx)), S b + fst jx)) (combine (seq 0 (length qNs)) qNs)) r = Some T ->
  (r = P /\ T = b) \/ (exists j x, nth_error qNs j = Some x /\ fst (fst x) = r /\ T = S b + j).
Proof.
  intros P b qNs r T H. cbn [lookup] in H. destruct (String.eqb r P) eqn:E.
  - left. apply String.eqb_eq in E. injection H as <-. auto.
  - right. apply (lookup_map_in (fun jx : nat * (rel * list ty * nat) => fst (fst (snd jx))) (fun jx => S b + fst jx)) in H as [[j x] [Hin [E1 E2]]].
    cbn [fst snd] in E1, E2. destruct (In_nth_error _ _ Hin) as [i Hi].
    apply nth_error_combine_inv in Hi as [Hs Hq].
    rewrite (nth_error_seq' 0 (length qNs) i ltac:(apply nth_error_Some_length' in Hq; exact Hq)) in Hs. injection Hs as <-.
    exists i, x. auto.
Qed.

Lemma lookup_tys : forall (A P : rel) (ta tsP : list ty) (qNs : list (rel * list ty * nat)) r ts,
  lookup ((A, ta) :: (P, tsP) :: map (fun x => (fst (fst x), snd (fst x))) qNs) r = Some ts ->
  (r = A /\ ts = ta) \/ (r = P /\ ts = tsP) \/ (exists x, In x qNs /\ fst (fst x) = r /\ ts = snd (fst x)).
Proof.
  intros A P ta tsP qNs r ts H. cbn [lookup] in H. destruct (String.eqb r A) eqn:EA.
  - left. apply String.eqb_eq in EA. injection H as <-. auto.
  - destruct (String.eqb r P) eqn:EP.
    + right; left. apply String.eqb_eq in EP. injection H as <-. auto.
    + right; right. apply (lookup_map_in (fun x : rel * list ty * nat => fst (fst x)) (fun x => snd (fst x))) in H as [x [Hx [E1 E2]]].
      exists x. auto.
Qed.

Lemma group_ext : forall ps1 ps2 k, (forall kv, In kv ps1 <-> In kv ps2) -> group ps1 k = group ps2 k.
Proof.
  intros ps1 ps2 k H. unfold group. apply canon_ext. intros v. rewrite !in_flat_map. split; intros [kv [H1 H2]]; exists kv;
    (split; [apply H; exact H1 | exact H2]).
Qed.

Lemma pairs_PR : forall a s kv, shape_of (sa_rA a) = Some (sa_sh a) ->
  In kv (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) <-> In kv (PR a s).
Proof. intros a s [k v] Hs. rewrite (agg_pairs_shape s (sa_rA a) (sa_sh a) k v Hs). unfold PR. rewrite in_prs. reflexivity. Qed.

Theorem lgen_ok : forall a tsP kts hts vt zrow qP qNs b code G G' s,
  lgen a tsP kts hts vt zrow qP qNs b = Some code ->
  sa_ok a = true -> sum_kind (sa_fk a) = true -> zrow_ok a zrow -> length G = b -> StronglySorted flt s ->
  nth_error G qP = Some (raw_rows (rel_args (sh_rel (sa_sh a)) s)) ->
  (forall vs, In vs (rel_args (sh_rel (sa_sh a)) s) -> length vs = length tsP) ->
  (forall x, In x qNs -> nth_error G (snd x) = Some (raw_rows (rel_args (fst (fst x)) s)) /\
                          forall vs, In vs (rel_args (fst (fst x)) s) -> length vs = length (snd (fst x))) ->
  ~ In (sh_rel (sa_sh a)) (map (fun x => fst (fst x)) qNs) ->
  ~ In (sa_A a) (sh_rel (sa_sh a) :: map (fun x => fst (fst x)) qNs) ->
  (forall r ps, In (r, ps) (negs (sh_rest (sa_sh a))) -> In r (map (fun x => fst (fst x)) qNs)) ->
  run_defs G code = Some G' ->
  exists vs Sv Hv, G' = G ++ vs /\ length vs = lgen_len (length qNs) /\
    nth_error vs (length qNs + 2) = Some Sv /\ nth_error vs (length qNs + 3) = Some Hv /\ sinv a hts s Sv Hv.
Proof.
  intros a tsP kts hts vt zrow qP qNs b code G G' s Hc Hok Hsk Hz LG Ss HqP ArP HqN NPN NA Hneg Hr.
  destruct (sa_ok_spec a Hok) as [Hsh [_ Hinj]].
  pose proof (shape_of_spec _ _ Hsh) as [Hrg _].
  assert (Nds : NoDup s) by exact (ss_nodup s Ss).
  unfold lgen in Hc. cbv zeta in Hc.
  match type of Hc with context [cg_head ?CC [sa_rA a] (sa_A a) XNil] =>
    set (C := CC) in Hc; destruct (cg_head C [sa_rA a] (sa_A a) XNil) as [cA|] eqn:HcA; [| discriminate] end.
  cbn [obind] in Hc. injection Hc as <-.
  set (P := sh_rel (sa_sh a)) in *. set (nn := length qNs) in *.
  cbn [run_defs app] in Hr.
  destruct (geval G [] (XPrim PArr [enc_rows qP tsP])) as [v0|] eqn:E0; [| discriminate].
  destruct (enc_arr_dl G [] qP tsP _ v0 HqP (rel_args_sorted' _ _ Ss) E0) as [gP [-> DP]].
  rewrite run_defs_app in Hr.
  destruct (run_defs (G ++ [GA gP]) (map (fun x => XPrim PArr [enc_rows (snd x) (snd (fst x))]) qNs)) as [G2|] eqn:H2; [| discriminate].
  destruct (run_encs qNs (G ++ [GA gP]) G2 s Ss (fun x Hx => nth_error_app_l _ _ _ _ (proj1 (HqN x Hx))) H2) as [nvs [-> [Lnvs Hnvs]]].
  destruct (run_defs_cons _ _ _ _ Hr) as [vA [EA Hr1]].
  destruct (run_defs_cons _ _ _ _ Hr1) as [vS [ES Hr2]].
  destruct (run_defs_cons _ _ _ _ Hr2) as [vH [EH Hr3]].
  destruct (run_defs_cons _ _ _ _ Hr3) as [vL [EL Hr4]].
  cbn [run_defs] in Hr4. injection Hr4 as <-.
  set (G2 := (G ++ [GA gP]) ++ nvs) in *.
  assert (LG2 : length G2 = S b + nn) by (unfold G2; rewrite !length_app, Lnvs, LG; cbn; lia).
  (* the database the collect rule's code reads *)
  set (d := mkdb ((P, rel_args P s) :: map (fun x => (fst (fst x), rel_args (fst (fst x)) s)) qNs)).
  assert (DPd : rel_args P d = rel_args P s).
  { apply rel_args_mkdb; [left; reflexivity | | apply rel_args_sorted', Ss].
    intros rows [E | Hin]; [injection E as E; symmetry; exact E |].
    apply in_map_iff in Hin as [x [E Hx]]. injection E as E1 E2. exfalso. apply NPN. rewrite <- E1. apply (in_map (fun x => fst (fst x))), Hx. }
  assert (DNd : forall x, In x qNs -> rel_args (fst (fst x)) d = rel_args (fst (fst x)) s).
  { intros x Hx. apply rel_args_mkdb; [right; apply in_map_iff; exists x; auto | | apply rel_args_sorted', Ss].
    intros rows [E | Hin].
    - injection E as E1 E2. exfalso. apply NPN. rewrite E1. apply (in_map (fun x => fst (fst x))), Hx.
    - apply in_map_iff in Hin as [y [E Hy]]. injection E as E1 E2. rewrite <- E2, E1. reflexivity. }
  assert (DAd : rel_args (sa_A a) d = []).
  { destruct (rel_args (sa_A a) d) as [|vs ?] eqn:E; [reflexivity | exfalso].
    assert (Hin : In vs (rel_args (sa_A a) d)) by (rewrite E; left; reflexivity).
    apply in_rel_args, in_mkdb in Hin as [rr [Hrr [Ef _]]]. cbn [fst] in Ef. apply NA.
    destruct Hrr as [<- | Hrr]; [left; cbn [fst] in Ef; symmetry; exact Ef |]. apply in_map_iff in Hrr as [x [<- Hx]]. right. rewrite Ef. apply (in_map (fun x => fst (fst x))), Hx. }
  assert (Ht : tabs_ok G2 C d).
  { intros r T HT. unfold tabof in HT. unfold C in HT. cbn [cc_tab] in HT.
    destruct (lookup_lgen P b qNs r T HT) as [[-> ->] | [j [x [Hj [Ex ->]]]]].
    - exists (GA gP). split.
      + unfold G2. rewrite <- app_assoc, nth_error_app2 by lia. rewrite LG, PeanoNat.Nat.sub_diag. reflexivity.
      + exists gP. split; [reflexivity |]. rewrite <- rel_args_slice, DPd. exact (proj1 DP).
    - destruct (Hnvs j x Hj) as [gs [Hg Dg]]. exists (GA gs). split.
      + unfold G2. rewrite nth_error_app2 by (rewrite length_app, LG; cbn; lia). rewrite length_app, LG. cbn [length].
        replace (S b + j - (b + 1)) with j by lia. exact Hg.
      + exists gs. split; [reflexivity |]. rewrite <- rel_args_slice, <- Ex, (DNd x (nth_error_In _ j Hj)). exact (proj1 Dg). }
  assert (Ha : arity_ok C d).
  { intros r ts f Hts Hf. unfold tyof, C in Hts. cbn [cc_ty] in Hts.
    assert (Hfr : In (snd f) (rel_args r d)) by (rewrite rel_args_slice; apply in_map, Hf).
    destruct (lookup_tys (sa_A a) P (kts ++ [TList vt]) tsP qNs r ts Hts) as [[-> _] | [[-> ->] | [x [Hx [Ex ->]]]]].
    - rewrite DAd in Hfr. destruct Hfr.
    - rewrite DPd in Hfr. exact (ArP _ Hfr).
    - rewrite <- Ex, (DNd x Hx) in Hfr. exact (proj2 (HqN x Hx) _ Hfr). }
  assert (HtyA : tyof C (sa_A a) = Some (kts ++ [TList vt])) by (unfold tyof, C; cbn [cc_ty lookup]; rewrite String.eqb_refl; reflexivity).
  destruct (cg_head_ok C [sa_rA a] (sa_A a) XNil cA G2 [] d (kts ++ [TList vt]) [] [] vA HcA HtyA Ht Ha (mkdb_sorted _) eq_refl eq_refl
              ltac:(constructor) ltac:(constructor) EA) as [ol [ovs [-> [Dol [Sol [_ Iol]]]]]].
  (* its pairs are the state's *)
  set (Cf := map (fun vs => (P, vs)) (rel_args P s)).
  assert (Hpairs : forall kv, In kv (agg_pairs d (sa_rA a) (sh_val (sa_sh a))) <-> In kv (PR a s)).
  { intros [k v]. rewrite (pairs_of_db a d s Cf (k, v) Hsh).
    - unfold PR. rewrite !in_prs. split; intros [f [Hf Hp]]; exists f; (split; [| exact Hp]).
      + apply in_pmap in Hf as [Ef Hf]. apply in_rel_args in Hf. destruct f as [fr fv]; cbn [fst snd] in *; subst fr; exact Hf.
      + apply in_pmap. pose proof (pair_at_rel _ _ _ _ _ Hp) as Ef. split; [exact Ef |]. apply in_rel_args.
        destruct f as [fr fv]; cbn [fst snd] in *; subst fr; exact Hf.
    - intros f Ef. unfold Cf. rewrite in_pmap. destruct f as [fr fv]. cbn [fst snd] in *. subst fr. split.
      + intros Hf. split; [reflexivity |]. rewrite <- DPd. apply in_rel_args, Hf.
      + intros [_ Hf]. rewrite <- DPd in Hf. apply in_rel_args, Hf.
    - intros f Hf. apply in_pmap in Hf as [E _]. exact E.
    - intros r ps Hrp f Ef. pose proof (Hneg r ps Hrp) as Hrq. apply in_map_iff in Hrq as [x [Ex Hx]].
      destruct f as [fr fv]. cbn [fst] in Ef. subst fr. rewrite <- !in_rel_args, <- Ex, (DNd x Hx). reflexivity. }
  assert (HAin : forall vs, In vs ovs <-> exists k, In k (map fst (PR a s)) /\
                   vs = k ++ [list_to_value (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k)]).
  { intros vs. rewrite Iol, (rules_of_one (sa_rA a) (sa_A a) eq_refl).
    assert (Hg : forall k, group (agg_pairs d (sa_rA a) (sh_val (sa_sh a))) k = group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k).
    { intros k. apply group_ext. intros kv. rewrite Hpairs, pairs_PR by exact Hsh. reflexivity. }
    split.
    - intros [[] | [r [[<- | []] Hr']]]. rewrite rule_out_iff in Hr'. unfold apply_rule in Hr'. rewrite Hrg, in_apply_agg in Hr'.
      destruct Hr' as [k [Hk E]]. injection E as E. exists k. split.
      + apply in_map_iff in Hk as [kv [<- Hkv]]. apply in_map. apply Hpairs, Hkv.
      + rewrite E, Hg. reflexivity.
    - intros [k [Hk ->]]. right. exists (sa_rA a). split; [left; reflexivity |]. rewrite rule_out_iff. unfold apply_rule. rewrite Hrg, in_apply_agg.
      exists k. split; [| rewrite Hg; reflexivity].
      apply in_map_iff in Hk as [kv [<- Hkv]]. apply in_map. apply Hpairs, Hkv. }
  assert (HAshape : forall vs, In vs ovs -> exists k l, length k = sa_nk a /\ vs = k ++ [list_to_value l]).
  { intros vs Hv. apply HAin in Hv as [k [Hk ->]]. apply in_map_iff in Hk as [[k' v] [Ek Hkv]]. cbn [fst] in Ek. subst k'.
    exists k, (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k). split; [exact (PR_key_length a s k v Hsh Hkv) | reflexivity]. }
  assert (Hrow : forall k l, In (k ++ [list_to_value l]) ovs -> length k = sa_nk a ->
                   In k (map fst (PR a s)) /\ l = group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k).
  { intros k l Hin Lk. apply HAin in Hin as [k' [Hk' E]].
    apply in_map_iff in Hk' as [[k'' v] [Ek Hkv]]. cbn [fst] in Ek. subst k''.
    destruct (app_ltv_inj k k' l _ ltac:(rewrite Lk; symmetry; exact (PR_key_length a s k' v Hsh Hkv)) E) as [<- <-].
    split; [apply in_map_iff; exists (k, v); auto | reflexivity]. }
  (* S *)
  assert (HAt : nth_error (G2 ++ [GA ol]) (S b + nn) = Some (GA ol)) by (rewrite nth_error_app2 by lia; rewrite LG2, PeanoNat.Nat.sub_diag; reflexivity).
  rewrite geval_prim in ES. cbn [gevals] in ES. rewrite geval_prim in ES. cbn [gevals] in ES.
  rewrite geval_foldr, (ev_tolist _ _ _ _ HAt), gv_nil in ES.
  destruct (foldr_go _ _ (XCons (srow_of (sa_nk a) (sa_fk a) (XVar 0)) (XVar 1)) (GL []) ol) as [fr|] eqn:Hfr; [| discriminate].
  destruct (srows_fold _ _ (sa_nk a) (sa_fk a) ol ovs fr Hsk Dol HAshape Hfr) as [Sr [-> [GSr [HS1 HS2]]]].
  cbn [prim_sem] in ES. injection ES as <-.
  destruct (sort_rows_ok Sr GSr) as [SSr ISr].
  assert (Gk : gok a s).
  { intros [k v] Hkv. assert (Hk : In k (map fst (PR a s))) by (apply in_map_iff; exists (k, v); auto).
    pose proof (PR_key_length a s k v Hsh Hkv) as Lk.
    assert (Hin : In (k ++ [list_to_value (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k)]) ovs) by (apply HAin; exists k; auto).
    destruct (HS2 k _ Hin Lk) as [g0 [_ [_ Gd]]]. apply Gd. apply in_group. apply pairs_PR; [exact Hsh | exact Hkv]. }
  assert (SR : srep (sa_nk a) (summ a s) (sort_dedup row_cmp Sr)).
  { apply srep_of_rows.
    - apply Forall_forall. intros g Hg. apply ISr in Hg. rewrite Forall_forall in GSr. exact (GSr g Hg).
    - exact SSr.
    - intros g Hg. apply ISr in Hg. destruct (HS1 g Hg) as [k [l [Hin [Lk [Rg _]]]]]. destruct (Hrow k l Hin Lk) as [Hk ->].
      exists k. split; [exact Lk |].
      assert (Hc : 0 < cnt k (PR a s)) by (apply cnt_pos; apply in_map_iff in Hk as [[k' v] [Ek Hkv]]; cbn [fst] in Ek; subst k'; exists v; exact Hkv).
      split; [apply summ_nz, Hc |]. rewrite Rg. unfold summ. rewrite (cnt_group a s k Hsh Hinj Nds), (smz_group a s k _ Hsh Hinj Nds). reflexivity.
    - intros k Lk Hn. apply summ_nz, cnt_pos in Hn as [v Hkv].
      assert (Hin : In (k ++ [list_to_value (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k)]) ovs).
      { apply HAin. exists k. split; [apply in_map_iff; exists (k, v); auto | reflexivity]. }
      destruct (HS2 k _ Hin Lk) as [g [Hg [Rg _]]]. exists g. split; [apply ISr, Hg |]. rewrite Rg. unfold summ.
      rewrite (cnt_group a s k Hsh Hinj Nds), (smz_group a s k _ Hsh Hinj Nds). reflexivity. }
  (* H *)
  assert (HSt : nth_error ((G2 ++ [GA ol]) ++ [GA (sort_dedup row_cmp Sr)]) (S (S b + nn)) = Some (GA (sort_dedup row_cmp Sr))).
  { rewrite nth_error_app2 by (rewrite length_app, LG2; cbn; lia). rewrite length_app, LG2. cbn [length].
    replace (S (S b + nn) - (S b + nn + 1)) with 0 by lia. reflexivity. }
  destruct (hb_ok a s _ [] hts zrow _ _ vH Hok Hsk Ss Gk Hz HSt SR EH) as [Hl [-> EHl]].
  assert (RH : in_range (Z.of_nat (length Hl)) = true).
  { refine (ev_len _ [] _ Hl vL _ EL). rewrite nth_error_app2 by (rewrite !length_app, LG2; cbn; lia). rewrite !length_app, LG2. cbn [length].
    match goal with |- nth_error _ ?i = _ => replace i with 0 by lia end. reflexivity. }
  exists ([GA gP] ++ nvs ++ [GA ol; GA (sort_dedup row_cmp Sr); GA Hl; vL]), (GA (sort_dedup row_cmp Sr)), (GA Hl).
  split; [unfold G2; rewrite <- !app_assoc; reflexivity |].
  split; [rewrite !length_app, Lnvs; unfold lgen_len; cbn; lia |].
  split; [replace (nn + 2) with (S (nn + 1)) by lia; cbn [app nth_error]; rewrite nth_error_app2 by lia; rewrite Lnvs;
          match goal with |- nth_error _ ?i = _ => replace i with 1 by lia end; reflexivity |].
  split; [replace (nn + 3) with (S (nn + 2)) by lia; cbn [app nth_error]; rewrite nth_error_app2 by lia; rewrite Lnvs;
          match goal with |- nth_error _ ?i = _ => replace i with 2 by lia end; reflexivity |].
  exists (sort_dedup row_cmp Sr), Hl. split; [reflexivity |]. split; [reflexivity |]. split; [exact SR |]. split; [exact EHl |]. split; [exact RH | exact Gk].
Qed.

(** ** The load's runs *)

Lemma is_ne_nil : forall l n c, is_ne [] l n c = None.
Proof.
  intros l n c. unfold is_ne. destruct l, n, c; try reflexivity;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

Lemma vok_nil : forall e, vok [] e = true.
Proof.
  intros e. induction e using fge_ind; cbn [vok]; rewrite ?is_ne_nil;
  repeat match goal with H : vok [] ?x = true |- context [vok [] ?x] => rewrite H end;
  repeat match goal with H : Forall _ ?es |- context [forallb (vok []) ?es] =>
    replace (forallb (vok []) es) with true by (symmetry; apply forallb_forall; intros e0 He0; rewrite Forall_forall in H; apply H, He0) end;
  reflexivity.
Qed.

Lemma vmapr_nil : forall Q c k ds, vmapr Q [] c k ds = map (vsh Q c k) ds.
Proof.
  intros Q c k ds. unfold vmapr. generalize 0. induction ds as [|d ds IH]; intros j; [reflexivity |].
  cbn [length seq combine map]. rewrite IH. reflexivity.
Qed.

Lemma fold_add_shift : forall {A} (f : A -> nat) l a b, fold_left (fun acc y => acc + f y) l (a + b) = a + fold_left (fun acc y => acc + f y) l b.
Proof. intros A f l. induction l as [|y l IH]; intros a b; cbn [fold_left]; [reflexivity |]. rewrite <- PeanoNat.Nat.add_assoc, IH. reflexivity. Qed.

Lemma run_concat_f : forall {A} (L : list A) (len : A -> nat) codes Gp G' (Post : nat -> A -> list gv -> Prop),
  length codes = length L ->
  (forall i x c G0 G1, nth_error L i = Some x -> nth_error codes i = Some c ->
     (exists pre, G0 = Gp ++ pre /\ length pre = fold_left (fun acc y => acc + len y) (firstn i L) 0) ->
     run_defs G0 c = Some G1 -> exists vs, G1 = G0 ++ vs /\ length vs = len x /\ Post i x vs) ->
  run_defs Gp (concat codes) = Some G' ->
  exists vss, G' = Gp ++ concat vss /\ length vss = length L /\
    forall i x vs, nth_error L i = Some x -> nth_error vss i = Some vs -> length vs = len x /\ Post i x vs.
Proof.
  intros A L len. induction L as [|x L IH]; intros codes Gp G' Post Lc H Hr.
  - destruct codes; [| discriminate]. cbn in Hr. injection Hr as <-. exists []. rewrite app_nil_r. split; [reflexivity |].
    split; [reflexivity |]. intros i y vs Hi. destruct i; discriminate.
  - destruct codes as [|c codes]; [discriminate |]. injection Lc as Lc.
    cbn [concat] in Hr. rewrite run_defs_app in Hr. destruct (run_defs Gp c) as [G1|] eqn:H1; [| discriminate].
    destruct (H 0 x c Gp G1 eq_refl eq_refl ltac:(exists []; rewrite app_nil_r; split; [reflexivity | reflexivity]) H1) as [vs0 [-> [L0 P0]]].
    assert (H' : forall i y c' G0 G2, nth_error L i = Some y -> nth_error codes i = Some c' ->
                   (exists pre, G0 = (Gp ++ vs0) ++ pre /\ length pre = fold_left (fun acc y => acc + len y) (firstn i L) 0) ->
                   run_defs G0 c' = Some G2 -> exists vs, G2 = G0 ++ vs /\ length vs = len y /\ Post (S i) y vs).
    { intros i y c' G0 G2 Hi Hc [pre [-> Lp]] Hr'. rewrite <- app_assoc in Hr' |- *.
      refine (H (S i) y c' (Gp ++ vs0 ++ pre) G2 Hi Hc _ Hr'). exists (vs0 ++ pre). split; [reflexivity |].
      cbn [firstn fold_left]. rewrite length_app, L0, Lp. replace (0 + len x) with (len x + 0) by lia.
      rewrite fold_add_shift. reflexivity. }
    destruct (IH codes (Gp ++ vs0) G' (fun i y vs => Post (S i) y vs) Lc H' Hr) as [vss [-> [Lv Hv]]].
    exists (vs0 :: vss). split; [cbn [concat]; rewrite app_assoc; reflexivity |]. split; [cbn; rewrite Lv; reflexivity |].
    intros [|i] y vs Hi Hvs; cbn in Hi, Hvs; [injection Hi as <-; injection Hvs as <-; auto | exact (Hv i y vs Hi Hvs)].
Qed.

Lemma nth_concat_var : forall {A} (vss : list (list A)) i vs j, nth_error vss i = Some vs -> j < length vs ->
  nth_error (concat vss) (length (concat (firstn i vss)) + j) = nth_error vs j.
Proof.
  intros A vss. induction vss as [|v vss IH]; intros i vs j Hi Hj; [destruct i; discriminate |].
  destruct i as [|i]; cbn in Hi.
  - injection Hi as <-. cbn. rewrite nth_error_app1 by exact Hj. reflexivity.
  - cbn [firstn concat]. rewrite length_app, nth_error_app2 by lia. replace (length v + length (concat (firstn i vss)) + j - length v)
      with (length (concat (firstn i vss)) + j) by lia. exact (IH i vs j Hi Hj).
Qed.

Lemma concat_firstn_len : forall {A B} (L : list A) (len : A -> nat) (vss : list (list B)) i,
  length vss = length L -> (forall i x vs, nth_error L i = Some x -> nth_error vss i = Some vs -> length vs = len x) ->
  length (concat (firstn i vss)) = fold_left (fun acc y => acc + len y) (firstn i L) 0.
Proof.
  intros A B L len. induction L as [|x L IH]; intros vss i Lv H.
  - destruct vss; [| discriminate]. destruct i; reflexivity.
  - destruct vss as [|vs vss]; [discriminate |]. injection Lv as Lv. destruct i as [|i]; [reflexivity |].
    cbn [firstn concat fold_left]. rewrite length_app, (H 0 x vs eq_refl eq_refl), PeanoNat.Nat.add_0_l.
    rewrite <- (PeanoNat.Nat.add_0_r (len x)) at 2. rewrite fold_add_shift.
    rewrite (IH vss i Lv (fun i' x' vs' Hx Hv => H (S i') x' vs' Hx Hv)). reflexivity.
Qed.

Lemma fold_snd : forall {A} (f : A -> nat) (l : list A) c i b0,
  fold_left (fun acc y => acc + f (snd y)) (firstn i (combine (seq c (length l)) l)) b0 = fold_left (fun acc a => acc + f a) (firstn i l) b0.
Proof.
  intros A f l. induction l as [|x l IH]; intros c i b0; [destruct i; reflexivity |].
  destruct i as [|i]; [reflexivity |]. cbn [length seq combine firstn fold_left snd]. apply IH.
Qed.

Lemma lgen_length : forall a tsP kts hts vt zrow qP qNs b code, lgen a tsP kts hts vt zrow qP qNs b = Some code -> length code = lgen_len (length qNs).
Proof.
  intros a tsP kts hts vt zrow qP qNs b code H. unfold lgen in H. cbv zeta in H.
  destruct (cg_head _ _ _ _); [| discriminate]. cbn [obind] in H. injection H as <-.
  cbn [length app]. rewrite ?length_app, ?length_map. cbn [length]. unfold lgen_len. lia.
Qed.

Theorem genda_by_load_spec : forall fuel p g s t,
  genda_by bgen fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepa fuel p t s.
Proof.
  intros fuel p g s t Hg Ss Hsr Hld.
  unfold crepa. unfold genda_by, genda_with in Hg. cbv zeta in Hg.
  set (l := saggs p) in *. assert (El : l = saggs p) by reflexivity. clearbody l.
  assert (Hl : l = [] \/ l <> []) by (destruct l; [left; reflexivity | right; discriminate]).
  destruct Hl as [Hl | Hl].
  { rewrite Hl in Hg |- *. exact (bload fuel p g s t Hg Ss Hsr Hld). }
  destruct l as [|a0 l0]; [contradiction |]. cbv iota in Hg |- *. set (l := a0 :: l0) in *. assert (Hl0 : l <> []) by discriminate. clearbody l. clear Hl. unfold crepl.
  destruct (bgen fuel (strip l p)) as [g'|] eqn:Hg'; [| discriminate]. cbn [obind] in Hg.
  destruct (bshape _ _ _ Hg') as [Hfuel [HR [HRs [[w HK] HKs]]]].
  set (p' := strip l p) in *. set (q := gendo_prog p') in *. set (D := decls q) in *.
  set (R := gk_rels g') in *. set (n := length R) in *. set (K := gk_states g') in *. set (nc := length K) in *.
  set (no := length (gk_outs g')) in *.
  set (st := states_of q) in *. set (k := length st) in *. set (m := length (wheads q)) in *. set (DS := delta_states q) in *.
  set (ns := 2 * length l) in *.
  destruct (gk_step g') as [ds main] eqn:Estep. cbn [gp_defs gp_main] in Hg.
  destruct main as [| | | | | | items | | | | | | | | | | | | | ]; try discriminate.
  destruct (gk_dump g') as [dds dmain] eqn:Edump. cbn [gp_defs gp_main] in Hg.
  destruct dds; [| discriminate].
  destruct dmain as [| | | | | | ditems | | | | | | | | | | | | | ]; try discriminate.
  destruct (gk_load g') as [lds lmain] eqn:Eload.
  destruct lmain as [| | | | | | litems | | | | | | | | | | | | | ]; try discriminate.
  match type of Hg with context [if negb ?c then None else _] => destruct c eqn:Hlen; cbn [negb] in Hg; [| discriminate] end.
  apply andb_true_iff in Hlen as [Hlen Hlgok]. apply andb_true_iff in Hlen as [Hlen HKext].
  apply andb_true_iff in Hlen as [Hlen Hlitems]. apply andb_true_iff in Hlen as [Hitems Hditems].
  apply PeanoNat.Nat.eqb_eq in Hitems, Hditems, Hlitems.
  set (mv := fun j : nat => if j <? n + nc then j else j + S ns) in *.
  set (sj := lk0 (combine st (seq 0 k))) in *.
  set (ri := lk0 (combine R (seq 0 n))) in *.
  set (lia := combine (seq 0 (length l)) l) in *.
  match type of Hg with context [all_some (map ?F lia)] => set (Fag := F) in Hg end.
  destruct (all_some (map Fag lia)) as [ags|] eqn:Hags; [| discriminate]. cbn [obind] in Hg.
  set (Q := map (fun iag : nat * sagg * aglob => (ri (sa_h (snd (fst iag))), ne_tab (ag_H (snd iag)))) (combine lia ags)) in *.
  set (Rp := map (fun iag : nat * sagg * aglob => (ri (sa_h (snd (fst iag))), XGlob (ag_H (snd iag)))) (combine lia ags)) in *.
  match type of Hg with context [if negb ?c then None else _] => destruct c eqn:Hchk; cbn [negb] in Hg; [| discriminate] end.
  match type of Hg with context [fold_left ?f (combine lia ags) (Some [])] =>
    set (Fs := f) in Hg; destruct (fold_left Fs (combine lia ags) (Some [])) as [sfx|] eqn:Hsfx; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [fold_left ?f lia (Some [])] =>
    set (Fl := f) in Hg; destruct (fold_left Fl lia (Some [])) as [lsfx|] eqn:Hlsfx; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-.
  destruct (saggs_spec p ltac:(rewrite <- El; exact Hl0)) as [Hsok Hstore]. rewrite <- El in Hsok, Hstore.
  apply andb_true_iff in Hchk as [Hchk HAp]. apply andb_true_iff in Hchk as [Hchk HBl].
  assert (HBl' : forall a, In a l -> (forall r, In r ([sa_A a; sa_h a] ++ sa_src a) -> In r R /\ ixname r = false) /\
        In (sh_rel (sa_sh a)) st /\ ~ In (sa_A a) st /\ ~ In (sa_h a) st /\ (sh_rel (sa_sh a) =? krel)%string = false /\
        (forall nps, In nps (negs (sh_rest (sa_sh a))) -> In (fst nps) st)).
  { intros a Ha. rewrite forallb_forall in HBl. specialize (HBl a Ha).
    apply andb_true_iff in HBl as [HB1 HG]. apply andb_true_iff in HB1 as [HB1 Hk]. apply andb_true_iff in HB1 as [HB1 Hh].
    apply andb_true_iff in HB1 as [HB1 HA']. apply andb_true_iff in HB1 as [HF HP].
    split; [| split; [| split; [| split; [| split]]]].
    - intros r Hr. rewrite forallb_forall in HF. destruct (proj1 (andb_true_iff _ _) (HF r Hr)) as [H1 H2]. split; [apply mem_in, H1 | apply negb_true_iff, H2].
    - apply mem_in, HP.
    - intros H. apply negb_true_iff in HA'. rewrite (proj2 (mem_in _ _) H) in HA'. discriminate.
    - intros H. apply negb_true_iff in Hh. rewrite (proj2 (mem_in _ _) H) in Hh. discriminate.
    - apply negb_true_iff, Hk.
    - intros nps Hn. rewrite forallb_forall in HG. apply mem_in, (HG nps Hn). }
  assert (SK : StronglySorted slt K) by (apply rstrict_sorted, HKs).
  assert (NdK : NoDup K) by (apply slt_nodup, SK).
  assert (NdS : NoDup st) by (rewrite HK in NdK; exact (NoDup_app_remove_r _ _ NdK)).
  assert (HK_st : forall j r, nth_error st j = Some r -> nth_error K j = Some r) by (intros j r H; rewrite HK; apply nth_error_app_l, H).
  assert (Hsj : forall r, In r st -> nth_error st (sj r) = Some r /\ sj r < k).
  { intros r Hr. pose proof (lk0_in0 st r Hr) as H. change (nth_error st (sj r) = Some r) in H. split; [exact H |].
    apply nth_error_Some_length' in H. exact H. }
  assert (Lk : k <= nc) by (unfold nc, k; rewrite HK, length_app; lia).
  (* the load's inputs: the state's rows, then nothing for the stores *)
  unfold genc_load in Hld. cbn [gk_load gk_states gp_defs gp_main] in Hld.
  set (ext := map (fun j => tld (nc + S j)) (seq 0 ns)) in *.
  assert (SKe : StronglySorted slt (K ++ ext)) by (apply rstrict_sorted, HKext).
  rewrite (split_rels_spec (K ++ ext) s Ss SKe) in Hld.
  unfold ir_load, ir_load_ref, run_prog in Hld. cbn [gp_defs gp_main] in Hld.
  rewrite !map_app in Hld.
  set (Bi := map raw_rows (map (fun r => rel_args r s) K)) in *.
  set (X := map raw_rows (map (fun r => rel_args r s) ext)) in *.
  assert (LBi : length Bi = nc) by (unfold Bi; rewrite !length_map; reflexivity).
  assert (LX : length X = ns) by (unfold X, ext; rewrite !length_map, length_seq; reflexivity).
  rewrite run_defs_app in Hld.
  destruct (run_defs (Bi ++ X) (map (vsh [] nc ns) lds)) as [Gl|] eqn:HGl; [| discriminate].
  destruct (run_defs Gl lsfx) as [Gf|] eqn:HGf; [| discriminate].
  match type of Hld with match geval Gf [] ?mn with _ => _ end = _ => destruct (geval Gf [] mn) as [vm|] eqn:Hm; [| discriminate] end.
  destruct vm as [| | | | tabs | | | | | |]; try discriminate. injection Hld as <-.
  (* gendo's load, with the globals above the stores moved up *)
  assert (V0 : vrel [] nc Bi Bi X).
  { split; [exact LBi |]. split; [exact LBi |]. split; [reflexivity |]. intros j ne Hj. discriminate. }
  assert (HGl' : run_defs (Bi ++ X ++ []) (vmapr [] [] nc (length X) lds) = Some Gl) by (rewrite app_nil_r, vmapr_nil, LX; exact HGl).
  destruct (run_vsh lds [] [] nc Bi Bi X [] Gl V0 (fun i d _ => vok_nil d) HGl') as [Bd' [EGl Hrun0]].
  cbn [app] in EGl, Hrun0. rewrite app_nil_r in Hrun0.
  destruct (run_defs_nth _ _ _ Hrun0) as [Bd'' [EB [LBd _]]]. apply app_inv_head in EB. subst Bd''.
  destruct (run_defs_nth _ _ _ HGf) as [svs [EGf [Lsvs _]]].
  rewrite geval_tup in Hm. match type of Hm with match gevals Gf [] ?L with _ => _ end = _ => destruct (gevals Gf [] L) as [vs|] eqn:Hgv; [| discriminate] end.
  injection Hm as <-.
  apply GirGen.gevals_app in Hgv as [t0 [rr [G1 [G2 [-> L1]]]]].
  assert (Ht0 : gevals (Bi ++ Bd') [] litems = Some t0).
  { replace Gf with (Bi ++ X ++ Bd' ++ svs) in G1 by (rewrite EGf, EGl, <- !app_assoc; reflexivity).
    rewrite <- LX in G1. rewrite (gevals_items [] nc Bi Bi X Bd' svs [] litems V0) in G1; [exact G1 | |].
    - apply forallb_forall. intros e _. apply vok_nil.
    - rewrite length_app, LBi, LBd. exact Hlgok. }
  assert (Hgl : genc_load g' s = Some t0).
  { unfold genc_load. change (gk_states g') with K. rewrite (split_rels_spec K s Ss SK). unfold ir_load, ir_load_ref, run_prog.
    rewrite Eload. cbn [gp_defs gp_main]. change (map raw_rows (map (fun r => rel_args r s) K)) with Bi. rewrite Hrun0, geval_tup, Ht0. reflexivity. }
  assert (Hsr' : forall f, In f s -> In (fst f) (states_of p')) by (intros f Hf; unfold p', states_of; rewrite strip_decls; apply Hsr, Hf).
  pose proof (bload fuel p' g' s t0 Hg' Ss Hsr' Hgl) as Hb0.
  destruct (bproj _ _ _ _ _ Hg' Hb0) as [_ [_ Hcd]].
  rewrite length_map in L1. pose proof (gevals_length _ _ _ _ Ht0) as Lt0. rewrite Hlitems in Lt0.
  pose proof (gevals_length _ _ _ _ G2) as Lrr.
  exists nc. rewrite (firstn_app_len _ _ _ Lt0). split; [exact Hb0 |].
  assert (Lrr' : length rr = ns).
  { rewrite Lrr, length_flat_map2 by reflexivity. rewrite length_combine, length_map. unfold lia. rewrite length_combine, length_seq. unfold ns. lia. }
  split; [rewrite length_app, Lt0, Lrr'; reflexivity |].
  (* the stores *)
  assert (LGl : length Gl = nc + ns + length lds) by (rewrite EGl, !length_app, LBi, LX, LBd; lia).
  destruct (fold_steps Fl (fun ia => lgen_len (length (negs (sh_rest (sa_sh (snd ia))))))
     (fun ia b c => exists tsP kts vt qNs hts, cols D (sh_rel (sa_sh (snd ia))) = Some tsP /\ a_types D (snd ia) = Some (kts, vt) /\
         all_some (map (fun nps => option_map (fun ts => (fst nps, ts, sj (fst nps))) (cols D (fst nps))) (negs (sh_rest (sa_sh (snd ia))))) = Some qNs /\
         cols D (sa_h (snd ia)) = Some hts /\
         lgen (snd ia) tsP kts hts vt (match sa_zero (snd ia) with Some c => enc c | None => None end) (sj (sh_rel (sa_sh (snd ia)))) qNs
              (nc + ns + length lds + b) = Some c)
     lia [] lsfx) as [codes [Esfx [Lcodes Hcodes]]].
  { intros x. reflexivity. }
  { intros sb x r HFr. unfold Fl in HFr. cbn [obind] in HFr.
    destruct (cols D (sh_rel (sa_sh (snd x)))) as [tsP|] eqn:HtsP; cbn [obind] in HFr; [| discriminate].
    destruct (a_types D (snd x)) as [[kts vt]|] eqn:Hat; cbn [obind] in HFr; [| discriminate].
    match type of HFr with obind (all_some ?L) _ = _ => destruct (all_some L) as [qNs|] eqn:HqNs; cbn [obind] in HFr; [| discriminate] end.
    destruct (cols D (sa_h (snd x))) as [hts|] eqn:Hh; cbn [obind] in HFr; [| discriminate].
    match type of HFr with obind ?lg _ = _ => destruct lg as [c|] eqn:Hc; cbn [obind] in HFr; [| discriminate] end.
    injection HFr as <-. exists c. split; [reflexivity |]. split.
    - rewrite (lgen_length _ _ _ _ _ _ _ _ _ _ Hc), (all_some_length' _ _ _ HqNs). reflexivity.
    - exists tsP, kts, vt, qNs, hts. auto. }
  { exact Hlsfx. }
  cbn [app] in Esfx. rewrite Esfx in HGf.
  set (lenf := fun ia : nat * sagg => lgen_len (length (negs (sh_rest (sa_sh (snd ia)))))).
  assert (Lcl : length lia = length l) by (unfold lia; rewrite length_combine, length_seq; lia).
  destruct (run_concat_f lia lenf codes Gl Gf (fun i ia vs => forall hts, cols D (sa_h (snd ia)) = Some hts ->
       exists Sv Hv, nth_error vs (length (negs (sh_rest (sa_sh (snd ia)))) + 2) = Some Sv /\
                     nth_error vs (length (negs (sh_rest (sa_sh (snd ia)))) + 3) = Some Hv /\ sinv (snd ia) hts s Sv Hv))
    as [vss [EGf2 [Lvss Hvss]]]; [exact Lcodes | | exact HGf |].
  { intros i ia c G0 G1x Hia Hci [pr [EG0 Lpr]] Hr.
    destruct (Hcodes i ia Hia) as [c' [Hc' Pc]]. rewrite Hci in Hc'. injection Hc' as <-.
    destruct ia as [i' a]. assert (Hia' := Hia). unfold lia in Hia'. apply nth_error_combine_inv in Hia' as [Hs' Ha'].
    rewrite (nth_error_seq' 0 (length l) i ltac:(apply nth_error_Some_length' in Ha'; exact Ha')) in Hs'. injection Hs' as <-.
    destruct Pc as [tsP [kts [vt [qNs [hts [HtsP [Hat [HqNs [Hh Hlg]]]]]]]]]. cbn [snd] in *.
    assert (Ha : In a l) by (apply (nth_error_In _ i Ha')).
    destruct (HBl' a Ha) as [Hrs [HPst [NA [_ [_ Hnst]]]]].
    pose proof (Hstore a Ha) as Hso. unfold store_ok in Hso. cbv zeta in Hso.
    apply andb_true_iff in Hso as [Hso Hzero]. apply andb_true_iff in Hso as [Hso _]. apply andb_true_iff in Hso as [Hso _].
    apply andb_true_iff in Hso as [Hso HnegsP]. apply andb_true_iff in Hso as [Hso _]. apply andb_true_iff in Hso as [Hso _].
    apply andb_true_iff in Hso as [Hok Hsk].
    assert (Hz : zrow_ok a (match sa_zero a with Some c => enc c | None => None end)).
    { unfold zrow_ok. destruct (sa_zero a) as [c0|]; [| exact Logic.I]. destruct (enc c0) as [gc|] eqn:Ec; [exact (enc_dec _ _ Ec) | discriminate]. }
    pose proof (all_some_Forall2 _ _ _ HqNs) as FqN.
    assert (HqN' : forall x, In x qNs -> exists nps, In nps (negs (sh_rest (sa_sh a))) /\ x = (fst nps, snd (fst x), sj (fst nps)) /\ cols D (fst nps) = Some (snd (fst x))).
    { intros x Hx. destruct (Forall2_in_r _ _ _ _ FqN Hx) as [nps [Hn Ex]]. cbv beta in Ex.
      destruct (cols D (fst nps)) as [ts|] eqn:Ec; [| discriminate]. injection Ex as <-. exists nps. cbn. auto. }
    assert (HBi : forall r, In r st -> nth_error G0 (sj r) = Some (raw_rows (rel_args r s))).
    { intros r Hrst. destruct (Hsj r Hrst) as [Hj Lj]. rewrite EG0, EGl. rewrite <- app_assoc, nth_error_app1 by (rewrite LBi; lia).
      unfold Bi. rewrite !nth_error_map, (HK_st _ _ Hj). reflexivity. }
    destruct (lgen_ok a tsP kts hts vt (match sa_zero a with Some c => enc c | None => None end) (sj (sh_rel (sa_sh a))) qNs (length G0) c G0 G1x s) as [vs [Sv [Hv [EG1 [Lvs [H8 [H9 Hsv]]]]]]].
    - rewrite EG0, length_app, LGl, Lpr. exact Hlg.
    - exact Hok.
    - exact Hsk.
    - exact Hz.
    - reflexivity.
    - exact Ss.
    - exact (HBi _ HPst).
    - intros vs0 Hv0. exact (crepd_arity fuel q _ s _ _ vs0 Hcd HPst HtsP Hv0).
    - intros x Hx. destruct (HqN' x Hx) as [nps [Hn [Ex Hc]]]. pose proof (Hnst nps Hn) as HN.
      rewrite Ex. cbn [fst snd]. split; [exact (HBi _ HN) |]. intros vs0 Hv0. exact (crepd_arity fuel q _ s _ _ vs0 Hcd HN Hc Hv0).
    - intros HinP. apply in_map_iff in HinP as [x [ExP Hx]]. destruct (HqN' x Hx) as [nps [Hn [Ex _]]].
      rewrite forallb_forall in HnegsP. pose proof (HnegsP nps Hn) as H1.
      apply andb_true_iff in H1 as [H1 _]. apply andb_true_iff in H1 as [_ H1]. rewrite Ex in ExP. cbn [fst] in ExP.
      rewrite ExP, String.eqb_refl in H1. discriminate.
    - intros [E | HinA]; [apply NA; rewrite <- E; exact HPst |]. apply in_map_iff in HinA as [x [ExA Hx]].
      destruct (HqN' x Hx) as [nps [Hn [Ex _]]]. apply NA. rewrite <- ExA, Ex. exact (Hnst nps Hn).
    - intros r ps Hrp. apply in_map_iff. destruct (Forall2_in_l _ _ _ _ FqN Hrp) as [x [Hx Ex]]. cbv beta in Ex.
      destruct (cols D (fst (r, ps))); [| discriminate]. injection Ex as <-. exists (r, l1, sj r). auto.
    - exact Hr.
    - exists vs. split; [exact EG1 |]. split; [rewrite Lvs; unfold lenf; cbn [snd]; rewrite (all_some_length' _ _ _ HqNs); reflexivity |].
      intros hts' Hh'. rewrite Hh in Hh'. injection Hh' as <-. exists Sv, Hv. rewrite <- (all_some_length' _ _ _ HqNs). auto. }
  (* each store among the loaded tables *)
  intros i a Hi.
  assert (Li : i < length l) by (apply nth_error_Some_length' in Hi; exact Hi).
  assert (Hia : nth_error lia i = Some (i, a)).
  { unfold lia. apply nth_error_combine'; [| exact Hi]. rewrite (nth_error_seq' 0 (length l) i Li). reflexivity. }
  destruct (Hcodes i (i, a) Hia) as [c [Hc Pc]]. destruct Pc as [tsP [kts [vt [qNs [hts [_ [_ [HqNs [Hh _]]]]]]]]]. cbn [snd] in *.
  destruct (nth_error vss i) as [vsi|] eqn:Hvsi; [| apply nth_error_None in Hvsi; rewrite Lvss, Lcl in Hvsi; lia].
  destruct (Hvss i (i, a) vsi Hia Hvsi) as [Lvsi Pvsi]. destruct (Pvsi hts Hh) as [Sv [Hv [H8 [H9 Hsv]]]]. cbn [snd] in *.
  exists hts, Sv, Hv. split; [exact Hh |].
  set (nn := length (negs (sh_rest (sa_sh a)))) in *.
  assert (Hpos : fold_left (fun acc a => acc + lgen_len (length (negs (sh_rest (sa_sh a))))) (firstn i l) (nc + ns + length lds)
                 = length Gl + length (concat (firstn i vss))).
  { rewrite LGl, (concat_firstn_len lia lenf vss i ltac:(rewrite Lvss; reflexivity) (fun i' x vs H1 H2 => proj1 (Hvss i' x vs H1 H2))).
    unfold lenf, lia. cbv beta. rewrite (fold_snd (fun a => lgen_len (length (negs (sh_rest (sa_sh a)))))).
    rewrite <- (PeanoNat.Nat.add_0_r (nc + ns + length lds)) at 1. rewrite fold_add_shift. reflexivity. }
  match type of G2 with gevals _ _ (flat_map ?F ?L) = _ =>
    assert (Hb : nth_error L i = Some (fold_left (fun acc a => acc + lgen_len (length (negs (sh_rest (sa_sh a))))) (firstn i l) (nc + ns + length lds), a))
      by (apply nth_error_combine'; [rewrite nth_error_map, Hia; reflexivity | exact Hi]);
    destruct (nth_flat_map2 F L i _ (fun _ => eq_refl) Hb) as [E8 E9];
    assert (E8x : nth_error (flat_map F L) (2 * i) = Some (XGlob (length Gl + length (concat (firstn i vss)) + nn + 2)))
      by (rewrite E8, Hpos; reflexivity);
    assert (E9x : nth_error (flat_map F L) (S (2 * i)) = Some (XGlob (length Gl + length (concat (firstn i vss)) + nn + 3)))
      by (rewrite E9, Hpos; reflexivity) end.
  assert (Lvsi' : length vsi = lgen_len nn) by exact Lvsi.
  assert (Hc8 : nth_error rr (2 * i) = Some Sv).
  { rewrite <- (gevals_nth _ _ _ _ _ _ G2 E8x), gv_glob, EGf2, <- !PeanoNat.Nat.add_assoc, nth_error_app2 by lia.
    rewrite PeanoNat.Nat.add_comm, PeanoNat.Nat.add_sub. rewrite (nth_concat_var vss i vsi (nn + 2) Hvsi ltac:(rewrite Lvsi'; unfold lgen_len; lia)). exact H8. }
  assert (Hc9 : nth_error rr (S (2 * i)) = Some Hv).
  { rewrite <- (gevals_nth _ _ _ _ _ _ G2 E9x), gv_glob, EGf2, <- !PeanoNat.Nat.add_assoc, nth_error_app2 by lia.
    rewrite PeanoNat.Nat.add_comm, PeanoNat.Nat.add_sub. rewrite (nth_concat_var vss i vsi (nn + 3) Hvsi ltac:(rewrite Lvsi'; unfold lgen_len; lia)). exact H9. }
  rewrite !nth_error_app2 by lia. rewrite Lt0. replace (nc + 2 * i - nc) with (2 * i) by lia. replace (S (nc + 2 * i) - nc) with (S (2 * i)) by lia.
  split; [exact Hc8 |]. split; [exact Hc9 | exact Hsv].
Qed.


Lemma crepa_sorted : forall fuel p t s, crepa fuel p t s -> StronglySorted flt s.
Proof.
  intros fuel p t s H. unfold crepa in H. destruct (saggs p); [exact (bsorted _ _ _ _ H) |].
  destruct H as [nc [H _]]. exact (bsorted _ _ _ _ H).
Qed.

End Base.


(** ** gendk's codec *)

Lemma gendk_rels : forall fuel p g, gendk fuel p = Some g -> 0 < fuel /\ gk_rels g = rsort (map rname (decls p)).
Proof.
  intros fuel p g Hg. unfold gendk, gendk_with in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate].
  cbn [negb] in Hg. apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [_ Hf]. apply PeanoNat.Nat.ltb_lt in Hf.
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))))
    as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  destruct (pspecs_ok (pspecs p) && pk_okb (decls p) (pspecs p) (strata p) && forallb (fun ps => mem (ps_src ps) (states_of p)) (pspecs p))
    eqn:Hpk; [| discriminate]. cbn [negb] in Hg.
  match type of Hg with context [rstrict ?K] =>
    match K with _ ++ _ => destruct (rstrict K) eqn:HK; [| discriminate] end end.
  cbn [negb] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|] eqn:Hstys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [htys|] eqn:Hhtys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|]; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [kstrata ?f ?D ?PK ?s0 ?ss] => destruct (kstrata f D PK s0 ss) as [ms1|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [dnext ?C ?gv ?F ?rs ?D ?hs ?od ?s ?a] =>
    destruct (dnext C gv F rs D hs od s a) as [[s2 nexts]|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [hT|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [PD|]; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-. split; [exact Hf | reflexivity].
Qed.

(** ** On gendo's code: [genda] *)

Definition brep_o (fuel : nat) (p : prog) (t : ctabs) (s : db) : Prop := crepd fuel (gendo_prog p) t s.

Lemma gendo_bshape : forall fuel p g, gendo fuel p = Some g ->
  0 < fuel /\ gk_rels g = rsort (map rname (decls (gendo_prog p))) /\ rstrict (gk_rels g) = true /\
  (exists w, gk_states g = states_of (gendo_prog p) ++ wnames w) /\ rstrict (gk_states g) = true.
Proof.
  intros fuel p g Hg. destruct (gendo_shape _ _ _ Hg) as [H1 [H2 [H3 [H4 H5]]]].
  split; [exact H1 |]. split; [exact H2 |]. split; [exact H3 |]. split; [eexists; exact H4 | exact H5].
Qed.

Lemma gendo_bproj : forall fuel p g t s, gendo fuel p = Some g -> brep_o fuel p t s ->
  length t = length (gk_states g) /\ agg_nc (gendo_prog p) <= length t /\
  crepd fuel (gendo_prog p) (firstn (agg_nc (gendo_prog p)) t) s.
Proof.
  intros fuel p g t s Hg Hc. destruct (gendo_shape _ _ _ Hg) as [_ [_ [_ [HK _]]]].
  pose proof Hc as Hc'. unfold brep_o, crepd in Hc'. cbv zeta in Hc'. destruct Hc' as [Lt _].
  assert (L : length t = agg_nc (gendo_prog p)) by exact Lt.
  split; [rewrite HK, length_app, wnames_length, L; unfold agg_nc; lia |]. split; [lia |].
  rewrite <- L, firstn_all. exact Hc.
Qed.

Theorem genda_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  genda fuel p = Some g -> crepa brep_o fuel p t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepa brep_o fuel p t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof. exact (genda_by_tick_spec gendo brep_o gendo_bshape gendo_bproj gendo_tick_spec). Qed.

Theorem genda_load_spec : forall fuel p g s t,
  genda fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepa brep_o fuel p t s.
Proof. exact (genda_by_load_spec gendo brep_o gendo_bshape gendo_bproj gendo_load_spec). Qed.

Lemma crepa_o_sorted : forall fuel p t s, crepa brep_o fuel p t s -> StronglySorted flt s.
Proof. exact (crepa_sorted brep_o (fun fuel p t s H => crepd_sorted _ _ _ _ H)). Qed.

Print Assumptions genda_tick_spec.
Print Assumptions genda_load_spec.

(** ** On gendkb's code (gendko's kept page lists, else gendo's): [gendak] *)

Definition brep_kb (fuel : nat) (p : prog) (t : ctabs) (s : db) : Prop :=
  match gendko fuel p with Some _ => crepdk fuel (gendo_prog p) t s | None => crepd fuel (gendo_prog p) t s end.

Lemma gendko_bshape : forall fuel p g, gendko fuel p = Some g ->
  0 < fuel /\ gk_rels g = rsort (map rname (decls (gendo_prog p))) /\ rstrict (gk_rels g) = true /\
  (exists w, gk_states g = states_of (gendo_prog p) ++ wnames w) /\ rstrict (gk_states g) = true.
Proof.
  intros fuel p g Hg. unfold gendko, gendkx in Hg. destruct (ix_hyg (iord_prog p)); [| discriminate].
  destruct (gendk_rels _ _ _ Hg) as [Hf Hr].
  destruct (gendk_shape _ _ _ Hg) as [tys [stys [htys [_ [_ [_ [_ [_ [Hst [HK [HR _]]]]]]]]]]].
  unfold gendo_prog. rewrite Hr. split; [exact Hf |]. split; [reflexivity |]. split; [exact HR |].
  split; [eexists; exact Hst | rewrite Hst; exact HK].
Qed.

Lemma gendko_bproj : forall fuel p g t s, gendko fuel p = Some g -> crepdk fuel (gendo_prog p) t s ->
  length t = length (gk_states g) /\ agg_nc (gendo_prog p) <= length t /\
  crepd fuel (gendo_prog p) (firstn (agg_nc (gendo_prog p)) t) s.
Proof.
  intros fuel p g t s Hg Hc. unfold gendko, gendkx in Hg. destruct (ix_hyg (iord_prog p)); [| discriminate].
  destruct (gendk_shape _ _ _ Hg) as [tys [stys [htys [_ [_ [_ [_ [_ [Hst _]]]]]]]]].
  unfold crepdk in Hc. cbv zeta in Hc. destruct Hc as [Lt [Hcd _]].
  unfold gendo_prog, agg_nc in *. rewrite Hst, length_app, wnames_length.
  split; [lia |]. split; [lia | exact Hcd].
Qed.

Lemma gendkb_bshape : forall fuel p g, gendkb fuel p = Some g ->
  0 < fuel /\ gk_rels g = rsort (map rname (decls (gendo_prog p))) /\ rstrict (gk_rels g) = true /\
  (exists w, gk_states g = states_of (gendo_prog p) ++ wnames w) /\ rstrict (gk_states g) = true.
Proof.
  intros fuel p g Hg. unfold gendkb in Hg. destruct (gendko fuel p) as [g'|] eqn:E.
  - injection Hg as <-. exact (gendko_bshape _ _ _ E).
  - exact (gendo_bshape _ _ _ Hg).
Qed.

Lemma gendkb_bproj : forall fuel p g t s, gendkb fuel p = Some g -> brep_kb fuel p t s ->
  length t = length (gk_states g) /\ agg_nc (gendo_prog p) <= length t /\
  crepd fuel (gendo_prog p) (firstn (agg_nc (gendo_prog p)) t) s.
Proof.
  intros fuel p g t s Hg Hc. unfold gendkb in Hg. unfold brep_kb in Hc. destruct (gendko fuel p) as [g'|] eqn:E.
  - injection Hg as <-. exact (gendko_bproj _ _ _ _ _ E Hc).
  - exact (gendo_bproj _ _ _ _ _ Hg Hc).
Qed.

Lemma gendkb_btick : forall fuel p g t s inputs t' adds dels outs,
  gendkb fuel p = Some g -> brep_kb fuel p t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ brep_kb fuel p t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros fuel p g t s inputs t' adds dels outs Hg Hc Hr. unfold gendkb in Hg. unfold brep_kb in Hc |- *.
  destruct (gendko fuel p) as [g'|] eqn:E.
  - injection Hg as <-. exact (gendko_tick_spec _ _ _ _ _ _ _ _ _ _ E Hc Hr).
  - exact (gendo_tick_spec _ _ _ _ _ _ _ _ _ _ Hg Hc Hr).
Qed.

Lemma gendkb_bload : forall fuel p g s t,
  gendkb fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> brep_kb fuel p t s.
Proof.
  intros fuel p g s t Hg Ss Hsr Hl. unfold gendkb in Hg. unfold brep_kb.
  destruct (gendko fuel p) as [g'|] eqn:E.
  - injection Hg as <-. exact (gendko_load_spec _ _ _ _ _ E Ss Hsr Hl).
  - exact (gendo_load_spec _ _ _ _ _ Hg Ss Hsr Hl).
Qed.

Lemma brep_kb_sorted : forall fuel p t s, brep_kb fuel p t s -> StronglySorted flt s.
Proof.
  intros fuel p t s H. unfold brep_kb in H. destruct (gendko fuel p).
  - exact (crepdk_sorted _ _ _ _ H).
  - exact (crepd_sorted _ _ _ _ H).
Qed.

Theorem gendak_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  gendak fuel p = Some g -> crepa brep_kb fuel p t s ->
  genc_tick g t (ix_strip inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepa brep_kb fuel p t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof. exact (genda_by_tick_spec gendkb brep_kb gendkb_bshape gendkb_bproj gendkb_btick). Qed.

Theorem gendak_load_spec : forall fuel p g s t,
  gendak fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepa brep_kb fuel p t s.
Proof. exact (genda_by_load_spec gendkb brep_kb gendkb_bshape gendkb_bproj gendkb_bload). Qed.

Lemma crepak_sorted : forall fuel p t s, crepa brep_kb fuel p t s -> StronglySorted flt s.
Proof. exact (crepa_sorted brep_kb brep_kb_sorted). Qed.

Print Assumptions gendak_tick_spec.
Print Assumptions gendak_load_spec.
