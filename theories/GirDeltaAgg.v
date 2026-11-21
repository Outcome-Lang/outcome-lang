(** * Aggregate stores for gend: the generator [genda] (step 4 of the
    compiled incremental maintenance design, docs/archive/research/wasm_backend.md)

    [genda] is gend's code ([GirDeltaOrder.gendo]) for the program without
    its served aggregates' strata ([GirDeltaAggSem.strip]), with each served
    fold head's facts read from a carried table [H] instead of computed,
    and the stores [S], [H] kept up to date at the end of the step
    ([GirDeltaAggCode]):
    - the stores are carried tables after gend's (names [wnames]), so every
      global gend's code reads at or above them moves up ([vsh]);
    - the fold head's table, which gend's code takes from the tick's input
      rows of the head, is the carried [H]; whether those rows are empty
      ([GirSkip.nonempty_in]) is whether [H] is ([vsh]'s replacements);
    - the suffix patches each store from the state's delta.

    [genda_tick_spec]: running [genda]'s step is [gendo]'s step on the
    inputs with the fold heads' facts ([geval_vsh], [run_vsh]), which is
    the stripped program's tick ([gendo_tick_spec]), which is the
    program's ([tick_strip]). *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Plan Incr IncrProof AggMaint Gir GirFacts GirGen GirProof GirCarried
  GirSkip GirSkipW GirIndex GirFuse GirFuseView GirDeltaSub GirDelta GirDeltaOrder GirDeltaAggSem GirDeltaAggCode.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** Moving globals up, and reading a carried table for an input's emptiness *)

Definition nlookup (Q : list (nat * ge)) (i : nat) : option ge :=
  match find (fun qe => Nat.eqb (fst qe) i) Q with Some qe => Some (snd qe) | None => None end.

Definition is_ne (Q : list (nat * ge)) (l n c : ge) : option ge :=
  match l, n, c with
  | XGlob i, XConst (GB false), XConst (GB true) => nlookup Q i
  | _, _, _ => None
  end.

Fixpoint vsh (Q : list (nat * ge)) (c k : nat) (e : ge) {struct e} : ge :=
  match e with
  | XGlob j => XGlob (if Nat.ltb j c then j else j + k)
  | XVar _ | XConst _ | XNil | XBail => e
  | XLet a b => XLet (vsh Q c k a) (vsh Q c k b)
  | XWith es b => XWith (map (vsh Q c k) es) (vsh Q c k b)
  | XIf a b d => XIf (vsh Q c k a) (vsh Q c k b) (vsh Q c k d)
  | XTup es => XTup (map (vsh Q c k) es)
  | XProj n i a => XProj n i (vsh Q c k a)
  | XInl a => XInl (vsh Q c k a)
  | XInr a => XInr (vsh Q c k a)
  | XCase a l r => XCase (vsh Q c k a) (vsh Q c k l) (vsh Q c k r)
  | XCons a b => XCons (vsh Q c k a) (vsh Q c k b)
  | XFoldR l i b => XFoldR (vsh Q c k l) (vsh Q c k i) (vsh Q c k b)
  | XRange lo hi i b => XRange (vsh Q c k lo) (vsh Q c k hi) (vsh Q c k i) (vsh Q c k b)
  | XWhile n s d b => XWhile (vsh Q c k n) (vsh Q c k s) (vsh Q c k d) (vsh Q c k b)
  | XGLet a b => XGLet (vsh Q c k a) (vsh Q c k b)
  | XMatchL l n d =>
      match is_ne Q l n d with Some ne => ne | None => XMatchL (vsh Q c k l) (vsh Q c k n) (vsh Q c k d) end
  | XPrim p es => XPrim p (map (vsh Q c k) es)
  end.

(** No read of a replaced input but whether it is empty. *)
Fixpoint vok (Q : list (nat * ge)) (e : ge) {struct e} : bool :=
  match e with
  | XGlob j => match nlookup Q j with Some _ => false | None => true end
  | XVar _ | XConst _ | XNil | XBail => true
  | XLet a b | XCons a b | XGLet a b => vok Q a && vok Q b
  | XWith es b => forallb (vok Q) es && vok Q b
  | XTup es | XPrim _ es => forallb (vok Q) es
  | XProj _ _ a | XInl a | XInr a => vok Q a
  | XIf a b d | XCase a b d | XFoldR a b d => vok Q a && vok Q b && vok Q d
  | XRange a b d f | XWhile a b d f => vok Q a && vok Q b && vok Q d && vok Q f
  | XMatchL l n d => match is_ne Q l n d with Some _ => true | None => vok Q l && vok Q n && vok Q d end
  end.

(** The two runs' globals: inputs and carried tables [Bi] ([c] of them)
    then the definitions [Bd]; [Bi'] (the same but at the replaced
    inputs), [X] (more carried tables), then the same [Bd]. *)
Definition vrel (Q : list (nat * ge)) (c : nat) (Bi Bi' X : list gv) : Prop :=
  length Bi = c /\ length Bi' = c /\
  (forall j, nlookup Q j = None -> nth_error Bi' j = nth_error Bi j) /\
  (forall j ne, nlookup Q j = Some ne ->
     forall Bd rho, geval (Bi' ++ X ++ Bd) rho ne = geval (Bi ++ Bd) rho (XMatchL (XGlob j) (XConst (GB false)) (XConst (GB true)))).

Lemma is_ne_spec : forall Q l n c ne, is_ne Q l n c = Some ne ->
  exists j, l = XGlob j /\ n = XConst (GB false) /\ c = XConst (GB true) /\ nlookup Q j = Some ne.
Proof.
  intros Q l n c ne H. unfold is_ne in H.
  repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end.
  eexists. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity | exact H].
Qed.

Lemma nth_vsh_glob : forall Q c Bi Bi' X Bd j, vrel Q c Bi Bi' X -> nlookup Q j = None ->
  nth_error (Bi' ++ X ++ Bd) (if Nat.ltb j c then j else j + length X) = nth_error (Bi ++ Bd) j.
Proof.
  intros Q c Bi Bi' X Bd j [L [L' [E _]]] Hj. destruct (Nat.ltb j c) eqn:Ejc.
  - apply PeanoNat.Nat.ltb_lt in Ejc. rewrite !nth_error_app1 by lia. apply E, Hj.
  - apply PeanoNat.Nat.ltb_ge in Ejc. rewrite !nth_error_app2 by lia.
    f_equal. lia.
Qed.

Lemma gevals_vsh : forall es Q c Bi Bi' X Bd rho,
  Forall (fun e => forall Q c Bi Bi' X Bd rho, vrel Q c Bi Bi' X -> vok Q e = true ->
                   geval (Bi' ++ X ++ Bd) rho (vsh Q c (length X) e) = geval (Bi ++ Bd) rho e) es ->
  vrel Q c Bi Bi' X -> forallb (vok Q) es = true ->
  gevals (Bi' ++ X ++ Bd) rho (map (vsh Q c (length X)) es) = gevals (Bi ++ Bd) rho es.
Proof.
  induction es as [|e es IH]; intros Q c Bi Bi' X Bd rho F V K; [reflexivity |].
  inversion F; subst. cbn [forallb] in K. andb_split. cbn [map gevals].
  erewrite H1 by eassumption. erewrite IH by eassumption. reflexivity.
Qed.

Theorem geval_vsh : forall e Q c Bi Bi' X Bd rho, vrel Q c Bi Bi' X -> vok Q e = true ->
  geval (Bi' ++ X ++ Bd) rho (vsh Q c (length X) e) = geval (Bi ++ Bd) rho e.
Proof.
  induction e as [ i | i | c0 | a b IHa IHb | es b IHes IHb | c0 a b IHc IHa IHb | es IHes | n i a IHa | a IHa | a IHa
                 | a l r IHa IHl IHr | | h t IHh IHt | l i b IHl IHi IHb | lo hi i b IHlo IHhi IHi IHb
                 | n s c0 b IHn IHs IHc IHb | a b IHa IHb | l n c0 IHl IHn IHc | p es IHes | ] using fge_ind;
    intros Q c Bi Bi' X Bd rho V K; cbn [vok] in K; andb_split.
  - reflexivity.
  - cbn [vsh]. rewrite !gv_glob. destruct (nlookup Q i) eqn:Ei; [discriminate |]. exact (nth_vsh_glob Q c Bi Bi' X Bd i V Ei).
  - reflexivity.
  - cbn [vsh geval]. rewrite (IHa Q c Bi Bi' X Bd rho V H). destruct (geval (Bi ++ Bd) rho a); [| reflexivity]. apply IHb; assumption.
  - cbn [vsh]. rewrite !geval_with. erewrite gevals_vsh by eassumption. destruct (gevals (Bi ++ Bd) rho es); [| reflexivity].
    apply IHb; assumption.
  - cbn [vsh geval]. erewrite IHc, IHa, IHb by eassumption. reflexivity.
  - cbn [vsh]. rewrite !geval_tup. erewrite gevals_vsh by eassumption. reflexivity.
  - cbn [vsh geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [vsh geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [vsh geval]. erewrite IHa by eassumption. reflexivity.
  - cbn [vsh geval]. erewrite IHa by eassumption. destruct (geval (Bi ++ Bd) rho a) as [[]|]; try reflexivity; apply IHl || apply IHr; assumption.
  - reflexivity.
  - cbn [vsh geval]. erewrite IHh, IHt by eassumption. reflexivity.
  - cbn [vsh]. rewrite !geval_foldr. erewrite IHl, IHi by eassumption.
    destruct (geval (Bi ++ Bd) rho l) as [[]|]; try reflexivity. destruct (geval (Bi ++ Bd) rho i) as [vi|]; [| reflexivity].
    induction l0 as [|x xs IHx]; [reflexivity |]. cbn [foldr_go]. rewrite IHx.
    destruct (foldr_go (Bi ++ Bd) rho b vi xs); [apply IHb; assumption | reflexivity].
  - cbn [vsh]. rewrite !geval_range. erewrite IHlo, IHhi, IHi by eassumption.
    destruct (geval (Bi ++ Bd) rho lo) as [[]|]; try reflexivity. destruct (geval (Bi ++ Bd) rho hi) as [[]|]; try reflexivity.
    destruct (geval (Bi ++ Bd) rho i) as [vi|]; [| reflexivity].
    induction (Z.to_nat (n0 - n)) as [|k IHk]; [reflexivity |]. cbn [range_go]. rewrite IHk.
    destruct (range_go (Bi ++ Bd) rho b n0 vi k); [apply IHb; assumption | reflexivity].
  - cbn [vsh]. rewrite !geval_while'. erewrite IHn, IHs by eassumption.
    destruct (geval (Bi ++ Bd) rho n) as [[]|]; try reflexivity. destruct (geval (Bi ++ Bd) rho s) as [s0|]; [| reflexivity].
    generalize s0. induction (Z.to_nat n0) as [|k IHk]; intros st; [reflexivity |]. cbn [while_go].
    erewrite IHc, IHb by eassumption.
    destruct (geval (Bi ++ Bd) (st :: rho) c0) as [[| [] | | | | | | | | |]|]; try reflexivity.
    destruct (geval (Bi ++ Bd) (st :: rho) b); [apply IHk | reflexivity].
  - cbn [vsh geval]. erewrite IHa by eassumption. destruct (geval (Bi ++ Bd) rho a) as [v|]; [| reflexivity].
    rewrite <- !app_assoc. apply IHb; assumption.
  - cbn [vsh]. destruct (is_ne Q l n c0) as [ne|] eqn:En.
    + destruct (is_ne_spec Q l n c0 ne En) as [j [-> [-> [-> Ej]]]].
      destruct V as [_ [_ [_ V]]]. apply V, Ej.
    + andb_split. rewrite !gv_matchl. erewrite IHl by eassumption.
      destruct (geval (Bi ++ Bd) rho l) as [[| | | | | | | [|h t] | | |]|]; try reflexivity; [apply IHn | apply IHc]; assumption.
  - cbn [vsh]. rewrite !geval_prim. erewrite gevals_vsh by eassumption. reflexivity.
  - reflexivity.
Qed.

(** The run, with each replaced input's emptiness read off a carried table,
    and each definition [Rp] names replaced by its expression. *)
Definition vmapr (Q Rp : list (nat * ge)) (c k : nat) (ds : list ge) : list ge :=
  map (fun id => match nlookup Rp (fst id) with Some e => e | None => vsh Q c k (snd id) end) (combine (seq 0 (length ds)) ds).


Theorem run_vsh : forall ds Q Rp c Bi Bi' X Bd G', vrel Q c Bi Bi' X ->
  (forall i d, nth_error ds i = Some d ->
     match nlookup Rp i with
     | Some e => forall Bd' rho, length Bd' = i -> geval (Bi' ++ X ++ Bd ++ Bd') rho e = geval (Bi ++ Bd ++ Bd') rho d
     | None => vok Q d = true
     end) ->
  run_defs (Bi' ++ X ++ Bd) (vmapr Q Rp c (length X) ds) = Some G' ->
  exists Bd', G' = Bi' ++ X ++ Bd ++ Bd' /\ run_defs (Bi ++ Bd) ds = Some (Bi ++ Bd ++ Bd').
Proof.
  intros ds Q Rp c Bi Bi' X Bd G' V H Hr. unfold vmapr in Hr.
  assert (Gen : forall j l Bd1 G1, (forall i d, nth_error l i = Some d ->
              match nlookup Rp (j + i) with
              | Some e => forall Bd' rho, length Bd' = j + i -> geval (Bi' ++ X ++ Bd ++ Bd') rho e = geval (Bi ++ Bd ++ Bd') rho d
              | None => vok Q d = true
              end) -> length Bd1 = j ->
            run_defs (Bi' ++ X ++ Bd ++ Bd1) (map (fun id => match nlookup Rp (fst id) with Some e => e | None => vsh Q c (length X) (snd id) end)
                                                 (combine (seq j (length l)) l)) = Some G1 ->
            exists Bd', G1 = Bi' ++ X ++ Bd ++ Bd1 ++ Bd' /\ run_defs (Bi ++ Bd ++ Bd1) l = Some (Bi ++ Bd ++ Bd1 ++ Bd')).
  { intros j l. revert j. induction l as [|d l IH]; intros j Bd1 G1 Hl L1 Hg.
    - cbn in Hg. injection Hg as <-. exists []. rewrite !app_nil_r. split; reflexivity.
    - cbn [length seq combine map run_defs fst snd] in Hg.
      assert (Hd : geval (Bi' ++ X ++ Bd ++ Bd1) [] (match nlookup Rp j with Some e => e | None => vsh Q c (length X) d end) =
                   geval (Bi ++ Bd ++ Bd1) [] d).
      { pose proof (Hl 0 d eq_refl) as H0. rewrite PeanoNat.Nat.add_0_r in H0. destruct (nlookup Rp j) as [e|].
        - apply H0. exact L1.
        - exact (geval_vsh d Q c Bi Bi' X (Bd ++ Bd1) [] V H0). }
      rewrite Hd in Hg. destruct (geval (Bi ++ Bd ++ Bd1) [] d) as [v|] eqn:Ev; [| discriminate].
      rewrite <- !app_assoc in Hg.
      destruct (IH (S j) (Bd1 ++ [v]) G1) as [Bd' [E1 E2]].
      + intros i d' Hi. replace (S j + i) with (j + S i) by lia. exact (Hl (S i) d' Hi).
      + rewrite length_app, L1. cbn. lia.
      + exact Hg.
      + exists (v :: Bd'). split; [rewrite E1, <- !app_assoc; reflexivity |].
        cbn [run_defs]. rewrite Ev. rewrite <- !app_assoc. rewrite <- !app_assoc in E2. exact E2. }
  rewrite <- (app_nil_r Bd) in Hr. destruct (Gen 0 ds [] G' (fun i d Hi => H i d Hi) eq_refl Hr) as [Bd' [E1 E2]].
  exists Bd'. rewrite app_nil_l in E1. rewrite app_nil_r, app_nil_l in E2. split; [exact E1 | exact E2].
Qed.
