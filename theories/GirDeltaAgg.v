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
  GirSkip GirSkipW GirIndex GirFuse GirFuseView GirDeltaSub GirDelta GirDeltaOrder GirDeltaPage GirDeltaAggSem GirDeltaAggCode.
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

(** ** The served aggregates *)

(** The fold stratum: the first later stratum that reads [A]. *)
Fixpoint fold_of (A : rel) (ss : list (list rule)) : option (list rule) :=
  match ss with
  | [] => None
  | rs :: ss' => if reads A rs then Some rs else fold_of A ss'
  end.

Fixpoint sagg_cands (ss : list (list rule)) : list sagg :=
  match ss with
  | [] => []
  | rs :: ss' =>
      match rs with
      | [r] => match ragg r, fold_of (head r) ss' with
               | Some _, Some hs => mk_sagg r hs :: sagg_cands ss'
               | _, _ => sagg_cands ss'
               end
      | _ => sagg_cands ss'
      end
  end.

Definition is_state (D : list reldecl) (r : rel) : bool :=
  match grole_of D r with Some State => true | _ => false end.

Definition flat_cols (D : list reldecl) (r : rel) : bool :=
  match cols D r with Some ts => forallb flat_ty ts | None => false end.

Definition first_var (sh : ashape) : option string := match sh_pats sh with PVar x :: _ => Some x | _ => None end.

(** The key columns and the collected value's type, from [A]'s columns. *)
Definition a_types (D : list reldecl) (a : sagg) : option (list ty * ty) :=
  match cols D (sa_A a) with
  | Some ts => match split_last ts with Some (kts, TList vt) => Some (kts, vt) | _ => None end
  | None => None
  end.

(** What the store needs of one aggregate. *)
Definition store_ok (D : list reldecl) (a : sagg) : bool :=
  let sh := sa_sh a in
  sa_ok a && sum_kind (sa_fk a) &&
  is_state D (sh_rel sh) && flat_cols D (sh_rel sh) &&
  forallb (fun nn => is_state D (fst nn) && flat_cols D (fst nn) && negb (String.eqb (fst nn) (sh_rel sh)) &&
                     match first_var sh with Some x => match link x (snd nn) with Some _ => true | None => false end | None => false end)
          (negs (sh_rest sh)) &&
  forallb (is_state D) (sa_src a) &&
  match a_types D a with
  | Some (kts, vt) => Nat.eqb (length kts) (sa_nk a) && forallb flat_ty kts &&
                      match cols D (sa_h a) with Some hts => if list_eq_dec ty_eq_dec hts (kts ++ [TInt]) then true else false | None => false end
  | None => false
  end &&
  match sa_zero a with Some c => match enc c with Some _ => true | None => false end | None => true end.

Definition saggs (p : prog) : list sagg :=
  let l := filter (store_ok (decls p)) (sagg_cands (strata p)) in
  if saggs_ok p l then l else [].

(** ** The code *)


Definition ne_any (qs : list nat) : ge := fold_right (fun q acc => gor (nonempty_in q) acc) gfalse qs.

(** Where one negated relation's tables are. *)
Record nglob := mk_nglob {
  ng_N : rel; ng_ts : list ty; ng_len : nat; ng_c : nat;
  ng_add : nat; ng_del : nat;                   (* its added and removed rows (raw) *)
  ng_old : nat; ng_oldo : option (nat * nat);    (* its table at the tick's start: base, overlays *)
  ng_new : nat; ng_newo : option (nat * nat)     (* its next table *)
}.

(** Where one aggregate's inputs and stores are. *)
Record aglob := mk_aglob {
  ag_qin : list nat;          (* input rows that must be empty *)
  ag_dP : nat; ag_aP : nat;   (* [P]'s removed and added rows (raw) *)
  ag_Pold : nat;              (* [P]'s table at the tick's start (plain) *)
  ag_S : nat; ag_H : nat;     (* the carried stores *)
  ag_negs : list nglob
}.

Definition ovl_old (x : nglob) : list ovl :=
  match ng_oldo x with Some (pp, mm) => [mk_ovl (ng_old x) pp mm (ng_ts x)] | None => [] end.
Definition ovl_new (x : nglob) : list ovl :=
  match ng_newo x with Some (pp, mm) => [mk_ovl (ng_new x) pp mm (ng_ts x)] | None => [] end.
(** Each row of the list [l] decoded and encoded again at columns [ts]:
    the rows gend's code would make of the same facts' input rows. *)
Definition reenc (ts : list ty) (l : ge) : ge :=
  XFoldR l XNil (XCons (XPrim (PRowEnc ts) [XPrim (PRowDec ts) [XVar 0]]) (XVar 1)).

(** The changed facts' values at each negated atom's place of [P]'s
    first variable, as one-column rows ([K]). *)
Definition kbody (x : nglob) : ge := XCons (XTup [XProj (length (ng_ts x)) (ng_c x) (XVar 0)]) (XVar 1).

Definition kdef (negs : list nglob) (kty : ty) : ge :=
  XPrim PArr [XPrim (PSortRows [kty]) [fold_right (fun x acc =>
      XFoldR (enc_rows (ng_add x) (ng_ts x)) (XFoldR (enc_rows (ng_del x) (ng_ts x)) acc (kbody x)) (kbody x)) XNil negs]].

(** The relation name [K]'s rows stand for in the rule finding [X]. *)
Definition krel : rel := tld 1.

Definition xdef (a : sagg) (tsP : list ty) (ag : aglob) (gK : nat) : ge :=
  let P := sh_rel (sa_sh a) in
  match ag_negs ag, tsP with
  | [], _ | _, [] => empty_tab tsP
  | _, kty :: _ =>
      match cg_head (mk_cctx [(P, ag_Pold ag); (krel, gK)] [(P, tsP); (krel, [kty])]) [xrule P krel 1 0 (length tsP)] P XNil with
      | Some c => c
      | None => XBail
      end
  end.

(** The suffix of one aggregate, its first definition global [b]: [K],
    the facts the negated atoms may reach ([X]), [P]'s removed and added
    rows, the candidates before and after, their pairs, then [S], [H]
    (rebuilt when some pair changed) and [H]'s length. *)
Definition sgen (a : sagg) (tsP kts hts : list ty) (vt : ty) (zrow : option gv) (ag : aglob) (b : nat) : option (list ge) :=
  let P := sh_rel (sa_sh a) in
  let negs := ag_negs ag in
  let tys := (P, tsP) :: map (fun x => (ng_N x, ng_ts x)) negs in
  let gX := S b in
  let gdP := S gX in let gaP := S gdP in let gCo := S gaP in let gCn := S gCo in
  let gPo := S gCn in let gPn := S gPo in let gS := S gPn in
  let Co := mk_cctx ((P, gCo) :: map (fun x => (ng_N x, ng_old x)) negs) tys in
  let Cn := mk_cctx ((P, gCn) :: map (fun x => (ng_N x, ng_new x)) negs) tys in
  let nk := sa_nk a in let fk := sa_fk a in let sts := kts ++ [TInt; TInt] in
  do po <- pairs_code Co (sa_rA a) (sh_val (sa_sh a)) kts vt;
  do pn <- pairs_code Cn (sa_rA a) (sh_val (sa_sh a)) kts vt;
  let RB := XPrim PArr [XFoldR (XGlob gPn) (XFoldR (XGlob gPo) (XPrim PToList [XGlob (ag_S ag)]) (supd nk sts fk (-1))) (supd nk sts fk 1)] in
  let HB := XPrim PArr [reenc hts (XPrim PToList [hbuild nk fk zrow (XPrim PToList [XGlob gS])])] in
  Some [kdef negs (hd TUnit tsP);
        xdef a tsP ag b;
        enc_rows (ag_dP ag) tsP;
        enc_rows (ag_aP ag) tsP;
        XPrim PArr [XPrim (PMergeRows tsP) [XGlob gdP; XPrim PToList [XGlob gX]]];
        XPrim PArr [XPrim (PMergeRows tsP) [XGlob gaP; XPrim (PMinusRows tsP) [XPrim PToList [XGlob gX]; XGlob gdP]]];
        dsub (flat_map ovl_old negs) po;
        dsub (flat_map ovl_new negs) pn;
        XMatchL (XGlob gPo) (XMatchL (XGlob gPn) (XGlob (ag_S ag)) RB) RB;
        XMatchL (XGlob gPo) (XMatchL (XGlob gPn) (XGlob (ag_H ag)) HB) HB;
        XPrim PLen [XGlob (S gS)]].

Definition sgen_len : nat := 11.

(** ** The load: each store from the state's facts *)

(** One [A] row [k ++ [vals]] to its [S] row [k ++ [n; z]]. *)
Definition zc_elem (fk : fkind) (x : ge) : ge :=
  match fk with
  | FSum _ p => if p then XProj 2 0 x else x
  | _ => XConst (GI 0)
  end.

Definition srow_of (nk : nat) (fk : fkind) (row : ge) : ge :=
  XTup (map (fun i => XProj (S nk) i row) (seq 0 nk) ++
        [XFoldR (XProj (S nk) nk row) (XConst (GI 0)) (XPrim (PBin OAdd) [XVar 1; XConst (GI 1)]);
         XFoldR (XProj (S nk) nk row) (XConst (GI 0)) (XPrim (PBin OAdd) [XVar 1; zc_elem fk (XVar 0)])]).

(** The load's definitions for one aggregate, from the state rows at the
    load's inputs [qP] and [qNs] (first global [b]): [P]'s and each negated
    relation's table, [A]'s table, [S], [H], [H]'s length. *)
Definition lgen (a : sagg) (tsP kts hts : list ty) (vt : ty) (zrow : option gv) (qP : nat) (qNs : list (rel * list ty * nat)) (b : nat) : option (list ge) :=
  let P := sh_rel (sa_sh a) in
  let nn := length qNs in
  let gA := S b + nn in
  let tys := (P, tsP) :: map (fun x => (fst (fst x), snd (fst x))) qNs in
  let tysA := (sa_A a, kts ++ [TList vt]) :: tys in
  let C := mk_cctx ((P, b) :: map (fun jx => (fst (fst (snd jx)), S b + fst jx)) (combine (seq 0 nn) qNs)) tysA in
  let nk := sa_nk a in let fk := sa_fk a in
  do cA <- cg_head C [sa_rA a] (sa_A a) XNil;
  Some ([XPrim PArr [enc_rows qP tsP]]
        ++ map (fun x => XPrim PArr [enc_rows (snd x) (snd (fst x))]) qNs
        ++ [cA;
            XPrim PArr [XPrim (PSortRows (kts ++ [TInt; TInt])) [XFoldR (XPrim PToList [XGlob gA]) XNil (XCons (srow_of nk fk (XVar 0)) (XVar 1))]];
            XPrim PArr [reenc hts (XPrim PToList [hbuild nk fk zrow (XPrim PToList [XGlob (S gA)])])];
            XPrim PLen [XGlob (S (S gA))]]).

Definition lgen_len (nn : nat) : nat := 5 + nn.

(** ** The generator *)

Definition glob_of (e : ge) : option nat := match e with XGlob g => Some g | _ => None end.

(** gend's definition of a relation's table from its input rows, for a relation that is not a state. *)
Definition is_enc (q : nat) (ts : list ty) (d : ge) : bool :=
  match d with
  | XPrim PArr [XFoldR (XGlob q') XNil (XCons (XPrim (PRowEnc ts') [XVar O]) (XVar (S O)))] =>
      Nat.eqb q q' && (if list_eq_dec ty_eq_dec ts ts' then true else false)
  | _ => false
  end.

(** The suffix's tables of the negated relations: at one global, one
    relation's table (and overlays); one relation's tables at one place. *)
Definition oeqb (a b : option (nat * nat)) : bool :=
  match a, b with
  | Some (x, y), Some (x', y') => Nat.eqb x x' && Nat.eqb y y'
  | None, None => true
  | _, _ => false
  end.

Definition apart_b (ngs : list nglob) : bool :=
  forallb (fun x => forallb (fun y =>
    (negb (Nat.eqb (ng_old x) (ng_old y)) || (String.eqb (ng_N x) (ng_N y) && oeqb (ng_oldo x) (ng_oldo y))) &&
    (negb (Nat.eqb (ng_new x) (ng_new y)) || (String.eqb (ng_N x) (ng_N y) && oeqb (ng_newo x) (ng_newo y))) &&
    (negb (String.eqb (ng_N x) (ng_N y)) ||
       (Nat.eqb (ng_old x) (ng_old y) && Nat.eqb (ng_new x) (ng_new y) &&
        if list_eq_dec ty_eq_dec (ng_ts x) (ng_ts y) then true else false))) ngs) ngs.

(** [H]'s emptiness, for a fold head's input rows'. *)
Definition ne_tab (g : nat) : ge := XIf (XPrim (PBin OEq) [XPrim PLen [XGlob g]; XConst (GI 0)]) gfalse gtrue.


(** [genda_by bgen]: the code of the base generator [bgen] ([gendo], or
    [gendkb]: gendko's kept page lists when it covers the program, else
    gendo's) for the program without its served aggregates, then the
    stores. [bgen]'s carried tables start with gend's (the states, the
    cached heads, the flags row, the delta states' overlays), and its step
    returns the outputs, then per carried table its added rows, its removed
    rows and its next table, as gend's does. *)
Definition genda_with
    (overlays : bool)
    (step_store : sagg -> list ty -> list ty -> list ty -> ty -> option gv -> aglob -> nat -> option (list ge))
    (load_store : sagg -> list ty -> list ty -> list ty -> ty -> option gv -> nat -> list (rel * list ty * nat) -> nat -> option (list ge))
    (l : list sagg) (bgen : nat -> prog -> option gcodec) (fuel : nat) (p : prog) : option gcodec :=
  match l with
  | [] => bgen fuel p
  | _ =>
  let p' := strip l p in
  do g' <- bgen fuel p';
  let q := gendo_prog p' in
  let D := decls q in
  let R := gk_rels g' in let n := length R in
  let K := gk_states g' in let nc := length K in
  let no := length (gk_outs g') in
  let st := states_of q in let k := length st in let m := length (wheads q) in let DS := delta_states q in
  let width := if overlays then 6 else 2 in
  let ns := width * length l in
  let ri := lk0 (combine R (seq 0 n)) in
  let sj := lk0 (combine st (seq 0 k)) in
  let ovi := fun r => k + m + 1 + 2 * dindex DS r in
  let ds := gp_defs (gk_step g') in
  let nd := length ds in
  match gp_main (gk_step g'), gp_defs (gk_dump g'), gp_main (gk_dump g'), gk_load g' with
  | XTup items, [], XTup ditems, mk_gprog lds (XTup litems) =>
    if negb (Nat.eqb (length items) (no + 3 * nc) && Nat.eqb (length ditems) nc && Nat.eqb (length litems) nc &&
             rstrict (K ++ map (fun j => tld (nc + S j)) (seq 0 ns)) &&
             forallb (GirFuseView.gok (fun j => Nat.ltb j (nc + length lds))) litems) then None else
    let mv := fun j => if Nat.ltb j (n + nc) then j else j + S ns in
    let gitem := fun j => option_map mv (glob_of (nth j items XBail)) in
    let lia := combine (seq 0 (length l)) l in
    (* where each aggregate's inputs and stores are *)
    do ags <- all_some (map (fun ia =>
         let i := fst ia in let a := snd ia in
         let P := sh_rel (sa_sh a) in let jP := sj P in
         do dP <- gitem (no + nc + jP);
         do aP <- gitem (no + jP);
         do x0 <- (match negs (sh_rest (sa_sh a)) with [] => Some EmptyString | _ => first_var (sa_sh a) end);
         do ngs <- all_some (map (fun nps =>
              let N := fst nps in let jN := sj N in
              do c <- link x0 (snd nps);
              do ts <- cols D N;
              do ad <- gitem (no + jN);
              do dl <- gitem (no + nc + jN);
              do nw <- gitem (no + 2 * nc + jN);
              do nwo <- (if mem N DS then
                           match gitem (no + 2 * nc + ovi N), gitem (no + 2 * nc + S (ovi N)) with
                           | Some pp, Some mm => Some (Some (pp, mm)) | _, _ => None end
                         else Some None);
              Some (mk_nglob N ts (length (snd nps)) c ad dl (n + jN) (if mem N DS then Some (n + ovi N, S (n + ovi N)) else None) nw nwo))
            (negs (sh_rest (sa_sh a))));
         if (match ngs with [] => false | _ => mem P DS end) then None else
         Some (mk_aglob (map ri ([sa_A a; sa_h a] ++ sa_src a)) dP aP (n + jP) (n + nc + width * i) (S (n + nc + width * i)) ngs)) lia);
    (* each fold head's input rows: its carried [H] *)
    let nonempty := fun ag =>
      if overlays then XPrim (PBin OLt) [XPrim PLen [XGlob (ag_S ag + 5)];
        XPrim (PBin OAdd) [XPrim PLen [XGlob (ag_H ag)]; XPrim PLen [XGlob (ag_S ag + 4)]]]
      else ne_tab (ag_H ag) in
    let Q := map (fun iag => (ri (sa_h (snd (fst iag))), nonempty (snd iag))) (combine lia ags) in
    let Rp := map (fun iag => (ri (sa_h (snd (fst iag))), XGlob (ag_H (snd iag)))) (combine lia ags) in
    let hts_of := fun j => match cols D (nth j R EmptyString) with Some ts => ts | None => [] end in
    if negb (forallb (fun id => match nlookup Rp (fst id) with Some _ => is_enc (fst id) (hts_of (fst id)) (snd id) | None => vok Q (snd id) end)
                     (combine (seq 0 nd) ds) &&
             forallb (vok Q) items && forallb (GirFuseView.gok (fun j => Nat.ltb j (n + nc + nd))) items &&
             forallb (fun x => forallb (fun r => mem r R && negb (ixname r)) ([sa_A x; sa_h x] ++ sa_src x) && mem (sh_rel (sa_sh x)) st &&
                               negb (mem (sa_A x) st) && negb (mem (sa_h x) st) && negb (String.eqb (sh_rel (sa_sh x)) krel) &&
                               forallb (fun nps => mem (fst nps) st) (negs (sh_rest (sa_sh x)))) l &&
             forallb (fun ag => apart_b (ag_negs ag)) ags)
    then None else
    (* each aggregate's suffix *)
    let emit := fun iag offset =>
         let a := snd (fst iag) in let ag := snd iag in
         do tsP <- (match cols D (sh_rel (sa_sh a)) with Some (t0 :: ts) => Some (t0 :: ts) | _ => None end);
         do kv <- a_types D a;
         let zrow := match sa_zero a with Some c => enc c | None => None end in
         do hts <- cols D (sa_h a);
         step_store a tsP (fst kv) hts (snd kv) zrow ag (n + nc + S ns + nd + offset) in
    let bases := map (fun iag => fold_left (fun acc ag => acc + sgen_len) (firstn (fst (fst iag)) ags) (n + nc + S ns + nd)) (combine lia ags) in
    (* An overlay suffix exposes its carried tables in its last [width]
       definitions. Derive their positions from the emitted code. *)
    do suffix <- (if overlays then
        fold_left (fun acc iag => do pair <- acc; let sb := fst pair in
          do code <- emit iag (length sb);
          if Nat.leb width (length code) then
            let start := n + nc + S ns + nd + length sb + (length code - width) in
            Some (sb ++ code, snd pair ++ map XGlob (seq start width))
          else None) (combine lia ags) (Some ([], []))
      else do sb <- fold_left (fun acc iag => do sb <- acc; do code <- emit iag (length sb);
                  Some (sb ++ code)) (combine lia ags) (Some []);
           Some (sb, flat_map (fun bx => [XGlob (fst bx + 8); XGlob (fst bx + 9)]) (combine bases ags)));
    let sfx := fst suffix in let snext := snd suffix in
    (* The base generator's encoded head global is an alias of H. Rewrite
       its consumers to read (H minus removals) union additions. *)
    let heads := map (fun iag => let j := ri (sa_h (snd (fst iag))) in let ag := snd iag in
      mk_ovl (n + nc + S ns + j) (ag_S ag + 4) (ag_S ag + 5) (hts_of j)) (combine lia ags) in
    let read_heads := fun es => if overlays then map (dsub heads) es else es in
    let vs := fun es => read_heads (map (vsh Q (n + nc) (S ns)) es) in
    let step := mk_gprog ([XIf (ne_any (flat_map ag_qin ags)) XBail (XConst GU)] ++ read_heads (vmapr Q Rp (n + nc) (S ns) ds) ++ sfx)
                  (XTup (vs (firstn no items) ++ vs (firstn nc (skipn no items)) ++ nils ns
                         ++ vs (firstn nc (skipn (no + nc) items)) ++ nils ns
                         ++ vs (skipn (no + 2 * nc) items) ++ snext)) in
    (* the load: gend's, then each store from the state's rows *)
    let nl := length lds in
    do lsfx <- fold_left (fun acc ia =>
         do sb <- acc;
         let a := snd ia in
         let P := sh_rel (sa_sh a) in
         do tsP <- cols D P;
         do kv <- a_types D a;
         let zrow := match sa_zero a with Some c => enc c | None => None end in
         do qNs <- all_some (map (fun nps => option_map (fun ts => (fst nps, ts, sj (fst nps))) (cols D (fst nps))) (negs (sh_rest (sa_sh a))));
         do hts <- cols D (sa_h a);
         do code <- load_store a tsP (fst kv) hts (snd kv) zrow (sj P) qNs (nc + ns + nl + length sb);
         Some (sb ++ code)) lia (Some []);
    let lbases := map (fun ia => fold_left (fun acc a => acc + (if overlays then 4 + lgen_len (length (negs (sh_rest (sa_sh a)))) else lgen_len (length (negs (sh_rest (sa_sh a)))))) (firstn (fst ia) l) (nc + ns + nl)) lia in
    let lnext := flat_map (fun bx => let b := fst bx in let a := snd bx in
                             let i := b + length (negs (sh_rest (sa_sh a))) in
                             if overlays then [XGlob (i + 2); XGlob (i + 3); XGlob (i + 5); XGlob (i + 6); XGlob (i + 7); XGlob (i + 8)]
                             else [XGlob (i + 2); XGlob (i + 3)])
                          (combine lbases l) in
    let load := mk_gprog (map (vsh [] nc ns) lds ++ lsfx) (XTup (map (vsh [] nc ns) litems ++ lnext)) in
    let dump := mk_gprog [] (XTup (ditems ++ nils ns)) in
    Some (mk_gcodec step load dump R (gk_outs g') (K ++ map (fun j => tld (nc + S j)) (seq 0 ns)))
  | _, _, _, _ => None
  end
  end.

Definition genda_by (bgen : nat -> prog -> option gcodec) (fuel : nat) (p : prog) :=
  genda_with false sgen lgen (saggs p) bgen fuel p.

(** On gendo's code. *)
Definition genda (fuel : nat) (p : prog) : option gcodec := genda_by gendo fuel p.

(** The base with kept page lists: gendko's code when it covers the
    program, else gendo's (as the server's [KK], falling back to [KD]). *)
Definition gendkb (fuel : nat) (p : prog) : option gcodec :=
  match gendko fuel p with Some g => Some g | None => gendo fuel p end.

(** On gendkb's code: aggregate stores and kept page lists. *)
Definition gendak (fuel : nat) (p : prog) : option gcodec := genda_by gendkb fuel p.

(** The program whose carried tables [genda_by]'s code keeps, and the
    columns of its carried tables (the base's, then each store's two), for
    the host. *)
Definition genda_prog (p : prog) : prog := match saggs p with [] => gendo_prog p | l => gendo_prog (strip l p) end.

Definition genda_sts_by (bsts : prog -> option (list (list ty))) (p : prog) : option (list (list ty)) :=
  match saggs p with
  | [] => bsts p
  | l =>
      match bsts (strip l p),
            all_some (map (fun a => match a_types (decls p) a, cols (decls p) (sa_h a) with
                                    | Some (kts, _), Some hts => Some [kts ++ [TInt; TInt]; hts]
                                    | _, _ => None
                                    end) l) with
      | Some b, Some st => Some (b ++ concat st)
      | _, _ => None
      end
  end.

Definition genda_sts (p : prog) : option (list (list ty)) := genda_sts_by gendo_sts p.

Definition gendkb_sts (fuel : nat) (p : prog) : option (list (list ty)) :=
  match gendko fuel p with Some _ => gendko_sts p | None => gendo_sts p end.

Definition gendak_sts (fuel : nat) (p : prog) : option (list (list ty)) := genda_sts_by (gendkb_sts fuel) p.
