(** * Closing the two carried LOAD obligations for proved_lib

    [GirWasmCarriedLoadReady] states [load_copy_provenance] and
    [load_buffer_separation] as premises of the generic load assembly.
    For an arbitrary library they are not consequences of lib_ok/lib_okF
    (a list-to-array instance may copy string payloads elsewhere). For the
    concrete library proved_lib they hold: this file executes the actual
    generated load function (input globals, the generated enc_rows/PArr
    definitions, the result record, the header stores) and tracks, for
    every table, the array descriptor stored in its header, its host byte
    origins, and its chronological fresh interval. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim
  GirWasmFoot GirWasmSimAll GirWasmFootAll GirWasmCarried GirWasmCarriedHdr
  GirWasmCarriedImg GirWasmCarriedLoad
  GirWasmCarriedLib GirWasmCarriedIns GirWasmCarriedInsFoot
  GirWasmCarriedLoadOwn GirWasmCarriedLoadTrace GirWasmCarriedLoadCopy
  GirWasmCarriedLoadReady GirWasmCarriedStep GirWasmFrag GirWasmMem GirWasmCons
  GirWasmLoop GirWasmLoopSim GirWasmTick GirWasmTickOut
  WasmRowOrigin WasmArrList WasmLib WasmLibFoot GirWasmWrites GirProof GirWasmCarriedLoadObl.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** ** Run-style composition *)

Lemma cl_wp_run : forall M run code s st (P : state -> list val -> Prop) s' st',
  wp M run code s st P -> seq (step M run) code s st = ONormal s' st' -> P s' st'.
Proof. intros M run code s st P s' st' W R. unfold wp in W. rewrite R in W. exact W. Qed.

Lemma cl_run_app : forall M run a b s st s2 st2,
  seq (step M run) (a ++ b) s st = ONormal s2 st2 ->
  exists s1 st1, seq (step M run) a s st = ONormal s1 st1 /\ seq (step M run) b s1 st1 = ONormal s2 st2.
Proof.
  intros M run a b s st s2 st2 R. rewrite seq_app in R.
  destruct (seq (step M run) a s st) as [s1 st1| | | |]; try discriminate.
  exists s1, st1. auto.
Qed.

(** ** One generated definition: its static shape *)

Lemma load_enc_array_compile : forall db Gs Rs i tys its loc c rt code c',
  nth_error Gs i = Some (YV (YRaw its), loc) ->
  cexp proved_lib db Gs Rs (XPrim PArr [GirGen.enc_rows i tys]) c = Some (rt, code, c') ->
  tys = its /\ rt = YA (tab_ty tys) /\ ext c c'.
Proof.
  intros db Gs Rs i tys its loc c rt code c' Gi Comp.
  rewrite cexp_prim in Comp by discriminate. cbn [cexps] in Comp.
  destruct (cexp proved_lib db Gs Rs (GirGen.enc_rows i tys) c)
    as [[[tl cl] cc]|] eqn:Enc; cbn [GirGen.obind] in Comp; [| discriminate].
  destruct (load_rows_compile_inv proved_lib db Gs Rs i tys its loc c tl cl cc Gi Enc)
    as (-> & -> & -> & ->).
  unfold cprim, cprim0, lib_call in Comp.
  cbn [reads_tables existsb gty_eqb andb proved_lib pl_inst proved_inst] in Comp.
  destruct (arr_list_ready (tab_ty its)) eqn:Ready; [| discriminate].
  cbn [GirGen.obind] in Comp. injection Comp as <- <- <-.
  split; [reflexivity |]. split; [reflexivity |].
  eapply ext_trans; [| apply ext_inst].
  unfold ext. cbn [c_locals c_data c_insts].
  split; [eexists; rewrite <- !app_assoc; reflexivity |].
  split; exists []; rewrite app_nil_r; reflexivity.
Qed.

Lemma load_defs_static : forall db jts Gs c Gs' code c',
  cdefs proved_lib db Gs (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) jts) c =
    Some (Gs', code, c') ->
  (forall jt, In jt jts -> exists its loc, nth_error Gs (fst jt) = Some (YV (YRaw its), loc)) ->
  ext c c'.
Proof.
  intros db jts. induction jts as [|jt rest IH]; intros Gs c Gs' code c' Comp Hin.
  - cbn in Comp. injection Comp as <- <- <-. apply ext_refl.
  - cbn [map cdefs] in Comp.
    destruct (cexp proved_lib db Gs [] (XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) c)
      as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Comp. cbn [fst snd] in Comp.
    destruct (cdefs proved_lib db (Gs ++ [(t, List.length (c_locals c1))])
      (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) rest)
      (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Comp as <- <- <-.
    destruct (Hin jt (or_introl eq_refl)) as (its & loc & Gj).
    destruct (load_enc_array_compile db Gs [] (fst jt) (snd jt) its loc c t cd c1 Gj E1)
      as (_ & _ & X1).
    eapply ext_trans; [exact X1 |]. eapply ext_trans; [apply ext_fresh |].
    eapply IH; [exact E2 |].
    intros jt' In'. destruct (Hin jt' (or_intror In')) as (its' & loc' & Gj').
    exists its', loc'. rewrite nth_error_app1; [exact Gj' |].
    apply nth_error_Some. congruence.
Qed.

(** ** The host source of one input relation *)

Definition load_host (a b : N) (m0 : N -> byte) (hp0 : N) (s : state) (loc : nat)
    (tys : list ty) (facts : list (list value)) : Prop :=
  exists p, lv s loc (V32 p) /\ lv s (S loc) (V32 (Z.of_nat (List.length facts))) /\
    (0 <= p < 2 ^ 32)%Z /\
    Z.to_N p + msize (tab_ty tys) * N.of_nat (List.length facts) <= hp0 /\
    (Z.of_nat (List.length facts) < 2 ^ 32)%Z /\
    elems (rY a b m0 hp0 (YRaw tys)) (msize (YRaw tys)) (Z.to_N p)
      (map GirWasmTick.raw_row_of facts).

Lemma load_host_frame : forall a b m0 hp0 s s' loc tys facts,
  load_host a b m0 hp0 s loc tys facts ->
  nth_error (s_locals s') loc = nth_error (s_locals s) loc ->
  nth_error (s_locals s') (S loc) = nth_error (s_locals s) (S loc) ->
  load_host a b m0 hp0 s' loc tys facts.
Proof.
  intros a b m0 hp0 s s' loc tys facts (p & P & C & Rest) E0 E1.
  exists p. unfold lv in *. rewrite E0, E1. auto.
Qed.

(** ** The certificate of one completed table *)

Definition load_slot a b (m0 : N -> byte) hp0 (m : N -> byte) (hp lo : N) (tys : list ty)
    (facts : list (list value)) (ptr cnt : Z) (rows : list gv) : Prop :=
  lo <= Z.to_N ptr /\ Z.to_N ptr + msize (tab_ty tys) * Z.to_N cnt <= hp /\
  rflat m hp (YA (tab_ty tys)) [V32 ptr; V32 cnt] (GA rows) /\
  elems (RowOrigin.good (origin := rY a b m0 hp0 (tab_ty tys)) (tab_ty tys) m0 hp0 m)
    (msize (tab_ty tys)) (Z.to_N ptr) rows /\
  Forall2 (fun vs v => exists gs, row_enc tys vs = Some gs /\ v = GT gs) facts rows.

Lemma load_slot_frame : forall a b m0 hp0 m hp lo tys facts ptr cnt rows m' hp' lo',
  load_slot a b m0 hp0 m hp lo tys facts ptr cnt rows -> hp <= hp' -> same_below hp m m' ->
  lo' <= lo -> load_slot a b m0 hp0 m' hp' lo' tys facts ptr cnt rows.
Proof.
  intros a b m0 hp0 m hp lo tys facts ptr cnt rows m' hp' lo' (Lo & Hi & V & C & R) Le Same Lo'.
  destruct (load_array_copy_frame (tab_ty tys) _ m0 hp0 m hp m' hp' ptr cnt rows V C Le Same)
    as [V' C'].
  split; [lia |]. split; [lia |]. auto.
Qed.

Print Assumptions load_enc_array_compile.
Print Assumptions load_defs_static.

(** ** The generated definitions, executed

    Each definition [XPrim PArr [enc_rows j tys]] runs the compiled
    enc_rows fragment and the concrete f_arr_list call; its descriptor is
    bound to two fresh locals. The certificate of every completed table is
    framed across the later definitions, and the arrays are ordered by
    allocation: each lies below the next one's start. *)
Lemma load_defs_run : forall a b m0 hp0 (sts : list (list ty)) (FACTS : list (list (list value)))
    db jts Gs c Gs' code c' M F cE s st sf stf hp,
  cdefs proved_lib db Gs (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) jts) c =
    Some (Gs', code, c') ->
  ext c' cE -> mod_ok proved_lib M cE ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  hp0 <= hp -> same_below hp0 m0 (mem_bytes (s_mem s)) ->
  (forall jt, In jt jts -> exists its loc facts,
     nth_error Gs (fst jt) = Some (YV (YRaw its), loc) /\ (S loc < List.length (c_locals c))%nat /\
     nth_error sts (fst jt) = Some its /\ nth_error FACTS (fst jt) = Some facts /\
     load_host a b m0 hp0 s loc its facts) ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  stf = st /\ exists hpf D (ptr cnt : nat -> Z) (kl : nat -> nat) (rws : nat -> list gv),
    Gs' = Gs ++ D /\ List.length D = List.length jts /\
    grown (List.length (c_locals c)) hp s hpf sf /\ map typeof (s_locals sf) = c_locals cE /\
    (forall d jt, nth_error jts d = Some jt -> exists facts,
       nth_error sts (fst jt) = Some (snd jt) /\ nth_error FACTS (fst jt) = Some facts /\
       nth_error D d = Some (YA (tab_ty (snd jt)), kl d) /\
       (kl d + 2 <= List.length (c_locals c'))%nat /\
       lslice (s_locals sf) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
       load_slot a b m0 hp0 (mem_bytes (s_mem sf)) hpf hp (snd jt) facts (ptr d) (cnt d) (rws d)) /\
    (forall d1 d2 jt1, (d1 < d2)%nat -> (d2 < List.length jts)%nat -> nth_error jts d1 = Some jt1 ->
       Z.to_N (ptr d1) + msize (tab_ty (snd jt1)) * Z.to_N (cnt d1) <= Z.to_N (ptr d2)).
Proof.
  intros a b m0 hp0 sts FACTS db jts.
  induction jts as [|[j tys] rest IH];
    intros Gs c Gs' code c' M F cE s st sf stf hp Comp Ext Mod Types Arena Grow0 Same0 Hin Run.
  - cbn in Comp. injection Comp as <- <- <-. cbn in Run. injection Run as <- <-.
    split; [reflexivity |].
    exists hp, [], (fun _ => 0%Z), (fun _ => 0%Z), (fun _ => 0%nat), (fun _ => []).
    split; [rewrite app_nil_r; reflexivity |]. split; [reflexivity |].
    split; [apply grown_refl; exact Arena |]. split; [exact Types |].
    split; [intros [|d] jt E; discriminate |].
    intros d1 d2 jt1 _ L2. cbn in L2. lia.
  - cbn [map cdefs] in Comp.
    destruct (cexp proved_lib db Gs [] (XPrim PArr [GirGen.enc_rows (fst (j, tys)) (snd (j, tys))]) c)
      as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Comp. cbn [fst snd] in Comp, E1.
    destruct (cdefs proved_lib db (Gs ++ [(t, List.length (c_locals c1))])
      (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) rest)
      (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Comp as <- <- <-.
    destruct (Hin (j, tys) (or_introl eq_refl)) as (its & loc & facts & Gj & Loc & Stj & Fj & Host).
    cbn [fst] in Gj, Stj, Fj.
    destruct (load_enc_array_compile db Gs [] j tys its loc c t cd c1 Gj E1) as (<- & -> & X1).
    set (k := List.length (c_locals c1)) in *.
    set (c2 := mk_cst (c_locals c1 ++ flat (YA (tab_ty tys))) (c_data c1) (c_insts c1)) in *.
    assert (X12 : ext c1 c2) by apply ext_fresh.
    assert (X23 : ext c2 c3).
    { eapply load_defs_static; [exact E2 |].
      intros jt' In'. destruct (Hin jt' (or_intror In')) as (its' & loc' & facts' & Gj' & _).
      exists its', loc'. rewrite nth_error_app1; [exact Gj' |]. apply nth_error_Some. congruence. }
    assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X23 | exact Ext]).
    assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
    assert (L01 : (List.length (c_locals c) <= k)%nat) by exact (ext_length _ _ X1).
    assert (L2 : List.length (c_locals c2) = (k + 2)%nat).
    { unfold c2. cbn [c_locals flat]. rewrite length_app. reflexivity. }
    (* the host source rows *)
    destruct Host as (p & P & Cnt & Prng & Bound & Count & Raw).
    destruct (load_raw_array_sources tys a b m0 hp0 (Z.to_N p) facts Raw)
      as (rows & Lrows & Sources & Enc).
    rewrite <- Lrows in Cnt, Bound, Count.
    (* the definition's code *)
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & Run1 & Run23).
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run23) as (s2 & st2 & Run2 & Run3).
    destruct (load_enc_array_normal db Gs [] j tys tys loc c (YA (tab_ty tys)) cd c1
      M F cE s st hp a b m0 hp0 p rows s1 st1 Gj E1 He1 Mod Types Arena Grow0 Same0
      Prng Bound Count Sources P Cnt Run1)
      as (_ & _ & call_top & hp1 & ptr & cnt & Top1 & Fresh1 & End1 & T1 & G1 & -> & V1 & C1).
    pose proof G1 as (Fr1 & Tl1 & A1 & Mo1).
    (* the descriptor into its fresh locals *)
    destruct (fresh_at (s_locals s1) c1 (flat (YA (tab_ty tys))) cE T1 He2) as [Lk Tk].
    set (P2 := fun (s' : state) (st' : list val) => st' = st /\ exists ls',
      s' = with_locals s1 ls' /\ map typeof ls' = map typeof (s_locals s1) /\
      (forall i, (i < k \/ k + 2 <= i)%nat -> nth_error ls' i = nth_error (s_locals s1) i) /\
      lslice ls' k 2 = [V32 ptr; V32 cnt]).
    assert (W2 : wp M (exec F M) (set_vars k (nflat (YA (tab_ty tys)))) s1
      (rev [V32 ptr; V32 cnt] ++ st) P2).
    { apply wp_bind; [reflexivity | exact Lk | unfold nflat; exact Tk |].
      intros ls' T' O' S'. split; [reflexivity |]. exists ls'. auto. }
    cbn [rev app] in W2.
    destruct (cl_wp_run _ _ _ _ _ _ _ _ W2 Run2) as (-> & ls2 & -> & T2 & O2 & S2).
    set (s2 := with_locals s1 ls2) in *.
    assert (Types2 : map typeof (s_locals s2) = c_locals cE) by (cbn [s2 s_locals with_locals]; rewrite T2; exact T1).
    assert (Arena2 : arena (s_globals s2) (s_mem s2) hp1) by exact A1.
    assert (Grow2 : hp0 <= hp1) by (destruct Mo1; lia).
    assert (Same2 : same_below hp0 m0 (mem_bytes (s_mem s2))).
    { intros x Hx. cbn [s2 s_mem with_locals]. rewrite (proj1 Mo1) by lia. apply Same0, Hx. }
    assert (Hin2 : forall jt, In jt rest -> exists its loc facts,
      nth_error (Gs ++ [(YA (tab_ty tys), k)]) (fst jt) = Some (YV (YRaw its), loc) /\
      (S loc < List.length (c_locals c2))%nat /\
      nth_error sts (fst jt) = Some its /\ nth_error FACTS (fst jt) = Some facts /\
      load_host a b m0 hp0 s2 loc its facts).
    { intros jt' In'. destruct (Hin jt' (or_intror In'))
        as (its' & loc' & facts' & Gj' & Loc' & Stj' & Fj' & Host').
      exists its', loc', facts'. split.
      { rewrite nth_error_app1; [exact Gj' |]. apply nth_error_Some. congruence. }
      split; [rewrite L2; lia |]. split; [exact Stj' |]. split; [exact Fj' |].
      eapply load_host_frame; [exact Host' | |].
      - cbn [s2 s_locals with_locals]. rewrite O2 by lia. apply Fr1. lia.
      - cbn [s2 s_locals with_locals]. rewrite O2 by lia. apply Fr1. lia. }
    destruct (IH (Gs ++ [(YA (tab_ty tys), k)]) c2 Gs2 codes c3 M F cE s2 st sf stf hp1
      E2 Ext Mod Types2 Arena2 Grow2 Same2 Hin2 Run3)
      as (-> & hpf & D' & ptr' & cnt' & kl' & rws' & -> & LD' & G3 & T3 & Slots & Order).
    pose proof G3 as (Fr3 & Tl3 & A3 & Mo3).
    split; [reflexivity |].
    exists hpf, ((YA (tab_ty tys), k) :: D'),
      (fun d => match d with O => ptr | S d' => ptr' d' end),
      (fun d => match d with O => cnt | S d' => cnt' d' end),
      (fun d => match d with O => k | S d' => kl' d' end),
      (fun d => match d with O => rows | S d' => rws' d' end).
    split; [rewrite <- app_assoc; reflexivity |].
    split; [cbn [List.length]; rewrite LD'; reflexivity |].
    split.
    { eapply grown_trans; [exact L01 | exact G1 |].
      eapply grown_trans; [| apply grown_locals; [exact A1 |] | exact G3].
      - rewrite L2. lia.
      - intros i Hi. cbn [s_locals]. apply O2. lia. }
    split; [exact T3 |].
    assert (Slot0 : load_slot a b m0 hp0 (mem_bytes (s_mem s1)) hp1 hp tys facts ptr cnt rows).
    { split; [lia |]. split; [exact End1 |]. split; [exact V1 |]. split; [exact C1 | exact Enc]. }
    split.
    + intros [|d] jt Ejt.
      * cbn in Ejt. injection Ejt as <-. cbn [fst snd]. exists facts.
        split; [exact Stj |]. split; [exact Fj |]. split; [reflexivity |].
        split; [rewrite <- L2; exact (ext_length _ _ X23) |].
        split.
        { rewrite <- S2. apply lslice_ext. intros i Hi. apply Fr3. rewrite L2. lia. }
        eapply load_slot_frame; [exact Slot0 | destruct Mo3; lia | | apply N.le_refl].
        intros x Hx. rewrite (proj1 Mo3) by exact Hx. reflexivity.
      * cbn in Ejt. destruct (Slots d jt Ejt) as (facts' & Stj' & Fj' & Dj' & Kl' & S' & Slot').
        exists facts'. split; [exact Stj' |]. split; [exact Fj' |]. split; [exact Dj' |].
        split; [exact Kl' |]. split; [exact S' |].
        eapply load_slot_frame; [exact Slot' | apply N.le_refl | intros x _; reflexivity | lia].
    + intros [|d1] [|d2] jt1 Lt Ld Ejt; try lia.
      * cbn in Ejt. injection Ejt as <-. cbn [fst snd].
        cbn [List.length] in Ld.
        destruct (nth_error rest d2) as [jt2|] eqn:Ejt2; [| apply nth_error_None in Ejt2; lia].
        destruct (Slots d2 jt2 Ejt2) as (_ & _ & _ & _ & _ & _ & Lo2 & _).
        lia.
      * cbn [List.length] in Ld. cbn in Ejt.
        exact (Order d1 d2 jt1 ltac:(lia) ltac:(lia) Ejt).
Qed.

Print Assumptions load_defs_run.

(** ** The result record, byte by byte

    [mk_record_ok] gives the record's VALUES; the header installation needs
    the stored WORDS to be exactly the descriptors held in the locals. *)

Lemma cl_Forall_combine_snd : forall {A B} (P : B -> Prop) (l1 : list A) (l2 : list B),
  List.length l2 = List.length l1 -> Forall (fun e => P (snd e)) (combine l1 l2) -> Forall P l2.
Proof.
  intros A B P l1. induction l1 as [|x l1 IH]; intros [|y l2] L H; cbn in *; try discriminate;
    [constructor |]. inversion H; subst. constructor; [exact H2 | apply IH; [lia | exact H3]].
Qed.

Lemma cl_Forall2_Forall_impl : forall {A B} (P : A -> Prop) (R R' : A -> B -> Prop) l1 l2,
  Forall P l1 -> Forall2 R l1 l2 -> (forall x y, P x -> R x y -> R' x y) -> Forall2 R' l1 l2.
Proof.
  intros A B P R R' l1 l2 HP HR H. induction HR as [|x y l1 l2 Hxy Hr IH]; constructor;
    inversion HP; subst; auto.
Qed.

Lemma cl_Forall2_nth : forall {A B} (R : A -> B -> Prop) l1 l2 i x y,
  Forall2 R l1 l2 -> nth_error l1 i = Some x -> nth_error l2 i = Some y -> R x y.
Proof.
  intros A B R l1 l2 i x y H. revert i. induction H as [|a b l1 l2 Hab Hr IH]; intros i Ex Ey;
    [destruct i; discriminate |].
  destruct i as [|i]; cbn in Ex, Ey; [injection Ex as <-; injection Ey as <-; exact Hab | exact (IH i Ex Ey)].
Qed.

(** [set_all]: each value group into its fresh locals, by identity. *)
Lemma set_all_ids : forall M run ts c ks c1 cE s wss st (P : state -> list val -> Prop),
  fresh_many ts c = (ks, c1) -> ext c1 cE -> map typeof (s_locals s) = c_locals cE ->
  Forall2 (fun t ws => map typeof ws = flat t) ts wss ->
  (forall ls', map typeof ls' = map typeof (s_locals s) ->
     (forall i, (i < List.length (c_locals c) \/ List.length (c_locals c1) <= i)%nat ->
        nth_error ls' i = nth_error (s_locals s) i) ->
     Forall2 (fun k ws => lslice ls' k (List.length ws) = ws) ks wss -> P (with_locals s ls') st) ->
  wp M run (set_all ts ks) s (rev (concat wss) ++ st) P.
Proof.
  intros M run ts. induction ts as [|t ts IH]; intros c ks c1 cE s wss st P Hf He Ht Hw HP.
  - cbn in Hf. injection Hf as <- <-. inversion Hw; subst. cbn [concat rev app set_all].
    destruct s as [ls g mm]. apply wp_nil. exact (HP ls eq_refl (fun _ _ => eq_refl) (Forall2_nil _)).
  - cbn in Hf. destruct (fresh_many ts (mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c)))
      as [ks' c2] eqn:E.
    injection Hf as <- <-.
    inversion Hw as [|t0 ws ts0 wss' Tw Hw' Et Ews]; subst.
    destruct (fresh_many_ext _ _ _ _ E) as [X2 [Lk' Fb]].
    pose proof (ext_length _ _ X2) as Lx. cbn [c_locals] in Lx. rewrite length_app in Lx.
    assert (Above : Forall (fun k => (List.length (c_locals c) + nflat t <= k)%nat) ks').
    { apply (cl_Forall_combine_snd _ ts ks' Lk').
      eapply Forall_impl; [| exact Fb]. intros e [H1 _]. cbn [c_locals] in H1.
      rewrite length_app in H1. unfold nflat. lia. }
    cbn [concat]. rewrite rev_app_distr, <- app_assoc.
    cbn [set_all]. apply wp_app.
    eapply (IH _ _ _ cE s wss' (rev ws ++ st)); [exact E | exact He | exact Ht | exact Hw' |].
    intros ls' T' O' S'.
    destruct (fresh_at ls' c (flat t) cE ltac:(rewrite T'; exact Ht) (ext_trans _ _ _ X2 He))
      as [Lk Tk].
    assert (Lws : List.length ws = nflat t) by (unfold nflat; rewrite <- Tw, length_map; reflexivity).
    apply (wp_bind M run (nflat t) (List.length (c_locals c)) ws (with_locals s ls') st);
      [exact Lws | exact Lk | cbn [s_locals with_locals]; unfold nflat; rewrite Tk, Tw; reflexivity |].
    intros ls'' T'' O'' S''. cbn [s_locals with_locals] in T'', O''.
    change (with_locals (with_locals s ls') ls'') with (with_locals s ls'').
    apply HP.
    + rewrite T''. exact T'.
    + intros i Hi. rewrite O'' by (unfold nflat; lia). apply O'. cbn [c_locals]. rewrite length_app. lia.
    + constructor; [rewrite Lws; exact S'' |].
      eapply cl_Forall2_Forall_impl; [exact Above | exact S' |].
      intros k ws' Hk Hs. etransitivity; [| exact Hs]. apply lslice_ext. intros i _. apply O''.
      unfold nflat in *. lia.
Qed.

(** The stored words of record fields, field by field. *)
Fixpoint wfields (m : N -> byte) (ts : list gty) (wss : list (list val)) (b off : N) : Prop :=
  match ts, wss with
  | t :: ts', ws :: wss' =>
      read_bytes m (b + up (galign t) off) (N.to_nat (msize t)) = fbytes m t ws /\
      wfields m ts' wss' b (up (galign t) off + msize t)
  | _, _ => True
  end.

Lemma fbytes_YA : forall m m' te ws, fbytes m (YA te) ws = fbytes m' (YA te) ws.
Proof. reflexivity. Qed.

Lemma store_fields_words : forall M run kp ts ks wss vs off s st p hp lim (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) -> List.length ks = List.length ts ->
  Forall (fun t => exists te, t = YA te) ts ->
  Forall2 (fun k ws => lslice (s_locals s) k (List.length ws) = ws) ks wss ->
  Forall2 (fun t ws => map typeof ws = flat t) ts wss ->
  menv (mem_bytes (s_mem s)) hp (s_locals s) (combine ts ks) vs ->
  hp <= p + off -> p + fend ts off <= lim -> lim <= mem_size (s_mem s) -> lim < 2 ^ 32 ->
  (forall m', mem_pages m' = mem_pages (s_mem s) ->
     (forall x, x < p + off -> mem_bytes m' x = mem_bytes (s_mem s) x) ->
     wfields (mem_bytes m') ts wss p off -> Q (with_mem s m') st) ->
  wp M run (store_fields kp off ts ks) s st Q.
Proof.
  intros M run kp ts. induction ts as [|t ts IH];
    intros ks wss vs off s st p hp lim Q Hkp Lks Hya Hids Htys Hm Hh Hl Hms H32 HQ.
  - destruct vs; [| inversion Hm]. cbn [store_fields]. destruct s as [ls g m]. apply wp_nil.
    exact (HQ m eq_refl (fun _ _ => eq_refl) I).
  - destruct ks as [|k ks]; [discriminate |]. injection Lks as Lks.
    destruct vs as [|v vs]; [inversion Hm |]. cbn [combine] in Hm. apply Forall2_cons_inv in Hm as [He Hr].
    inversion Hids as [|k0 ws ks0 wss' Id Hids' Ek Ews]; subst.
    inversion Htys as [|t0 ws0 ts0 wss0 Ty Htys' Et Ews0]; subst.
    inversion Hya as [|t1 ts1 Ya Hya' Et1]; subst.
    destruct Ya as [te ->].
    unfold gloc in He. cbn [fst snd] in He.
    assert (Lws : List.length ws = nflat (YA te)) by (unfold nflat; rewrite <- Ty, length_map; reflexivity).
    rewrite Lws in Id.
    cbn [store_fields]. apply wp_app.
    set (off' := up (galign (YA te)) off).
    pose proof (up_ge (galign (YA te)) off (galign_pos (YA te))) as Hup.
    change (fend (YA te :: ts) off) with (fend ts (off' + msize (YA te))) in Hl.
    pose proof (fend_ge ts (off' + msize (YA te))) as Hfe.
    eapply store_at_cont with (p := p) (lim := lim) (hp := hp) (v := v);
      [exact Hkp | reflexivity | exact He | lia | exact Hms | exact H32 |].
    intros m1 Hp1 Ho1 Hrd1.
    apply (IH ks wss' vs (off' + msize (YA te))%N (with_mem s m1) st p hp lim).
    + exact Hkp.
    + exact Lks.
    + exact Hya'.
    + exact Hids'.
    + exact Htys'.
    + eapply menv_mem; [exact Hr |]. split; [| lia]. intros x Hx. apply Ho1. lia.
    + lia.
    + exact Hl.
    + unfold mem_size in *. cbn [s_mem with_mem]. rewrite Hp1. exact Hms.
    + exact H32.
    + intros m' Hp' Ho' Hf'. cbn [s_mem with_mem] in Hp', Ho'.
      change (with_mem (with_mem s m1) m') with (with_mem s m').
      apply HQ.
      * rewrite Hp', Hp1. reflexivity.
      * intros x Hx. rewrite Ho' by lia. apply Ho1. lia.
      * cbn [wfields]. split; [| exact Hf'].
        rewrite <- Id. rewrite (fbytes_YA _ (mem_bytes (s_mem s))), <- Hrd1.
        apply read_bytes_ext. intros i Hi. apply Ho'. lia.
Qed.

Lemma wfields_nth : forall m ts wss b off d t ws o, wfields m ts wss b off ->
  nth_error ts d = Some t -> nth_error wss d = Some ws -> nth_error (offsets off ts) d = Some o ->
  read_bytes m (b + o) (N.to_nat (msize t)) = fbytes m t ws.
Proof.
  intros m ts. induction ts as [|t0 ts IH]; intros wss b off d t ws o H Et Ew Eo;
    [destruct d; discriminate |].
  destruct wss as [|ws0 wss]; [destruct d; discriminate |]. cbn [wfields] in H. destruct H as [H0 Hr].
  destruct d as [|d]; cbn in Et, Ew, Eo.
  - injection Et as <-. injection Ew as <-. injection Eo as <-. exact H0.
  - exact (IH wss b _ d t ws o Hr Et Ew Eo).
Qed.

(** A stored descriptor pair reads back as its two words. *)
Lemma words_ld : forall m a z1 z2, (0 <= z1 < 2 ^ 32)%Z -> (0 <= z2 < 2 ^ 32)%Z ->
  read_bytes m a (N.to_nat 8) = WasmSub.le_bytes 4 (wrap I32 z1) ++ WasmSub.le_bytes 4 (wrap I32 z2) ->
  ld m a 4 = z1 /\ ld m (a + 4) 4 = z2.
Proof.
  intros m a z1 z2 H1 H2 E2. change (N.to_nat 8) with (4 + 4)%nat in E2. rewrite read_bytes_split in E2.
  apply app_len_inj in E2 as [E3 E4]; [| rewrite read_bytes_length, le_bytes_length; reflexivity].
  replace (a + N.of_nat 4) with (a + 4) in E4 by lia.
  rewrite (ld_bytes _ _ _ _ E3), (ld_bytes _ _ _ _ E4), !le_Z_le_bytes, !(GirWasmAlloc.wrap_small I32)
    by (rewrite GirWasmAlloc.modulus32; lia).
  split; apply Z.mod_small; cbn; lia.
Qed.

(** [mk_record] of array descriptors: the record at the old top holds,
    at each field's offset, exactly that field's two words. *)
Lemma mk_record_words : forall ts c mk c', mk_record ts c = (mk, c') ->
  forall M F s st hp cE wss vs, ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    Forall (fun t => exists te, t = YA te) ts ->
    Forall2 (fun t ws => map typeof ws = flat t) ts wss ->
    List.length vs = List.length ts ->
    (forall d t ws v, nth_error ts d = Some t -> nth_error wss d = Some ws -> nth_error vs d = Some v ->
       rflat (mem_bytes (s_mem s)) hp t ws v) ->
    wp M (exec F M) mk s (rev (concat wss) ++ st) (fun s' st' =>
      map typeof (s_locals s') = c_locals cE /\
      grown (List.length (c_locals c)) hp s (hp + msize (YT ts)) s' /\
      st' = V32 (Z.of_N hp) :: st /\
      wfields (mem_bytes (s_mem s')) ts wss hp 0).
Proof.
  intros ts c mk c' H. unfold mk_record in H. destruct (fresh_many ts c) as [ks c1] eqn:Ef.
  unfold fresh_vt in H. injection H as <- <-.
  intros M F s st hp cE wss vs He Hf Ht A Hya Htys Lvs Hv.
  destruct (fresh_many_ext _ _ _ _ Ef) as [X1 [Lks Fb]].
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  pose proof (ext_length _ _ X1) as L01.
  assert (Lwss : List.length wss = List.length ts) by (symmetry; exact (Forall2_length Htys)).
  apply wp_app. apply (set_all_ids M (exec F M) ts c ks c1 cE s wss st);
    [exact Ef | exact (ext_trans _ _ _ X2 He) | exact Ht | exact Htys |].
  intros ls1 T1 O1 Id1.
  destruct (fresh_vt_at ls1 c1 I32 cE ltac:(rewrite T1; exact Ht) He) as [w [Ew Tw]].
  assert (Hk1 : (List.length (c_locals c1) < List.length ls1)%nat) by (apply nth_error_Some; congruence).
  assert (Me1 : menv (mem_bytes (s_mem s)) hp ls1 (combine ts ks) vs).
  { apply Forall2_nth_intro; [rewrite length_combine, Lks, Lvs; lia |].
    intros d e v Ee Ev.
    destruct (nth_error ts d) as [t|] eqn:Et;
      [| apply nth_error_None in Et; apply nth_error_Some_length' in Ee; rewrite length_combine in Ee; lia].
    destruct (nth_error ks d) as [k|] eqn:Ek;
      [| apply nth_error_None in Ek; apply nth_error_Some_length' in Ee; rewrite length_combine in Ee; lia].
    rewrite (nth_error_combine' ts ks d t k Et Ek) in Ee. injection Ee as <-.
    destruct (nth_error wss d) as [ws|] eqn:Ews;
      [| apply nth_error_None in Ews; apply nth_error_Some_length' in Et; lia].
    unfold gloc. cbn [fst snd].
    assert (Lw : List.length ws = nflat t).
    { pose proof (cl_Forall2_nth _ _ _ _ _ _ Htys Et Ews) as Tw'. cbv beta in Tw'.
      unfold nflat. rewrite <- Tw', length_map. reflexivity. }
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Id1 Ek Ews) as Idk. cbv beta in Idk.
    rewrite Lw in Idk. rewrite Idk.
    exact (Hv d t ws v Et Ews Ev). }
  apply wp_app. eapply alloc_into_wp; [exact Hf | exact A | exact Ew | exact Tw |].
  intros s2 Hl2 A2 T2 Sb2.
  pose proof A as [g0 [_ [_ [H8 [H32 _]]]]]. pose proof A2 as [g2 [_ [Hm2 [_ [H322 _]]]]].
  assert (Hfe : fend ts 0 <= msize (YT ts)) by (change (msize (YT ts)) with (up 8 (fend ts 0)); apply up_ge; lia).
  apply wp_app. eapply store_fields_words with (p := hp) (hp := hp) (lim := (hp + msize (YT ts))%N) (wss := wss).
  - rewrite Hl2. apply nth_error_lset1_same; exact Hk1.
  - exact Lks.
  - exact Hya.
  - rewrite Hl2. apply Forall2_nth_intro; [rewrite Lks, Lwss; reflexivity |].
    intros d k ws Ek Ews.
    destruct (nth_error ts d) as [t|] eqn:Et;
      [| apply nth_error_None in Et; apply nth_error_Some_length' in Ek; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Id1 Ek Ews) as Idk. cbv beta in Idk.
    assert (Bk : (k + nflat t <= List.length (c_locals c1))%nat).
    { rewrite Forall_forall in Fb.
      exact (proj2 (Fb (t, k) (nth_error_In _ d (nth_error_combine' ts ks d t k Et Ek)))). }
    assert (Lw : List.length ws = nflat t).
    { pose proof (cl_Forall2_nth _ _ _ _ _ _ Htys Et Ews) as Tw'. cbv beta in Tw'.
      unfold nflat. rewrite <- Tw', length_map. reflexivity. }
    etransitivity; [| exact Idk]. apply lslice_ext. intros i Hi.
    apply nth_error_lset1_other; [exact Hk1 | unfold nflat in *; lia].
  - exact Htys.
  - rewrite Hl2. eapply menv_after with (n := List.length (c_locals c1));
      [exact Me1 | | apply frame_lset; [lia | exact Hk1] | split; [exact Sb2 | lia]].
    eapply Forall_impl; [| exact Fb]. intros e [_ H2]. exact H2.
  - lia.
  - lia.
  - exact Hm2.
  - exact H322.
  - intros m' Hp' Ho' Hfl.
    apply wp_lget with (w := V32 (Z.of_N hp));
      [cbn [s_locals with_mem]; rewrite Hl2; apply nth_error_lset1_same; exact Hk1 |].
    apply wp_nil. cbn [s_locals s_globals s_mem with_mem].
    split; [rewrite Hl2, (typeof_lset ls1 _ _ w Ew) by (rewrite Tw; reflexivity); rewrite T1; exact Ht |].
    split; [| split; [reflexivity | exact Hfl]].
    split; [| split; [| split]].
    + intros i Hi. cbn [s_locals with_mem]. rewrite Hl2, nth_error_lset1_other by (exact Hk1 || lia).
      apply O1. lia.
    + cbn [s_globals with_mem]. rewrite T2. reflexivity.
    + eapply arena_pages; [exact A2 | exact Hp'].
    + split; [intros x Hx; cbn [s_mem with_mem]; rewrite Ho' by lia; apply Sb2, Hx | lia].
Qed.

Print Assumptions set_all_ids.
Print Assumptions store_fields_words.
Print Assumptions mk_record_words.

(** ** The generated main: the tuple of the definitions' globals *)

Lemma cl_cexp_glob : forall L db Gs Rs i c,
  cexp L db Gs Rs (XGlob i) c =
  match nth_error Gs i with Some (t, k) => Some (t, get_vars k (nflat t), c) | None => None end.
Proof. reflexivity. Qed.

Lemma cexps_globs : forall L db Gs Rs gl c ts codes c',
  cexps L db Gs Rs (map XGlob gl) c = Some (ts, codes, c') ->
  c' = c /\ List.length ts = List.length gl /\ exists kks, List.length kks = List.length gl /\
    Forall2 (fun g tk => nth_error Gs g = Some tk) gl (combine ts kks) /\
    codes = concat (map (fun tk => get_vars (snd tk) (nflat (fst tk))) (combine ts kks)).
Proof.
  intros L db Gs Rs gl. induction gl as [|g gl IH]; intros c ts codes c' H.
  - cbn in H. injection H as <- <- <-. split; [reflexivity |]. split; [reflexivity |].
    exists []. split; [reflexivity |]. split; [constructor | reflexivity].
  - cbn [map cexps] in H. rewrite cl_cexp_glob in H.
    destruct (nth_error Gs g) as [[t k]|] eqn:Eg; [| discriminate].
    cbn beta iota in H.
    destruct (cexps L db Gs Rs (map XGlob gl) c) as [[[ts' codes'] c'']|] eqn:Er; [| discriminate].
    injection H as <- <- <-.
    destruct (IH c ts' codes' c'' Er) as (-> & Lts & kks & Lk & Fk & ->).
    split; [reflexivity |]. split; [cbn; lia |].
    exists (k :: kks). split; [cbn; lia |]. split; [constructor; [exact Eg | exact Fk] |].
    reflexivity.
Qed.

Lemma globs_wp : forall M run tks rest s st (P : state -> list val -> Prop),
  Forall (fun tk => (snd tk + nflat (fst tk) <= List.length (s_locals s))%nat) tks ->
  wp M run rest s (rev (concat (map (fun tk => lslice (s_locals s) (snd tk) (nflat (fst tk))) tks)) ++ st) P ->
  wp M run (concat (map (fun tk => get_vars (snd tk) (nflat (fst tk))) tks) ++ rest) s st P.
Proof.
  intros M run tks. induction tks as [|tk tks IH]; intros rest s st P B W; [exact W |].
  inversion B; subst. cbn [map concat] in *. rewrite <- app_assoc.
  apply wp_get_vars; [exact H1 |]. apply IH; [exact H2 |].
  rewrite rev_app_distr, <- app_assoc in W. exact W.
Qed.

Lemma load_main_run : forall db Gs gl c ts cm c2 M F cE s st sf stf hp
    (kl : nat -> nat) (ptr cnt : nat -> Z) (rws : nat -> list gv),
  cexp proved_lib db Gs [] (XTup (map XGlob gl)) c = Some (YT ts, cm, c2) ->
  ext c2 cE -> nth_error (wm_funcs M) 0 = Some alloc ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  (forall d g, nth_error gl d = Some g -> exists te, nth_error Gs g = Some (YA te, kl d) /\
     lslice (s_locals s) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
     rflat (mem_bytes (s_mem s)) hp (YA te) [V32 (ptr d); V32 (cnt d)] (GA (rws d))) ->
  seq (step M (exec F M)) cm s st = ONormal sf stf ->
  stf = V32 (Z.of_N hp) :: st /\ map typeof (s_locals sf) = c_locals cE /\
  grown (List.length (c_locals c)) hp s (hp + msize (YT ts)) sf /\
  List.length ts = List.length gl /\
  forall d g te, nth_error gl d = Some g -> nth_error Gs g = Some (YA te, kl d) ->
    exists off, nth_error ts d = Some (YA te) /\ nth_error (offsets 0 ts) d = Some off /\
      ld (mem_bytes (s_mem sf)) (hp + off) 4 = ptr d /\
      ld (mem_bytes (s_mem sf)) (hp + off + 4) 4 = cnt d.
Proof.
  intros db Gs gl c ts cm c2 M F cE s st sf stf hp kl ptr cnt rws Comp Ext Alloc Types Arena Glob Run.
  rewrite cexp_tup in Comp.
  destruct (cexps proved_lib db Gs [] (map XGlob gl) c) as [[[ts1 codes] c1]|] eqn:Es;
    [| discriminate].
  cbn beta iota in Comp.
  destruct (mk_record ts1 c1) as [mk c2'] eqn:Em. injection Comp as -> <- <-.
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Es) as (-> & Lts & kks & Lk & Fk & ->).
  (* each field: its type, its locals and its value *)
  assert (At : forall d t kk, nth_error ts d = Some t -> nth_error kks d = Some kk ->
    exists g te, nth_error gl d = Some g /\ t = YA te /\ kk = kl d /\
      nth_error Gs g = Some (YA te, kl d) /\
      lslice (s_locals s) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
      rflat (mem_bytes (s_mem s)) hp (YA te) [V32 (ptr d); V32 (cnt d)] (GA (rws d))).
  { intros d t kk Et Ek.
    destruct (nth_error gl d) as [g|] eqn:Eg; [| apply nth_error_None in Eg; apply nth_error_Some_length' in Et; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fk Eg (nth_error_combine' ts kks d t kk Et Ek)) as Gg.
    destruct (Glob d g Eg) as (te & Gg' & Ids & Val).
    rewrite Gg in Gg'. injection Gg' as -> ->.
    exists g, te. auto 7. }
  set (tks := combine ts kks).
  set (wss := map (fun tk => lslice (s_locals s) (snd tk) (nflat (fst tk))) tks).
  assert (Ltks : List.length tks = List.length ts) by (unfold tks; rewrite length_combine; lia).
  assert (Wd : forall d t kk, nth_error ts d = Some t -> nth_error kks d = Some kk ->
    exists te, t = YA te /\ nth_error wss d = Some [V32 (ptr d); V32 (cnt d)]).
  { intros d t kk Et Ek. destruct (At d t kk Et Ek) as (g & te & _ & -> & -> & _ & Ids & _).
    exists te. split; [reflexivity |].
    unfold wss, tks. rewrite nth_error_map, (nth_error_combine' ts kks d (YA te) (kl d) Et Ek).
    cbn [fst snd]. rewrite <- Ids. reflexivity. }
  assert (Lkt : forall d t, nth_error ts d = Some t -> exists kk, nth_error kks d = Some kk).
  { intros d t Et. destruct (nth_error kks d) as [kk|] eqn:Ek; [eauto |].
    apply nth_error_None in Ek. apply nth_error_Some_length' in Et. lia. }
  (* the globals onto the stack *)
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & Run1 & Run2).
  assert (W1 : wp M (exec F M) (concat (map (fun tk => get_vars (snd tk) (nflat (fst tk))) tks) ++ [])
    s st (fun s' st' => s' = s /\ st' = rev (concat wss) ++ st)).
  { apply globs_wp; [| apply wp_nil; split; reflexivity].
    apply Forall_forall. intros [t kk] Hin. apply In_nth_error in Hin as [d Ed].
    unfold tks in Ed.
    destruct (nth_error ts d) as [t'|] eqn:Et;
      [| apply nth_error_None in Et; apply nth_error_Some_length' in Ed; rewrite length_combine in Ed; lia].
    destruct (Lkt d t' Et) as [kk' Ek].
    rewrite (nth_error_combine' ts kks d t' kk' Et Ek) in Ed. injection Ed as <- <-.
    destruct (At d t' kk' Et Ek) as (g & te & _ & -> & -> & _ & Ids & _).
    cbn [fst snd]. assert (L2 : List.length (lslice (s_locals s) (kl d) 2) = 2%nat) by (rewrite Ids; reflexivity).
    unfold lslice in L2. rewrite length_firstn, length_skipn in L2. cbn. lia. }
  rewrite app_nil_r in W1.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W1 Run1) as [-> ->].
  (* the record *)
  set (vs := map (fun d => GA (rws d)) (List.seq 0 (List.length ts))).
  assert (Ya : Forall (fun t => exists te, t = YA te) ts).
  { apply Forall_forall. intros t Hin. apply In_nth_error in Hin as [d Et].
    destruct (Lkt d t Et) as [kk Ek]. destruct (Wd d t kk Et Ek) as (te & -> & _). eauto. }
  assert (Tys : Forall2 (fun t ws => map typeof ws = flat t) ts wss).
  { apply Forall2_nth_intro; [unfold wss; rewrite length_map; lia |].
    intros d t ws Et Ews. destruct (Lkt d t Et) as [kk Ek].
    destruct (Wd d t kk Et Ek) as (te & -> & Ews'). rewrite Ews in Ews'. injection Ews' as ->.
    reflexivity. }
  destruct (mk_record_ok ts c mk c2' Em) as [Xm _].
  pose proof (mk_record_words ts c mk c2' Em M F s st hp cE wss vs Ext Alloc Types Arena Ya Tys
    ltac:(unfold vs; rewrite length_map, length_seq; reflexivity)) as Wm.
  assert (Vals : forall d t ws v, nth_error ts d = Some t -> nth_error wss d = Some ws ->
    nth_error vs d = Some v -> rflat (mem_bytes (s_mem s)) hp t ws v).
  { intros d t ws v Et Ews Ev. destruct (Lkt d t Et) as [kk Ek].
    destruct (At d t kk Et Ek) as (g & te & _ & -> & -> & _ & _ & Val).
    destruct (Wd d (YA te) (kl d) Et Ek) as (te' & _ & Ews'). rewrite Ews in Ews'. injection Ews' as ->.
    unfold vs in Ev. rewrite nth_error_map, (nth_error_seq' 0 _ d (nth_error_Some_length' _ _ _ Et)) in Ev.
    injection Ev as <-. exact Val. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wm Vals) Run2) as (T2 & G2 & -> & Fields).
  split; [reflexivity |]. split; [exact T2 |]. split; [exact G2 |]. split; [exact Lts |].
  intros d g te Eg Gg.
  destruct (nth_error ts d) as [t|] eqn:Et; [| apply nth_error_None in Et; apply nth_error_Some_length' in Eg; lia].
  destruct (Lkt d t Et) as [kk Ek].
  destruct (At d t kk Et Ek) as (g' & te' & Eg' & -> & -> & Gg' & _ & Val).
  rewrite Eg in Eg'. injection Eg' as <-. rewrite Gg in Gg'. injection Gg' as <-.
  destruct (nth_error (offsets 0 ts) d) as [off|] eqn:Eo;
    [| apply nth_error_None in Eo; rewrite offsets_len in Eo; apply nth_error_Some_length' in Et; lia].
  destruct (Wd d (YA te) (kl d) Et Ek) as (_ & _ & Ews).
  pose proof (wfields_nth _ _ _ _ _ _ _ _ _ Fields Et Ews Eo) as Rd.
  destruct Val as (Pr & Cr & _).
  destruct (words_ld _ _ _ _ Pr Cr Rd) as [E0 E4].
  exists off. auto.
Qed.

Print Assumptions load_main_run.
