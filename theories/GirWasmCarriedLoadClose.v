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
  GirWasmFoot GirWasmSimAll GirWasmLibFoot GirWasmFootAll GirWasmCarried GirWasmCarriedHdr
  GirWasmCarriedImg GirWasmCarriedLoad
  GirWasmCarriedLib GirWasmCarriedIns GirWasmCarriedInsFoot
  GirWasmCarriedLoadOwn GirWasmCarriedLoadTrace GirWasmCarriedLoadCopy
  GirWasmCarriedLoadReady GirWasmCarriedStep GirWasmFrag GirWasmMem GirWasmCons
  GirWasmLoop GirWasmLoopSim GirWasmTick GirWasmTickOut
  WasmRowOrigin WasmArrList WasmLib WasmLibFoot GirWasmWrites GirProof GirWasmCarriedLoadObl
  GirWasmLibCongr GirWasmNoIns.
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

Section LoadLibrary.
(** The library, and the state schemas whose list-PArr instance is the
    proved [f_arr_list] (all of them at proved_lib; the flat ones, which
    are the only ones [load_pre] admits, at proved_lib_st). *)
Variable Lb : prim_lib.
Variable schema_ok : list ty -> Prop.
Hypothesis L_values : lib_ok_ni alloc Lb.
Hypothesis L_footprints : lib_okF_ni alloc Lb.
Hypothesis L_arr_list : arr_list_instances Lb schema_ok.
Hypothesis schema_ok_flat : forall its, forallb GirWasm.flat_col its = true -> schema_ok its.

(** ** One generated definition: its static shape *)

Lemma load_enc_array_compile : forall db Gs Rs i tys its loc c rt code c',
  schema_ok its ->
  nth_error Gs i = Some (YV (YRaw its), loc) ->
  cexp Lb db Gs Rs (XPrim PArr [GirGen.enc_rows i tys]) c = Some (rt, code, c') ->
  tys = its /\ rt = YA (tab_ty tys) /\ ext c c'.
Proof.
  intros db Gs Rs i tys its loc c rt code c' Ok Gi Comp.
  rewrite cexp_prim in Comp by discriminate. cbn [cexps] in Comp.
  destruct (cexp Lb db Gs Rs (GirGen.enc_rows i tys) c)
    as [[[tl cl] cc]|] eqn:Enc; cbn [GirGen.obind] in Comp; [| discriminate].
  destruct (load_rows_compile_inv Lb db Gs Rs i tys its loc c tl cl cc Gi Enc)
    as (-> & -> & -> & ->).
  unfold cprim, cprim0, lib_call in Comp.
  cbn [reads_tables existsb gty_eqb andb] in Comp.
  destruct (pl_inst Lb PArr [YL (tab_ty its)]) as [[rt0 f0]|] eqn:Inst; [| discriminate].
  destruct (L_arr_list its rt0 f0 Ok Inst) as (Ready & -> & ->).
  cbn [GirGen.obind] in Comp. injection Comp as <- <- <-.
  split; [reflexivity |]. split; [reflexivity |].
  eapply ext_trans; [| apply ext_inst].
  unfold ext. cbn [c_locals c_data c_insts].
  split; [eexists; rewrite <- !app_assoc; reflexivity |].
  split; exists []; rewrite app_nil_r; reflexivity.
Qed.

Lemma load_defs_static : forall db jts Gs c Gs' code c',
  cdefs Lb db Gs (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) jts) c =
    Some (Gs', code, c') ->
  (forall jt, In jt jts -> exists its loc,
     nth_error Gs (fst jt) = Some (YV (YRaw its), loc) /\ schema_ok its) ->
  ext c c'.
Proof.
  intros db jts. induction jts as [|jt rest IH]; intros Gs c Gs' code c' Comp Hin.
  - cbn in Comp. injection Comp as <- <- <-. apply ext_refl.
  - cbn [map cdefs] in Comp.
    destruct (cexp Lb db Gs [] (XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) c)
      as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Comp. cbn [fst snd] in Comp.
    destruct (cdefs Lb db (Gs ++ [(t, List.length (c_locals c1))])
      (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) rest)
      (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Comp as <- <- <-.
    destruct (Hin jt (or_introl eq_refl)) as (its & loc & Gj & Ok).
    destruct (load_enc_array_compile db Gs [] (fst jt) (snd jt) its loc c t cd c1 Ok Gj E1)
      as (_ & _ & X1).
    eapply ext_trans; [exact X1 |]. eapply ext_trans; [apply ext_fresh |].
    eapply IH; [exact E2 |].
    intros jt' In'. destruct (Hin jt' (or_intror In')) as (its' & loc' & Gj' & Ok').
    exists its', loc'. split; [| exact Ok']. rewrite nth_error_app1; [exact Gj' |].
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

Timeout 300 Print Assumptions load_enc_array_compile.
Timeout 300 Print Assumptions load_defs_static.

(** ** The generated definitions, executed

    Each definition [XPrim PArr [enc_rows j tys]] runs the compiled
    enc_rows fragment and the concrete f_arr_list call; its descriptor is
    bound to two fresh locals. The certificate of every completed table is
    framed across the later definitions, and the arrays are ordered by
    allocation: each lies below the next one's start. *)
Lemma load_defs_run : forall a b m0 hp0 (sts : list (list ty)) (FACTS : list (list (list value)))
    db jts Gs c Gs' code c' M F cE s st sf stf hp,
  cdefs Lb db Gs (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) jts) c =
    Some (Gs', code, c') ->
  ext c' cE -> mod_ok Lb M cE ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  hp0 <= hp -> same_below hp0 m0 (mem_bytes (s_mem s)) ->
  (forall j its, nth_error sts j = Some its -> schema_ok its) ->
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
    intros Gs c Gs' code c' M F cE s st sf stf hp Comp Ext Mod Types Arena Grow0 Same0 SOk Hin Run.
  - cbn in Comp. injection Comp as <- <- <-. cbn in Run. injection Run as <- <-.
    split; [reflexivity |].
    exists hp, [], (fun _ => 0%Z), (fun _ => 0%Z), (fun _ => 0%nat), (fun _ => []).
    split; [rewrite app_nil_r; reflexivity |]. split; [reflexivity |].
    split; [apply grown_refl; exact Arena |]. split; [exact Types |].
    split; [intros [|d] jt E; discriminate |].
    intros d1 d2 jt1 _ L2. cbn in L2. lia.
  - cbn [map cdefs] in Comp.
    destruct (cexp Lb db Gs [] (XPrim PArr [GirGen.enc_rows (fst (j, tys)) (snd (j, tys))]) c)
      as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Comp. cbn [fst snd] in Comp, E1.
    destruct (cdefs Lb db (Gs ++ [(t, List.length (c_locals c1))])
      (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)]) rest)
      (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Comp as <- <- <-.
    destruct (Hin (j, tys) (or_introl eq_refl)) as (its & loc & facts & Gj & Loc & Stj & Fj & Host).
    cbn [fst] in Gj, Stj, Fj.
    pose proof (SOk j its Stj) as OkJ.
    destruct (load_enc_array_compile db Gs [] j tys its loc c t cd c1 OkJ Gj E1) as (<- & -> & X1).
    set (k := List.length (c_locals c1)) in *.
    set (c2 := mk_cst (c_locals c1 ++ flat (YA (tab_ty tys))) (c_data c1) (c_insts c1)) in *.
    assert (X12 : ext c1 c2) by apply ext_fresh.
    assert (X23 : ext c2 c3).
    { eapply load_defs_static; [exact E2 |].
      intros jt' In'. destruct (Hin jt' (or_intror In')) as (its' & loc' & facts' & Gj' & _ & Stj' & _).
      exists its', loc'. split; [| exact (SOk _ _ Stj')].
      rewrite nth_error_app1; [exact Gj' |]. apply nth_error_Some. congruence. }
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
    destruct (load_enc_array_normal_lib Lb schema_ok L_arr_list db Gs [] j tys tys loc c (YA (tab_ty tys)) cd c1
      M F cE s st hp a b m0 hp0 p rows s1 st1 OkJ Gj E1 He1 Mod Types Arena Grow0 Same0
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
      E2 Ext Mod Types2 Arena2 Grow2 Same2 SOk Hin2 Run3)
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

Timeout 300 Print Assumptions load_defs_run.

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

Timeout 300 Print Assumptions set_all_ids.
Timeout 300 Print Assumptions store_fields_words.
Timeout 300 Print Assumptions mk_record_words.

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
  cexp Lb db Gs [] (XTup (map XGlob gl)) c = Some (YT ts, cm, c2) ->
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
  destruct (cexps Lb db Gs [] (map XGlob gl) c) as [[[ts1 codes] c1]|] eqn:Es;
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

Timeout 300 Print Assumptions load_main_run.

(** ** The whole load function *)

Lemma wp_with_run : forall M run code s st (P : state -> list val -> Prop),
  wp M run code s st P ->
  wp M run code s st (fun s' st' => P s' st' /\ seq (step M run) code s st = ONormal s' st').
Proof.
  intros M run code s st P W. unfold wp in *.
  destruct (seq (step M run) code s st); auto.
Qed.

Lemma arena_top_eq : forall g m h1 h2, arena g m h1 -> arena g m h2 -> h1 = h2.
Proof.
  intros g m h1 h2 (g1 & E1 & _) (g2 & E2 & _). rewrite E1 in E2. injection E2 as E _.
  apply N2Z.inj. exact E.
Qed.

(** What the load leaves for one table: the descriptor in its header is a
    fresh array of host byte copies, below the final top. *)
Definition load_final a b (m0 : N -> byte) hp0 (mf : N -> byte) (top lo : N) (tys : list ty)
    (facts : list (list value)) (ptr cnt : Z) (rows : list gv) : Prop :=
  lo <= Z.to_N ptr /\ Z.to_N ptr + msize (tab_ty tys) * Z.to_N cnt <= top /\
  cnt = Z.of_nat (List.length rows) /\
  elems (RowOrigin.good (origin := rY a b m0 hp0 (tab_ty tys)) (tab_ty tys) m0 hp0 mf)
    (msize (tab_ty tys)) (Z.to_N ptr) rows /\
  Forall2 (fun vs v => exists gs, row_enc tys vs = Some gs /\ v = GT gs) facts rows.

Lemma load_slot_final : forall a b m0 hp0 m hp lo tys facts ptr cnt rows mf top,
  load_slot a b m0 hp0 m hp lo tys facts ptr cnt rows -> hp <= top ->
  (forall x, Z.to_N ptr <= x < Z.to_N ptr + msize (tab_ty tys) * Z.to_N cnt -> mf x = m x) ->
  load_final a b m0 hp0 mf top lo tys facts ptr cnt rows.
Proof.
  intros a b m0 hp0 m hp lo tys facts ptr cnt rows mf top (Lo & Hi & V & C & R) Le Same.
  destruct V as (Pr & Cr & (Ec & _) & _).
  split; [exact Lo |]. split; [lia |]. split; [exact Ec |]. split; [| exact R].
  eapply RowOrigin.elems_good_frame; [exact C |].
  intros x Hx. apply Same. rewrite Ec, <- nat_N_Z, N2Z.id. lia.
Qed.

Theorem load_exec_lib : forall pld pdm sts M facts b img F hp z1 g'' m k s st
    (stys : list (list ty)),
  (forall j its, nth_error sts j = Some its -> schema_ok its) ->
  gp_defs pld = map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)])
    (combine (List.seq 0 (List.length stys)) stys) ->
  gp_main pld = XTup (map XGlob (List.seq (List.length stys) (List.length stys))) ->
  forallb okA (gp_defs pld) = true -> okA (gp_main pld) = true ->
  forallb okA (gp_defs pdm) = true -> okA (gp_main pdm) = true ->
  (prog_no_ins pdm = true \/ forall ts ats, pl_inst Lb (PInsRows ts) ats = None) ->
  load_shape Lb pld pdm sts M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: g'') m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts facts b = Some img -> wc_agrees (getm m) b img ->
  N.of_nat (b + List.length img) <= hp -> heap_base (List.length sts) <= N.of_nat b ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: g'') m = ONormal s st ->
  exists top (ptr cnt : nat -> Z) (rws : nat -> list gv),
    nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
    (forall j tys, nth_error sts j = Some tys ->
       nth_error stys j = Some tys /\
       ldN (mem_bytes (s_mem s)) (tab_hdr j) = Z.to_N (ptr j) /\
       ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4 = cnt j /\
       exists fs, nth_error facts j = Some fs /\
         load_final tab_base (heap_base (List.length sts)) (mem_bytes m) hp (mem_bytes (s_mem s))
           top hp tys fs (ptr j) (cnt j) (rws j)) /\
    (forall i j ti, (i < j)%nat -> (j < List.length sts)%nat -> nth_error sts i = Some ti ->
       Z.to_N (ptr i) + msize (tab_ty ti) * Z.to_N (cnt i) <= Z.to_N (ptr j)).
Proof.
  intros pld pdm sts M facts b img F hp z1 g'' m k s st stys
    SOk Hdefs Hmain Hd Hmn Hdd Hmd Hnd Hc Hk A Hdat He Hag Hb Hbb Hi.
  pose proof (fun e db He => sime_f_ni Lb db e L_values L_footprints He) as HP.
  assert (HPs : forall e db, okN e = true -> sime Lb db e) by (intros e db H; exact (proj1 (HP e db H))).
  destruct (load_shape_no_ins stys) as [NLd NLm]. rewrite <- Hdefs in NLd. rewrite <- Hmain in NLm.
  set (g := V32 (Z.of_N hp) :: V32 z1 :: g'') in *.
  destruct Hc as (fs & c1' & fl & c2' & fd & c3' & Ecl & Ecd & Ef_M & Ed_M & Ek).
  assert (Ek' : (inst_base Lb + List.length (c_insts c3') + 2)%nat = k)
    by (rewrite Ek in Hk; injection Hk as E; rewrite <- E; reflexivity).
  set (nt := List.length sts) in *. set (db := heap_base nt) in *.
  destruct (cload_inv Lb db pld sts c1' fl c2' Ecl)
    as (Gi & pro & c0 & Gs & cd & c1 & ts & cm & c2 & te & Ein & E1 & E2 & Lts & Tts & Ete & Ec & Ef).
  assert (Dump : (exists d, c_data c3' = c_data c2' ++ d) /\ (exists d, c_insts c3' = c_insts c2' ++ d) /\
    forallb (forallb flat_col) sts = true).
  { destruct Hnd as [Nd | None].
    - unfold prog_no_ins in Nd. apply andb_true_iff in Nd as [Ndd Ndm].
      exact (cdump_grows Lb okN HPs db pdm sts c2' fd c3' (forallb_okN _ Hdd Ndd) (okN_intro _ Hmd Ndm) Ecd).
    - exact (cdump_grows Lb okA (fun e db H => sim_all_ok Lb (lib_ok_ni_none _ _ L_values None) db e H)
        db pdm sts c2' fd c3' Hdd Hmd Ecd). }
  destruct Dump as [[dx Edx] [[ix Eix] Fo]].
  set (kr := List.length (c_locals c2)) in *.
  destruct (in_globals_static _ _ _ _ _ _ Ein) as [Ec0 [LG0 NG0]].
  set (n0 := List.length (c_locals c0)).
  assert (B0 : mbound n0 Gi).
  { apply Forall_forall. intros e Hin. apply In_nth_error in Hin as [j Ej].
    assert (Hj : (j < List.length sts)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
    destruct (nth_error sts j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
    rewrite (NG0 j tys Et) in Ej. injection Ej as <-. unfold n0. rewrite Ec0. cbn. unfold nflat. cbn.
    rewrite repeat_length. lia. }
  destruct (cdefs_sim Lb okN HPs _ _ _ _ _ _ _ (forallb_okN _ Hd NLd) B0 E1) as [B1 [X1 W1]].
  destruct (HPs _ db (okN_intro _ Hmn NLm) _ _ _ _ _ _ E2) as [X2 W2].
  (* the main's shape: K tables, the K globals after the inputs *)
  set (K := List.length stys) in *.
  assert (E2' := E2). rewrite Hmain, cexp_tup in E2'.
  destruct (cexps Lb db Gs [] (map XGlob (List.seq K K)) c1) as [[[ts1 codes1] c11]|] eqn:Es1;
    [| discriminate].
  cbn beta iota in E2'. destruct (mk_record ts1 c11) as [mk1 c12] eqn:Em1. injection E2' as -> _ _.
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Es1) as (_ & LtsK & _).
  rewrite length_seq in LtsK.
  assert (LK : K = nt) by (unfold nt; lia).
  subst c2'. set (cE := mk_cst (c_locals c2 ++ [I32; I32]) (c_data c2) (c_insts c2)) in *.
  assert (X3 : ext c2 cE) by apply ext_fresh.
  assert (X13 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact X3]).
  assert (X03 : ext c0 cE) by (eapply ext_trans; [exact X1 | exact X13]).
  assert (Eent : nth_error (wm_funcs M) k = Some fl) by (rewrite <- Ek', Ef_M; apply funcs_at; reflexivity).
  assert (Hmo : mod_ok Lb M cE).
  { exists (ix ++ [reset_carried; clear_func (ctop sts c3'); fl; fs; fd]). rewrite Ef_M, Eix, <- !app_assoc. reflexivity. }
  rewrite Ed_M in Hdat. pose proof (Forall_inv Hdat) as Dd. cbn [d_offset d_bytes] in Dd.
  assert (Hdo : data_ok db (c_data cE) (mem_bytes m) hp)
    by (rewrite Edx in Dd; exact (data_ok_prefix _ _ _ _ _ Dd)).
  assert (LcE : exists a, c_locals cE = I32 :: a).
  { destruct X03 as [[a Ea] _]. rewrite Ea, Ec0. cbn. eexists; reflexivity. }
  destruct LcE as [aL EaL].
  (* the inputs *)
  assert (Hbl : (b + List.length img <= N.to_nat hp)%nat) by lia.
  destruct (enc_rels_fsY m (N.to_nat hp) tab_base db sts facts b img He Hag Hbl Hbb) as (hsc & Lh & Lf & Hh & Hr).
  rewrite N2Nat.id in Hr.
  pose proof A as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Hdb : db <= hp) by lia.
  assert (Hdb8 : tab_base < db) by (unfold db, heap_base, tab_hdr, tab_base; lia).
  set (hs := map (fun pc => (Z.of_nat (fst pc), Z.of_nat (snd pc))) hsc).
  set (G0 := map GirWasmTick.raw_rel facts).
  set (jts := combine (List.seq 0 K) stys).
  set (Post := fun (s' : state) (st' : list val) => st' = [V32 0%Z] /\
    exists top (ptr cnt : nat -> Z) (rws : nat -> list gv),
    nth_error (s_globals s') 1 = Some (V32 (Z.of_N top)) /\
    (forall j tys, nth_error sts j = Some tys ->
       nth_error stys j = Some tys /\
       ldN (mem_bytes (s_mem s')) (tab_hdr j) = Z.to_N (ptr j) /\
       ld (mem_bytes (s_mem s')) (tab_hdr j + 4) 4 = cnt j /\
       exists fs, nth_error facts j = Some fs /\
         load_final tab_base db (mem_bytes m) hp (mem_bytes (s_mem s')) top hp tys fs (ptr j) (cnt j) (rws j)) /\
    (forall i j ti, (i < j)%nat -> (j < nt)%nat -> nth_error sts i = Some ti ->
       Z.to_N (ptr i) + msize (tab_ty ti) * Z.to_N (cnt i) <= Z.to_N (ptr j))).
  set (s0 := mk_state (V32 (Z.of_nat b) :: map default_val aL) g m).
  assert (T0 : map typeof (s_locals s0) = c_locals cE)
    by (rewrite EaL; unfold s0; cbn [s_locals map typeof]; rewrite typeof_defaults; reflexivity).
  destruct F as [|F].
  { unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi. rewrite Ef in Hi. cbn in Hi. discriminate. }
  assert (W : wp M (exec F M) (pro ++ cd ++ cm ++ ([ILocalSet kr; IConst I32 0; ILocalSet (kr + 1)] ++ te ++
                 [IGlobalGet 0; IGlobalSet 1; IConst I32 0])) s0 [] Post).
  { apply wp_app.
    destruct X03 as [[sfx Esfx] _].
    rewrite Ec0 in Esfx. cbn [c_locals] in Esfx.
    assert (Ty0 : map typeof (s_locals s0) = c_locals (mk_cst [I32] [] []) ++ repeat I32 (2 * List.length sts) ++ sfx)
      by (rewrite T0, Esfx; cbn; reflexivity).
    destruct (fresh_types (s_locals s0) (mk_cst [I32] [] []) (repeat I32 (2 * List.length sts)) sfx Ty0) as [Ls0 Tsl].
    rewrite repeat_length in Ls0, Tsl.
    apply (in_globals_wp M (exec F M) sts 0 (mk_cst [I32] (c_data c1') (c_insts c1')) Gi pro c0 s0 [] _ (Z.of_nat b) hs Ein).
    - reflexivity.
    - lia.
    - cbn. lia.
    - exact Ls0.
    - exact Tsl.
    - unfold hs. rewrite length_map. exact Lh.
    - intros j pc Ej. unfold hs in Ej. rewrite nth_error_map in Ej.
      destruct (nth_error hsc j) as [pcn|] eqn:Ejn; [| discriminate]. injection Ej as <-.
      destruct (Hh j pcn Ejn) as [E1a [E1b _]]. cbn [s0 s_mem fst snd].
      replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j))) with (N.of_nat (b + 8 * j)) by lia.
      replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j) + 4)) with (N.of_nat (b + 8 * j + 4)) by lia.
      assert (Hjl : (j < List.length sts)%nat) by (rewrite <- Lh; apply nth_error_Some; congruence).
      assert (Limg : (8 * List.length sts <= List.length img)%nat) by (destruct (encode_rels_bounds _ _ _ _ He); lia).
      split; [unfold mem_size in *; lia |]. split; [exact E1a | exact E1b].
    - intros ls1 T1 O1 S1.
      set (s1 := with_locals s0 ls1).
      assert (Ent : forall j e v, nth_error Gi j = Some e -> nth_error G0 j = Some v ->
                exists tys rows pcn, nth_error sts j = Some tys /\ nth_error facts j = Some rows /\ nth_error hsc j = Some pcn /\
                  e = (YV (YRaw tys), (1 + 2 * j)%nat) /\ v = GirWasmTick.raw_rel rows /\
                  lslice ls1 (snd e) (nflat (fst e)) = [V32 (Z.of_nat (fst pcn)); V32 (Z.of_nat (snd pcn))]).
      { intros j e v Ee Ev. assert (Hjl : (j < List.length sts)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
        destruct (nth_error sts j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
        destruct (nth_error facts j) as [rows|] eqn:Er; [| apply nth_error_None in Er; lia].
        destruct (nth_error hsc j) as [pcn|] eqn:Ejn; [| apply nth_error_None in Ejn; lia].
        rewrite (NG0 j tys Et) in Ee. injection Ee as <-. unfold G0 in Ev. rewrite nth_error_map, Er in Ev. injection Ev as <-.
        exists tys, rows, pcn. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
        split; [cbn; reflexivity |]. split; [reflexivity |].
        cbn [fst snd]. unfold nflat. cbn [flat List.length].
        assert (Ej' : nth_error hs j = Some (Z.of_nat (fst pcn), Z.of_nat (snd pcn))) by (unfold hs; rewrite nth_error_map, Ejn; reflexivity).
        pose proof (S1 j _ Ej') as Es. cbn [c_locals List.length] in Es. exact Es. }
      assert (Hi1 : minv Lb db M cE Gi [] G0 [] n0 hp s1).
      { split; [exact Hmo |]. split; [cbn; rewrite T1; exact T0 |]. split; [exact A |]. split; [exact Hdo |].
        split; [| split; [constructor |]; split; [exact B0 | constructor]].
        apply Forall2_nth_intro; [unfold G0; rewrite length_map; lia |].
        intros j e v Ee Ev. destruct (Ent j e v Ee Ev) as (tys & rows & pcn & Et & Er & Ejn & -> & -> & Es).
        unfold gloc. cbn [fst snd] in Es. cbn [fst snd s1 with_locals s_locals s_mem]. rewrite Es.
        exact (proj1 (Hr j tys rows pcn Et Er Ejn)). }
      (* the host source of every input relation *)
      assert (Hosts : forall jt, In jt jts -> exists its loc fs,
        nth_error Gi (fst jt) = Some (YV (YRaw its), loc) /\ (S loc < List.length (c_locals c0))%nat /\
        nth_error sts (fst jt) = Some its /\ nth_error facts (fst jt) = Some fs /\
        load_host tab_base db (mem_bytes m) hp s1 loc its fs).
      { intros [j tys] Hin. cbn [fst snd].
        apply In_nth_error in Hin as [d Ed]. unfold jts in Ed.
        assert (Hd' : (d < K)%nat).
        { apply nth_error_Some_length' in Ed. rewrite length_combine, length_seq in Ed. lia. }
        destruct (nth_error stys d) as [tys'|] eqn:Esd; [| apply nth_error_None in Esd; unfold K in Hd'; lia].
        rewrite (nth_error_combine' _ _ d d tys' (nth_error_seq' 0 K d Hd') Esd) in Ed.
        injection Ed as <- <-.
        assert (Hjl : (d < List.length sts)%nat) by (fold nt; lia).
        destruct (nth_error sts d) as [its|] eqn:Et; [| apply nth_error_None in Et; lia].
        destruct (nth_error facts d) as [rows|] eqn:Er; [| apply nth_error_None in Er; lia].
        destruct (nth_error hsc d) as [pcn|] eqn:Ejn; [| apply nth_error_None in Ejn; lia].
        assert (Ev : nth_error G0 d = Some (GirWasmTick.raw_rel rows)) by (unfold G0; rewrite nth_error_map, Er; reflexivity).
        destruct (Ent d _ _ (NG0 d its Et) Ev) as (tys2 & rows2 & pcn2 & Et2 & Er2 & Ejn2 & Ee2 & _ & Es2).
        rewrite Et in Et2. injection Et2 as <-. rewrite Er in Er2. injection Er2 as <-.
        rewrite Ejn in Ejn2. injection Ejn2 as <-.
        exists its, (1 + 2 * d)%nat, rows.
        split; [rewrite (NG0 d its Et); reflexivity |].
        split; [rewrite Ec0; cbn [c_locals]; rewrite length_app, repeat_length; cbn [List.length]; lia |].
        split; [reflexivity |]. split; [reflexivity |].
        clear Ee2.
        assert (Es3 : lslice ls1 (1 + 2 * d) 2 = [V32 (Z.of_nat (fst pcn)); V32 (Z.of_nat (snd pcn))])
          by exact Es2.
        destruct (Hr d its rows pcn Et Er Ejn) as [_ Fy].
        destruct (Hh d pcn Ejn) as (_ & _ & Pr & Cr).
        cbn [fsY GirWasmTick.raw_rel] in Fy. destruct Fy as (_ & _ & (Ec' & Clt) & Inb & Rows).
        rewrite length_map in Ec', Inb. unfold inb in Inb.
        exists (Z.of_nat (fst pcn)).
        unfold lv. cbn [s1 s_locals with_locals].
        split; [rewrite <- (Nat.add_0_r (1 + 2 * d)); apply (lslice_at ls1 _ 2 0); rewrite Es3; reflexivity |].
        split.
        { replace (S (1 + 2 * d)) with (1 + 2 * d + 1)%nat by lia. apply (lslice_at ls1 _ 2 1).
          rewrite Es3. cbn. rewrite Ec'. reflexivity. }
        split; [lia |].
        split; [rewrite <- load_raw_tuple_size; exact Inb |].
        split; [lia |].
        exact Rows. }
      apply wp_app. eapply wp_mono; [| apply (wp_with_run _ _ _ _ _ _ (W1 M F G0 s1 [] hp cE X13 Hi1))].
      intros s2 st2 [[-> [hp1 [Gr1 [G' [Ed Hi2]]]]] Run1].
      assert (E1' := E1). rewrite Hdefs in E1'.
      destruct (load_defs_run tab_base db (mem_bytes m) hp sts facts db jts Gi c0 Gs cd c1 M F cE s1 [] s2 []
        hp E1' X13 Hmo ltac:(cbn; rewrite T1; exact T0) A (N.le_refl _) (fun _ _ => eq_refl) SOk Hosts Run1)
        as (_ & hpf & D & ptr & cnt & kl & rws & EGs & LD & Grf & T2 & Slots & Order).
      assert (Ehp : hpf = hp1) by exact (arena_top_eq _ _ _ _ (proj1 (proj2 (proj2 Grf))) (proj1 (proj2 (proj2 Gr1)))).
      subst hpf.
      (* the result record *)
      apply wp_app. eapply wp_mono; [| apply (wp_with_run _ _ _ _ _ _ (W2 M F G' [] s2 [] hp1 cE X3 Hi2))].
      intros s3 st3 [[T3 [hp3 [Gr3 [v [ws [Ev [-> Rv]]]]]]] Run2].
      assert (E2m := E2). rewrite Hmain in E2m.
      assert (Glob : forall d gg, nth_error (List.seq K K) d = Some gg -> exists te0,
        nth_error Gs gg = Some (YA te0, kl d) /\
        lslice (s_locals s2) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
        rflat (mem_bytes (s_mem s2)) hp1 (YA te0) [V32 (ptr d); V32 (cnt d)] (GA (rws d))).
      { intros d gg Eg'.
        assert (Hd' : (d < K)%nat) by (apply nth_error_Some_length' in Eg'; rewrite length_seq in Eg'; exact Eg').
        rewrite nth_error_seq' in Eg' by exact Hd'. injection Eg' as <-.
        destruct (nth_error stys d) as [tys|] eqn:Esd; [| apply nth_error_None in Esd; unfold K in Hd'; lia].
        assert (Ejt : nth_error jts d = Some (d, tys)).
        { unfold jts. rewrite (nth_error_combine' _ _ d d tys (nth_error_seq' 0 K d Hd') Esd). reflexivity. }
        destruct (Slots d (d, tys) Ejt) as (fs' & _ & _ & Dd' & _ & Ids & (_ & _ & Val & _)).
        exists (tab_ty tys). split; [| split; [exact Ids | exact Val]].
        rewrite EGs, nth_error_app2 by (rewrite LG0; fold nt; lia).
        replace (K + d - List.length Gi)%nat with d by (rewrite LG0; fold nt; lia). exact Dd'. }
      destruct (load_main_run db Gs (List.seq K K) c1 ts cm c2 M F cE s2 [] s3 (rev ws ++ []) hp1 kl ptr cnt rws
        E2m X3 (mod_ok_alloc _ _ _ Hmo) T2 (proj1 (proj2 (proj2 Grf))) Glob Run2)
        as (Est3 & _ & Grm & _ & Words).
      pose proof Gr3 as [_ [Tg3 [A3 Mo3]]]. pose proof Gr1 as [_ [Tg1 [_ Mo1]]].
      assert (Ehp3 : hp3 = hp1 + msize (YT ts)) by exact (arena_top_eq _ _ _ _ A3 (proj1 (proj2 (proj2 Grm)))).
      assert (Lws : List.length ws = 1%nat).
      { apply (f_equal (@List.length val)) in Est3. rewrite length_app, length_rev in Est3.
        cbn in Est3. lia. }
      destruct ws as [|w [|w' ws]]; cbn [List.length] in Lws; try lia.
      cbn [rev app] in Est3. injection Est3 as ->.
      cbn [rflat] in Rv. destruct v as [| | | | tabs | | | | | | ]; try contradiction.
      destruct Rv as [Rp Hfl].
      pose proof A3 as [g3 [Eg3 [Hle3 [H83 [H323 Hpg3]]]]].
      assert (Eg3t : g3 = V32 z1 :: g'').
      { assert (E : tl (s_globals s3) = tl g) by (rewrite Tg3, Tg1; reflexivity). rewrite Eg3 in E. exact E. }
      assert (Lhp : hp <= hp1) by (destruct Mo1; lia).
      (* the epilogue: the result record in [kr], each table's header *)
      cbn [app].
      assert (Nk0 : nth_error (c_locals cE) kr = Some I32)
        by (unfold cE, kr; cbn [c_locals]; rewrite <- (Nat.add_0_r (List.length (c_locals c2))); rewrite nth_app_len; reflexivity).
      assert (Nk1 : nth_error (c_locals cE) (kr + 1) = Some I32) by (unfold cE, kr; cbn [c_locals]; rewrite nth_app_len; reflexivity).
      destruct (ltyp s3 (c_locals cE) kr I32 T3 Nk0) as [w0 [K0 Tw0]].
      apply (wp_lset' M _ kr _ s3 [] _ (V32 (Z.of_N hp1)) w0 K0 Tw0).
      set (s4 := setl s3 kr (V32 (Z.of_N hp1))).
      assert (T4 : map typeof (s_locals s4) = c_locals cE) by (eapply typeof_setl'; [exact K0 | exact Tw0 | exact T3]).
      apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
      destruct (ltyp s4 (c_locals cE) (kr + 1) I32 T4 Nk1) as [w1 [K1 Tw1]].
      apply (wp_lset' M _ (kr + 1) _ s4 [] _ (V32 0) w1 K1 Tw1).
      set (s5 := setl s4 (kr + 1) (V32 0)).
      assert (Kr5 : lv s5 kr (V32 (Z.of_N hp1))).
      { unfold s5, lv. rewrite (setl_ne s4 (kr + 1) (V32 0) kr w1 K1) by lia. eapply lv_setl_same. exact K0. }
      assert (Kf5 : lv s5 (kr + 1) (V32 0)) by (eapply lv_setl_same; exact K1).
      assert (Mem5 : s_mem s5 = s_mem s3) by (unfold s5, s4; rewrite !setl_mem; reflexivity).
      assert (Glob5 : s_globals s5 = s_globals s3) by (unfold s5, s4; rewrite !setl_globals; reflexivity).
      assert (Hdbt : tab_hdr (0 + List.length ts) + 8 = db) by (rewrite Lts; reflexivity).
      apply (tabs_out_wp M (exec F M) kr (kr + 1) ts (offsets 0 ts) 0 _ s5 [] Post (Z.of_N hp1) 0 z1 te Ete Kr5 Kf5
        ltac:(lia) ltac:(lia)).
      + rewrite Mem5. unfold mem_size in *. lia.
      + lia.
      + rewrite Glob5, Eg3, Eg3t. reflexivity.
      + intros i t off Eti Eoi. rewrite Mem5. rewrite N2Z.id in Hfl.
        destruct (flds_nth _ _ _ _ _ i t off Hfl Eti Eoi) as [vi [Evi Hvi]].
        pose proof (load_types_nth ts sts Tts) as Tn.
        destruct (nth_error sts i) as [tys|] eqn:Esi;
          [| apply nth_error_None in Esi; apply nth_error_Some_length' in Eti; lia].
        rewrite N2Z.id.
        destruct (Tn i t tys Eti Esi) as [-> | ->]; cbn [slot_size].
        * cbn [rmem] in Hvi. destruct vi; try contradiction; destruct Hvi as [Hin _];
            (split; [unfold inb in Hin; unfold mem_size in *; lia | right; unfold db in Hdb; lia]).
        * cbn [rmem] in Hvi. destruct vi; try contradiction. destruct Hvi as [Hin _].
          split; [unfold inb in Hin; unfold mem_size in *; lia | right; unfold db in Hdb; lia].
      + intros s6 Gl6 Pg6 _ Ag6 Te6.
        apply wp_cons. cbn [step exec_basic]. rewrite Gl6, Glob5, Eg3, Eg3t. cbn [nth_error].
        apply wp_cons. cbn [step exec_basic]. rewrite Gl6, Glob5, Eg3, Eg3t.
        cbn [set_val typeof vt_eqb with_globals].
        apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z. apply wp_nil.
        split; [reflexivity |].
        cbn [with_globals s_globals s_mem].
        set (mf := mem_bytes (s_mem s6)). set (m3 := mem_bytes (s_mem s3)).
        rewrite Mem5 in Te6, Ag6. fold m3 mf in Te6, Ag6.
        exists hp3, ptr, cnt, rws. split; [reflexivity |].
        split.
        * intros j tys Ej.
          assert (Hj : (j < K)%nat) by (rewrite LK; apply nth_error_Some_length' in Ej; exact Ej).
          destruct (nth_error stys j) as [tys'|] eqn:Esj; [| apply nth_error_None in Esj; unfold K in Hj; lia].
          assert (Ejt : nth_error jts j = Some (j, tys')).
          { unfold jts. rewrite (nth_error_combine' _ _ j j tys' (nth_error_seq' 0 K j Hj) Esj). reflexivity. }
          destruct (Slots j (j, tys') Ejt) as (fsj & Stj & Fj & Dj & _ & _ & Slot).
          cbn [fst snd] in Stj, Fj, Dj, Slot. rewrite Ej in Stj. injection Stj as <-.
          split; [reflexivity |].
          assert (Gj : nth_error (List.seq K K) j = Some (K + j)%nat) by (rewrite nth_error_seq' by exact Hj; reflexivity).
          assert (GsKj : nth_error Gs (K + j) = Some (YA (tab_ty tys), kl j)).
          { rewrite EGs, nth_error_app2 by (rewrite LG0; fold nt; lia).
            replace (K + j - List.length Gi)%nat with j by (rewrite LG0; fold nt; lia). exact Dj. }
          destruct (Words j (K + j)%nat (tab_ty tys) Gj GsKj) as (off & Etj & Eoj & W0 & W4).
          pose proof (tabs_eff_nth _ _ _ _ _ _ j _ off Te6 Etj Eoj) as Tj. cbn [Nat.add] in Tj.
          destruct Tj as (H0 & H4 & _).
          rewrite N2Z.id in H0, H4. unfold m3 in H0, H4.
          split; [unfold ldN; rewrite H0, W0; reflexivity |].
          split; [rewrite H4, W4; reflexivity |].
          exists fsj. split; [exact Fj |].
          assert (Slot3 : load_slot tab_base db (mem_bytes m) hp m3 hp3 hp tys fsj (ptr j) (cnt j) (rws j)).
          { eapply load_slot_frame; [exact Slot | lia | | apply N.le_refl].
            intros x Hx. exact (proj1 (proj2 (proj2 (proj2 Grm))) x Hx). }
          apply (load_slot_final _ _ _ _ _ _ _ _ _ _ _ _ mf hp3 Slot3 (N.le_refl _)).
          intros x Hx. apply Ag6. right.
          destruct Slot3 as (Lo3 & _).
          replace (0 + List.length ts)%nat with nt by (rewrite Lts; reflexivity).
          assert (Hdbe : tab_hdr nt + 8 = db) by reflexivity. lia.
        * intros i j ti Lt Lj Ei.
          assert (Hi' : (i < K)%nat) by lia.
          destruct (nth_error stys i) as [tsi|] eqn:Esi; [| apply nth_error_None in Esi; unfold K in Hi'; lia].
          assert (Eit : nth_error jts i = Some (i, tsi)).
          { unfold jts. rewrite (nth_error_combine' _ _ i i tsi (nth_error_seq' 0 K i Hi') Esi). reflexivity. }
          destruct (Slots i (i, tsi) Eit) as (_ & Sti & _). cbn [fst snd] in Sti. rewrite Ei in Sti. injection Sti as <-.
          exact (Order i j (i, ti) Lt ltac:(unfold jts; rewrite length_combine, length_seq; unfold K in *; lia) Eit). }
  (* the call *)
  unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi.
  rewrite Ef in Hi. cbn [fn_params fn_results fn_body List.length Nat.leb firstn rev app args_ok typeof vt_eqb andb skipn] in Hi.
  unfold call_locals in Hi. cbn [fn_params fn_locals app] in Hi.
  replace (match c_locals c2 ++ [I32; I32] with [] => [] | _ :: l => l end) with aL in Hi
    by (change (c_locals c2 ++ [I32; I32]) with (c_locals cE); rewrite EaL; reflexivity).
  cbn [s_globals s_mem] in Hi.
  rewrite exec_S in Hi.
  fold s0 in Hi.
  unfold wp in W.
  destruct (seq (step M (exec F M)) _ s0 []) as [s1 st1 | [|j] s1 st1 | s1 st1 | |] eqn:Es;
    cbn [call_out] in Hi; try discriminate; try contradiction.
  destruct W as [-> Hpost].
  cbn [List.length Nat.eqb] in Hi. injection Hi as <- <-. exact Hpost.
Qed.

Timeout 300 Print Assumptions load_exec_lib.

(** ** The GIR side: the rows the load program builds *)

Lemma enc_def_enc : forall G i ts rows res, nth_error G i = Some (raw_rows rows) ->
  geval G [] (XPrim PArr [GirGen.enc_rows i ts]) = Some res ->
  exists gs, res = GA gs /\ Forall2 (fun vs w => exists g, row_enc ts vs = Some g /\ w = GT g) rows gs.
Proof.
  intros G i ts rows res Hi Hg. change (XPrim PArr [GirGen.enc_rows i ts]) with (enc_def ts i) in Hg.
  unfold enc_def in Hg. rewrite geval_prim in Hg. cbn [gevals] in Hg.
  rewrite geval_foldr in Hg. cbn [geval] in Hg. rewrite Hi in Hg. unfold raw_rows in Hg. cbn [geval] in Hg.
  assert (H : forall rows res, foldr_go G [] (XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1)) (GL [])
                                 (map (fun vs => GL (map GRaw vs)) rows) = Some res ->
              exists gs, res = GL gs /\
                Forall2 (fun vs w => exists g, row_enc ts vs = Some g /\ w = GT g) rows gs).
  { clear. induction rows as [|vs rows IH]; intros res Hf; cbn in Hf.
    - injection Hf as <-. exists []. split; [reflexivity | constructor].
    - destruct (foldr_go G [] _ (GL []) (map (fun vs => GL (map GRaw vs)) rows)) as [a|] eqn:Ea; [| discriminate].
      destruct (IH a eq_refl) as [gs [-> Hr]].
      rewrite GirProof.raws_map in Hf.
      destruct (row_enc ts vs) as [g|] eqn:Er; [| discriminate]. cbn in Hf. injection Hf as <-.
      exists (GT g :: gs). split; [reflexivity |]. constructor; [exists g; auto | exact Hr]. }
  destruct (foldr_go G [] _ (GL []) _) as [r0|] eqn:Ef in Hg; [| discriminate].
  destruct (H rows r0 Ef) as [gs [-> Hr]]. cbn [prim_sem] in Hg. injection Hg as <-. exists gs. auto.
Qed.

Lemma load_prog_rows : forall (stys : list (list ty)) pld FACTS tabs,
  gp_defs pld = map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)])
    (combine (List.seq 0 (List.length stys)) stys) ->
  gp_main pld = XTup (map XGlob (List.seq (List.length stys) (List.length stys))) ->
  List.length FACTS = List.length stys ->
  ir_load pld FACTS = Some tabs ->
  forall j tys fs v, nth_error stys j = Some tys -> nth_error FACTS j = Some fs -> nth_error tabs j = Some v ->
    exists l, v = GA l /\ Forall2 (fun vs w => exists gs, row_enc tys vs = Some gs /\ w = GT gs) fs l.
Proof.
  intros stys pld FACTS tabs Hdefs Hmain LF Hl j tys fs v Hj Hf Hv.
  set (k := List.length stys) in *.
  unfold ir_load, ir_load_ref, run_prog in Hl. rewrite Hdefs, Hmain in Hl.
  set (Gin := map raw_rows FACTS) in *.
  assert (LGin : List.length Gin = k) by (unfold Gin; rewrite length_map; exact LF).
  destruct (run_defs Gin _) as [G'|] eqn:HG'; [| discriminate].
  destruct (run_defs_nth _ Gin G' HG') as [vs [-> [Lvs Hvs]]].
  rewrite geval_tup in Hl.
  destruct (gevals (Gin ++ vs) [] (map XGlob (List.seq k k))) as [tv|] eqn:Hev; [| discriminate].
  injection Hl as <-.
  assert (Hjk : (j < k)%nat) by (apply nth_error_Some_length' in Hj; exact Hj).
  destruct (Hvs j (XPrim PArr [GirGen.enc_rows j tys])) as [v' [Hv' Gv]].
  { rewrite nth_error_map, (nth_error_combine' (List.seq 0 k) stys j j tys (nth_error_seq' 0 k j Hjk) Hj).
    reflexivity. }
  assert (HGi : nth_error (Gin ++ firstn j vs) j = Some (raw_rows fs)).
  { rewrite nth_error_app1 by lia. unfold Gin. rewrite nth_error_map, Hf. reflexivity. }
  destruct (enc_def_enc _ j tys fs v' HGi Gv) as [gs [-> Hgs]].
  destruct (GirProof.gevals_nth _ [] _ tv j (XGlob (k + j)) Hev) as [w [Hw Gw]].
  { rewrite nth_error_map, nth_error_seq' by exact Hjk. reflexivity. }
  rewrite Hv in Hw. injection Hw as <-. cbn [geval] in Gw.
  rewrite nth_error_app2 in Gw by lia. replace (k + j - List.length Gin)%nat with j in Gw by lia.
  rewrite Hv' in Gw. injection Gw as <-. exists gs. auto.
Qed.

Lemma split_rels_length : forall rs d, List.length (split_rels rs d) = List.length rs.
Proof.
  induction rs as [|r rs IH]; intros d; cbn [split_rels]; [reflexivity |].
  destruct (take_rel r d) as [a d']. cbn [List.length]. rewrite IH. reflexivity.
Qed.

Lemma row_enc_rows_unique : forall tys fs l1 l2,
  Forall2 (fun vs w => exists gs, row_enc tys vs = Some gs /\ w = GT gs) fs l1 ->
  Forall2 (fun vs w => exists gs, row_enc tys vs = Some gs /\ w = GT gs) fs l2 -> l1 = l2.
Proof.
  intros tys fs l1 l2 H1. revert l2. induction H1 as [|vs w fs l1 [g [Eg ->]] Hr IH]; intros l2 H2;
    inversion H2 as [|vs' w' fs' l2' [g' [Eg' ->]] Hr']; subst; [reflexivity |].
  rewrite Eg in Eg'. injection Eg' as <-. f_equal. exact (IH _ Hr').
Qed.

(** ** The two load obligations, for the library *)

(** The actual load's descriptors, as the trace's [p]/[c] name them. *)
Lemma load_trace_descriptors_lib_b : forall use_ins v q F s st rows top m3 p c,
  load_pre_by (genh_b use_ins) v Lb q -> load_trace q F s st rows top m3 p c ->
  (forall j tys l, nth_error (li_sts q) j = Some tys -> nth_error rows j = Some l ->
     li_hp q <= Z.to_N (p j) /\ Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j) <= top /\
     c j = Z.of_nat (List.length l) /\
     elems (RowOrigin.good
       (origin := rY tab_base (heap_base (List.length (li_sts q))) (mem_bytes (li_mem q)) (li_hp q) (tab_ty tys))
       (tab_ty tys) (mem_bytes (li_mem q)) (li_hp q) (mem_bytes (s_mem s))) (msize (tab_ty tys)) (Z.to_N (p j)) l) /\
  (forall i j ti, (i < j)%nat -> (j < List.length (li_sts q))%nat -> nth_error (li_sts q) i = Some ti ->
     Z.to_N (p i) + msize (tab_ty ti) * Z.to_N (c i) <= Z.to_N (p j)).
Proof.
  intros use_ins v q F s st rows top m3 p c Pre Trace.
  pose proof Pre as (Gen & Sorted & State & Hd & Hm & Hdd & Hmd & Comp & Export & A & Data & Enc & Agree & Bound & Base & Flat).
  destruct Trace as (Run & Load & Rep & Stack & C & Top & Le & Same & Ag & Arrays & Headers).
  destruct (genh_b_shape _ _ _ _ Gen) as (tys0 & stys & Htys & Hstys & Hst & Hrs & Hload & _).
  assert (Lst : List.length stys = List.length (states_of (li_prog q))) by exact (all_some_length' _ _ _ Hstys).
  assert (Hdefs : gp_defs (gk_load (li_gc q)) = map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)])
    (combine (List.seq 0 (List.length stys)) stys)) by (rewrite Hload, Lst; reflexivity).
  assert (Hmain : gp_main (gk_load (li_gc q)) = XTup (map XGlob (List.seq (List.length stys) (List.length stys))))
    by (rewrite Hload, Lst; reflexivity).
  assert (SOk : forall j its, nth_error (li_sts q) j = Some its -> schema_ok its).
  { intros j its Ej. apply schema_ok_flat.
    exact (proj1 (forallb_forall _ _) Flat its (nth_error_In _ _ Ej)). }
  destruct (load_exec_lib (gk_load (li_gc q)) (gk_dump (li_gc q)) (li_sts q)
    (li_module q) (split_rels (gk_states (li_gc q)) (li_state q)) (li_base q) (li_image q) F
    (li_hp q) (li_z1 q) (li_tail q) (li_mem q) (li_entry q) s st stys
    SOk Hdefs Hmain Hd Hm Hdd Hmd (or_introl (proj2 (proj2 (proj2 (genh_b_no_ins _ _ _ _ Gen)))))
    (compile_var_load_shape _ _ _ _ _ _ _ _ _ Comp) Export A Data Enc Agree Bound Base Run)
    as (top' & ptr & cnt & rws & Top' & PerJ & Order).
  assert (Etop : top' = top).
  { rewrite Top in Top'. injection Top' as E. apply N2Z.inj. symmetry. exact E. }
  subst top'.
  assert (LF : List.length (split_rels (gk_states (li_gc q)) (li_state q)) = List.length stys)
    by (rewrite split_rels_length, Hst, Lst; reflexivity).
  unfold genc_load in Load.
  pose proof (load_prog_rows stys (gk_load (li_gc q)) _ _ Hdefs Hmain LF Load) as Sem.
  assert (Desc : forall j tys, nth_error (li_sts q) j = Some tys ->
    Z.to_N (p j) = Z.to_N (ptr j) /\ c j = cnt j).
  { intros j tys Ej. destruct (PerJ j tys Ej) as (_ & H0 & H4 & _).
    destruct (Headers j tys Ej) as (G0 & G4 & _). split; congruence. }
  split.
  - intros j tys l Ej El.
    destruct (PerJ j tys Ej) as (Esj & _ & _ & fs & Efs & Fin).
    destruct (Desc j tys Ej) as [Ep Ec].
    destruct (Sem j tys fs (GA l) Esj Efs ltac:(rewrite nth_error_map, El; reflexivity))
      as (l' & El' & Enc').
    injection El' as <-.
    destruct Fin as (Lo & Hi & Cnt & Copies & Enc2).
    rewrite (row_enc_rows_unique tys fs l (rws j) Enc' Enc2).
    rewrite Ep, Ec. auto.
  - intros i j ti Lt Lj Ei.
    destruct (nth_error (li_sts q) j) as [tj|] eqn:Ej; [| apply nth_error_None in Ej; lia].
    destruct (Desc i ti Ei) as [Epi Eci]. destruct (Desc j tj Ej) as [Epj _].
    rewrite Epi, Eci, Epj. exact (Order i j ti Lt Lj Ei).
Qed.

Lemma load_trace_descriptors_lib : forall v q F s st rows top m3 p c,
  load_pre_by genh v Lb q -> load_trace q F s st rows top m3 p c ->
  (forall j tys l, nth_error (li_sts q) j = Some tys -> nth_error rows j = Some l ->
     li_hp q <= Z.to_N (p j) /\ Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j) <= top /\
     c j = Z.of_nat (List.length l) /\
     elems (RowOrigin.good
       (origin := rY tab_base (heap_base (List.length (li_sts q))) (mem_bytes (li_mem q)) (li_hp q) (tab_ty tys))
       (tab_ty tys) (mem_bytes (li_mem q)) (li_hp q) (mem_bytes (s_mem s))) (msize (tab_ty tys)) (Z.to_N (p j)) l) /\
  (forall i j ti, (i < j)%nat -> (j < List.length (li_sts q))%nat -> nth_error (li_sts q) i = Some ti ->
     Z.to_N (p i) + msize (tab_ty ti) * Z.to_N (c i) <= Z.to_N (p j)).
Proof. exact (load_trace_descriptors_lib_b true). Qed.

(** The two named obligations of [GirWasmCarriedLoadReady.load_genh_b_ready],
    exactly as stated there, for the library [Lb]. *)
Theorem load_copy_provenance_lib_b : forall use_ins v q F s st rows top m3 p c,
  load_pre_by (genh_b use_ins) v Lb q -> load_trace q F s st rows top m3 p c ->
  load_copies (li_sts q) rows (mem_bytes (li_mem q)) m3 (li_hp q) top p c.
Proof.
  intros use_ins v q F s st rows top m3 p c Pre Trace.
  destruct (load_trace_descriptors_lib_b use_ins v q F s st rows top m3 p c Pre Trace) as [Each _].
  pose proof Pre as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Base & _).
  pose proof Trace as (_ & _ & _ & _ & _ & _ & _ & _ & Ag & Arrays & _).
  intros j tys l Ej El.
  destruct (Each j tys l Ej El) as (Lo & Hi & Cnt & Copies).
  split; [exact (fsY_rflat _ _ _ _ _ _ _ (Arrays j tys l Ej El)) |].
  split; [exact Lo |].
  eapply RowOrigin.elems_good_frame; [exact Copies |].
  intros x Hx. symmetry. apply Ag.
  - rewrite Cnt, <- nat_N_Z, N2Z.id in Hi. lia.
  - right. assert (Hb : heap_base (List.length (li_sts q)) <= li_hp q).
    { rewrite Nat2N.inj_add in Bound. lia. }
    lia.
Qed.

Theorem load_copy_provenance_lib : forall v q F s st rows top m3 p c,
  load_pre_by genh v Lb q -> load_trace q F s st rows top m3 p c ->
  load_copies (li_sts q) rows (mem_bytes (li_mem q)) m3 (li_hp q) top p c.
Proof. exact (load_copy_provenance_lib_b true). Qed.

Theorem load_buffer_separation_lib_b : forall use_ins v q F s st rows top m3 p c,
  load_pre_by (genh_b use_ins) v Lb q -> load_trace q F s st rows top m3 p c ->
  load_buffers_separate (li_sts q) p c.
Proof.
  intros use_ins v q F s st rows top m3 p c Pre Trace.
  destruct (load_trace_descriptors_lib_b use_ins v q F s st rows top m3 p c Pre Trace) as [_ Order].
  apply (load_fresh_intervals_separate (li_sts q) p c (fun j => Z.to_N (p j))
    (fun j => match nth_error (li_sts q) j with
              | Some tys => Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j) | None => 0 end)).
  - intros j tys Ej. rewrite Ej. lia.
  - intros i j ti tj Ei Ej Lt. rewrite Ei.
    exact (Order i j ti Lt (nth_error_Some_length' _ _ _ Ej) Ei).
Qed.

Theorem load_buffer_separation_lib : forall v q F s st rows top m3 p c,
  load_pre_by genh v Lb q -> load_trace q F s st rows top m3 p c ->
  load_buffers_separate (li_sts q) p c.
Proof. exact (load_buffer_separation_lib_b true). Qed.

(** [load_genh_b_ready] with both obligations discharged for [Lb], for either
    insertion mode and compiler variant [v]. *)
Definition load_genh_ready_lib_vb (use_ins v : bool) :=
  load_genh_b_ready Lb L_values L_footprints use_ins v
    (load_copy_provenance_lib_b use_ins v) (load_buffer_separation_lib_b use_ins v).

Definition load_genh_ready_lib_v (v : bool) := load_genh_ready_lib_vb true v.

(** [compile_carried]'s. *)
Definition load_genh_ready_lib := load_genh_ready_lib_v false.
Definition load_genh_ready_lib_b (use_ins : bool) := load_genh_ready_lib_vb use_ins false.

End LoadLibrary.

(** ** The concrete library proved_lib (statements as before) *)

Definition proved_schema_ok (_ : list ty) : Prop := True.

Lemma load_trace_descriptors : forall q F s st rows top m3 p c,
  load_pre proved_lib q -> load_trace q F s st rows top m3 p c ->
  (forall j tys l, nth_error (li_sts q) j = Some tys -> nth_error rows j = Some l ->
     li_hp q <= Z.to_N (p j) /\ Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j) <= top /\
     c j = Z.of_nat (List.length l) /\
     elems (RowOrigin.good
       (origin := rY tab_base (heap_base (List.length (li_sts q))) (mem_bytes (li_mem q)) (li_hp q) (tab_ty tys))
       (tab_ty tys) (mem_bytes (li_mem q)) (li_hp q) (mem_bytes (s_mem s))) (msize (tab_ty tys)) (Z.to_N (p j)) l) /\
  (forall i j ti, (i < j)%nat -> (j < List.length (li_sts q))%nat -> nth_error (li_sts q) i = Some ti ->
     Z.to_N (p i) + msize (tab_ty ti) * Z.to_N (c i) <= Z.to_N (p j)).
Proof.
  exact (load_trace_descriptors_lib proved_lib proved_schema_ok (lib_ok_ni_of _ _ proved_lib_ok) (lib_okF_ni_of _ _ proved_lib_okF)
    proved_arr_list_instances (fun _ _ => I) false).
Qed.

Theorem load_exec_proved : forall pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st
    (stys : list (list ty)),
  gp_defs pld = map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)])
    (combine (List.seq 0 (List.length stys)) stys) ->
  gp_main pld = XTup (map XGlob (List.seq (List.length stys) (List.length stys))) ->
  forallb okA (gp_defs pld) = true -> okA (gp_main pld) = true ->
  forallb okA (gp_defs pdm) = true -> okA (gp_main pdm) = true ->
  compile_carried proved_lib pst pld pdm ins sts outs = Some M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: g'') m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts facts b = Some img -> wc_agrees (getm m) b img ->
  N.of_nat (b + List.length img) <= hp -> heap_base (List.length sts) <= N.of_nat b ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: g'') m = ONormal s st ->
  exists top (ptr cnt : nat -> Z) (rws : nat -> list gv),
    nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
    (forall j tys, nth_error sts j = Some tys ->
       nth_error stys j = Some tys /\
       ldN (mem_bytes (s_mem s)) (tab_hdr j) = Z.to_N (ptr j) /\
       ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4 = cnt j /\
       exists fs, nth_error facts j = Some fs /\
         load_final tab_base (heap_base (List.length sts)) (mem_bytes m) hp (mem_bytes (s_mem s))
           top hp tys fs (ptr j) (cnt j) (rws j)) /\
    (forall i j ti, (i < j)%nat -> (j < List.length sts)%nat -> nth_error sts i = Some ti ->
       Z.to_N (ptr i) + msize (tab_ty ti) * Z.to_N (cnt i) <= Z.to_N (ptr j)).
Proof.
  intros pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st stys Hdefs Hmain Hd Hm Hdd Hmd Hc.
  exact (load_exec_lib proved_lib proved_schema_ok (lib_ok_ni_of _ _ proved_lib_ok) (lib_okF_ni_of _ _ proved_lib_okF)
    proved_arr_list_instances pld pdm sts M facts b img F hp z1 g'' m k s st stys
    (fun _ _ _ => I) Hdefs Hmain Hd Hm Hdd Hmd (or_intror (fun _ _ => eq_refl)) (compile_carried_load_shape _ _ _ _ _ _ _ _ Hc)).
Qed.

Theorem load_copy_provenance_proved : forall q F s st rows top m3 p c,
  load_pre proved_lib q -> load_trace q F s st rows top m3 p c ->
  load_copies (li_sts q) rows (mem_bytes (li_mem q)) m3 (li_hp q) top p c.
Proof.
  exact (load_copy_provenance_lib proved_lib proved_schema_ok (lib_ok_ni_of _ _ proved_lib_ok) (lib_okF_ni_of _ _ proved_lib_okF)
    proved_arr_list_instances (fun _ _ => I) false).
Qed.

Theorem load_buffer_separation_proved : forall q F s st rows top m3 p c,
  load_pre proved_lib q -> load_trace q F s st rows top m3 p c ->
  load_buffers_separate (li_sts q) p c.
Proof.
  exact (load_buffer_separation_lib proved_lib proved_schema_ok (lib_ok_ni_of _ _ proved_lib_ok) (lib_okF_ni_of _ _ proved_lib_okF)
    proved_arr_list_instances (fun _ _ => I) false).
Qed.

(** [load_genh_ready] with both obligations discharged: the executable load
    establishes the recurrent carried invariant, for proved_lib, with no
    remaining premise. *)
Definition load_genh_ready_proved :=
  load_genh_ready proved_lib (lib_ok_ni_of _ _ proved_lib_ok) (lib_okF_ni_of _ _ proved_lib_okF) false
    load_copy_provenance_proved load_buffer_separation_proved.

Check load_genh_ready_proved.
Timeout 300 Print Assumptions load_genh_ready_lib.
Timeout 300 Print Assumptions load_genh_ready_lib_v.
Timeout 300 Print Assumptions load_trace_descriptors.
Timeout 300 Print Assumptions load_copy_provenance_proved.
Timeout 300 Print Assumptions load_buffer_separation_proved.
Timeout 300 Print Assumptions load_genh_ready_proved.
