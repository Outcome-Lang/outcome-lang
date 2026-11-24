(** * genw's definitions' provenance: each next table (#257)

    Over the step's definitions ([GirWasmSkipWOuter]'s Section Outer: the
    definitions run from [s0], the state after the carried prologue, to
    [sd]), [GirWasmSkipWGen]'s shapes give each next table's [tout]: where
    its array comes from (the carried table's rows, or born during one of
    a set of definitions):

    - [st_tout]: a state relation's, born in its skip tuple or its encoded
      table ([GirWasmSkipWOuter.state_tout]);
    - [hd_tout]: a cached head's, born in its stratum's skip tuple or its
      encoded table ([heads_tout] for a plain stratum, [skip_proj_tout]
      with [GirWasmSkipWRec.rec_then] for a recursive one);
    - [fl_tout]: the flags row's, born in its own definition.

    The encoded tables' types come from [GirWasmSkipWTy]. Then each
    table's footprint at the end ([tab_fpre]) and any two tables apart
    ([tabs_apart]: different owners by [tout_apart], two heads of one skip
    tuple by [heads_same]); and the composition,
    [step_prefix_tables_w_proved]: [GirWasmEndToEndW]'s former Section
    hypothesis, for every step input [step_pre_w] admits. Closed. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirProof GirGen GirFrame GirSkip GirSkipW
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot GirWasmWrites
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedStateAlloc GirWasmPrimAll GirWasmCarriedStateful
  WasmLib WasmLibStFoot GirWasmFootSim GirWasmRFoot GirWasmRFootSim GirWasmRFootAll
  GirWasmSkipWProv GirWasmBirth GirWasmCarriedStateShape WasmLibStRAll GirWasmBorn
  GirWasmPipe GirWasmPipeT GirWasmPipeV GirWasmCarriedSuffixTab GirWasmSkipWTables
  GirWasmSkipWOuter GirWasmBornLoop GirWasmSkipWRec GirWasmBornApart GirWasmSkipWApart
  GirWasmSkipWGen GirWasmSkipWTy GirWasmCarriedStep GirWasmCarriedSuffixView GirWasmSkipWStep GirWasmSkipWCarried
  GirWasmSkipWOut GirWasmCarriedLoad GirWasmCarriedLoadReady GirWasmCarriedCounts GirWasmCarriedLoadClose GirWasmTick
  GirWasmCarriedProvedStep GirWasmCarriedStepObl.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Section Defs.
Variables (db : N) (M : wmodule) (F : nat) (cE : cst) (ds : list ge) (Gs0 : list (gty * nat)) (G0 : list gv)
  (c0 : cst) (Gsf : list (gty * nat)) (code : list instr) (cf : cst) (s0 sd : state) (h0 hd : N) (Gf : list gv).
Hypothesis Good : forallb okA ds = true.
Hypothesis Comp : cdefs proved_lib_st db Gs0 ds c0 = Some (Gsf, code, cf).
Hypothesis Ext : ext cf cE.
Hypothesis Inv0 : minv proved_lib_st db M cE Gs0 [] G0 [] (List.length (c_locals c0)) h0 s0.
Hypothesis Run : seq (step M (exec F M)) code s0 [] = ONormal sd [].
Hypothesis RD : run_defs G0 ds = Some Gf.
Hypothesis InvF : minv proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.

(** The globals before the definitions: the inputs, then the carried tables. *)
Variables (n : nat) (sts : list (list ty)).
Hypothesis LGs0 : List.length Gs0 = (n + List.length sts)%nat.
Hypothesis Ins : forall r, (r < n)%nat -> exists its lr, nth_error Gs0 r = Some (YV (YRaw its), lr).
Hypothesis Cars : forall k tk, nth_error sts k = Some tk -> exists kk,
  nth_error Gs0 (n + k) = Some (YRef (tab_ty tk), kk) /\
  nth_error (s_locals s0) kk = Some (V32 (Z.of_N (tab_hdr k))) /\ tab_hdr k + 16 <= h0.
Hypothesis Flat : forall k tk, nth_error sts k = Some tk -> forallb flat_col tk = true.

Local Notation otout := (tout db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0).

Lemma gsf_pre : forall g, (g < List.length Gs0)%nat -> nth_error Gsf g = nth_error Gs0 g.
Proof.
  intros g Hg. destruct (cdefs_prefix _ _ _ _ _ _ _ _ Comp) as [more ->]. apply nth_error_app1. exact Hg.
Qed.

Lemma env_pre : forall j g, (g < List.length Gs0)%nat ->
  nth_error (firstn (List.length Gs0 + j) Gsf) g = nth_error Gs0 g.
Proof.
  intros j g Hg. rewrite nth_error_firstn. destruct (Nat.ltb g (List.length Gs0 + j)) eqn:E;
    [| apply PeanoNat.Nat.ltb_ge in E; lia]. exact (gsf_pre g Hg).
Qed.

(** A view's global is an array. *)
Lemma view_glob_ty : forall j i, nth_error ds j = Some (view i) ->
  exists te kg, nth_error Gsf (List.length Gs0 + j) = Some (YA te, kg).
Proof.
  intros j i Ej. destruct (cdefs_env _ _ _ _ _ _ _ _ _ _ Comp Ej) as (ci & t & ce & c1 & k & Ec & Et).
  destruct (view_type proved_lib_st proved_lib_st_arr_type _ _ _ _ _ _ _ _ Ec) as [y ->]. eauto.
Qed.

(** A table pipeline over one carried table: the encoded state table. *)
Lemma enc_st_tsf : forall r gk ts, tsf [gk; gk] (XMatchL (XGlob r) (XGlob gk)
    (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob gk]; enc_rows r ts]])).
Proof.
  intros r gk ts. change [gk; gk] with ([gk] ++ [gk]).
  apply tsf_matchl; [reflexivity | apply tsf_glob |]. apply tsf_arr.
  exact (vsf_merge [gk] false ts (XPrim PToList [XGlob gk]) (enc_rows r ts) (vsf_tolist gk) eq_refl).
Qed.

(** ** A state relation's next table *)

Lemma st_tout : forall k ji r tk li pt ct,
  st_shape (List.length Gs0) n ds k ji r -> nth_error sts k = Some tk ->
  nth_error Gsf (List.length Gs0 + ji) = Some (YA (tab_ty tk), li) -> lslice (s_locals sd) li 2 = [V32 pt; V32 ct] ->
  exists jb, nth_error ds ji = Some (XProj 3 0 (XGlob (List.length Gs0 + jb))) /\ (n <= jb)%nat /\
    otout (fun j => j = jb \/ j = r) k tk pt ct.
Proof.
  intros k ji r tk li pt ct (jb & jc & jn & gd & dsi & dN & ad & dl & E1 & L1 & E2 & L2 & E3 & E4 & Lr & Ln & [ts Enc] & Alt)
    Ek Eti Wi.
  exists jb. split; [exact E1 |]. split; [exact Ln |].
  destruct (Cars k tk Ek) as (kk & Egk & Slot & Hdr).
  assert (Lk : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
  destruct (cdefs_env _ _ _ _ _ _ _ _ _ _ Comp Enc) as (ci & tT & ce & c1 & kT & EcT & EtT).
  destruct (Ins r Lr) as (its & lr & Er).
  assert (TT : tT = YA (tab_ty tk)).
  { apply (enc_st_ty db (firstn (List.length Gs0 + r) Gsf) [] r (n + k) ts its lr (map ty_gty tk) kk ci tT ce c1).
    - rewrite env_pre by lia. exact Er.
    - rewrite env_pre by lia. exact Egk.
    - exact (tab_ty_flat_cols' _ (Flat k tk Ek)).
    - exact EcT. }
  subst tT.
  assert (Fk : forallb flat_col tk = true) by exact (Flat k tk Ek).
  assert (Wk : forall J, otout J k tk pt ct -> (forall j, J j -> j = jb \/ j = r) -> otout (fun j => j = jb \/ j = r) k tk pt ct)
    by (intros J T W; exact (tout_weaken _ _ _ _ _ _ _ _ _ _ _ _ _ J _ k tk pt ct W T)).
  apply (Wk (fun j => j = jb \/ (List.length Gs0 + j)%nat = (List.length Gs0 + r)%nat)); [| intros j [H | H]; [left | right]; lia].
  destruct Alt as [(gsT & PT & AT) | Hh].
  - apply (state_tout db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 hd Gf Good Comp Ext Inv0 Run RD InvF
      ji jb jc jn 3%nat gd dsi dN ad dl (n + k)%nat kk k tk li pt ct (List.length Gs0 + r)%nat kT (XMatchL (XGlob r) (XGlob (n + k)%nat) (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob (n + k)%nat]; enc_rows r ts]])) gsT [(n + k)%nat; (n + k)%nat]
      E1 L1 E2 L2 E3 E4); try assumption; try lia.
    left. split; [exact PT |]. split; [exact AT |]. split; [lia |]. split; [exact EtT |].
    split; [replace (List.length Gs0 + r - List.length Gs0)%nat with r by lia; exact Enc |].
    split; [apply enc_st_tsf | repeat constructor].
  - apply (state_tout db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 hd Gf Good Comp Ext Inv0 Run RD InvF
      ji jb jc jn 3%nat gd dsi dN ad dl (n + k)%nat kk k tk li pt ct (List.length Gs0 + r)%nat kT (XGlob 0) [] [(n + k)%nat; (n + k)%nat]
      E1 L1 E2 L2 E3 E4); try assumption; try lia.
    right. exact Hh.
Qed.


(** ** A cached head's next table *)

(** The head's encoded table: a list of its input's rows made an array,
    of the carried table's type when its columns are. *)
Lemma enc_hd_glob : forall r ts tk, enc_hd ds r ts -> (r < n)%nat -> map ty_gty ts = map ty_gty tk ->
  exists kT, nth_error Gsf (List.length Gs0 + r) = Some (YA (tab_ty tk), kT).
Proof.
  intros r ts tk Enc Lr Ets.
  destruct (cdefs_env _ _ _ _ _ _ _ _ _ _ Comp Enc) as (ci & tT & ce & c1 & kT & EcT & EtT).
  destruct (Ins r Lr) as (its & lr & Er).
  rewrite (enc_hd_ty proved_lib_st db _ [] r ts its lr ci tT ce c1 parr_list_inst
    ltac:(rewrite env_pre by lia; exact Er) EcT) in EtT.
  exists kT. unfold tab_ty. rewrite <- Ets. exact EtT.
Qed.

(** The encoded table's own provenance: born in its definition. *)
Lemma enc_hd_tout : forall r ts tk k kT, enc_hd ds r ts -> (r < n)%nat -> forallb flat_col tk = true ->
  nth_error Gsf (List.length Gs0 + r) = Some (YA (tab_ty tk), kT) ->
  forall p c, lslice (s_locals sd) kT 2 = [V32 p; V32 c] -> otout (fun j => j = r) k tk p c.
Proof.
  intros r ts tk k kT Enc Lr Fl ET p c Wp.
  destruct (Ins r Lr) as (its & lr & Er).
  apply (parr_list_tout db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 hd Gf Good Comp Ext Inv0 Run RD InvF
    r (enc_rows r ts) tk kT p c k Enc); [| exact Fl | exact ET | exact Wp].
  intros Gs1 c1 t ce ci Pre Ce. right. exists (YT (map ty_gty ts)).
  apply (enc_rows_ty proved_lib_st db Gs1 [] r ts its lr c1 t ce ci ltac:(rewrite Pre by lia; rewrite gsf_pre by lia; exact Er) Ce).
Qed.

Lemma hd_tout : forall k ji r ts tk li pt ct,
  hd_shape (List.length Gs0) n ds k ji r ts -> nth_error sts k = Some tk -> map ty_gty ts = map ty_gty tk ->
  nth_error Gsf (List.length Gs0 + ji) = Some (YA (tab_ty tk), li) -> lslice (s_locals sd) li 2 = [V32 pt; V32 ct] ->
  exists nh idx jb, nth_error ds ji = Some (XProj nh idx (XGlob (List.length Gs0 + jb))) /\ (n <= jb)%nat /\
    otout (fun j => j = r \/ j = jb) k tk pt ct.
Proof.
  intros k ji r ts tk li pt ct (jb & nh & idx & gd & dsi & Ts & Cs & E1 & L1 & E2 & E3 & L3 & E4 & HCs & Lr & Ln & Enc & K & LTs)
    Ek Ets Eti Wi.
  exists nh, idx, jb. split; [exact E1 |]. split; [exact Ln |].
  destruct (Cars k tk Ek) as (kk & Egk & Slot & Hdr).
  assert (Lk : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
  assert (Fk : forallb flat_col tk = true) by exact (Flat k tk Ek).
  destruct (enc_hd_glob r ts tk Enc Lr Ets) as [kT ET].
  pose proof (enc_hd_tout r ts tk k kT Enc Lr Fk ET) as HT.
  assert (HCs' : forall g, In g Cs -> (g < List.length Gs0 + jb)%nat /\ exists te kg, nth_error Gsf g = Some (YA te, kg)).
  { intros g Hg. destruct (HCs g Hg) as (k' & -> & Lk' & Ev). split; [lia |].
    exact (view_glob_ty _ _ Ev). }
  destruct K as [(ETs & (dN & EdN & PT) & _) | (kr & tss & tabs & news & news1 & fuel & projs & ts_idx &
                                                  Edsi & Ltabs & Ltss & Lidx & Etab & Etss & Eproj & ETs)].
  - exact (heads_tout db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 hd Gf Good Comp Ext Inv0 Run RD InvF
      (fun j => j = r) ji jb (n + k)%nat idx nh idx gd dsi dN Ts Cs (n + k)%nat kk k tk li pt ct (List.length Gs0 + r)%nat kT
      E1 L1 E2 ETs E3 HCs' L3 E4 EdN PT ltac:(lia) ET
      HT
      ltac:(lia) Egk Slot Hdr Fk Eti Wi).
  - subst dsi.
    assert (GdR : forallb okA (rec_ds kr tss tabs news news1 fuel projs (List.length Gs0 + jb)) = true).
    { rewrite forallb_forall in Good. pose proof (Good _ (nth_error_In _ _ E2)) as G2.
      cbn [okA] in G2. apply andb_true_iff in G2 as [G2 _]. apply andb_true_iff in G2 as [_ G2].
      exact (proj1 (glets_okA _ _ G2)). }
    exact (skip_proj_tout db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 hd Gf Good Comp Ext Inv0 Run RD InvF
      (fun j => j = r) ji jb (n + k)%nat nh idx gd _ Ts Cs (n + k)%nat kk k tk li pt ct (List.length Gs0 + r)%nat kT
      E1 L1 E2 E3 HCs' L3 E4 ltac:(lia) ET
      HT
      (fun c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v off LG Pre Ce X I R Ar Ev Rv Eo TA JT =>
         rec_then db M F cE kr tss tabs news news1 fuel projs idx (List.length Gs0 + r)%nat tk kT ts_idx Ts
           (List.length Gs0 + jb)%nat Ltabs Ltss Lidx Etab Etss Eproj ETs GdR Fk
           c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v off LG ltac:(rewrite Pre by lia; exact ET) Ce X I R Ar Ev Rv Eo TA JT)
      ltac:(lia) Egk Slot Hdr Fk Eti Wi).
Qed.

(** ** The flags row *)

Lemma fl_tout : forall jf k tk li pt ct, fl_shape ds jf -> forallb flat_col tk = true ->
  nth_error Gsf (List.length Gs0 + jf) = Some (YA (tab_ty tk), li) -> lslice (s_locals sd) li 2 = [V32 pt; V32 ct] ->
  otout (fun j => j = jf) k tk pt ct.
Proof.
  intros jf k tk li pt ct (_ & fs & Ef) Fl Etf Wf.
  apply (parr_list_tout db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 hd Gf Good Comp Ext Inv0 Run RD InvF
    jf (XCons (XTup fs) XNil) tk li pt ct k Ef); [| exact Fl | exact Etf | exact Wf].
  intros Gs1 c1 t ce ci _ Ce. remember (XTup fs) as tf eqn:Etf0. cbn [cexp] in Ce.
  destruct (cexp proved_lib_st db Gs1 [] tf c1) as [[[th ch] c2]|]; [| discriminate].
  cbn [obind cexp elem] in Ce. destruct (join th YBot) as [te|]; [| discriminate].
  destruct (mk_cell te c2). injection Ce as <- _ _. right. eauto.
Qed.


(** ** The carried tables at the definitions' end

    Their rows (a header's pointer and count at [sd]) are apart from each
    other's, and avoided by everything at the definitions' start. *)
Definition chi (m : N -> byte) (k : nat) (tk : list ty) : N :=
  ldN m (tab_hdr k) + msize (tab_ty tk) * Z.to_N (ld m (tab_hdr k + 4) 4).

Hypothesis CarSep : forall k k' tk tk', k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
  iapart (ldN (mem_bytes (s_mem sd)) (tab_hdr k)) (chi (mem_bytes (s_mem sd)) k tk)
         (ldN (mem_bytes (s_mem sd)) (tab_hdr k')) (chi (mem_bytes (s_mem sd)) k' tk').
Hypothesis CarPre : forall k tk, nth_error sts k = Some tk ->
  fpreR (ldN (mem_bytes (s_mem sd)) (tab_hdr k)) (chi (mem_bytes (s_mem sd)) k tk)
    proved_lib_st db M cE Gs0 [] G0 [] (List.length (c_locals c0)) h0 s0.

Lemma cap_carried : forall m k tk pt ct, Z.to_N pt = ldN m (tab_hdr k) -> ct = ld m (tab_hdr k + 4) 4 ->
  cap_hi tk pt ct = chi m k tk.
Proof. intros m k tk pt ct E1 E2. unfold cap_hi, chi. rewrite E1, E2. reflexivity. Qed.

Lemma tab_fpre : forall J k tk pt ct, nth_error sts k = Some tk -> otout J k tk pt ct ->
  ((Z.to_N pt = ldN (mem_bytes (s_mem sd)) (tab_hdr k) /\ ct = ld (mem_bytes (s_mem sd)) (tab_hdr k + 4) 4) \/
   h0 <= Z.to_N pt) /\
  fpreR (Z.to_N pt) (cap_hi tk pt ct) proved_lib_st db M cE Gsf [] Gf [] (List.length (c_locals cf)) hd sd.
Proof.
  intros J k tk pt ct Ek T.
  apply (tout_fpreR db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 hd Gf Good Comp Ext Inv0 Run RD InvF J k tk pt ct T).
  intros [E1 E2]. rewrite E1, (cap_carried _ _ _ _ _ E1 E2). exact (CarPre k tk Ek).
Qed.

(** Two tables of different owners are apart. *)
Lemma tout_apart' : forall (J J' : nat -> Prop) k k' tk tk' pt ct pt' ct', k <> k' ->
  nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
  otout J k tk pt ct -> otout J' k' tk' pt' ct' -> (forall j, J j -> J' j -> False) ->
  iapart (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct').
Proof.
  intros J J' k k' tk tk' pt ct pt' ct' Nk Ek Ek' T T' Dis.
  apply (tout_apart db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0 hd Gf Good Ext Inv0 RD InvF J J' k k' tk tk' pt ct pt' ct'
    T T' Dis).
  - intros [E1 E2] [E1' E2']. rewrite E1, E1', (cap_carried _ _ _ _ _ E1 E2), (cap_carried _ _ _ _ _ E1' E2').
    exact (CarSep k k' tk tk' Nk Ek Ek').
  - intros [E1 E2]. rewrite (cap_carried _ _ _ _ _ E1 E2). exact (proj1 (proj2 (CarPre k tk Ek))).
  - intros [E1 E2]. rewrite (cap_carried _ _ _ _ _ E1 E2). exact (proj1 (proj2 (CarPre k' tk' Ek'))).
Qed.

(** A view's slot at the end: its carried table's header's pointer and count. *)
Lemma view_words : forall k tk jc, nth_error sts k = Some tk -> nth_error ds jc = Some (view (n + k)) ->
  exists kC, nth_error Gsf (List.length Gs0 + jc) = Some (YA (tab_ty tk), kC) /\
    lslice (s_locals sd) kC 2 = [V32 (ld (mem_bytes (s_mem sd)) (tab_hdr k) 4); V32 (ld (mem_bytes (s_mem sd)) (tab_hdr k + 4) 4)].
Proof.
  intros k tk jc Ek Ec.
  destruct (Cars k tk Ek) as (kk & Egk & Slot & Hdr).
  assert (Lk : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
  destruct (dev_exists db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 Good Comp Ext Inv0 Run jc _ Ec)
    as (Gs1c & c1c & G1c & s1c & h1c & tc & cdc & c2c & s2c & h2c & wsc & vc & Devc).
  pose proof (dev_final db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0 hd Gf Good Ext Inv0 RD InvF _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc)
    as (_ & _ & EGsc & _ & _ & _ & Wsc & _).
  destruct (dev_parts db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc)
    as (Compc & X2c & Inv1c & Runc & Gr1c & Evc & Rvc & Gr0c).
  destruct (view_run db Gs1c (n + k)%nat (tab_ty tk) kk c1c tc cdc c2c M F cE G1c s1c h1c s2c wsc
    ltac:(rewrite (dev_gs0 db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc (n + k)%nat ltac:(lia));
          exact Egk) Compc X2c Inv1c Runc)
    as (-> & _ & pc & Spc & Ewsc).
  assert (Epc : pc = Z.of_N (tab_hdr k)).
  { pose proof Inv0 as (_ & _ & _ & _ & _ & _ & BG0 & _).
    unfold mbound in BG0. rewrite Forall_forall in BG0. pose proof (BG0 _ (nth_error_In _ _ Egk)) as B0. cbn [fst snd] in B0.
    change (nflat (YRef (tab_ty tk))) with 1%nat in B0.
    destruct Gr0c as (Fr0c & _ & _ & _).
    rewrite (lslice_frame _ _ _ _ _ Fr0c B0), (lslice_one _ _ _ Slot) in Spc. injection Spc as <-. reflexivity. }
  subst pc. rewrite N2Z.id in Ewsc.
  destruct Gr0c as (_ & _ & _ & [_ Le0c]).
  exists (List.length (c_locals c2c)). split; [exact EGsc |].
  change (nflat (YA (tab_ty tk))) with 2%nat in Wsc. rewrite Wsc, Ewsc.
  assert (Hm : forall x, (tab_hdr k <= x < tab_hdr k + 8) -> mem_bytes (s_mem s1c) x = mem_bytes (s_mem sd) x)
    by (intros x Hx; apply (dev_mem1 db M F cE ds Gs0 G0 c0 Gsf cf s0 sd h0 hd Gf Good Ext Inv0 RD InvF _ _ _ _ _ _ _ _ _ _ _ _ _ _ Devc); lia).
  f_equal; [| f_equal]; f_equal; apply ld_ext; intros x Hx; apply Hm; lia.
Qed.

(** ** Owners: the definitions a next table may be born in *)

Variables (kst : nat) (hts : list (list ty)) (rf : nat -> nat) (gl : list nat).
Hypothesis Lgl : List.length gl = List.length sts.
Hypothesis Lsts : List.length sts = (kst + List.length hts + 1)%nat.
Hypothesis StS : forall k, (k < kst)%nat -> exists ji, nth_error gl k = Some (List.length Gs0 + ji)%nat /\
  st_shape (List.length Gs0) n ds k ji (rf k).
Hypothesis HdS : forall i ts, nth_error hts i = Some ts -> exists ji, nth_error gl (kst + i) = Some (List.length Gs0 + ji)%nat /\
  hd_shape (List.length Gs0) n ds (kst + i) ji (rf (kst + i)) ts /\
  (forall tk, nth_error sts (kst + i) = Some tk -> map ty_gty ts = map ty_gty tk).
Hypothesis FlS : exists jf, nth_error gl (kst + List.length hts) = Some (List.length Gs0 + jf)%nat /\ fl_shape ds jf.
Hypothesis Inj : forall k k', (k < kst + List.length hts)%nat -> (k' < kst + List.length hts)%nat -> rf k = rf k' -> k = k'.

Lemma jf_last : forall jf ji e, fl_shape ds jf -> nth_error ds ji = Some e -> (forall a, e <> XPrim PArr a) -> (ji < jf)%nat.
Proof.
  intros jf ji e (Ljf & fs & Ef) Ej Ne.
  assert (L : (ji < List.length ds)%nat) by (apply nth_error_Some; congruence).
  destruct (PeanoNat.Nat.eq_dec ji jf) as [-> | N]; [| lia].
  rewrite Ef in Ej. injection Ej as Ee. exfalso. exact (Ne _ (eq_sym Ee)).
Qed.

Lemma tab_owner : forall k tk gk li pt ct, nth_error sts k = Some tk -> nth_error gl k = Some gk ->
  nth_error Gsf gk = Some (YA (tab_ty tk), li) -> lslice (s_locals sd) li 2 = [V32 pt; V32 ct] ->
  exists A R, otout (fun j => j = A \/ j = R) k tk pt ct /\
    (((k < kst + List.length hts)%nat /\ R = rf k /\ (R < n)%nat /\ (n <= A)%nat /\ (S A < List.length ds)%nat /\
       exists ji nh idx, gk = (List.length Gs0 + ji)%nat /\ nth_error ds ji = Some (XProj nh idx (XGlob (List.length Gs0 + A)))) \/
     (k = kst + List.length hts /\ R = A /\ S A = List.length ds)%nat).
Proof.
  intros k tk gk li pt ct Ek Egk Etk Wk.
  destruct FlS as (jf & Ejf & Fs).
  assert (Lk : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
  destruct (PeanoNat.Nat.lt_ge_cases k kst) as [Ls | Ls].
  - destruct (StS k Ls) as (ji & Egl & Sh). rewrite Egl in Egk. injection Egk as <-.
    pose proof Sh as (jb0 & _ & _ & _ & _ & _ & _ & _ & _ & L1 & _ & _ & _ & _ & Lr & _).
    destruct (st_tout k ji (rf k) tk li pt ct Sh Ek Etk Wk) as (jb & E1 & Ln & T).
    exists jb, (rf k). split; [exact T |]. left.
    assert (Ji : (ji < jf)%nat) by (apply (jf_last jf ji _ Fs E1); discriminate).
    pose proof Sh as (jb1 & _ & _ & _ & _ & _ & _ & _ & E1' & L1' & _).
    rewrite E1 in E1'. injection E1' as Eb. assert (jb1 = jb) by lia. subst jb1.
    destruct Fs as [Ljf _]. split; [lia |]. split; [reflexivity |]. split; [exact Lr |]. split; [exact Ln |].
    split; [lia |]. exists ji, 3%nat, 0%nat. split; [reflexivity | exact E1].
  - destruct (PeanoNat.Nat.lt_ge_cases k (kst + List.length hts)) as [Lh | Lh].
    + destruct (nth_error hts (k - kst)) as [ts|] eqn:Ets; [| apply nth_error_None in Ets; lia].
      destruct (HdS (k - kst) ts Ets) as (ji & Egl & Sh & Tys).
      replace (kst + (k - kst))%nat with k in Egl, Sh, Tys by lia.
      rewrite Egl in Egk. injection Egk as <-.
      pose proof Sh as (jb1 & nh1 & idx1 & _ & _ & _ & _ & E1' & L1' & _ & _ & _ & _ & _ & Lr & _).
      destruct (hd_tout k ji (rf k) ts tk li pt ct Sh Ek (Tys tk Ek) Etk Wk) as (nh & idx & jb & E1 & Ln & T).
      exists jb, (rf k). split; [eapply tout_weaken; [| exact T]; intros j [H | H]; [right | left]; exact H |].
      left. assert (Ji : (ji < jf)%nat) by (apply (jf_last jf ji _ Fs E1); discriminate).
      rewrite E1 in E1'. injection E1' as _ _ Eb. assert (jb1 = jb) by lia. subst jb1.
      destruct Fs as [Ljf _]. split; [lia |]. split; [reflexivity |]. split; [exact Lr |]. split; [exact Ln |].
      split; [lia |]. exists ji, nh, idx. split; [reflexivity | exact E1].
    + assert (Ek' : k = (kst + List.length hts)%nat) by lia. subst k.
      rewrite Ejf in Egk. injection Egk as <-.
      pose proof (fl_tout jf (kst + List.length hts)%nat tk li pt ct Fs (Flat _ tk Ek) Etk Wk) as T.
      exists jf, jf. split; [eapply tout_weaken; [| exact T]; intros j H; left; exact H |].
      right. destruct Fs as [Ljf _]. lia.
Qed.


(** ** Two heads of one stratum *)

(** A table global's words at the end: a pointer and a count. *)
Lemma glob_words : forall g te kg, nth_error Gsf g = Some (YA te, kg) ->
  exists p c, lslice (s_locals sd) kg 2 = [V32 p; V32 c].
Proof.
  intros g te kg Eg. pose proof InvF as (_ & _ & _ & _ & Env & _).
  destruct (menv_nth _ _ _ _ _ _ _ Env Eg) as (v & _ & Rg). unfold gloc in Rg. cbn [fst snd] in Rg.
  destruct (rflat_YA _ _ _ _ _ Rg) as (p & c & l & E & _). change (nflat (YA te)) with 2%nat in E. eauto.
Qed.

(** Two encoded head tables are apart, at any state whose slots are the end's. *)
Lemma encs_apart : forall k k' tk tk' r r' ts ts' kT kT' (ls : list val), k <> k' -> r <> r' ->
  nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
  enc_hd ds r ts -> enc_hd ds r' ts' -> (r < n)%nat -> (r' < n)%nat ->
  nth_error Gsf (List.length Gs0 + r) = Some (YA (tab_ty tk), kT) ->
  nth_error Gsf (List.length Gs0 + r') = Some (YA (tab_ty tk'), kT') ->
  lslice ls kT 2 = lslice (s_locals sd) kT 2 -> lslice ls kT' 2 = lslice (s_locals sd) kT' 2 ->
  iapart (rlo (lslice ls kT 2)) (rhi (msize (tab_ty tk)) (lslice ls kT 2))
    (rlo (lslice ls kT' 2)) (rhi (msize (tab_ty tk')) (lslice ls kT' 2)).
Proof.
  intros k k' tk tk' r r' ts ts' kT kT' ls Nk Nr Ek Ek' Enc Enc' Lr Lr' ET ET' S1 S2.
  rewrite S1, S2.
  destruct (glob_words _ _ _ ET) as (p & c & W). destruct (glob_words _ _ _ ET') as (p' & c' & W').
  rewrite W, W'. cbn [rlo rhi]. fold (cap_hi tk p c). fold (cap_hi tk' p' c').
  apply (tout_apart' (fun j => j = r) (fun j => j = r') k k' tk tk' p c p' c' Nk Ek Ek'
    (enc_hd_tout r ts tk k kT Enc Lr (Flat k tk Ek) ET p c W)
    (enc_hd_tout r' ts' tk' k' kT' Enc' Lr' (Flat k' tk' Ek') ET' p' c' W')).
  intros j -> ->. exact (Nr eq_refl).
Qed.

Lemma glets_tup_glob_inj : forall dsi dsi' Ts Ts', glets dsi (XTup (map XGlob Ts)) = glets dsi' (XTup (map XGlob Ts')) ->
  dsi = dsi' /\ Ts = Ts'.
Proof.
  intros dsi dsi' Ts Ts' E. destruct (glets_tup_inj _ _ _ _ E) as [-> E2]. split; [reflexivity |].
  exact (map_XGlob_inj _ _ E2).
Qed.

Lemma rec_not_plain : forall kr tss tabs news news1 fuel projs g,
  Forall (fun d => exists e, d = XPrim PArr [e]) (rec_ds kr tss tabs news news1 fuel projs g) -> False.
Proof.
  intros kr tss tabs news news1 fuel projs g H. unfold rec_ds in H.
  inversion H as [| ? ? _ H2]; subst. inversion H2 as [| ? ? (e & Ee) _]; subst. discriminate Ee.
Qed.

Lemma heads_same : forall k k' tk tk' ji ji' r r' ts ts' li li' pt ct pt' ct' A nh idx nh' idx',
  k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' -> r <> r' ->
  hd_shape (List.length Gs0) n ds k ji r ts -> hd_shape (List.length Gs0) n ds k' ji' r' ts' ->
  map ty_gty ts = map ty_gty tk -> map ty_gty ts' = map ty_gty tk' ->
  nth_error ds ji = Some (XProj nh idx (XGlob (List.length Gs0 + A))) ->
  nth_error ds ji' = Some (XProj nh' idx' (XGlob (List.length Gs0 + A))) ->
  nth_error Gsf (List.length Gs0 + ji) = Some (YA (tab_ty tk), li) ->
  nth_error Gsf (List.length Gs0 + ji') = Some (YA (tab_ty tk'), li') ->
  lslice (s_locals sd) li 2 = [V32 pt; V32 ct] -> lslice (s_locals sd) li' 2 = [V32 pt'; V32 ct'] ->
  iapart (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct').
Proof.
  intros k k' tk tk' ji ji' r r' ts ts' li li' pt ct pt' ct' A nh0 idx0 nh0' idx0' Nk Ek Ek' Nr
    (jb & nh & idx & gd & dsi & Ts & Cs & E1 & L1 & E2 & E3 & L3 & E4 & HCs & Lr & Ln & Enc & K & LTs)
    (jb' & nh' & idx' & gd' & dsi' & Ts' & Cs' & E1' & L1' & E2' & E3' & L3' & E4' & HCs' & Lr' & Ln' & Enc' & K' & LTs')
    Tys Tys' EA EA' Eti Eti' Wi Wi'.
  rewrite E1 in EA. injection EA as <- <- EbA. assert (jb = A) by lia. subst jb. clear EbA.
  rewrite E1' in EA'. injection EA' as <- <- EbA. assert (jb' = A) by lia. subst jb'. clear EbA.
  rewrite E2 in E2'. injection E2' as <- Eg Ec.
  destruct (glets_tup_glob_inj _ _ _ _ Eg) as [<- <-]. apply map_XGlob_inj in Ec. subst Cs'.
  assert (Ni : idx <> idx') by (intros ->; rewrite E3 in E3'; injection E3' as Ek2; apply Nk; lia).
  destruct (Cars k tk Ek) as (kk & _ & _ & _). destruct (Cars k' tk' Ek') as (kk' & _ & _ & _).
  destruct (view_words k tk (n + k)%nat Ek E4) as (kC & EgC & WC).
  destruct (view_words k' tk' (n + k')%nat Ek' E4') as (kC' & EgC' & WC').
  destruct (enc_hd_glob r ts tk Enc Lr Tys) as [kT ET].
  destruct (enc_hd_glob r' ts' tk' Enc' Lr' Tys') as [kT' ET'].
  assert (HCsA : forall g, In g Cs -> (g < List.length Gs0 + A)%nat /\ exists te kg, nth_error Gsf g = Some (YA te, kg)).
  { intros g Hg. destruct (HCs g Hg) as (k2 & -> & Lk2 & Ev). split; [lia |].
    exact (view_glob_ty _ _ Ev). }
  assert (Kept : iapart (rlo (lslice (s_locals sd) kC 2)) (rhi (msize (tab_ty tk)) (lslice (s_locals sd) kC 2))
    (rlo (lslice (s_locals sd) kC' 2)) (rhi (msize (tab_ty tk')) (lslice (s_locals sd) kC' 2))).
  { rewrite WC, WC'. cbn [rlo rhi]. exact (CarSep k k' tk tk' Nk Ek Ek'). }
  assert (Fk : forallb flat_col tk = true) by exact (Flat k tk Ek).
  assert (Fk' : forallb flat_col tk' = true) by exact (Flat k' tk' Ek').
  apply (heads_pair db M F cE ds Gs0 G0 c0 Gsf code cf s0 sd h0 hd Gf Good Comp Ext Inv0 Run RD InvF
    ji ji' A nh idx idx' gd dsi Ts Cs tk tk' (List.length Gs0 + (n + k))%nat (List.length Gs0 + (n + k'))%nat kC kC'
    li li' pt ct pt' ct' E1 L1 ltac:(rewrite E1'; f_equal; f_equal; congruence) L1' E2 HCsA E3 E3' EgC EgC' Kept);
    [| exact Eti | exact Wi | exact Eti' | exact Wi'].
  intros c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v offT offT' LG Pre Sl Ce X I R Ar Ev Rv Eo Eo' TA J J'.
  assert (GT : nth_error Gs1 (List.length Gs0 + r)%nat = Some (YA (tab_ty tk), kT)) by (rewrite Pre by lia; exact ET).
  assert (GT' : nth_error Gs1 (List.length Gs0 + r')%nat = Some (YA (tab_ty tk'), kT')) by (rewrite Pre by lia; exact ET').
  pose proof (Sl _ _ _ GT) as SlT. pose proof (Sl _ _ _ GT') as SlT'.
  change (nflat (YA (tab_ty tk))) with 2%nat in SlT. change (nflat (YA (tab_ty tk'))) with 2%nat in SlT'.
  pose proof (encs_apart k k' tk tk' r r' ts ts' kT kT' (s_locals s1) Nk Nr Ek Ek' Enc Enc' Lr Lr' ET ET' SlT SlT') as Before.
  assert (Gd : forallb okA dsi = true).
  { rewrite forallb_forall in Good. pose proof (Good _ (nth_error_In _ _ E2)) as G2.
    cbn [okA] in G2. apply andb_true_iff in G2 as [G2 _]. apply andb_true_iff in G2 as [_ G2].
    exact (proj1 (glets_okA _ _ G2)). }
  destruct K as [(ETs & (dN & EdN & PT) & Arr) | (kr & tss & tabs & news & news1 & fuel & projs & ts_idx &
                                                    Edsi & Ltabs & Ltss & Lidx & Etab & Etss & Eproj & ETs)];
  destruct K' as [(ETs' & (dN' & EdN' & PT') & Arr') | (kr' & tss' & tabs' & news' & news1' & fuel' & projs' & ts_idx' &
                                                    Edsi' & Ltabs' & Ltss' & Lidx' & Etab' & Etss' & Eproj' & ETs')].
  - exact (heads_then_pair db M F cE dsi Ts idx idx' idx idx' dN dN' (List.length Gs0 + r)%nat (List.length Gs0 + r')%nat
      tk tk' kT kT' (List.length Gs0 + A)%nat Ni ETs ETs' EdN EdN' PT PT' Gd Fk Fk'
      c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v offT offT' LG ltac:(lia) ltac:(lia) GT GT' Ce X I R Rv Eo Eo' TA Before).
  - subst dsi. exfalso. exact (rec_not_plain _ _ _ _ _ _ _ _ Arr).
  - subst dsi. exfalso. exact (rec_not_plain _ _ _ _ _ _ _ _ Arr').
  - rewrite Edsi in Edsi'.
    destruct (rec_ds_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ltabs Ltss Ltabs' Ltss' Edsi') as (<- & <- & <- & <-).
    subst dsi.
    destruct (PeanoNat.Nat.lt_ge_cases idx idx') as [Lii | Lii].
    + exact (rec_then_pair db M F cE kr tss tabs news news1 fuel projs idx idx' (List.length Gs0 + r)%nat (List.length Gs0 + r')%nat
        tk tk' kT kT' ts_idx ts_idx' Ts (List.length Gs0 + A)%nat Ltabs Ltss Lii Lidx' Etab Etss Etab' Etss' Eproj Eproj'
        ETs ETs' Gd Fk Fk' c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v offT offT' LG GT GT' Ce X I R Ar Ev Rv Eo Eo' TA J J' Before).
    + assert (Lii' : (idx' < idx)%nat) by lia.
      unfold fapart. apply iapart_sym.
      exact (rec_then_pair db M F cE kr tss tabs news news1 fuel projs idx' idx (List.length Gs0 + r')%nat (List.length Gs0 + r)%nat
        tk' tk kT' kT ts_idx' ts_idx Ts (List.length Gs0 + A)%nat Ltabs Ltss Lii' Lidx Etab' Etss' Etab Etss Eproj' Eproj
        ETs' ETs Gd Fk' Fk c tst ca c2 Gs1 G1 s1 h1 s3 hp3 ws v offT' offT LG GT' GT Ce X I R Ar Ev Rv Eo' Eo TA J' J
        (iapart_sym _ _ _ _ Before)).
Qed.

(** ** Any two next tables *)

Lemma tabs_apart : forall k k' tk tk' gk gk' li li' pt ct pt' ct', k <> k' ->
  nth_error sts k = Some tk -> nth_error sts k' = Some tk' -> nth_error gl k = Some gk -> nth_error gl k' = Some gk' ->
  nth_error Gsf gk = Some (YA (tab_ty tk), li) -> nth_error Gsf gk' = Some (YA (tab_ty tk'), li') ->
  lslice (s_locals sd) li 2 = [V32 pt; V32 ct] -> lslice (s_locals sd) li' 2 = [V32 pt'; V32 ct'] ->
  iapart (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct').
Proof.
  intros k k' tk tk' gk gk' li li' pt ct pt' ct' Nk Ek Ek' Eg Eg' Et Et' W W'.
  destruct (tab_owner k tk gk li pt ct Ek Eg Et W) as (A & R & T & O).
  destruct (tab_owner k' tk' gk' li' pt' ct' Ek' Eg' Et' W') as (A' & R' & T' & O').
  destruct (PeanoNat.Nat.eq_dec A A') as [<- | NA].
  2: { apply (tout_apart' _ _ k k' tk tk' pt ct pt' ct' Nk Ek Ek' T T').
       intros j Hj Hj'.
       destruct O as [(Lk & -> & LR & LA & SA & _) | (Ek1 & -> & SA)];
         destruct O' as [(Lk' & -> & LR' & LA' & SA' & _) | (Ek1' & -> & SA')];
         destruct Hj as [-> | ->]; destruct Hj' as [E | E]; first [lia | apply Nk; first [apply Inj; assumption | lia]]. }
  destruct O as [(Lk & -> & LR & LA & SA & ji & nh & idx & -> & EA) | (Ek1 & -> & SA)];
    destruct O' as [(Lk' & -> & LR' & LA' & SA' & ji' & nh' & idx' & -> & EA') | (Ek1' & -> & SA')]; try lia.
  assert (Nr : rf k <> rf k') by (intros E; apply Nk; apply Inj; assumption).
  (* the kinds: two tables of one skip tuple are heads *)
  assert (Kd : forall k0 ji0 nh0 idx0 tk0, (k0 < kst + List.length hts)%nat -> nth_error sts k0 = Some tk0 ->
    nth_error gl k0 = Some (List.length Gs0 + ji0)%nat -> nth_error ds ji0 = Some (XProj nh0 idx0 (XGlob (List.length Gs0 + A))) ->
    ((k0 < kst)%nat /\ exists gd dsi jn ad dl jc, nth_error ds A = Some (XIf (XGlob gd)
        (glets dsi (XTup [XGlob (List.length Gs0 + A + jn); ad; dl])) (XTup [XGlob (List.length Gs0 + jc); XNil; XNil])) /\
        nth_error ds jc = Some (view (n + k0))) \/
    (exists ts, hd_shape (List.length Gs0) n ds k0 ji0 (rf k0) ts /\ map ty_gty ts = map ty_gty tk0)).
  { intros k0 ji0 nh0 idx0 tk0 L0 Ek0 Eg0 EA0.
    destruct (PeanoNat.Nat.lt_ge_cases k0 kst) as [Ls | Ls].
    - left. split; [exact Ls |].
      destruct (StS k0 Ls) as (ji1 & Egl & Sh). rewrite Eg0 in Egl. injection Egl as Eji. assert (ji1 = ji0) by lia. subst ji1.
      destruct Sh as (jb & jc & jn & gd & dsi & dN & ad & dl & E1 & _ & E2 & _ & E3 & _).
      rewrite E1 in EA0. injection EA0 as _ _ EbA. assert (jb = A) by lia. subst jb.
      exists gd, dsi, jn, ad, dl, jc. auto.
    - right. destruct (nth_error hts (k0 - kst)) as [ts|] eqn:Ets; [| apply nth_error_None in Ets; lia].
      destruct (HdS (k0 - kst) ts Ets) as (ji1 & Egl & Sh & Tys).
      replace (kst + (k0 - kst))%nat with k0 in Egl, Sh, Tys by lia.
      rewrite Eg0 in Egl. injection Egl as Eji. assert (ji1 = ji0) by lia. subst ji1.
      exists ts. split; [exact Sh | exact (Tys tk0 Ek0)]. }
  destruct (Kd k ji nh idx tk Lk Ek Eg EA) as [(Ls & gd & dsi & jn & ad & dl & jc & EbA & Ejc) | (ts & Sh & Tys)];
  destruct (Kd k' ji' nh' idx' tk' Lk' Ek' Eg' EA') as [(Ls' & gd' & dsi' & jn' & ad' & dl' & jc' & EbA' & Ejc') | (ts' & Sh' & Tys')].
  - exfalso. rewrite EbA in EbA'. injection EbA' as _ _ Ejc2. assert (jc' = jc) by lia. subst jc'.
    rewrite Ejc in Ejc'. injection Ejc' as Ek2. apply Nk. lia.
  - exfalso. destruct Sh' as (jb & nh2 & idx2 & gd2 & dsi2 & Ts2 & Cs2 & E1 & _ & E2 & _).
    rewrite E1 in EA'. injection EA' as _ _ EbA2. assert (jb = A) by lia. subst jb.
    rewrite EbA in E2. injection E2 as _ _ ECs.
    destruct Cs2 as [|c1 [|c2 Cs2]]; cbn [map] in ECs; discriminate.
  - exfalso. destruct Sh as (jb & nh2 & idx2 & gd2 & dsi2 & Ts2 & Cs2 & E1 & _ & E2 & _).
    rewrite E1 in EA. injection EA as _ _ EbA2. assert (jb = A) by lia. subst jb.
    rewrite EbA' in E2. injection E2 as _ _ ECs.
    destruct Cs2 as [|c1 [|c2 Cs2]]; cbn [map] in ECs; discriminate.
  - rewrite Eg in Eg.
    assert (Et1 : nth_error Gsf (List.length Gs0 + ji)%nat = Some (YA (tab_ty tk), li)) by exact Et.
    assert (Et1' : nth_error Gsf (List.length Gs0 + ji')%nat = Some (YA (tab_ty tk'), li')) by exact Et'.
    exact (heads_same k k' tk tk' ji ji' (rf k) (rf k') ts ts' li li' pt ct pt' ct' A nh idx nh' idx'
      Nk Ek Ek' Nr Sh Sh' Tys Tys' EA EA' Et1 Et1' W W').
Qed.

End Defs.

Timeout 300 Print Assumptions st_tout.
Timeout 300 Print Assumptions hd_tout.
Timeout 300 Print Assumptions fl_tout.
Timeout 300 Print Assumptions tab_fpre.
Timeout 300 Print Assumptions tab_owner.
Timeout 300 Print Assumptions tabs_apart.

(** ** genw's prefix provenance, proved

    [GirWasmEndToEndW]'s former Section hypothesis [step_prefix_tables_w]:
    for the skip path's step ([step_pre_w] at the proved stateful library),
    the prefix leaves each next table's array fresh or its own carried
    rows, apart from the others, with every other value and the outputs
    outside it ([GirWasmCarriedSuffixView.prefix_tables_v]). The run splits
    into the inputs, the carried prologue ([GirWasmSkipWCarried.carried_start]:
    the definitions' start), the definitions and the outputs; the
    definitions' end is where Section [Defs]'s facts hold, with the shapes
    of [GirWasmSkipWGen.genw_prov_shape], and
    [GirWasmSkipWProv.prefix_tables_v_of_prov] composes them. *)

Lemma outs_iapart : forall a b c d b' d', outs a b c (d - c) -> b' <= b -> d' <= d -> iapart a b' c d'.
Proof.
  intros a b c d b' d' O Lb Ld. unfold iapart.
  destruct (N.le_gt_cases d' c) as [H | H]; [right; left; exact H |].
  destruct (O c ltac:(lia) ltac:(lia)) as [H1 | H1]; [| right; right; left; lia].
  destruct (N.le_gt_cases d' a) as [H2 | H2]; [right; right; right; exact H2 |].
  destruct (O a ltac:(lia) ltac:(lia)) as [H3 | H3]; [lia | left; lia].
Qed.

Theorem step_prefix_tables_w_proved : forall q p F s st hp G vs ws,
  step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.
Proof.
  intros q p F s st hp G vs ws Pre Static Reach Rd Ev Stack Inv.
  pose proof Pre as (Gen & Compile & _ & [Owned _] & FlatS & Enc & _ & _ & _ & _).
  pose proof Static as (_ & _ & _ & _ & Main & _ & Tabs & _ & X & X2 & Good & He & Defs & Exps & _ & _ & _ & _ & _ & Code & _).
  pose proof Code as (_ & Input & _).
  set (m0 := mem_bytes (si_mem q)).
  set (sts := si_sts q).
  (* the runs: inputs, prologue, definitions, outputs *)
  unfold step_reached in Reach.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Reach) as (s_in & st_in & Ri & Rp).
  unfold cp_prefix in Rp.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Rp) as (s1 & st1 & Rpro & Rrest).
  destruct (carried_start q p F s_in st_in s1 st1 Pre Static Ri Rpro) as (-> & Inv1 & Slots1 & Mem1 & CarStart).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Rrest) as (sd & std & Rdefs & Routs).
  assert (BG : mbound (List.length (c_locals (cp_c p))) (cp_Gi p ++ cp_Gt p))
    by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv1))))))).
  assert (Sims : Forall (fun e => forall c t code c',
    cexp proved_lib_st (heap_base (List.length sts)) (cp_Gs p) [] e c = Some (t, code, c') ->
    sim proved_lib_st (heap_base (List.length sts)) (cp_Gs p) [] e c t code c') (cp_es p)).
  { apply Forall_forall. intros e InE. apply sim_all_ok; [exact proved_lib_st_ok |].
    exact (proj1 (forallb_forall _ _) He e InE). }
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Sims Exps) as [Xout Wout].
  assert (Ext1 : ext (cp_c1 p) (cp_cE p)) by (eapply ext_trans; eassumption).
  destruct (cdefs_sim proved_lib_st okA (fun e db H => sim_all_ok proved_lib_st proved_lib_st_ok db e H)
    _ _ _ _ _ _ _ Good BG Defs) as [BGd [_ Wdefs]].
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wdefs (si_module q) F
    (map raw_rows (si_facts q) ++ tagged (si_rows q)) s1 [] (si_hp q) (cp_cE p) Ext1 Inv1) Rdefs)
    as (-> & hd & Grd & GD & RGD & InvD).
  rewrite Rd in RGD. injection RGD as <-.
  (* the definitions' end: the outputs' run keeps the definitions' slots *)
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wout (si_module q) F G [] sd [] hd (cp_cE p) X2 InvD) Routs)
    as (_ & hpo & Gro & _).
  assert (SlotSd : forall g tg kg, nth_error (cp_Gs p) g = Some (tg, kg) ->
    lslice (s_locals s) kg (nflat tg) = lslice (s_locals sd) kg (nflat tg)).
  { intros g tg kg Eg. pose proof InvD as (_ & _ & _ & _ & _ & _ & BGs & _).
    unfold mbound in BGs. rewrite Forall_forall in BGs. pose proof (BGs _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
    exact (lslice_frame _ _ _ _ _ (proj1 Gro) B0). }
  (* the step's inputs and carried tables *)
  destruct (in_globals_static _ _ _ _ _ _ Input) as [_ [Li Ei]].
  destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [Ct0 [Lt Etg]].
  set (n := List.length (cp_Gi p)).
  pose proof (proj1 Owned) as (hpe & g1e & tle & Ege & Ae & Bndse & De & Lre & Tablese).
  unfold si_globals in Ege. injection Ege as Ehe Eg1e Etle. apply N2Z.inj in Ehe, Eg1e. subst hpe g1e tle.
  assert (HB : heap_base (List.length sts) <= si_hp q) by (unfold sts; lia).
  assert (Sb : forall y, y < si_hp q -> mem_bytes (s_mem sd) y = mem_bytes (s_mem s1) y)
    by (intros y Hy; exact (proj1 (proj2 (proj2 (proj2 Grd))) y Hy)).
  assert (HdrM : forall k y, (k < List.length sts)%nat -> tab_hdr k <= y < tab_hdr k + 8 -> mem_bytes (s_mem sd) y = m0 y).
  { intros k y Lk Hy. rewrite Sb by (unfold heap_base, tab_hdr in *; lia).
    rewrite Mem1, (mark_counts_header _ 0 k _ y ltac:(lia)). rewrite (proj2 (entry_state_parts q p)). reflexivity. }
  assert (CbufE : forall k, (k < List.length sts)%nat -> ldN (mem_bytes (s_mem sd)) (tab_hdr k) = cbuf m0 k).
  { intros k Lk. unfold cbuf, ldN. f_equal. apply ld_ext. intros y Hy. apply (HdrM k); [exact Lk | lia]. }
  assert (CntE : forall k, (k < List.length sts)%nat -> ld (mem_bytes (s_mem sd)) (tab_hdr k + 4) 4 = ld m0 (tab_hdr k + 4) 4).
  { intros k Lk. apply ld_ext. intros y Hy. apply (HdrM k); [exact Lk | lia]. }
  assert (ChiE : forall k tk, nth_error sts k = Some tk ->
    chi (mem_bytes (s_mem sd)) k tk = cap_hi tk (Z.of_N (cbuf m0 k)) (ld m0 (tab_hdr k + 4) 4)).
  { intros k tk Ek. assert (Lk : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
    unfold chi, cap_hi. rewrite CbufE, CntE, N2Z.id by exact Lk. reflexivity. }
  assert (CapLe : forall k tk, nth_error sts k = Some tk ->
    cap_hi tk (Z.of_N (cbuf m0 k)) (ld m0 (tab_hdr k + 4) 4) <= cend m0 k tk).
  { intros k tk Ek.
    destruct (nth_error (si_rows q) k) as [lk|] eqn:Elk;
      [| exfalso; apply nth_error_None in Elk; apply nth_error_Some_length' in Ek; unfold sts in Ek; lia].
    pose proof (Tablese k tk lk Ek Elk) as Tk.
    unfold ctab in Tk. cbn [rflat] in Tk. destruct Tk as [_ H]. rewrite N2Z.id in H. unfold hdr in H.
    destruct H as (_ & _ & Cap & _ & [[Hc _] _]).
    unfold cap_hi, cend. rewrite N2Z.id. fold m0 in Hc, Cap |- *. rewrite Hc, GirWasmTick.ZN_nat.
    apply N.add_le_mono_l. apply N.mul_le_mono_l. lia. }
  (* the definitions' facts *)
  assert (LGs0 : List.length (cp_Gi p ++ cp_Gt p) = (n + List.length sts)%nat) by (rewrite length_app, Lt; reflexivity).
  assert (Ins : forall r, (r < n)%nat -> exists its lr, nth_error (cp_Gi p ++ cp_Gt p) r = Some (YV (YRaw its), lr)).
  { intros r Lr. rewrite nth_error_app1 by exact Lr.
    destruct (nth_error (si_ins q) r) as [its|] eqn:Eits; [| apply nth_error_None in Eits; unfold n in Lr; lia].
    exists its. eexists. exact (Ei r its Eits). }
  assert (Cars : forall k tk, nth_error sts k = Some tk -> exists kk,
    nth_error (cp_Gi p ++ cp_Gt p) (n + k) = Some (YRef (tab_ty tk), kk) /\
    nth_error (s_locals s1) kk = Some (V32 (Z.of_N (tab_hdr k))) /\ tab_hdr k + 16 <= si_hp q).
  { intros k tk Ek. assert (Lk : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
    exists (List.length (c_locals (cp_c0 p)) + k)%nat.
    split; [rewrite nth_error_app2 by lia; replace (n + k - List.length (cp_Gi p))%nat with k by lia; exact (Etg k tk Ek) |].
    split; [exact (Slots1 k Lk) |]. unfold heap_base, tab_hdr in *. lia. }
  assert (Flat : forall k tk, nth_error sts k = Some tk -> forallb flat_col tk = true).
  { intros k tk Ek. rewrite forallb_forall in FlatS. exact (FlatS tk (nth_error_In _ _ Ek)). }
  assert (CarSep : forall k k' tk tk', k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
    iapart (ldN (mem_bytes (s_mem sd)) (tab_hdr k)) (chi (mem_bytes (s_mem sd)) k tk)
           (ldN (mem_bytes (s_mem sd)) (tab_hdr k')) (chi (mem_bytes (s_mem sd)) k' tk')).
  { intros k k' tk tk' Nk Ek Ek'.
    assert (Lk : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
    assert (Lk' : (k' < List.length sts)%nat) by (apply nth_error_Some; congruence).
    rewrite CbufE, CbufE, ChiE, ChiE by assumption.
    destruct (proj2 Owned) as (lim & _ & (_ & _ & Apart & _)).
    apply (outs_iapart _ (cend m0 k tk) _ (cend m0 k' tk')); [exact (Apart k k' tk tk' Ek Ek' Nk) | |];
      apply CapLe; assumption. }
  assert (CarPre : forall k tk, nth_error sts k = Some tk ->
    fpreR (ldN (mem_bytes (s_mem sd)) (tab_hdr k)) (chi (mem_bytes (s_mem sd)) k tk)
      proved_lib_st (heap_base (List.length sts)) (si_module q) (cp_cE p) (cp_Gi p ++ cp_Gt p) []
      (map raw_rows (si_facts q) ++ tagged (si_rows q)) [] (List.length (c_locals (cp_c p))) (si_hp q) s1).
  { intros k tk Ek. assert (Lk : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
    rewrite CbufE, ChiE by assumption. exact (CarStart k tk Ek). }
  (* genw's shapes *)
  apply genwx_genw in Gen.
  destruct (genw_prov_shape _ _ _ Gen) as (es & gl & kst & hts & rf & MainG & Lgl0 & Lst & StS0 & HdS0 & FlS0 & Inj & LoadMain).
  pose proof (pre_w_states_length proved_lib_st q Pre) as States.
  assert (Inputs : List.length (si_ins q) = List.length (gk_rels (si_gc q))).
  { pose proof Pre as (_ & _ & _ & _ & _ & Enc' & _ & _ & _ & state & inputs & _ & Facts).
    rewrite (encode_rels_length _ _ _ _ Enc'), Facts, length_split_rels. reflexivity. }
  assert (EB : (List.length (gk_rels (si_gc q)) + List.length (gk_states (si_gc q)))%nat =
               List.length (cp_Gi p ++ cp_Gt p)) by (rewrite LGs0, States, <- Inputs, <- Li; reflexivity).
  assert (En : List.length (gk_rels (si_gc q)) = n) by (unfold n; rewrite Li, Inputs; reflexivity).
  rewrite EB in StS0, HdS0, FlS0. rewrite En in StS0, HdS0.
  assert (Lgl : List.length gl = List.length sts) by (rewrite Lgl0, States; reflexivity).
  assert (Lsts : List.length sts = (kst + List.length hts + 1)%nat) by (unfold sts; rewrite <- States; exact Lst).
  assert (HdS : forall i ts, nth_error hts i = Some ts -> exists ji,
    nth_error gl (kst + i)%nat = Some (List.length (cp_Gi p ++ cp_Gt p) + ji)%nat /\
    hd_shape (List.length (cp_Gi p ++ cp_Gt p)) n (gp_defs (gk_step (si_gc q))) (kst + i)%nat ji (rf (kst + i)%nat) ts /\
    (forall tk, nth_error sts (kst + i)%nat = Some tk -> map ty_gty ts = map ty_gty tk)).
  { intros i ts Ets. destruct (HdS0 i ts Ets) as (ji & Egl & Sh & Eld).
    exists ji. split; [exact Egl |]. split; [exact Sh |].
    intros tk Etk.
    destruct (compile_var_load_shape _ _ _ _ _ _ _ _ _ Compile) as (fs & c1 & fl & c2 & fd & c3 & Cl & _).
    assert (LM : gp_main (gk_load (si_gc q)) = XTup (map XGlob (List.seq (List.length sts) (List.length sts)))).
    { rewrite LoadMain, States. reflexivity. }
    pose proof (load_tab_ty proved_lib_st _ _ sts c1 fl c2 (kst + i)%nat _ tk (YT (map ty_gty ts)) Cl LM Eld Etk
      (fun Gs Rs c t code c' Ce => load_head_ty _ _ _ _ _ _ _ _ Ce)) as Te.
    injection Te as Te. exact Te. }
  assert (Tables : cp_tables p = map XGlob gl).
  { pose proof Code as (_ & _ & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
      Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tg & _ & Ltc & _).
    rewrite MainG in Main. injection Main as Main.
    symmetry. eapply equal_app_suffix; [exact Main |].
    rewrite length_map, Lgl0, States, <- Ltc.
    exact (cexps_length _ _ _ _ _ _ _ _ _ Ec). }
  set (DB := heap_base (List.length sts)).
  pose proof (tabs_apart DB (si_module q) F (cp_cE p) (gp_defs (gk_step (si_gc q))) (cp_Gi p ++ cp_Gt p)
    (map raw_rows (si_facts q) ++ tagged (si_rows q)) (cp_c p) (cp_Gs p) (cp_cd p) (cp_c1 p) s1 sd (si_hp q) hd G
    Good Defs Ext1 Inv1 Rdefs Rd InvD n sts LGs0 Ins Cars Flat CarSep CarPre kst hts rf gl Lgl Lsts StS0 HdS FlS0 Inj)
    as Apart.
  pose proof (tab_owner DB (si_module q) F (cp_cE p) (gp_defs (gk_step (si_gc q))) (cp_Gi p ++ cp_Gt p)
    (map raw_rows (si_facts q) ++ tagged (si_rows q)) (cp_c p) (cp_Gs p) (cp_cd p) (cp_c1 p) s1 sd (si_hp q) hd G
    Good Defs Ext1 Inv1 Rdefs Rd InvD n sts LGs0 Ins Cars Flat kst hts rf gl Lgl Lsts StS0 HdS FlS0) as Owner.
  (* a table's words at the end of the definitions *)
  assert (TabSd : forall k tk pt ct v, tab_arr q p G s k tk pt ct v -> exists gk li,
    nth_error sts k = Some tk /\ nth_error gl k = Some gk /\ nth_error (cp_Gs p) gk = Some (YA (tab_ty tk), li) /\
    lslice (s_locals sd) li 2 = [V32 pt; V32 ct]).
  { intros k tk pt ct v (Ek & i & lk & Ti & Si & Sl & _).
    rewrite Tables, nth_error_map in Ti. destruct (nth_error gl k) as [g|] eqn:Eg; [| discriminate].
    injection Ti as ->. exists i, lk. split; [exact Ek |]. split; [reflexivity |]. split; [exact Si |].
    rewrite <- Sl. symmetry. exact (SlotSd _ _ _ Si). }
  apply (prefix_tables_v_of_prov proved_lib_st proved_lib_st_ok proved_lib_st_okR q p F s st hp G vs ws sd hd
    Static FlatS (step_out_transparent_w proved_lib_st q p Pre Static) Routs Ev Stack Inv).
  - intros k tk pt ct v Tab.
    destruct (TabSd k tk pt ct v Tab) as (gk & li & Ek & Eg & Et & W).
    destruct (Owner k tk gk li pt ct Ek Eg Et W) as (A & R & T & _).
    assert (Lk : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
    destruct (tab_fpre DB (si_module q) F (cp_cE p) (gp_defs (gk_step (si_gc q))) (cp_Gi p ++ cp_Gt p)
      (map raw_rows (si_facts q) ++ tagged (si_rows q)) (cp_c p) (cp_Gs p) (cp_cd p) (cp_c1 p) s1 sd (si_hp q) hd G
      Good Defs Ext1 Inv1 Rdefs Rd InvD sts CarPre _ k tk pt ct Ek T) as [Src Fp].
    split; [| exact Fp].
    unfold tab_src. destruct Src as [[E1 E2] | H]; [right | left; exact H].
    rewrite E1, CbufE by exact Lk. rewrite E2, CntE by exact Lk. split; reflexivity.
  - intros k tk pt ct v k' tk' pt' ct' v' Tab Tab' Nk.
    destruct (TabSd k tk pt ct v Tab) as (gk & li & Ek & Eg & Et & W).
    destruct (TabSd k' tk' pt' ct' v' Tab') as (gk' & li' & Ek' & Eg' & Et' & W').
    apply iapart_outs. apply iapart_sym.
    exact (Apart k' k tk' tk gk' gk li' li pt' ct' pt ct Nk Ek' Ek Eg' Eg Et' Et W' W).
Qed.

Timeout 300 Print Assumptions step_prefix_tables_w_proved.
