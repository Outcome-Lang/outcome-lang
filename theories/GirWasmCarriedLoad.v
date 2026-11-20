(** * Carried state: [load]

    [load_sound]: the host writes the state facts' image at [b] (above the
    headers' region), calls [load] on [b]; a normal return means GIR's load
    program on the facts gives the tables [tabs], and the module now holds
    them: [cinv] with global 1 at the arena's top (everything [load]
    allocated is kept).

    The footprint companion ([GirWasmFoot.sime_f]) gives that the load's
    results read nothing of the headers' region [[tab_base, heap_base nt)],
    so writing the headers ([tabs_out]) keeps them. The load's result
    types must be the tables' (an array of rows of the state relation's
    columns, or the carried table itself), checked by [cload]. *)

From Stdlib Require Import Ascii String ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import WasmCodec GirWasmTick Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmCons GirWasmTickOut GirWasmFoot
  GirWasmCarried GirWasmCarriedFoot GirWasmCarriedHdr GirWasmCarriedImg GirWasmCarriedLayout GirProof.
Import ListNotations.

Local Open Scope Z_scope.
Set Default Timeout 20.

Definition rows_of (v : gv) : list gv := match v with GA l | GRef _ l => l | _ => [] end.

(** The compiler's schema check discharges the former [load_types]
    hypothesis, including for empty tables. *)
Lemma tab_type_ok_spec : forall ts sts,
  length ts = length sts -> forallb tab_type_ok (combine ts sts) = true ->
  Forall2 (fun t tys => t = YA (tab_ty tys) \/ t = YRef (tab_ty tys)) ts sts.
Proof.
  induction ts as [|t ts IH]; intros [|tys sts] Len H; try discriminate; [constructor |].
  cbn [combine forallb] in H. apply andb_true_iff in H as [Ht Hr].
  constructor; [| apply IH; [cbn in Len; lia | exact Hr]].
  destruct t; cbn [tab_type_ok fst snd] in Ht; try discriminate;
    apply gty_eqb_eq in Ht; subst; unfold tab_ty; auto.
Qed.

Lemma load_types_nth : forall ts sts,
  Forall2 (fun t tys => t = YA (tab_ty tys) \/ t = YRef (tab_ty tys)) ts sts ->
  forall i t tys, nth_error ts i = Some t -> nth_error sts i = Some tys ->
  t = YA (tab_ty tys) \/ t = YRef (tab_ty tys).
Proof.
  intros ts sts H. induction H as [|t tys ts sts Ht Hr IH]; intros i u us Eu Eus;
    destruct i; cbn in Eu, Eus; try discriminate.
  - injection Eu as <-. injection Eus as <-. exact Ht.
  - exact (IH i u us Eu Eus).
Qed.

Lemma cload_inv : forall L db p sts c00 f c, cload L db p sts c00 = Some (f, c) ->
  exists Gi pro c0 Gs cd c1 ts cm c2 te,
    in_globals 0 sts (mk_cst [I32] (c_data c00) (c_insts c00)) = (Gi, pro, c0) /\
    cdefs L db Gi (gp_defs p) c0 = Some (Gs, cd, c1) /\
    cexp L db Gs [] (gp_main p) c1 = Some (YT ts, cm, c2) /\
    length ts = length sts /\
    Forall2 (fun t tys => t = YA (tab_ty tys) \/ t = YRef (tab_ty tys)) ts sts /\
    tabs_out (length (c_locals c2)) (length (c_locals c2) + 1) 0 ts (offsets 0 ts) = Some te /\
    c = mk_cst (c_locals c2 ++ [I32; I32]) (c_data c2) (c_insts c2) /\
    f = mk_func [I32] [I32] (skipn 1 (c_locals c2 ++ [I32; I32]))
          (pro ++ cd ++ cm ++ ([ILocalSet (length (c_locals c2)); IConst I32 0; ILocalSet (length (c_locals c2) + 1)] ++ te ++
           [IGlobalGet 0; IGlobalSet 1; IConst I32 0])).
Proof.
  intros L db p sts c00 f c H. unfold cload in H.
  destruct (in_globals 0 sts (mk_cst [I32] (c_data c00) (c_insts c00))) as [[Gi pro] c0] eqn:Ein.
  destruct (cdefs L db Gi (gp_defs p) c0) as [[[Gs cd] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs [] (gp_main p) c1) as [[[rt cm] c2]|] eqn:E2; [| discriminate].
  destruct rt as [| | | | | ts | | | | | | ]; try discriminate.
  destruct (Nat.eqb (length ts) (length sts) && forallb tab_type_ok (combine ts sts)) eqn:Eok; [| discriminate].
  apply andb_true_iff in Eok as [Elen Etypes]. apply Nat.eqb_eq in Elen.
  pose proof (tab_type_ok_spec ts sts Elen Etypes) as Tts.
  cbv beta iota zeta delta [fresh_vt] in H. cbn [c_locals c_data c_insts] in H.
  rewrite length_app in H. cbn [length] in H.
  destruct (tabs_out (length (c_locals c2)) (length (c_locals c2) + 1) 0 ts (offsets 0 ts)) as [te|] eqn:Et; [| cbn iota in H; discriminate].
  injection H as <- <-.
  exists Gi, pro, c0, Gs, cd, c1, ts, cm, c2, te. repeat split; try assumption.
  - rewrite <- app_assoc. reflexivity.
  - rewrite <- app_assoc. reflexivity.
Qed.

Lemma cdump_grows : forall L (P : ge -> bool), (forall e db, P e = true -> sime L db e) ->
  forall db p sts c00 f c, forallb P (gp_defs p) = true -> P (gp_main p) = true -> cdump L db p sts c00 = Some (f, c) ->
  (exists d, c_data c = c_data c00 ++ d) /\ (exists d, c_insts c = c_insts c00 ++ d) /\ forallb (forallb flat_col) sts = true.
Proof.
  intros L P HP db p sts c00 f c Hd Hm H.
  destruct (cdump_inv L db p sts c00 f c H) as (Gt & pro & c0 & Gs & cd & c1 & ts & cm & c2 & Ein & E1 & E2 & _ & _ & Fo & -> & _).
  destruct (tab_globals_static _ _ _ _ _ _ Ein) as [Ec0 [LG0 NG0]].
  assert (B0 : mbound (length (c_locals c0)) Gt).
  { apply Forall_forall. intros e Hin. apply In_nth_error in Hin as [j Ej].
    assert (Hj : (j < length sts)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
    destruct (nth_error sts j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
    rewrite (NG0 j tys Et) in Ej. injection Ej as <-. rewrite Ec0. cbn. unfold nflat. cbn.
    rewrite repeat_length. lia. }
  destruct (cdefs_sim L P HP _ _ _ _ _ _ _ Hd B0 E1) as [_ [[_ [[d1 D1] [i1 I1]]] _]].
  destruct (HP _ db Hm _ _ _ _ _ _ E2) as [[_ [[d2 D2] [i2 I2]]] _].
  rewrite Ec0 in D1, I1. cbn [c_data c_insts] in D1, I1. cbn [c_data c_insts].
  split; [exists (d1 ++ d2); rewrite D2, D1, app_assoc; reflexivity |].
  split; [exists (i1 ++ i2); rewrite I2, I1, app_assoc; reflexivity | exact Fo].
Qed.

Lemma data_ok_prefix : forall db d e m lim, data_ok db (d ++ e) m lim -> data_ok db d m lim.
Proof.
  intros db d e m lim [L R]. rewrite length_app in L. split; [lia |].
  rewrite length_app, read_bytes_split in R.
  apply (f_equal (firstn (length d))) in R. rewrite !firstn_app, read_bytes_length, Nat.sub_diag in R.
  cbn [firstn] in R. rewrite !app_nil_r, firstn_all in R.
  rewrite <- (read_bytes_length m db (length d)) in R at 1. rewrite firstn_all in R. exact R.
Qed.

Lemma offsets_len : forall ts off, length (offsets off ts) = length ts.
Proof. induction ts as [|t ts IH]; intros off; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

(** The bytes [k > 0] from [p] outside [[a, b)] lie wholly on one side. *)
Lemma outs_side : forall a b p k, (a < b)%N -> (0 < k)%N -> outs a b p k -> (p + k <= a \/ b <= p)%N.
Proof.
  intros a b p k Lab Lk O. destruct (N.lt_ge_cases p a) as [Lp | Lp].
  - left. destruct (N.le_gt_cases (p + k) a) as [H | H]; [exact H |]. exfalso.
    destruct (O a ltac:(lia) ltac:(lia)); lia.
  - right. destruct (O p ltac:(lia) ltac:(lia)); lia.
Qed.

Lemma tabs_eff_nth : forall m m' p ts offs j i t off, tabs_eff m m' p j ts offs ->
  nth_error ts i = Some t -> nth_error offs i = Some off ->
  match t with
  | YA _ => ld m' (tab_hdr (j + i)) 4 = ld m (p + off) 4 /\ ld m' (tab_hdr (j + i) + 4) 4 = ld m (p + off + 4) 4 /\
            ld m' (tab_hdr (j + i) + 8) 4 = ld m (p + off + 4) 4
  | YRef _ => ld m (p + off) 4 = Z.of_N (tab_hdr (j + i)) /\
              (forall x, (tab_hdr (j + i) <= x < tab_hdr (j + i) + 16)%N -> m' x = m x)
  | _ => False
  end.
Proof.
  intros m m' p. induction ts as [|t0 ts IH]; intros offs j i t off H Ei Eo; [destruct i; discriminate |].
  destruct offs as [|o offs]; [destruct H |]. cbn [tabs_eff] in H. destruct H as [H0 Hr].
  destruct i as [|i]; cbn in Ei, Eo.
  - injection Ei as <-. injection Eo as <-. rewrite Nat.add_0_r. exact H0.
  - replace (j + S i)%nat with (S j + i)%nat by lia. exact (IH _ _ _ _ _ Hr Ei Eo).
Qed.

Lemma tab_hdr_inj : forall i j, tab_hdr i = tab_hdr j -> i = j.
Proof. intros i j H. unfold tab_hdr, tab_base in H. lia. Qed.

(** An array result written into its header: the table, below the top. *)
Lemma ctabF_arr : forall a db m3 mf hp3 j tys slot v,
  forallb flat_col tys = true -> (tab_hdr j + 12 <= db)%N -> (db <= hp3)%N -> (a < db)%N -> (hp3 < 2 ^ 32)%N ->
  rY a db m3 hp3 (YA (tab_ty tys)) slot v -> agree_out a db hp3 m3 mf ->
  ld mf (tab_hdr j) 4 = ld m3 slot 4 -> ld mf (tab_hdr j + 4) 4 = ld m3 (slot + 4) 4 ->
  ld mf (tab_hdr j + 8) 4 = ld m3 (slot + 4) 4 ->
  ctabF a db mf hp3 j tys (rows_of v).
Proof.
  intros a db m3 mf hp3 j tys slot v Fl Lh Ld Lab H32 H Ag E0 E4 E8.
  assert (Rt : row_ty_ok (tab_ty tys)) by exact (tab_ty_row tys Fl).
  destruct v as [| | | | | | | | l | | n l]; cbn [rY] in H; try contradiction;
    destruct H as [[Hi [[Ec Ec32] [Hin He]]] _]; cbn [rows_of]; unfold ctabF; cbn [fsY];
    (split; [unfold tab_hdr, tab_base in *; lia |]); rewrite N2Z.id; cbn [hdr];
    (split; [reflexivity |]); (split; [unfold inb; lia |]);
    rewrite E8, E4; unfold ldN; rewrite E0; fold (ldN m3 slot); rewrite Ec;
    (split; [lia |]); (split; [rewrite ZN_nat; exact Hin |]);
    (split; [split; [reflexivity | rewrite <- Ec; exact Ec32] |]); (split; [exact Hin |]);
    (eapply elems_impl; [| exact He]); intros q x Hx;
    exact (rY_agree_row a db hp3 m3 mf _ q x Rt Ag Hx).
Qed.

Lemma ctab_arr : forall a db m3 mf hp3 j tys slot v,
  forallb flat_col tys = true -> (tab_hdr j + 12 <= db)%N -> (db <= hp3)%N -> (a < db)%N -> (hp3 < 2 ^ 32)%N ->
  rY a db m3 hp3 (YA (tab_ty tys)) slot v -> agree_out a db hp3 m3 mf ->
  ld mf (tab_hdr j) 4 = ld m3 slot 4 -> ld mf (tab_hdr j + 4) 4 = ld m3 (slot + 4) 4 ->
  ld mf (tab_hdr j + 8) 4 = ld m3 (slot + 4) 4 ->
  ctab mf hp3 j tys (rows_of v).
Proof. intros. eapply ctabF_ctab. eapply ctabF_arr; eauto. Qed.

(** The carried table result: its own header, unchanged; its rows below
    the top. *)
Lemma ctabF_ref : forall a db m3 mf hp3 j tys slot v,
  forallb flat_col tys = true -> (a < db)%N -> (hp3 < 2 ^ 32)%N ->
  rY a db m3 hp3 (YRef (tab_ty tys)) slot v -> agree_out a db hp3 m3 mf ->
  ld m3 slot 4 = Z.of_N (tab_hdr j) -> (forall x, (tab_hdr j <= x < tab_hdr j + 16)%N -> mf x = m3 x) ->
  ctabF a db mf hp3 j tys (rows_of v) /\ exists l, v = GRef j l.
Proof.
  intros a db m3 mf hp3 j tys slot v Fl Lab H32 H Ag Es Uh.
  assert (Rt : row_ty_ok (tab_ty tys)) by exact (tab_ty_row tys Fl).
  destruct v as [| | | | | | | | | | loc l]; cbn [rY] in H; try contradiction.
  destruct H as [[Hi Hh] _]. unfold ldN in Hh. rewrite Es, N2Z.id in Hh.
  cbn [hdr] in Hh. destruct Hh as [Eh [Hi12 [Lc [Hcap [[Ec Ec32] [Hin He]]]]]].
  apply tab_hdr_inj in Eh. subst loc.
  assert (E0 : ld mf (tab_hdr j) 4 = ld m3 (tab_hdr j) 4) by (apply ld_ext; intros y Hy; apply Uh; lia).
  assert (E4 : ld mf (tab_hdr j + 4) 4 = ld m3 (tab_hdr j + 4) 4) by (apply ld_ext; intros y Hy; apply Uh; lia).
  assert (E8 : ld mf (tab_hdr j + 8) 4 = ld m3 (tab_hdr j + 8) 4) by (apply ld_ext; intros y Hy; apply Uh; lia).
  split; [| eexists; reflexivity].
  unfold ctabF. cbn [fsY rows_of]. split; [unfold inb, tab_hdr, tab_base in *; lia |]. rewrite N2Z.id. cbn [hdr].
  unfold ldN. rewrite E0, E4, E8.
  split; [reflexivity |]. split; [exact Hi12 |]. split; [exact Lc |]. split; [exact Hcap |].
  split; [split; [exact Ec | exact Ec32] |]. split; [exact Hin |].
  eapply elems_impl; [| exact He]. intros q x Hx.
  exact (rY_agree_row a db hp3 m3 mf _ q x Rt Ag Hx).
Qed.

Lemma ctab_ref : forall a db m3 mf hp3 j tys slot v,
  forallb flat_col tys = true -> (a < db)%N -> (hp3 < 2 ^ 32)%N ->
  rY a db m3 hp3 (YRef (tab_ty tys)) slot v -> agree_out a db hp3 m3 mf ->
  ld m3 slot 4 = Z.of_N (tab_hdr j) -> (forall x, (tab_hdr j <= x < tab_hdr j + 16)%N -> mf x = m3 x) ->
  ctab mf hp3 j tys (rows_of v) /\ exists l, v = GRef j l.
Proof.
  intros a db m3 mf hp3 j tys slot v Fl Lab H32 H Ag Es Uh.
  destruct (ctabF_ref a db m3 mf hp3 j tys slot v Fl Lab H32 H Ag Es Uh) as [F R].
  split; [eapply ctabF_ctab; exact F | exact R].
Qed.

(** What the load proofs read of a carried module: its [load] and [dump]
    functions as [cload]/[cdump] compile them after some step function, its
    functions, its data and its load export. [compile_carried] gives it
    ([compile_carried_load_shape]), and so does the keep-view variant
    [GirWasmKeepView.compile_carried_v] with the dump on the carried schemas
    (GirWasmCarriedLoadReady), whose [load] is [cload]'s too. *)
Definition load_shape (L : prim_lib) (load dump : gprog) (sts : list (list ty)) (M : wmodule) : Prop :=
  exists fs c1 fl c2 fd c3,
    cload L (heap_base (length sts)) load sts c1 = Some (fl, c2) /\
    cdump L (heap_base (length sts)) dump sts c2 = Some (fd, c3) /\
    wm_funcs M = alloc :: pl_funcs L ++ c_insts c3 ++ [reset_carried; clear_func (ctop sts c3); fl; fs; fd] /\
    wm_data M = [mk_data (heap_base (length sts)) (c_data c3)] /\
    find_export load_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3) + 2)).

Lemma compile_carried_load_shape : forall L step load dump ins sts outs M,
  compile_carried L step load dump ins sts outs = Some M -> load_shape L load dump sts M.
Proof.
  intros L step load dump ins sts outs M Hc.
  destruct (compile_carried_inv _ _ _ _ _ _ _ _ Hc)
    as (fs & c1 & fl & c2 & fd & c3 & _ & Ecl & Ecd & Ef & _ & Ed & _ & _ & Ek & _ & _).
  exists fs, c1, fl, c2, fd, c3. auto.
Qed.

(** [load]: from the state facts' image at [b] (above the headers), a
    normal return builds the tables GIR's load program computes, and keeps
    them ([cinv], global 1 at the arena's top). *)
Definition load_boundary (sts : list (list ty)) (tabs : list gv)
    (m0 mf : N -> byte) (hp0 top : N) : Prop :=
  exists m3 p ts,
    (hp0 <= top)%N /\ same_below hp0 m0 m3 /\
    agree_out tab_base (heap_base (length sts)) top m3 mf /\
    length ts = length sts /\
    Forall2 (fun t tys => t = YA (tab_ty tys) \/ t = YRef (tab_ty tys)) ts sts /\
    flds (rY tab_base (heap_base (length sts)) m3 top) ts p 0 tabs /\
    tabs_eff m3 mf p 0 ts (offsets 0 ts).

Theorem load_sound_boundary_sh : forall L (P : ge -> bool), (forall e db, P e = true -> sime_f L db e) ->
  forall pld pdm sts M facts b img F hp z1 g'' m k s st,
  forallb P (gp_defs pld) = true -> P (gp_main pld) = true ->
  forallb P (gp_defs pdm) = true -> P (gp_main pdm) = true ->
  load_shape L pld pdm sts M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: g'') m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts facts b = Some img -> wc_agrees (getm m) b img -> (N.of_nat (b + length img) <= hp)%N ->
  (heap_base (length sts) <= N.of_nat b)%N ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: g'') m = ONormal s st ->
  exists tabs, run_prog pld (map raw_rel facts) = Some (GT tabs) /\ st = [V32 0] /\ length tabs = length sts /\
    cinv M sts (map rows_of tabs) (s_globals s) (s_mem s) /\
    exists top, nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
      cfoot sts (map rows_of tabs) (mem_bytes (s_mem s)) top /\
      load_boundary sts tabs (mem_bytes m) (mem_bytes (s_mem s)) hp top.
Proof.
  intros L P HP pld pdm sts M facts b img F hp z1 g'' m k s st Hd Hmn Hdd Hmd Hc Hk A Hdat He Hag Hb Hbb Hi.
  assert (HPs : forall e db, P e = true -> sime L db e) by (intros e db H; exact (proj1 (HP e db H))).
  set (g := V32 (Z.of_N hp) :: V32 z1 :: g'') in *.
  destruct Hc as (fs & c1' & fl & c2' & fd & c3' & Ecl & Ecd & Ef_M & Ed_M & Ek).
  rewrite Ek in Hk. injection Hk as Ek'.
  set (nt := length sts) in *. set (db := heap_base nt) in *.
  destruct (cload_inv L db pld sts c1' fl c2' Ecl)
    as (Gi & pro & c0 & Gs & cd & c1 & ts & cm & c2 & te & Ein & E1 & E2 & Lts & Tts & Ete & Ec & Ef).
  destruct (cdump_grows L P HPs db pdm sts c2' fd c3' Hdd Hmd Ecd) as [[dx Edx] [[ix Eix] Fo]].
  set (kr := length (c_locals c2)) in *.
  destruct (in_globals_static _ _ _ _ _ _ Ein) as [Ec0 [LG0 NG0]].
  set (n0 := length (c_locals c0)).
  assert (B0 : mbound n0 Gi).
  { apply Forall_forall. intros e Hin. apply In_nth_error in Hin as [j Ej].
    assert (Hj : (j < length sts)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
    destruct (nth_error sts j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
    rewrite (NG0 j tys Et) in Ej. injection Ej as <-. unfold n0. rewrite Ec0. cbn. unfold nflat. cbn.
    rewrite repeat_length. lia. }
  destruct (cdefs_sim L P HPs _ _ _ _ _ _ _ Hd B0 E1) as [B1 [X1 W1]].
  pose proof (cdefs_fc L P HP _ db _ _ _ _ _ Hd B0 E1) as W1F.
  destruct (HPs _ db Hmn _ _ _ _ _ _ E2) as [X2 W2].
  pose proof (proj2 (HP _ db Hmn) _ _ _ _ _ _ E2) as W2F.
  subst c2'. set (cE := mk_cst (c_locals c2 ++ [I32; I32]) (c_data c2) (c_insts c2)) in *.
  assert (X3 : ext c2 cE) by apply ext_fresh.
  assert (X13 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact X3]).
  assert (X03 : ext c0 cE) by (eapply ext_trans; [exact X1 | exact X13]).
  assert (Eent : nth_error (wm_funcs M) k = Some fl) by (rewrite <- Ek', Ef_M; apply funcs_at; reflexivity).
  assert (Hmo : mod_ok L M cE).
  { exists (ix ++ [reset_carried; clear_func (ctop sts c3'); fl; fs; fd]). rewrite Ef_M, Eix, <- !app_assoc. reflexivity. }
  rewrite Ed_M in Hdat. pose proof (Forall_inv Hdat) as Dd. cbn [d_offset d_bytes] in Dd.
  assert (Hdo : data_ok db (c_data cE) (mem_bytes m) hp) by (rewrite Edx in Dd; exact (data_ok_prefix _ _ _ _ _ Dd)).
  assert (LcE : exists a, c_locals cE = I32 :: a).
  { destruct X03 as [[a Ea] _]. rewrite Ea, Ec0. cbn. eexists; reflexivity. }
  destruct LcE as [aL EaL].
  (* the inputs *)
  assert (Hbl : (b + length img <= N.to_nat hp)%nat) by lia.
  destruct (enc_rels_fsY m (N.to_nat hp) tab_base db sts facts b img He Hag Hbl Hbb) as (hsc & Lh & Lf & Hh & Hr).
  rewrite N2Nat.id in Hr.
  pose proof A as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Hdb : (db <= hp)%N) by lia.
  assert (Hdb8 : (tab_base < db)%N) by (unfold db, heap_base, tab_hdr, tab_base; lia).
  assert (Hout : forall cE', GirWasmFoot.outs tab_base db db cE') by (intros; apply outs_above; lia).
  set (hs := map (fun pc => (Z.of_nat (fst pc), Z.of_nat (snd pc))) hsc).
  set (G0 := map raw_rel facts).
  set (Post := fun (s' : state) (st' : list val) => exists tabs, run_prog pld G0 = Some (GT tabs) /\ st' = [V32 0] /\
                 length tabs = length sts /\ cinv M sts (map rows_of tabs) (s_globals s') (s_mem s') /\
                 exists top, nth_error (s_globals s') 1 = Some (V32 (Z.of_N top)) /\
                   cfoot sts (map rows_of tabs) (mem_bytes (s_mem s')) top /\
                   load_boundary sts tabs (mem_bytes m) (mem_bytes (s_mem s')) hp top).
  set (s0 := mk_state (V32 (Z.of_nat b) :: map default_val aL) g m).
  assert (T0 : map typeof (s_locals s0) = c_locals cE) by (rewrite EaL; unfold s0; cbn [s_locals map typeof]; rewrite typeof_defaults; reflexivity).
  destruct F as [|F].
  { unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi. rewrite Ef in Hi. cbn in Hi. discriminate. }
  assert (W : wp M (exec F M) (pro ++ cd ++ cm ++ ([ILocalSet kr; IConst I32 0; ILocalSet (kr + 1)] ++ te ++
                 [IGlobalGet 0; IGlobalSet 1; IConst I32 0])) s0 [] Post).
  { apply wp_app.
    destruct X03 as [[sfx Esfx] _].
    rewrite Ec0 in Esfx. cbn [c_locals] in Esfx.
    assert (Ty0 : map typeof (s_locals s0) = c_locals (mk_cst [I32] [] []) ++ repeat I32 (2 * length sts) ++ sfx)
      by (rewrite T0, Esfx; cbn; reflexivity).
    destruct (fresh_types (s_locals s0) (mk_cst [I32] [] []) (repeat I32 (2 * length sts)) sfx Ty0) as [Ls0 Tsl].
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
      replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j)))%N with (N.of_nat (b + 8 * j)) by lia.
      replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j) + 4))%N with (N.of_nat (b + 8 * j + 4)) by lia.
      assert (Hjl : (j < length sts)%nat) by (rewrite <- Lh; apply nth_error_Some; congruence).
      assert (Limg : (8 * length sts <= length img)%nat) by (destruct (encode_rels_bounds _ _ _ _ He); lia).
      split; [unfold mem_size in *; lia |]. split; [exact E1a | exact E1b].
    - intros ls1 T1 O1 S1.
      set (s1 := with_locals s0 ls1).
      assert (Ent : forall j e v, nth_error Gi j = Some e -> nth_error G0 j = Some v ->
                exists tys rows pcn, nth_error sts j = Some tys /\ nth_error facts j = Some rows /\ nth_error hsc j = Some pcn /\
                  e = (YV (YRaw tys), (1 + 2 * j)%nat) /\ v = raw_rel rows /\
                  lslice ls1 (snd e) (nflat (fst e)) = [V32 (Z.of_nat (fst pcn)); V32 (Z.of_nat (snd pcn))]).
      { intros j e v Ee Ev. assert (Hjl : (j < length sts)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
        destruct (nth_error sts j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
        destruct (nth_error facts j) as [rows|] eqn:Er; [| apply nth_error_None in Er; lia].
        destruct (nth_error hsc j) as [pcn|] eqn:Ejn; [| apply nth_error_None in Ejn; lia].
        rewrite (NG0 j tys Et) in Ee. injection Ee as <-. unfold G0 in Ev. rewrite nth_error_map, Er in Ev. injection Ev as <-.
        exists tys, rows, pcn. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
        split; [cbn; reflexivity |]. split; [reflexivity |].
        cbn [fst snd]. unfold nflat. cbn [flat length].
        assert (Ej' : nth_error hs j = Some (Z.of_nat (fst pcn), Z.of_nat (snd pcn))) by (unfold hs; rewrite nth_error_map, Ejn; reflexivity).
        pose proof (S1 j _ Ej') as Es. cbn [c_locals length] in Es. exact Es. }
      assert (Hi1 : minv L db M cE Gi [] G0 [] n0 hp s1).
      { split; [exact Hmo |]. split; [cbn; rewrite T1; exact T0 |]. split; [exact A |]. split; [exact Hdo |].
        split; [| split; [constructor |]; split; [exact B0 | constructor]].
        apply Forall2_nth_intro; [unfold G0; rewrite length_map; lia |].
        intros j e v Ee Ev. destruct (Ent j e v Ee Ev) as (tys & rows & pcn & Et & Er & Ejn & -> & -> & Es).
        unfold gloc. cbn [fst snd] in Es. cbn [fst snd s1 with_locals s_locals s_mem]. rewrite Es. exact (proj1 (Hr j tys rows pcn Et Er Ejn)). }
      assert (HF1 : fenv tab_base db (mem_bytes (s_mem s1)) hp (s_locals s1) Gi G0).
      { apply Forall2_nth_intro; [unfold G0; rewrite length_map; lia |].
        intros j e v Ee Ev. destruct (Ent j e v Ee Ev) as (tys & rows & pcn & Et & Er & Ejn & -> & -> & Es).
        cbn [fst snd] in Es. cbn [fst snd s1 with_locals s_locals s_mem]. rewrite Es. exact (proj2 (Hr j tys rows pcn Et Er Ejn)). }
      apply wp_app. eapply wp_mono; [| apply (wp_and _ _ _ _ _ _ _ (W1 M F G0 s1 [] hp cE X13 Hi1)
                                                (W1F M F G0 s1 [] hp cE tab_base db X13 Hi1 Hdb (Hout _) HF1))].
      intros s2 st2 [[-> [hp1 [Gr1 [G' [Ed Hi2]]]]] HFd].
      pose proof (HFd hp1 G' Gr1 Ed) as HG2. clear HFd.
      assert (Hdb1 : (db <= hp1)%N) by (destruct Gr1 as [_ [_ [_ [_ L1]]]]; lia).
      apply wp_app. eapply wp_mono; [| apply (wp_and _ _ _ _ _ _ _ (W2 M F G' [] s2 [] hp1 cE X3 Hi2)
                                                (W2F M F G' [] s2 [] hp1 cE tab_base db X3 Hi2 Hdb1 (Hout _) HG2 (Forall2_nil _)))].
      intros s3 st3 [[T3 [hp3 [Gr3 [v [ws [Ev [-> Rv]]]]]]] HF3].
      pose proof (HF3 hp3 v ws Gr3 eq_refl Ev Rv) as Fv. clear HF3.
      destruct ws as [|w ws]; [destruct v; contradiction |]. destruct w as [pz|]; [| destruct v; contradiction].
      destruct ws; [| destruct v; contradiction]. destruct v as [| | | | tabs | | | | | | ]; try contradiction.
      destruct Rv as [Rp Hfl]. destruct Fv as [_ Hfy]. cbn [rev app].
      pose proof Gr3 as [_ [Tg3 [A3 Mo3]]]. pose proof Gr1 as [_ [Tg1 [_ Mo1]]].
      pose proof A3 as [g3 [Eg3 [Hle3 [H83 [H323 Hpg3]]]]].
      assert (Eg3t : g3 = V32 z1 :: g'').
      { assert (E : tl (s_globals s3) = tl g) by (rewrite Tg3, Tg1; reflexivity). rewrite Eg3 in E. exact E. }
      assert (Lhp : (hp <= hp3)%N) by (destruct Mo1, Mo3; lia).
      assert (Ltabs : length tabs = length sts) by (rewrite (flds_length _ _ _ _ _ Hfl); exact Lts).
      (* the epilogue: the result record in [kr], each table's header *)
      cbn [app].
      assert (Nk0 : nth_error (c_locals cE) kr = Some I32) by (unfold cE, kr; cbn [c_locals]; rewrite <- (Nat.add_0_r (length (c_locals c2))); rewrite nth_app_len; reflexivity).
      assert (Nk1 : nth_error (c_locals cE) (kr + 1) = Some I32) by (unfold cE, kr; cbn [c_locals]; rewrite nth_app_len; reflexivity).
      destruct (ltyp s3 (c_locals cE) kr I32 T3 Nk0) as [w0 [K0 Tw0]].
      apply (wp_lset' M _ kr _ s3 [] _ (V32 pz) w0 K0 Tw0).
      set (s4 := setl s3 kr (V32 pz)).
      assert (T4 : map typeof (s_locals s4) = c_locals cE) by (eapply typeof_setl'; [exact K0 | exact Tw0 | exact T3]).
      apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0.
      destruct (ltyp s4 (c_locals cE) (kr + 1) I32 T4 Nk1) as [w1 [K1 Tw1]].
      apply (wp_lset' M _ (kr + 1) _ s4 [] _ (V32 0) w1 K1 Tw1).
      set (s5 := setl s4 (kr + 1) (V32 0)).
      assert (Kr5 : lv s5 kr (V32 pz)).
      { unfold s5, lv. rewrite (setl_ne s4 (kr + 1) (V32 0) kr w1 K1) by lia. eapply lv_setl_same. exact K0. }
      assert (Kf5 : lv s5 (kr + 1) (V32 0)) by (eapply lv_setl_same; exact K1).
      assert (Mem5 : s_mem s5 = s_mem s3) by (unfold s5, s4; rewrite !setl_mem; reflexivity).
      assert (Glob5 : s_globals s5 = s_globals s3) by (unfold s5, s4; rewrite !setl_globals; reflexivity).
      assert (Hdbt : (tab_hdr (0 + length ts) + 8 = db)%N) by (rewrite Lts; reflexivity).
      apply (tabs_out_wp M (exec F M) kr (kr + 1) ts (offsets 0 ts) 0 _ s5 [] Post pz 0 z1 te Ete Kr5 Kf5 ltac:(lia) Rp).
      + rewrite Mem5. unfold mem_size in *. lia.
      + lia.
      + rewrite Glob5, Eg3, Eg3t. reflexivity.
      + intros i t off Eti Eoi. rewrite Mem5.
        destruct (flds_nth _ _ _ _ _ i t off Hfy Eti Eoi) as [vi [Evi Hvi]].
        pose proof (load_types_nth ts sts Tts) as Tn.
        destruct (nth_error sts i) as [tys|] eqn:Esi;
          [| apply nth_error_None in Esi; apply nth_error_Some_length' in Eti; lia].
        destruct (Tn i t tys Eti Esi) as [-> | ->]; cbn [slot_size].
        * cbn [rY] in Hvi. destruct vi; try contradiction; destruct Hvi as [[Hin _] Ho];
            (destruct (outs_side tab_base db _ 8 Hdb8 ltac:(lia) Ho) as [Os | Os];
             [split; [unfold inb in Hin; unfold mem_size in *; lia | left; exact Os] |
              split; [unfold inb in Hin; unfold mem_size in *; lia | right; lia]]).
        * cbn [rY] in Hvi. destruct vi; try contradiction. destruct Hvi as [[Hin _] Ho].
          destruct (outs_side tab_base db _ 4 Hdb8 ltac:(lia) Ho) as [Os | Os];
            [split; [unfold inb in Hin; unfold mem_size in *; lia | left; exact Os] |
             split; [unfold inb in Hin; unfold mem_size in *; lia | right; lia]].
      + intros s6 Gl6 Pg6 _ Ag6 Te6.
        apply wp_cons. cbn [step exec_basic]. rewrite Gl6, Glob5, Eg3, Eg3t. cbn [nth_error].
        apply wp_cons. cbn [step exec_basic]. rewrite Gl6, Glob5, Eg3, Eg3t.
        cbn [set_val typeof vt_eqb with_globals].
        apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0. apply wp_nil.
        exists tabs. split; [unfold run_prog; rewrite Ed; exact Ev |]. split; [reflexivity |]. split; [exact Ltabs |].
        cbn [s_globals s_mem].
        set (mf := mem_bytes (s_mem s6)). set (m3 := mem_bytes (s_mem s3)).
        assert (Agf : agree_out tab_base db hp3 m3 mf).
        { intros x Hx Ho. unfold mf, m3. rewrite Ag6, Mem5; [reflexivity |].
          destruct Ho as [Ho | Ho]; [left; unfold tab_hdr; lia | right; lia]. }
        assert (Hfoot : cfoot sts (map rows_of tabs) mf hp3).
        { intros j tys l Ej El. rewrite nth_error_map in El.
        destruct (nth_error tabs j) as [vj|] eqn:Evj; [| discriminate]. injection El as <-.
        assert (Hjn : (j < length ts)%nat) by (rewrite Lts; apply nth_error_Some; congruence).
        destruct (nth_error ts j) as [t|] eqn:Etj; [| apply nth_error_None in Etj; lia].
        destruct (nth_error (offsets 0 ts) j) as [off|] eqn:Eoj; [| apply nth_error_None in Eoj; rewrite offsets_len in Eoj; lia].
        destruct (flds_nth _ _ _ _ _ j t off Hfy Etj Eoj) as [vi [Evi Hvi]]. rewrite Evj in Evi. injection Evi as <-.
        pose proof (load_types_nth ts sts Tts) as Tn.
        pose proof (tabs_eff_nth _ _ _ _ _ _ j t off Te6 Etj Eoj) as Tj. cbn [Nat.add] in Tj.
        assert (Flj : forallb flat_col tys = true) by (rewrite forallb_forall in Fo; apply Fo; eapply nth_error_In; exact Ej).
        rewrite Mem5 in Tj. fold m3 mf in Tj.
        destruct (Tn j t tys Etj Ej) as [-> | ->].
        * destruct Tj as [T0' [T4' T8']].
          assert (Hhdr : (tab_hdr j + 12 <= db)%N).
          { assert (Hjl : (j < nt)%nat) by lia. unfold db, heap_base, tab_hdr in *. lia. }
          exact (ctabF_arr tab_base db m3 mf hp3 j tys (Z.to_N pz + off) vj Flj Hhdr
            ltac:(lia) Hdb8 H323 Hvi Agf T0' T4' T8').
        * destruct Tj as [Es Uh].
          exact (proj1 (ctabF_ref tab_base db m3 mf hp3 j tys (Z.to_N pz + off) vj Flj Hdb8 H323 Hvi Agf Es Uh)). }
        split.
        { exists hp3, hp3, g''. split; [reflexivity |].
          split; [exists (V32 (Z.of_N hp3) :: g''); split; [reflexivity |];
                  unfold with_globals; cbn [s_mem]; unfold mem_size in *; rewrite Pg6, Mem5;
                  split; [exact Hle3 |]; split; [exact H83 |]; split; [exact H323 | exact Hpg3] |].
          split; [change (db <= hp3 <= hp3)%N; lia |]. split.
          { rewrite Ed_M. constructor; [| constructor]. cbn [d_offset d_bytes].
            assert (Dm3 : data_ok db (c_data c3') m3 hp3) by (eapply data_ok_mono; [| exact Dd]; eapply mono_trans; [exact Mo1 | exact Mo3]).
            destruct Dm3 as [Dl Dr]. split; [exact Dl |]. rewrite <- Dr at 2. apply read_bytes_ext. intros y Hy.
            apply Agf; lia. }
          split; [rewrite length_map; exact Ltabs |]. intros j tys l Ej El.
          eapply ctabF_ctab. exact (Hfoot j tys l Ej El). }
        exists hp3. split; [reflexivity |]. split; [exact Hfoot |].
        exists m3, (Z.to_N pz), ts.
        split; [exact Lhp |]. split.
        { exact (proj1 (mono_trans _ _ _ _ _ _ Mo1 Mo3)). }
        split; [exact Agf |]. split; [exact Lts |]. split; [exact Tts |].
        split; [exact Hfy |]. rewrite Mem5 in Te6. exact Te6. }
  (* the call *)
  unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi.
  rewrite Ef in Hi. cbn [fn_params fn_results fn_body length Nat.leb firstn rev app args_ok typeof vt_eqb andb skipn] in Hi.
  unfold call_locals in Hi. cbn [fn_params fn_locals app] in Hi.
  replace (match c_locals c2 ++ [I32; I32] with [] => [] | _ :: l => l end) with aL in Hi
    by (change (c_locals c2 ++ [I32; I32]) with (c_locals cE); rewrite EaL; reflexivity).
  cbn [s_globals s_mem] in Hi.
  rewrite exec_S in Hi.
  fold s0 in Hi.
  unfold wp in W.
  destruct (seq (step M (exec F M)) _ s0 []) as [s1 st1 | [|j] s1 st1 | s1 st1 | |] eqn:Es;
    cbn [call_out] in Hi; try discriminate; try contradiction.
  destruct W as [tabs [Er [-> [Lt Hcv]]]].
  cbn [length Nat.eqb] in Hi. injection Hi as <- <-. exists tabs. cbn [s_mem s_globals app]. auto.
Qed.

Theorem load_sound_boundary : forall L (P : ge -> bool), (forall e db, P e = true -> sime_f L db e) ->
  forall pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st,
  forallb P (gp_defs pld) = true -> P (gp_main pld) = true ->
  forallb P (gp_defs pdm) = true -> P (gp_main pdm) = true ->
  compile_carried L pst pld pdm ins sts outs = Some M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: g'') m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts facts b = Some img -> wc_agrees (getm m) b img -> (N.of_nat (b + length img) <= hp)%N ->
  (heap_base (length sts) <= N.of_nat b)%N ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: g'') m = ONormal s st ->
  exists tabs, run_prog pld (map raw_rel facts) = Some (GT tabs) /\ st = [V32 0] /\ length tabs = length sts /\
    cinv M sts (map rows_of tabs) (s_globals s) (s_mem s) /\
    exists top, nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
      cfoot sts (map rows_of tabs) (mem_bytes (s_mem s)) top /\
      load_boundary sts tabs (mem_bytes m) (mem_bytes (s_mem s)) hp top.
Proof.
  intros L P HP pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st Hd Hmn Hdd Hmd Hc.
  exact (load_sound_boundary_sh L P HP pld pdm sts M facts b img F hp z1 g'' m k s st Hd Hmn Hdd Hmd
    (compile_carried_load_shape _ _ _ _ _ _ _ _ Hc)).
Qed.

Theorem load_sound_foot : forall L (P : ge -> bool), (forall e db, P e = true -> sime_f L db e) ->
  forall pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st,
  forallb P (gp_defs pld) = true -> P (gp_main pld) = true ->
  forallb P (gp_defs pdm) = true -> P (gp_main pdm) = true ->
  compile_carried L pst pld pdm ins sts outs = Some M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: g'') m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts facts b = Some img -> wc_agrees (getm m) b img -> (N.of_nat (b + length img) <= hp)%N ->
  (heap_base (length sts) <= N.of_nat b)%N ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: g'') m = ONormal s st ->
  exists tabs, run_prog pld (map raw_rel facts) = Some (GT tabs) /\ st = [V32 0] /\ length tabs = length sts /\
    cinv M sts (map rows_of tabs) (s_globals s) (s_mem s) /\
    exists top, nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
      cfoot sts (map rows_of tabs) (mem_bytes (s_mem s)) top.
Proof.
  intros L P HP pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st
    Hd Hmn Hdd Hmd Hc Hk A Hdat He Hag Hb Hbb Hi.
  destruct (load_sound_boundary L P HP pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st
    Hd Hmn Hdd Hmd Hc Hk A Hdat He Hag Hb Hbb Hi)
    as (tabs & Er & Est & Lt & C & top & Etop & Foot & Trace).
  exists tabs. split; [exact Er |]. split; [exact Est |]. split; [exact Lt |].
  split; [exact C |]. exists top. auto.
Qed.

Theorem load_sound : forall L (P : ge -> bool), (forall e db, P e = true -> sime_f L db e) ->
  forall pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st,
  forallb P (gp_defs pld) = true -> P (gp_main pld) = true ->
  forallb P (gp_defs pdm) = true -> P (gp_main pdm) = true ->
  compile_carried L pst pld pdm ins sts outs = Some M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: g'') m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts facts b = Some img -> wc_agrees (getm m) b img -> (N.of_nat (b + length img) <= hp)%N ->
  (heap_base (length sts) <= N.of_nat b)%N ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: g'') m = ONormal s st ->
  exists tabs, run_prog pld (map raw_rel facts) = Some (GT tabs) /\ st = [V32 0] /\ length tabs = length sts /\
    cinv M sts (map rows_of tabs) (s_globals s) (s_mem s).
Proof.
  intros L P HP pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st Hd Hmn Hdd Hmd Hc Hk A Hdat He Hag Hb Hbb Hi.
  destruct (load_sound_foot L P HP pst pld pdm ins sts outs M facts b img F hp z1 g'' m k s st
    Hd Hmn Hdd Hmd Hc Hk A Hdat He Hag Hb Hbb Hi) as (tabs & Er & Est & Lt & Hcv & Hfoot).
  exists tabs. auto.
Qed.

Timeout 300 Print Assumptions ctabF_arr.
Timeout 300 Print Assumptions ctabF_ref.
Timeout 300 Print Assumptions ctab_arr.
Timeout 300 Print Assumptions ctab_ref.
Timeout 300 Print Assumptions load_sound_foot.
Timeout 300 Print Assumptions load_sound_boundary.
Timeout 300 Print Assumptions load_sound_boundary_sh.
Timeout 300 Print Assumptions compile_carried_load_shape.
Timeout 300 Print Assumptions load_sound.
Timeout 300 Print Assumptions tab_type_ok_spec.
Timeout 300 Print Assumptions load_types_nth.
Timeout 300 Print Assumptions cload_inv.
