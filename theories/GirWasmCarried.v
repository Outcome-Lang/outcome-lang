(** * Carried state through the compiled module: the invariant, reset, dump

    [GirWasm.compile_carried] builds one module from [GirGen.genh]'s three
    programs: [load] builds the state relations' tables in the module's
    memory, [step] runs a tick on them (updating them, in place or not),
    [dump] reads them back as facts. Between calls the tables live in the
    module's memory: table [j]'s header {ptr, count, capacity} at
    [tab_hdr j], its rows (and every string byte they reference) below
    global 1, the carried region's top, which [reset] does not reach.

    This file:
    - [cinv M sts rows g m]: the carried invariant on the module's globals
      [g] and memory [m]: global 0 is an arena top at or above global 1,
      the static data is below global 1, and each table [j] (row types
      [nth j sts]) is [GRef j (nth j rows)] read through its header, below
      global 1 ([ctab]);
    - [cinv_reset] ([reset] keeps it, at the arena top global 1),
      [cinv_write] (any write at or above global 1 keeps it, with any new
      arena top: what the host does when it writes inputs into the gap);
    - [dump_sound]: under [cinv], a normal return of [dump] gives a header
      that [WasmCodec.decode_rels] reads as GIR's [run_prog dump] on the
      tables, and [cinv] still holds (the dump writes only above the
      arena's top). *)

From Stdlib Require Import Ascii String ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmFoldL GirWasmMap GirWasmArith WasmCodec GirWasmTick GirWasmTickOut
  GirGen GirFrame.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The invariant *)

Definition tab_ty (tys : list ty) : gty := YT (map ty_gty tys).

(** Table [j], of row types [tys], holds [l]: its header at [tab_hdr j], its
    rows and every byte they reference below [g1]. *)
Definition ctab (m : N -> byte) (g1 : N) (j : nat) (tys : list ty) (l : list gv) : Prop :=
  rflat m g1 (YRef (tab_ty tys)) [V32 (Z.of_N (tab_hdr j))] (GRef j l).

Definition cinv (M : wmodule) (sts : list (list ty)) (rows : list (list gv)) (g : list val) (m : mem) : Prop :=
  exists hp g1 g', g = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: g' /\
    arena g m hp /\ (heap_base (length sts) <= g1 <= hp)%N /\
    Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) g1) (wm_data M) /\
    length rows = length sts /\
    forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l -> ctab (mem_bytes m) g1 j tys l.

Lemma ctab_mono : forall m m' g1 g1' j tys l, mono m m' g1 g1' -> ctab m g1 j tys l -> ctab m' g1' j tys l.
Proof. intros m m' g1 g1' j tys l Hm H. exact (rflat_mono _ _ _ _ _ _ _ Hm H). Qed.

Lemma data_ok_all_mono : forall ds m m' lim lim', mono m m' lim lim' ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) m lim) ds -> Forall (fun d => data_ok (d_offset d) (d_bytes d) m' lim') ds.
Proof. intros ds m m' lim lim' Hm H. eapply Forall_impl; [| exact H]. intros d Hd. eapply data_ok_mono; eauto. Qed.

(** Any write at or above global 1, and any new arena top at or above it,
    keep the invariant. *)
Lemma cinv_write : forall M sts rows hp g1 g' m hp' m',
  cinv M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: g') m ->
  same_below g1 (mem_bytes m) (mem_bytes m') ->
  arena (V32 (Z.of_N hp') :: V32 (Z.of_N g1) :: g') m' hp' -> (g1 <= hp')%N ->
  cinv M sts rows (V32 (Z.of_N hp') :: V32 (Z.of_N g1) :: g') m'.
Proof.
  intros M sts rows hp g1 g' m hp' m' [hp0 [g10 [g0 [E [A [L [D [Lr T]]]]]]]] Sb A' L'.
  injection E as E1 E2 <-. apply N2Z.inj in E1. apply N2Z.inj in E2. subst hp0 g10.
  assert (Hm : mono (mem_bytes m) (mem_bytes m') g1 g1) by (split; [exact Sb | lia]).
  exists hp', g1, g'. split; [reflexivity |]. split; [exact A' |]. split; [lia |].
  split; [exact (data_ok_all_mono _ _ _ _ _ Hm D) |]. split; [exact Lr |].
  intros j tys l Ej El. exact (ctab_mono _ _ _ _ _ _ _ Hm (T j tys l Ej El)).
Qed.

Lemma cinv_globals : forall M sts rows g m, cinv M sts rows g m ->
  exists hp g1 g', g = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: g' /\ (g1 <= hp)%N /\ arena g m hp.
Proof. intros M sts rows g m [hp [g1 [g' [E [A [L _]]]]]]. exists hp, g1, g'. split; [exact E |]. split; [lia | exact A]. Qed.

(** [reset]: the arena's top back to global 1; nothing else changes. *)
Lemma cinv_reset : forall M sts rows g m F k s st,
  nth_error (wm_funcs M) k = Some reset_carried -> cinv M sts rows g m ->
  invoke F M k [] g m = ONormal s st ->
  exists hp g1 g', g = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: g' /\
    st = [V32 (Z.of_N g1)] /\ s_globals s = V32 (Z.of_N g1) :: V32 (Z.of_N g1) :: g' /\ s_mem s = m /\
    cinv M sts rows (s_globals s) (s_mem s).
Proof.
  intros M sts rows g m F k s st Hk Hc Hi.
  pose proof Hc as [hp [g1 [g' [E [A [L [D [Lr T]]]]]]]].
  destruct F as [|F]; [unfold invoke in Hi; cbn in Hi; rewrite Hk in Hi; discriminate |].
  unfold invoke in Hi. cbn [step] in Hi. rewrite Hk in Hi. subst g.
  cbn in Hi. injection Hi as <- <-.
  exists hp, g1, g'. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  cbn [s_globals s_mem].
  destruct A as [g0 [E0 [Hle [H8 [H32 Hpg]]]]].
  assert (Hb : (16 <= heap_base (length sts))%N) by (unfold heap_base, tab_hdr, tab_base; lia).
  exists g1, g1, g'. split; [reflexivity |].
  split; [exists (V32 (Z.of_N g1) :: g'); split; [reflexivity |]; split; [lia |]; split; [lia |]; split; [lia | exact Hpg] |].
  split; [lia |]. split; [exact D |]. split; [exact Lr | exact T].
Qed.

(** ** The prologue: [tab_globals] *)

Lemma tab_globals_static : forall tss j c Gs code c', tab_globals j tss c = (Gs, code, c') ->
  c' = mk_cst (c_locals c ++ repeat I32 (length tss)) (c_data c) (c_insts c) /\ length Gs = length tss /\
  forall i tys, nth_error tss i = Some tys -> nth_error Gs i = Some (YRef (tab_ty tys), (length (c_locals c) + i)%nat).
Proof.
  induction tss as [|tys tss IH]; intros j c Gs code c' H; cbn [tab_globals] in H.
  - injection H as <- <- <-. destruct c; cbn. rewrite app_nil_r. split; [reflexivity |]. split; [reflexivity |].
    intros [|i]; discriminate.
  - unfold fresh_vt in H. cbn [fst snd] in H.
    destruct (tab_globals (S j) tss (mk_cst (c_locals c ++ [I32]) (c_data c) (c_insts c))) as [[Gs1 code1] c2] eqn:E.
    injection H as <- <- <-.
    destruct (IH _ _ _ _ _ E) as [-> [L R]]. cbn [c_locals c_data c_insts length].
    split; [rewrite <- app_assoc; reflexivity |]. split; [cbn; lia |].
    intros [|i] tys1 Ei; cbn in Ei |- *.
    + injection Ei as <-. rewrite Nat.add_0_r. reflexivity.
    + rewrite (R i tys1 Ei). cbn [c_locals]. rewrite length_app. cbn [length]. f_equal. f_equal. lia.
Qed.

Lemma tab_globals_wp : forall M run tss j c Gs code c' s st (P : state -> list val -> Prop),
  tab_globals j tss c = (Gs, code, c') ->
  (length (c_locals c) + length tss <= length (s_locals s))%nat ->
  map typeof (lslice (s_locals s) (length (c_locals c)) (length tss)) = repeat I32 (length tss) ->
  (forall i, (i < length tss)%nat -> Z.of_N (tab_hdr (j + i)) < 2 ^ 32) ->
  (forall ls1, map typeof ls1 = map typeof (s_locals s) ->
     (forall x, (x < length (c_locals c) \/ length (c_locals c) + length tss <= x)%nat ->
        nth_error ls1 x = nth_error (s_locals s) x) ->
     (forall i, (i < length tss)%nat -> nth_error ls1 (length (c_locals c) + i) = Some (V32 (Z.of_N (tab_hdr (j + i))))) ->
     P (with_locals s ls1) st) ->
  wp M run code s st P.
Proof.
  intros M run. induction tss as [|tys tss IH]; intros j c Gs code c' s st P H Ll Ty Hb HP; cbn [tab_globals] in H.
  - injection H as <- <- <-. apply wp_nil. destruct s as [ls g m].
    replace (mk_state ls g m) with (with_locals (mk_state ls g m) ls) by reflexivity.
    apply HP; [reflexivity | auto | intros i Hi; cbn in Hi; lia].
  - unfold fresh_vt in H. cbn [fst snd] in H.
    destruct (tab_globals (S j) tss (mk_cst (c_locals c ++ [I32]) (c_data c) (c_insts c))) as [[Gs1 code1] c2] eqn:E.
    injection H as <- <- <-.
    set (k := length (c_locals c)) in *. cbn [length] in Ll, Ty, Hb, HP.
    destruct (nth_error (s_locals s) k) as [w0|] eqn:Ew0; [| apply nth_error_None in Ew0; lia].
    rewrite (lslice_S _ _ _ w0 Ew0) in Ty. cbn [map repeat] in Ty. injection Ty as Tw0 Ty.
    assert (Hb0 : Z.of_N (tab_hdr j) < 2 ^ 32) by (rewrite <- (Nat.add_0_r j); apply Hb; lia).
    cbn [app]. apply wp_cons. cbn [step exec_basic mkval].
    rewrite (wrap_small I32) by (rewrite modulus32; lia).
    apply wp_lset with (w := w0); [exact Ew0 | rewrite Tw0; reflexivity |].
    set (s1 := with_locals s (lset (s_locals s) k [V32 (Z.of_N (tab_hdr j))])).
    assert (Hk : (k < length (s_locals s))%nat) by lia.
    assert (T1 : map typeof (s_locals s1) = map typeof (s_locals s)).
    { cbn [s1 s_locals with_locals]. apply (typeof_lset _ k _ w0 Ew0). rewrite Tw0. reflexivity. }
    assert (O1 : forall x, x <> k -> nth_error (s_locals s1) x = nth_error (s_locals s) x).
    { intros x D. cbn [s1 s_locals with_locals]. apply nth_error_lset1_other; lia. }
    assert (A1 : nth_error (s_locals s1) k = Some (V32 (Z.of_N (tab_hdr j)))).
    { cbn [s1 s_locals with_locals]. apply nth_error_lset1_same. lia. }
    assert (Ls1 : length (s_locals s1) = length (s_locals s)) by (rewrite <- (length_map typeof), T1, length_map; reflexivity).
    eapply (IH (S j) _ Gs1 code1 c2 s1 st P E).
    + cbn [c_locals]. rewrite length_app. cbn [length]. lia.
    + cbn [c_locals]. rewrite length_app. cbn [length]. replace (k + 1)%nat with (S k) by lia.
      rewrite <- Ty. unfold lslice. rewrite <- !firstn_map, <- !skipn_map. f_equal.
      apply nth_error_ext. intros x. rewrite !nth_error_skipn, !nth_error_map. rewrite O1 by lia. f_equal. f_equal. unfold k. lia.
    + intros i Hi. replace (S j + i)%nat with (j + S i)%nat by lia. apply Hb. lia.
    + intros ls1 T2 O2 S2. cbn [s1 with_locals s_globals s_mem s_locals] in *.
      change (P (with_locals s ls1) st).
      cbn [c_locals] in O2, S2. rewrite length_app in O2, S2. cbn [length] in O2, S2. fold k in O2, S2.
      apply HP.
      * rewrite T2. exact T1.
      * intros x Hx. rewrite O2 by lia. apply O1. lia.
      * intros [|i] Hi.
        { rewrite !Nat.add_0_r, O2 by lia. exact A1. }
        { replace (k + S i)%nat with (k + 1 + i)%nat by lia. replace (j + S i)%nat with (S j + i)%nat by lia.
          apply S2. lia. }
Qed.

(** ** The module *)

Definition ctop (sts : list (list ty)) (c : cst) : N := round8 (heap_base (length sts) + N.of_nat (length (c_data c))).

Lemma compile_carried_inv : forall L step load dump ins sts outs M,
  compile_carried L step load dump ins sts outs = Some M ->
  exists fs c1 fl c2 fd c3,
    cstep L (heap_base (length sts)) step ins sts outs (mk_cst [] [] []) = Some (fs, c1) /\
    cload L (heap_base (length sts)) load sts c1 = Some (fl, c2) /\
    cdump L (heap_base (length sts)) dump sts c2 = Some (fd, c3) /\
    wm_funcs M = alloc :: pl_funcs L ++ c_insts c3 ++ [reset_carried; clear_func (ctop sts c3); fl; fs; fd] /\
    wm_globals M = [mk_global I32 true (Z.of_N (ctop sts c3)); mk_global I32 true (Z.of_N (ctop sts c3))] /\
    wm_data M = [mk_data (heap_base (length sts)) (c_data c3)] /\
    find_export reset_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3))) /\
    find_export clear_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3) + 1)) /\
    find_export load_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3) + 2)) /\
    find_export step_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3) + 3)) /\
    find_export dump_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3) + 4)).
Proof.
  intros L step load dump ins sts outs M H. unfold compile_carried in H.
  destruct (cstep L (heap_base (length sts)) step ins sts outs (mk_cst [] [] [])) as [[fs c1]|] eqn:E1; [| discriminate].
  destruct (cload L (heap_base (length sts)) load sts c1) as [[fl c2]|] eqn:E2; [| discriminate].
  destruct (cdump L (heap_base (length sts)) dump sts c2) as [[fd c3]|] eqn:E3; [| discriminate].
  cbn in H. injection H as <-.
  exists fs, c1, fl, c2, fd, c3. repeat split; try reflexivity.
  all: try assumption. all: cbn; f_equal; f_equal; lia.
Qed.

Lemma funcs_at : forall L c3 rest i f, nth_error rest i = Some f ->
  nth_error (alloc :: pl_funcs L ++ c_insts c3 ++ rest) (inst_base L + length (c_insts c3) + i) = Some f.
Proof.
  intros L c3 rest i f H. unfold inst_base. cbn [Nat.add nth_error].
  rewrite nth_error_app2 by lia. rewrite nth_error_app2 by lia.
  replace (length (pl_funcs L) + length (c_insts c3) + i - length (pl_funcs L) - length (c_insts c3))%nat with i by lia.
  exact H.
Qed.

(** ** [dump] *)

Lemma cdump_inv : forall L db p sts c00 f c, cdump L db p sts c00 = Some (f, c) ->
  exists Gt pro c0 Gs cd c1 ts cm c2,
    tab_globals 0 sts (mk_cst [] (c_data c00) (c_insts c00)) = (Gt, pro, c0) /\
    cdefs L db Gt (gp_defs p) c0 = Some (Gs, cd, c1) /\
    cexp L db Gs [] (gp_main p) c1 = Some (YT ts, cm, c2) /\
    length ts = length sts /\ forallb out_ok (combine ts sts) = true /\ forallb (forallb flat_col) sts = true /\
    c = mk_cst (c_locals c2 ++ scratch) (c_data c2) (c_insts c2) /\
    f = mk_func [] [I32] (c_locals c2 ++ scratch) (pro ++ cd ++ cm ++ tick_epi (length (c_locals c2)) ts sts).
Proof.
  intros L db p sts c00 f c H. unfold cdump in H.
  destruct (forallb (forallb flat_col) sts) eqn:Fo; [| discriminate].
  destruct (tab_globals 0 sts (mk_cst [] (c_data c00) (c_insts c00))) as [[Gt pro] c0] eqn:Ein.
  destruct (cdefs L db Gt (gp_defs p) c0) as [[[Gs cd] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs [] (gp_main p) c1) as [[[rt cm] c2]|] eqn:E2; [| discriminate].
  destruct rt as [| | | | | ts | | | | | | ]; try discriminate.
  destruct (Nat.eqb (length ts) (length sts)) eqn:Elen; [| discriminate]. apply Nat.eqb_eq in Elen.
  unfold rows_epi in H. rewrite Elen, Nat.leb_refl in H. cbn [andb] in H.
  destruct (forallb out_ok (combine ts sts)) eqn:Eok; [| discriminate].
  cbv beta iota zeta delta [fresh_vt c_locals c_data c_insts] in H.
  injection H as <- <-.
  replace (firstn (length sts) ts) with ts by (rewrite <- Elen, firstn_all; reflexivity).
  exists Gt, pro, c0, Gs, cd, c1, ts, cm, c2. repeat split; try assumption.
  - unfold scratch. rewrite <- !app_assoc. reflexivity.
  - unfold scratch, tick_epi. rewrite <- !app_assoc. cbn [app].
    rewrite !length_app. cbn [length]. repeat rewrite <- Nat.add_assoc. reflexivity.
Qed.

(** The tables as the dump's globals: each header's address holds its table. *)
Lemma tab_menv : forall m g1 hp sts rows Gt ls1,
  (g1 <= hp)%N -> length rows = length sts -> length Gt = length sts ->
  (forall j tys, nth_error sts j = Some tys -> nth_error Gt j = Some (YRef (tab_ty tys), j)) ->
  (forall j, (j < length sts)%nat -> nth_error ls1 j = Some (V32 (Z.of_N (tab_hdr j)))) ->
  (forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l -> ctab m g1 j tys l) ->
  menv m hp ls1 Gt (tagged rows).
Proof.
  intros m g1 hp sts rows Gt ls1 Lg Lr LG NG S1 Tab.
  apply Forall2_nth_intro; [rewrite length_tagged; lia |].
  intros j e v Ee Ev. assert (Hj : (j < length sts)%nat) by (rewrite <- LG; apply nth_error_Some; congruence).
  destruct (nth_error sts j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
  destruct (nth_error rows j) as [l|] eqn:El; [| apply nth_error_None in El; lia].
  rewrite (NG j tys Et) in Ee. injection Ee as <-. rewrite (nth_tagged rows j l El) in Ev. injection Ev as <-.
  unfold gloc. cbn [fst snd]. unfold nflat. cbn [flat length].
  rewrite (lslice_S _ _ _ _ (S1 j Hj)). unfold lslice at 1. cbn [firstn].
  apply (rflat_mono _ m m g1 hp); [split; [intros x _; reflexivity | exact Lg] |].
  exact (Tab j tys l Et El).
Qed.

(** [dump]: under the invariant, a normal return gives the header of GIR's
    dump on the tables (decoded as [WasmCodec.decode_rels] reads it), and
    the invariant still holds. *)
Theorem dump_sound : forall L (P : ge -> bool), (forall e db, P e = true -> sime L db e) ->
  forall pst pld pdm ins sts outs M rows g m F k s st,
  forallb P (gp_defs pdm) = true -> P (gp_main pdm) = true ->
  compile_carried L pst pld pdm ins sts outs = Some M ->
  find_export dump_name (wm_exports M) = Some (EFunc k) ->
  cinv M sts rows g m ->
  invoke F M k [] g m = ONormal s st ->
  exists v res h, run_prog pdm (tagged rows) = Some v /\ tick_rows v = Some res /\ st = [V32 h] /\
    decode_rels (getm (s_mem s)) sts (Z.to_nat h) = (if wc_oks sts res then Some res else None) /\
    cinv M sts rows (s_globals s) (s_mem s).
Proof.
  intros L P HP pst pld pdm ins sts outs M rows g m F k s st Hd Hmn Hc Hk Hcv Hi.
  destruct (compile_carried_inv _ _ _ _ _ _ _ _ Hc)
    as (fs & c1' & fl & c2' & f & c & _ & _ & Ecd & Ef_M & _ & Ed_M & _ & _ & _ & _ & Ek).
  rewrite Ek in Hk. injection Hk as Ek'.
  set (db := heap_base (length sts)) in *.
  destruct (cdump_inv L db pdm sts c2' f c Ecd)
    as (Gt & pro & c0 & Gs & cd & c1 & ts & cm & c2 & Ein & E1 & E2 & Lts & Eok & Fo & Ec & Ef).
  set (kk := length (c_locals c2)) in *.
  destruct (tab_globals_static _ _ _ _ _ _ Ein) as [Ec0 [LG0 NG0]].
  cbn [c_locals length Nat.add] in Ec0, NG0.
  set (nt := length sts) in *.
  set (n0 := length (c_locals c0)).
  assert (Ln0 : n0 = nt) by (unfold n0; rewrite Ec0; cbn; rewrite repeat_length; reflexivity).
  assert (B0 : mbound n0 Gt).
  { apply Forall_forall. intros e Hin. apply In_nth_error in Hin as [j Ej].
    assert (Hj : (j < nt)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
    destruct (nth_error sts j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
    rewrite (NG0 j tys Et) in Ej. injection Ej as <-. cbn. unfold nflat. cbn. lia. }
  destruct (cdefs_sim L P HP _ _ _ _ _ _ _ Hd B0 E1) as [B1 [X1 W1]].
  destruct (HP _ db Hmn _ _ _ _ _ _ E2) as [X2 W2].
  subst c. set (cE := mk_cst (c_locals c2 ++ scratch) (c_data c2) (c_insts c2)) in *.
  assert (X3 : ext c2 cE) by apply ext_fresh.
  assert (X13 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact X3]).
  assert (X03 : ext c0 cE) by (eapply ext_trans; [exact X1 | exact X13]).
  assert (Eent : nth_error (wm_funcs M) k = Some f) by (rewrite <- Ek', Ef_M; apply funcs_at; reflexivity).
  assert (Hmo : mod_ok L M cE) by (exists [reset_carried; clear_func (ctop sts cE); fl; fs; f]; exact Ef_M).
  (* the invariant at the call *)
  pose proof Hcv as [hp [g1 [g' [Eg [A [[Lb Lg] [Dat [Lr Tab]]]]]]]].
  rewrite Ed_M in Dat. pose proof (Forall_inv Dat) as Dd. cbn [d_offset d_bytes] in Dd.
  assert (Mg : mono (mem_bytes m) (mem_bytes m) g1 hp) by (split; [intros x _; reflexivity | exact Lg]).
  assert (Hdo : data_ok db (c_data cE) (mem_bytes m) hp) by exact (data_ok_mono _ _ _ _ _ _ Mg Dd).
  pose proof A as [g'' [Eg' [Hle [H8 [H32 Hpg]]]]].
  assert (Hb : forall i, (i < nt)%nat -> Z.of_N (tab_hdr (0 + i)) < 2 ^ 32).
  { intros i Hi'. destruct Dd as [Dl _]. unfold db, heap_base, tab_hdr, tab_base in *. lia. }
  set (G0 := tagged rows).
  set (Post := fun (s' : state) (st' : list val) => exists v res hz, run_prog pdm G0 = Some v /\ tick_rows v = Some res /\
                 st' = [V32 hz] /\ decode_rels (getm (s_mem s')) sts (Z.to_nat hz) = (if wc_oks sts res then Some res else None) /\
                 cinv M sts rows (s_globals s') (s_mem s')).
  set (s0 := mk_state (map default_val (c_locals cE)) g m).
  assert (T0 : map typeof (s_locals s0) = c_locals cE) by (unfold s0; cbn [s_locals]; apply typeof_defaults).
  destruct F as [|F].
  { unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi. rewrite Ef in Hi. cbn in Hi. discriminate. }
  assert (W : wp M (exec F M) (pro ++ cd ++ cm ++ tick_epi kk ts sts) s0 [] Post).
  { apply wp_app.
    destruct X03 as [[sfx Esfx] _].
    rewrite Ec0 in Esfx. cbn [c_locals] in Esfx.
    assert (Ty0 : map typeof (s_locals s0) = c_locals (mk_cst [] [] []) ++ repeat I32 nt ++ sfx)
      by (rewrite T0, Esfx; reflexivity).
    destruct (fresh_types (s_locals s0) (mk_cst [] [] []) (repeat I32 nt) sfx Ty0) as [Ls0 Tsl].
    rewrite repeat_length in Ls0, Tsl. cbn [c_locals length] in Ls0, Tsl.
    apply (tab_globals_wp M (exec F M) sts 0 (mk_cst [] (c_data c2') (c_insts c2')) Gt pro c0 s0 [] _ Ein).
    - cbn [c_locals length]. exact Ls0.
    - cbn [c_locals length]. exact Tsl.
    - exact Hb.
    - intros ls1 T1 O1 S1. cbn [c_locals length Nat.add] in O1, S1.
      set (s1 := with_locals s0 ls1).
      assert (Hi1 : minv L db M cE Gt [] G0 [] n0 hp s1).
      { split; [exact Hmo |]. split; [cbn; rewrite T1; exact T0 |]. split; [exact A |]. split; [exact Hdo |].
        split; [| split; [constructor |]; split; [exact B0 | constructor]].
        apply (tab_menv _ g1 hp sts rows Gt ls1 Lg Lr LG0); [exact NG0 | exact S1 | exact Tab]. }
      apply wp_app. eapply wp_mono; [| apply (W1 M F G0 s1 [] hp cE X13 Hi1)].
      intros s2 st2 [-> [hp1 [Gr1 [G' [Ed Hi2]]]]].
      apply wp_app. eapply wp_mono; [| apply (W2 M F G' [] s2 [] hp1 cE X3 Hi2)].
      intros s3 st3 [T3 [hp3 [Gr3 [v [ws [Ev [-> Rv]]]]]]].
      destruct ws as [|w ws]; [destruct v; contradiction |]. destruct w as [pz|]; [| destruct v; contradiction].
      destruct ws; [| destruct v; contradiction]. destruct v as [| | | | lvs | | | | | | ]; try contradiction.
      destruct Rv as [Rp Hfl]. cbn [rev app].
      pose proof Gr3 as [_ [_ [A3 _]]].
      unfold tick_epi. cbn [app].
      assert (Nk : forall i t, nth_error scratch i = Some t -> nth_error (c_locals cE) (kk + i) = Some t)
        by (intros i t Ei; unfold cE, kk; cbn [c_locals]; rewrite nth_app_len; exact Ei).
      assert (Nk0 : nth_error (c_locals cE) kk = Some I32) by (rewrite <- (Nat.add_0_r kk); exact (Nk 0%nat I32 eq_refl)).
      destruct (ltyp s3 (c_locals cE) kk I32 T3 Nk0) as [w0 [K0 Tw0]].
      apply (wp_lset' M _ kk _ s3 [] _ (V32 pz) w0 K0 Tw0).
      set (s4 := setl s3 kk (V32 pz)).
      assert (T4 : map typeof (s_locals s4) = c_locals cE) by (eapply typeof_setl'; [exact K0 | exact Tw0 | exact T3]).
      destruct (ltyp s4 (c_locals cE) (kk + 1) I32 T4 (Nk 1%nat I32 eq_refl)) as [w1 [K1 Tw1]].
      assert (A4 : arena (s_globals s4) (s_mem s4) hp3) by (unfold s4; rewrite setl_globals, setl_mem; exact A3).
      apply wp_app. apply (alloc_into_wp M F s4 [] (kk + 1) (8 * N.of_nat (length sts)) hp3 w1 _ (mod_ok_alloc _ _ _ Hmo) A4 K1 Tw1).
      intros s5 L5 A5 Tg5 Sb5.
      assert (Hk1 : (kk + 1 < length (s_locals s4))%nat) by (eapply lv_length; exact K1).
      assert (T5 : map typeof (s_locals s5) = c_locals cE) by (rewrite L5, (typeof_lset _ _ _ w1 K1) by (rewrite Tw1; reflexivity); exact T4).
      assert (Kr5 : lv s5 kk (V32 pz)).
      { unfold lv. rewrite L5, nth_error_lset1_other by (try exact Hk1; lia). eapply lv_setl_same. exact K0. }
      assert (Kh5 : lv s5 (kk + 1) (V32 (Z.of_N hp3))) by (unfold lv; rewrite L5; apply nth_error_lset1_same; exact Hk1).
      assert (Hi5 : oinv (mem_bytes (s_mem s3)) hp3 hp3 (length sts) [] [] s5 (hp3 + 8 * N.of_nat (length sts))).
      { split; [exact A5 |]. split; [lia |]. split; [lia |].
        split; [intros x Hx; rewrite Sb5 by exact Hx; unfold s4; rewrite setl_mem; reflexivity |].
        split; [reflexivity |]. split; [cbn; lia |]. intros [|i]; discriminate. }
      apply (outs_code_wp M F kk (kk + 1) (kk + 2) (kk + 3) (kk + 4) (kk + 5) (kk + 6) (kk + 7) (c_locals cE)
               (mem_bytes (s_mem s3)) hp3 hp3 (length sts) pz ts 0%N lvs sts 0%nat [] [] s5 (hp3 + 8 * N.of_nat (length sts))%N [] _ Post
               (mod_ok_alloc _ _ _ Hmo)).
      + repeat constructor; cbn; lia.
      + exact T5.
      + exact (Nk 2%nat I32 eq_refl).
      + exact (Nk 3%nat I32 eq_refl).
      + exact (Nk 4%nat I32 eq_refl).
      + exact (Nk 5%nat I32 eq_refl).
      + exact (Nk 6%nat I64 eq_refl).
      + exact (Nk 7%nat I64 eq_refl).
      + exact Kr5.
      + exact Kh5.
      + exact Rp.
      + exact Hfl.
      + exact Lts.
      + exact Eok.
      + exact Fo.
      + exact Hi5.
      + reflexivity.
      + reflexivity.
      + lia.
      + intros s6 hp6 rd6 Hi6 Er6 Kh6 Tg6.
        apply wp_lget with (w := V32 (Z.of_N hp3)); [exact Kh6 |]. apply wp_nil.
        exists (GT lvs), rd6, (Z.of_N hp3). split; [unfold run_prog; rewrite Ed; exact Ev |].
        split; [exact Er6 |]. split; [reflexivity |].
        destruct Hi6 as [A6 [_ [Lh6 [Sb6 [Lr6 [_ Ho6]]]]]]. cbn [app] in Lr6, Ho6.
        pose proof A6 as [g6 [Eg6 [Hle6 _]]].
        split.
        { replace (Z.to_nat (Z.of_N hp3)) with (N.to_nat hp3) by lia.
          apply (decode_outs (s_mem s6) hp6); [rewrite <- flat_cols_wc; exact Fo | exact Lr6 | exact Hle6 |].
          intros j tys rws Ej Er. destruct (Ho6 j tys rws Ej Er) as [q [cq [Lq [_ [_ [_ [HL Hq]]]]]]].
          apply Hq; [exact HL | intros; reflexivity]. }
        (* the tables are untouched: everything happened above the arena's top *)
        destruct Gr1 as [_ [Tg1 [_ Mo1]]]. destruct Gr3 as [_ [Tg3 [_ Mo3]]].
        assert (Eg6t : g6 = V32 (Z.of_N g1) :: g').
        { assert (E : tl (s_globals s6) = tl g) by
            (rewrite Tg6, Tg5; unfold s4; rewrite setl_globals, Tg3, Tg1; reflexivity).
          rewrite Eg6, Eg in E. exact E. }
        rewrite Eg6, Eg6t in A6 |- *.
        rewrite Eg in Hcv.
        apply (cinv_write M sts rows hp g1 g' m hp6 (s_mem s6) Hcv); [| exact A6 | ].
        * intros x Hx. destruct Mo1 as [S1' L1']. destruct Mo3 as [S3 L3].
          rewrite Sb6 by lia. rewrite S3 by lia. rewrite S1' by lia. reflexivity.
        * destruct Mo1, Mo3. lia. }
  (* the call *)
  unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi.
  rewrite Ef in Hi. cbn [fn_params fn_results fn_body length Nat.leb firstn rev app args_ok skipn] in Hi.
  unfold call_locals in Hi. cbn [fn_params fn_locals app] in Hi.
  change (c_locals c2 ++ scratch) with (c_locals cE) in Hi.
  cbn [s_globals s_mem] in Hi.
  rewrite exec_S in Hi.
  fold s0 in Hi.
  unfold wp in W.
  destruct (seq (step M (exec F M)) (pro ++ cd ++ cm ++ tick_epi kk ts sts) s0 []) as [s1 st1 | [|j] s1 st1 | s1 st1 | |] eqn:Es;
    cbn [call_out] in Hi; try discriminate; try contradiction.
  destruct W as [v [res [hz [Er [Et [-> [Ed Hc6]]]]]]].
  cbn [length Nat.eqb] in Hi. injection Hi as <- <-. exists v, res, hz. cbn [s_mem s_globals app]. auto.
Qed.

Print Assumptions dump_sound.
