(** * Carried state: [load]

    [load_sound]: the host writes the state facts' image at [b] (above the
    headers' region), calls [load] on [b]; a normal return means GIR's load
    program on the facts gives the tables [tabs], and the module now holds
    them: [cinv] with global 1 at the arena's top (everything [load]
    allocated is kept).

    The footprint companion ([GirWasmFoot.sime_f]) gives that the load's
    results read nothing of the headers' region [[tab_base, heap_base nt)],
    so writing the headers ([tabs_out]) keeps them. The load's result
    types must be the tables' ([load_types]: an array of rows of the state
    relation's columns, or the carried table itself), which [cload] does
    not check. *)

From Stdlib Require Import Ascii String ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import WasmCodec GirWasmTick Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmCons GirWasmTickOut GirWasmFoot
  GirWasmCarried GirWasmCarriedFoot GirWasmCarriedHdr GirWasmCarriedImg.
Import ListNotations.

Local Open Scope Z_scope.

Definition rows_of (v : gv) : list gv := match v with GA l | GRef _ l => l | _ => [] end.

(** The load's result types are the tables'. *)
Definition load_types (L : prim_lib) (db : N) (p : gprog) (sts : list (list ty)) : Prop :=
  forall c00 Gi pro c0 Gs cd c1 ts cm c2,
    in_globals 0 sts (mk_cst [I32] (c_data c00) (c_insts c00)) = (Gi, pro, c0) ->
    cdefs L db Gi (gp_defs p) c0 = Some (Gs, cd, c1) -> cexp L db Gs [] (gp_main p) c1 = Some (YT ts, cm, c2) ->
    Forall2 (fun t tys => t = YA (tab_ty tys) \/ t = YRef (tab_ty tys)) ts sts.

Lemma cload_inv : forall L db p sts c00 f c, cload L db p sts c00 = Some (f, c) ->
  exists Gi pro c0 Gs cd c1 ts cm c2 te,
    in_globals 0 sts (mk_cst [I32] (c_data c00) (c_insts c00)) = (Gi, pro, c0) /\
    cdefs L db Gi (gp_defs p) c0 = Some (Gs, cd, c1) /\
    cexp L db Gs [] (gp_main p) c1 = Some (YT ts, cm, c2) /\
    length ts = length sts /\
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
  destruct (Nat.eqb (length ts) (length sts)) eqn:Elen; [| discriminate]. apply Nat.eqb_eq in Elen.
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
Lemma ctab_arr : forall a db m3 mf hp3 j tys slot v,
  forallb flat_col tys = true -> (tab_hdr j + 12 <= db)%N -> (db <= hp3)%N -> (a < db)%N -> (hp3 < 2 ^ 32)%N ->
  rY a db m3 hp3 (YA (tab_ty tys)) slot v -> agree_out a db hp3 m3 mf ->
  ld mf (tab_hdr j) 4 = ld m3 slot 4 -> ld mf (tab_hdr j + 4) 4 = ld m3 (slot + 4) 4 ->
  ld mf (tab_hdr j + 8) 4 = ld m3 (slot + 4) 4 ->
  ctab mf hp3 j tys (rows_of v).
Proof.
  intros a db m3 mf hp3 j tys slot v Fl Lh Ld Lab H32 H Ag E0 E4 E8.
  assert (Rt : row_ty_ok (tab_ty tys)) by exact (tab_ty_row tys Fl).
  destruct v as [| | | | | | | | l | | n l]; cbn [rY] in H; try contradiction;
    destruct H as [[Hi [[Ec Ec32] [Hin He]]] _]; cbn [rows_of]; unfold ctab; cbn [rflat];
    (split; [unfold tab_hdr, tab_base in *; lia |]); rewrite N2Z.id; cbn [hdr];
    (split; [reflexivity |]); (split; [unfold inb; lia |]);
    rewrite E8, E4; unfold ldN; rewrite E0; fold (ldN m3 slot); rewrite Ec;
    (split; [lia |]); (split; [rewrite ZN_nat; exact Hin |]);
    (split; [split; [reflexivity | rewrite <- Ec; exact Ec32] |]); (split; [exact Hin |]);
    (eapply elems_impl; [| exact He]); intros q x Hx; apply (rY_rmem _ a db);
    exact (rY_agree_row a db hp3 m3 mf _ q x Rt Ag Hx).
Qed.

(** The carried table result: its own header, unchanged; its rows below
    the top. *)
Lemma ctab_ref : forall a db m3 mf hp3 j tys slot v,
  forallb flat_col tys = true -> (a < db)%N -> (hp3 < 2 ^ 32)%N ->
  rY a db m3 hp3 (YRef (tab_ty tys)) slot v -> agree_out a db hp3 m3 mf ->
  ld m3 slot 4 = Z.of_N (tab_hdr j) -> (forall x, (tab_hdr j <= x < tab_hdr j + 16)%N -> mf x = m3 x) ->
  ctab mf hp3 j tys (rows_of v) /\ exists l, v = GRef j l.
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
  unfold ctab. cbn [rflat rows_of]. split; [unfold inb, tab_hdr, tab_base in *; lia |]. rewrite N2Z.id. cbn [hdr].
  unfold ldN. rewrite E0, E4, E8.
  split; [reflexivity |]. split; [exact Hi12 |]. split; [exact Lc |]. split; [exact Hcap |].
  split; [split; [exact Ec | exact Ec32] |]. split; [exact Hin |].
  eapply elems_impl; [| exact He]. intros q x Hx. apply (rY_rmem _ a db).
  exact (rY_agree_row a db hp3 m3 mf _ q x Rt Ag Hx).
Qed.
