(** * WasmLibFoot: the proved library instances meet the footprint obligation

    [GirWasmLibFoot.inst_okF] for the instances of [WasmLib.proved_inst]:
    Fresh strings, escape's identity branch, the array identity, scalar
    results, and the row-copy primitives all preserve [fsY]. The separate
    [WasmRowOrigin] / [WasmMergeOrigin] companions retain each source's
    typed footprint; [WasmRowFoot] relocates it to the fresh result array.
    [proved_lib_okF] covers the whole proved library. [foot_lib] is now a
    compatibility alias of [proved_lib]. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Gir WasmSub WasmPrims WasmArena WasmShow WasmArenaAlloc GirWasm WasmBridge.
From OC Require Import GirWasmFoot GirWasmFootCons GirWasmLibFoot WasmLib.
From OC Require Import WasmArrList.
From OC Require Import WasmEscape WasmJoin WasmStrInst WasmSortCall WasmParse WasmCharLen.
From OC Require Import GirFacts WasmMerge WasmMergeV WasmSortV WasmPairs WasmRowOrigin WasmMergeOrigin WasmRowFoot.
Import WasmRows.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The proved instances *)

Theorem parse_instF : forall L,
  inst_okF GirWasm.alloc L (PUn OParseInt) [YS] YI f_parse_int.
Proof. intros L. apply inst_okF_scalar. reflexivity. Qed.

Theorem prefix_instF : forall L,
  inst_okF GirWasm.alloc L (PBin OPrefix) [YS; YS] YB f_prefix.
Proof. intros L. apply inst_okF_scalar. reflexivity. Qed.

Theorem charlen_instF : forall L,
  inst_okF GirWasm.alloc L (PUn OCharLen) [YS] YI f_charlen.
Proof. intros L. apply inst_okF_scalar. reflexivity. Qed.

Print Assumptions parse_instF.
Print Assumptions prefix_instF.
Print Assumptions charlen_instF.

Theorem concat_instF : forall L, inst_okF GirWasm.alloc L (PBin OConcat) [YS; YS] YS (f_concat 0).
Proof.
  intros L M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hf) as Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [a [-> [-> [Pa Sa]]]]].
  destruct (rflat_YS _ _ _ _ A2) as [pb [b [-> [-> [Pb Sb]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hb' : bytes_at (s_mem s) pb (list_byte_of_string b)).
  { rewrite <- (Z2N.id pb) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hla : pa + Z.of_nat (List.length (list_byte_of_string a)) <= Z.of_N hp).
  { destruct Sa as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Hlb : pb + Z.of_nat (List.length (list_byte_of_string b)) <= Z.of_N hp).
  { destruct Sb as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (fun F => concat_call_alloc M k H0 Hk F s st pa pb _ _ (Z.of_N hp) g' Eg Har' ltac:(lia) Ha Hla Hb' Hlb)
    as C.
  cbv zeta in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  apply call_specF_fuel with (N := 2%nat). intros F HF. destruct F as [|[|F]]; try lia.
  destruct (C F) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v _ Est _ Hr.
  assert (Er : res = [V32 q; V32 (Z.of_nat (String.length a) + Z.of_nat (String.length b))]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. apply fsY_str_fresh; [lia | exact Hr].
Qed.

Theorem show_instF : forall L, inst_okF GirWasm.alloc L (PUn OShow) [YI] YS (f_show 0).
Proof.
  intros L M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hf) as Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YI _ _ _ _ A1) as [z0 [-> [-> Rz]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (in_range_62 z0 Rz) as Hz.
  pose proof (fun F HF => show_call_alloc M k H0 Hk F s st z0 (Z.of_N hp) g' Eg Har' ltac:(lia) Hz HF) as C.
  cbv zeta in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  apply call_specF_fuel with (N := 21%nat). intros F HF. destruct F as [|F]; try lia.
  destruct (C F ltac:(lia)) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v _ Est _ Hr.
  assert (Er : res = [V32 q; V32 (Z.of_nat (String.length (show_int z0)))]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. apply fsY_str_fresh; [lia | exact Hr].
Qed.

Theorem arr_id_instF : forall L te, inst_okF GirWasm.alloc L PArr [YV te] (YA te) f_arr_id.
Proof.
  intros L te M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (rflat_YV _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [p [c [l [-> [-> _]]]]].
  change (prim_sem PArr [GL l]) with (Some (GA l)).
  assert (E : forall F, (1 <= F)%nat -> step M (exec F M) (ICall k) s (rev [V32 p; V32 c] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 p; V32 c] ++ st)).
  { intros F HF. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
    unfold f_arr_id in Hk. enter_call Hk. cbn [seq step exec_basic nth_error s_locals]. call_done. }
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite E by exact HF.
  apply (call_specF_same s st hp); [exact Har |]. exact A1.
Qed.

Theorem escape_instF : forall L, inst_okF GirWasm.alloc L (PUn OEscape) [YS] YS (f_escape 0).
Proof.
  intros L M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (rflat_YS _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [pa [a [-> [-> [Pa Sa]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hla : pa + Z.of_nat (List.length (list_byte_of_string a)) <= Z.of_N hp).
  { destruct Sa as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (fun F HF => escape_call_origin M 0 k (alloc_ok_0 M H0) Hk F s st pa _ (Z.of_N hp) g' Eg Har' ltac:(lia) Ha Hla HF)
    as C.
  cbv zeta in C. rewrite <- escape_bytes in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  change (prim_sem (PUn OEscape) [GS a]) with (Some (GS (escape a))).
  apply call_specF_fuel with (N := (String.length a + 4)%nat). intros F HF. destruct F as [|F]; try lia.
  destruct (C F ltac:(lia)) as [Et | [q [hp' [m' [Eo [Hbs [Q2 [Q1 [Q3 [Q4 [Pg [Ag Or]]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v _ Est Ev Hr.
  assert (Er : res = [V32 q; V32 (Z.of_nat (String.length (escape a)))]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  destruct Or as [Hq | [-> EB]].
  - apply fsY_str_fresh; [lia | exact Hr].
  - pose proof (f_equal (@List.length byte) EB) as El.
    rewrite !list_byte_of_string_length in El.
    split; [exact Hr |]. rewrite El. exact (proj2 A1).
Qed.

Theorem join_instF : forall L, inst_okF GirWasm.alloc L (PUn OJoin) [YL YS] YS (f_join 0).
Proof.
  intros L M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hf) as Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (WasmSortCall.rflat_YL _ _ _ _ _ A1) as [pl [l [-> [-> [Hpl Hc]]]]].
  destruct (cells_YS _ _ _ _ Hc) as [ss El].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  rewrite <- (N2Z.id hp) in Hc.
  pose proof (fun F HF => join_call M 0 k (alloc_ok_0 M H0) Hk F s st (Z.to_N pl) l (Z.of_N hp) g' Eg Har' ltac:(lia) Hc HF)
    as C.
  cbv zeta in C. rewrite Z2N.id in C by lia. rewrite jbytes_concat in C.
  replace (gstrs l) with ss in C by (rewrite El; symmetry; apply gstrs_map).
  rewrite list_byte_of_string_length in C.
  cbn [rev List.app].
  replace (prim_sem (PUn OJoin) [GL l]) with (Some (GS (String.concat "" ss))) by (rewrite El; symmetry; apply join_sem).
  set (r := String.concat "" ss) in *.
  apply call_specF_fuel with (N := (List.length l + 4)%nat). intros F HF. destruct F as [|F]; try lia.
  destruct (C F ltac:(lia)) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v _ Est _ Hr.
  assert (Er : res = [V32 q; V32 (Z.of_nat (String.length r))]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. apply fsY_str_fresh; [lia | exact Hr].
Qed.


Print Assumptions escape_instF.
Print Assumptions join_instF.


Lemma inline_row : forall ts, forallb flat_col ts = true -> inline_tree (YT ts) = true.
Proof.
  intros ts H. cbn [inline_tree]. apply forallb_forall.
  intros t Hin. apply flat_col_inline. exact (proj1 (forallb_forall _ _) H t Hin).
Qed.

Lemma inline_val : forall vt, flat_val vt = true -> inline_tree vt = true.
Proof.
  refine (flat_val_ind _ _ _).
  - intros t Ht. exact (flat_col_inline t Ht).
  - intros a b Ha _ IH. cbn [inline_tree forallb]. rewrite (flat_col_inline a Ha), IH. reflexivity.
Qed.

Lemma inline_pair : forall kts vt, forallb flat_col kts = true -> flat_val vt = true ->
  inline_tree (YT [YT kts; vt]) = true.
Proof.
  intros kts vt Hk Hv. pose proof (inline_row kts Hk) as Hkt.
  change (forallb inline_tree kts = true) in Hkt.
  cbn [inline_tree forallb]. rewrite Hkt, (inline_val vt Hv). reflexivity.
Qed.

Theorem sortrows_instF : forall L ts n, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  forallb flat_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_okF GirWasm.alloc L (PSortRows n) [YL (YT ts)] (YV (YT ts)) (f_sortrows ts).
Proof.
  intros L ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v [-> A]].
  destruct (rflat_YL _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A))
    as [pl [l [-> [-> [Hpl Hc]]]]].
  pose proof (proj2 (proj1 A)) as HcF.
  change (prim_sem (PSortRows n) [GL l]) with (Some (GL (sort_dedup row_cmp l))).
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]].
  cbn [s_globals s_mem s_locals] in *. subst g.
  cbn [rev List.app].
  apply call_specF_fuel with (N := (2 * List.length l + big + 40)%nat). intros F HF.
  destruct (RowOrigin.sortv_run (origin := rY a0 b0 (mem_bytes m) hp (YT ts))
      M (YT ts) (cmpb 1 0 2 8 ts) row_cmp Hsz Hszb (WasmCopy.msize_YT_mod8 _)
      (rows_cmp ts Hts M Hstr) (rows_reloc ts Hts)
       good_row GirProof.row_cmp_heq GirProof.row_cmp_hrefl GirProof.row_cmp_hanti GirProof.row_cmp_htrans (rows_good ts Hts)
      k locs g' m hp pl l st F H0 Hk Har Hpl Hc HcF HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  apply (copied_array_fsY a0 b0 (mem_bytes m) (mem_bytes m') hp hp' (YT ts) p cnt _);
    try assumption.
  apply inline_row; assumption.
Qed.

Theorem sortpairs_instF : forall L kts vt n t, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  forallb flat_col kts = true -> flat_val vt = true ->
  (0 < msize (YT [YT kts; vt]))%N -> (msize (YT [YT kts; vt]) < 2 ^ 31)%N ->
  inst_okF GirWasm.alloc L (PSortPairs n t) [YL (YT [YT kts; vt])] (YV (YT [YT kts; vt])) (f_sortpairs kts vt).
Proof.
  intros L kts vt n t Hl Hkt Hv Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v [-> A]].
  destruct (rflat_YL _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A))
    as [pl [l [-> [-> [Hpl Hc]]]]].
  pose proof (proj2 (proj1 A)) as HcF.
  change (prim_sem (PSortPairs n t) [GL l]) with (Some (GL (sort_dedup pair_cmp l))).
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]].
  cbn [s_globals s_mem s_locals] in *. subst g.
  cbn [rev List.app].
  apply call_specF_fuel with (N := (2 * List.length l + big + 40)%nat). intros F HF.
  destruct (RowOrigin.sortv_run (origin := rY a0 b0 (mem_bytes m) hp (YT [YT kts; vt]))
      M (YT [YT kts; vt]) (pcmpb 1 0 2 8 kts vt) pair_cmp Hsz Hszb (WasmCopy.msize_YT_mod8 _)
      (pairs_cmp kts vt Hkt Hv M Hstr) (pairs_reloc kts vt Hkt Hv)
       good_pair pair_heq pair_hrefl pair_hanti pair_htrans (pairs_good kts vt Hkt Hv)
      k locs g' m hp pl l st F H0 Hk Har Hpl Hc HcF HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  apply (copied_array_fsY a0 b0 (mem_bytes m) (mem_bytes m') hp hp' (YT [YT kts; vt]) p cnt _);
    try assumption.
  apply inline_pair; assumption.
Qed.


Theorem mergev_instF : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  forallb flat_col ts = true -> (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 32)%N ->
  inst_okF GirWasm.alloc L (mv_prim minus n) [YV (YT ts); YV (YT ts)] (YV (YT ts)) (f_mergev minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A B]]]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A)) as [pa [ca [a [-> [-> Ra]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ B)) as [pb [cb [b [-> [-> Rb]]]]].
  pose proof (fsY_rflat _ _ _ _ _ _ _ A) as Ar.
  pose proof (fsY_rflat _ _ _ _ _ _ _ B) as Br.
  pose proof (proj2 (proj2 (proj2 (proj2 A)))) as Ea.
  pose proof (proj2 (proj2 (proj2 (proj2 B)))) as Eb.
  assert (Ep : prim_sem (mv_prim minus n) [GL a; GL b] = Some (GL (gm minus a b)))
    by (destruct minus; reflexivity).
  rewrite Ep.
  apply call_specF_fuel with (N := (List.length a + List.length b + N.to_nat hp + 6)%nat). intros F HF.
  destruct (MergeOrigin.mergev_run_origin (origin := rY a0 b0 (mem_bytes (s_mem s)) hp (YT ts))
    M minus ts k s st hp pa ca a pb cb b Hstr H0 Hk Hts Hsz Hszb Har Ar Br Ea Eb F HF)
    as [Et | [m' [hp' [cnt [Eo [Har' [Hh [Sb [Rf Rc]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 (Z.of_N hp); V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Har') as Eh. subst hp2.
  apply (copied_array_fsY a0 b0 (mem_bytes (s_mem s)) (mem_bytes m') hp hp' (YT ts) (Z.of_N hp) cnt _);
    try assumption; try (rewrite N2Z.id; lia).
  - apply inline_row. exact Hts.
  - rewrite N2Z.id. eapply GirWasmProof.elems_mono; [| exact Rc].
    intros dst x [src [[R O] C]]. exists src. split; [exact R |]. split; assumption.
Qed.

Print Assumptions mergev_instF.
Print Assumptions sortrows_instF.
Print Assumptions sortpairs_instF.


(** ** The whole proved library *)

Theorem proved_lib_okF : lib_okF GirWasm.alloc proved_lib.
Proof.
  intros p ats rt f H. cbn [pl_inst proved_lib] in H. unfold proved_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-;
  repeat match goal with E : _ && _ = true |- _ => apply andb_true_iff in E as [? ?] end;
  repeat match goal with E : gty_eqb _ _ = true |- _ => apply GirWasmProof.gty_eqb_eq in E; subst end;
  repeat match goal with E : flat_row _ _ = true |- _ => apply flat_row_eq in E as [-> ?] end;
  repeat match goal with E : arr_list_ready _ = true |- _ => apply arr_list_ready_spec in E as [? [? [? ?]]] end;
  first [ apply inst_okF_scalar; reflexivity
        | apply concat_instF | apply show_instF | apply escape_instF | apply join_instF | apply arr_id_instF
        | apply arr_list_instF; assumption
        | apply (mergev_instF _ false); [reflexivity | assumption | apply N.ltb_lt; assumption | apply N.ltb_lt; assumption]
        | apply (mergev_instF _ true); [reflexivity | assumption | apply N.ltb_lt; assumption | apply N.ltb_lt; assumption]
        | apply sortrows_instF; [reflexivity | assumption | apply N.ltb_lt; assumption | apply N.ltb_lt; assumption]
        | apply sortpairs_instF; [reflexivity | assumption | assumption | apply N.ltb_lt; assumption | apply N.ltb_lt; assumption] ].
Qed.

(** Compatibility names: there is no longer a smaller footprint library. *)
Definition foot_ready (_ : prim) : bool := true.
Definition foot_inst := proved_inst.
Definition foot_lib := proved_lib.

Theorem foot_lib_ok : lib_ok GirWasm.alloc foot_lib.
Proof. exact proved_lib_ok. Qed.

Theorem foot_lib_okF : lib_okF GirWasm.alloc foot_lib.
Proof. exact proved_lib_okF. Qed.

Print Assumptions proved_lib_okF.
Print Assumptions foot_lib_ok.
Print Assumptions foot_lib_okF.
