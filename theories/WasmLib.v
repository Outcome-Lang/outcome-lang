(** * WasmLib: the proved primitives library

    [proved_lib] is a [GirWasm.prim_lib] whose every instance is a function
    proved here to meet [GirWasm.inst_ok] ([proved_lib_ok]). It answers the
    primitive instances that are proved so far and [None] for the others (the
    compiler then refuses the program); it replaces the unproved
    [GirWasmBench.bench_lib] entry by entry, with the same parameters,
    results and allocator index (function 0).

    The library's own functions ([pl_funcs], module functions 1, 2, ...)
    are helpers the instances call: [f_strcmp] is function 1.

    Bridging: [WasmPrims]/[WasmArena]/[WasmShow] state their call theorems
    on [step M (exec F M) (ICall k)] from any caller state with strings as
    [bytes_at]; here strings are related to [GirWasm.str_at] and the
    results to [call_spec] (any fuel, by monotonicity). *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims WasmArena WasmShow WasmArenaAlloc GirWasm WasmBridge WasmRows WasmSearch WasmMergeV WasmSortCall WasmPairs WasmEscape WasmJoin WasmStrInst WasmParse WasmCharLen.
From OC Require GirWasmProof GirWasmBench WasmAppendP WasmAppendPCall WasmPrimCmp WasmTabFoldPCall WasmPrimCmpRow WasmGroupFoldPCall WasmClosure2 WasmClosureInst WasmPrimTabEq WasmLookupInst.
From OC Require WasmPrimListEq WasmPrimChars WasmPrimLower WasmPrimSortW WasmPrimCmpStr WasmByte.
From OC Require Import WasmArrList WasmInsRowsCode.
From OC Require Import WasmPrimToList WasmPrimNil WasmPrimMergeL WasmPrimArrPtr.
From OC Require Import WasmRowsList WasmPrimSortL WasmPrimMergeLL WasmPrimJoinNil.
Import ListNotations.

Local Open Scope Z_scope.

(** ** String concatenation ([PBin OConcat] on [YS], [YS]) *)

Theorem concat_inst : forall L, inst_ok GirWasm.alloc L (PBin OConcat) [YS; YS] YS (f_concat 0).
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [a [-> [-> [Pa Sa]]]]].
  destruct (rflat_YS _ _ _ _ A2) as [pb [b [-> [-> [Pb Sb]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hb : bytes_at (s_mem s) pb (list_byte_of_string b)).
  { rewrite <- (Z2N.id pb) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hla : pa + Z.of_nat (List.length (list_byte_of_string a)) <= Z.of_N hp).
  { destruct Sa as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Hlb : pb + Z.of_nat (List.length (list_byte_of_string b)) <= Z.of_N hp).
  { destruct Sb as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (fun F => concat_call_alloc M k H0 Hk F s st pa pb _ _ (Z.of_N hp) g' Eg Har' ltac:(lia) Ha Hla Hb Hlb)
    as C.
  cbv zeta in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  change (prim_sem (PBin OConcat) [GS a; GS b]) with (Some (GS (a ++ b))).
  split.
  - apply call_spec_fuel with (N := 2%nat). intros F HF. destruct F as [|[|F]]; try lia.
    destruct (C F) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
      [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec].
    exists (GS (a ++ b)), (Z.to_N hp'), [V32 q; V32 (Z.of_nat (String.length a) + Z.of_nat (String.length b))].
    cbn [s_locals s_globals s_mem rev List.app tl]. rewrite Eg. cbn [tl].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply (arena_after (Z.of_N hp)); lia || exact Pg |].
    split; [lia |].
    split; [apply same_below_agree; exact Ag |].
    cbn [rflat]. rewrite length_append.
    split; [lia |]. split; [lia |].
    apply bytes_str_at.
    + rewrite list_byte_of_string_app. exact Hbs.
    + rewrite length_append, Z2N.id by lia. lia.
  - intros v _. exists 2%nat. destruct (C 0%nat) as [Et | [q [hp' [m' [Eo _]]]]];
      [rewrite Et | rewrite Eo]; discriminate.
Qed.

(** ** Decimal printing ([PUn OShow] on [YI]) *)

Theorem show_inst : forall L, inst_ok GirWasm.alloc L (PUn OShow) [YI] YS (f_show 0).
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YI _ _ _ _ A1) as [z0 [-> [-> Rz]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (in_range_62 z0 Rz) as Hz.
  pose proof (fun F HF => show_call_alloc M k H0 Hk F s st z0 (Z.of_N hp) g' Eg Har' ltac:(lia) Hz HF) as C.
  cbv zeta in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  change (prim_sem (PUn OShow) [GI z0]) with (Some (GS (show_int z0))).
  split.
  - apply call_spec_fuel with (N := 21%nat). intros F HF. destruct F as [|F]; try lia.
    destruct (C F ltac:(lia)) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
      [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec].
    exists (GS (show_int z0)), (Z.to_N hp'), [V32 q; V32 (Z.of_nat (String.length (show_int z0)))].
    cbn [s_locals s_globals s_mem rev List.app tl]. rewrite Eg. cbn [tl].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply (arena_after (Z.of_N hp)); lia || exact Pg |].
    split; [lia |].
    split; [apply same_below_agree; exact Ag |].
    cbn [rflat].
    split; [lia |]. split; [lia |].
    apply bytes_str_at; [exact Hbs |]. rewrite Z2N.id by lia. lia.
  - intros v _. exists 21%nat. destruct (C 20%nat ltac:(lia)) as [Et | [q [hp' [m' [Eo _]]]]];
      [rewrite Et | rewrite Eo]; discriminate.
Qed.

(** ** Row comparison and equality ([PRowCmp], [PRowEq]) on records of flat
    fields, and string equality ([PBin OEq] on [YS]) *)

Ltac enter_call Hk :=
  cbn [step]; rewrite Hk;
  cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
       List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem];
  change (wrap I32 0) with 0; rewrite ?exec_S.

Ltac call_done :=
  cbn [seq call_out Datatypes.length Nat.eqb List.app skipn s_locals s_globals s_mem]; reflexivity.

(** The flat values of the result, the arena unchanged. *)
Lemma call_spec_same : forall s st hp rt v res,
  arena (s_globals s) (s_mem s) hp -> rflat (mem_bytes (s_mem s)) hp rt res v ->
  call_spec (ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev res ++ st)) s st hp rt (Some v).
Proof.
  intros s st hp rt v res Har Hr. cbn [call_spec]. exists v, hp, res.
  cbn [s_locals s_globals s_mem].
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [exact Har |]. split; [lia |]. split; [intros x _; reflexivity | exact Hr].
Qed.

Theorem parse_inst : forall L, inst_ok GirWasm.alloc L (PUn OParseInt) [YS] YI f_parse_int.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [a [-> [-> [Pa Sa]]]]].
  pose proof Har as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  pose proof (fun F HF => parse_call M k Hk F s st pa _ Ha HF) as C.
  cbv zeta in C. rewrite list_byte_of_string_length in C.
  cbn [rev List.app].
  change (prim_sem (PUn OParseInt) [GS a])
    with (if in_range (parse_int a) then Some (GI (parse_int a)) else None).
  rewrite parse_int_bytes.
  split.
  - apply call_spec_fuel with (N := (String.length a + 4)%nat).
    intros F HF. destruct F as [|F]; [lia |].
    destruct (C F ltac:(lia)) as [Et | [Hr Eo]]; [rewrite Et; exact I |].
    rewrite Eo, (pint_range _ Hr).
    apply (call_spec_same s st hp YI _ [V64 (wrap I64 (pint (list_byte_of_string a)))] Har).
    cbn [rflat]. split; [apply pint_range; exact Hr | reflexivity].
  - intros v _. exists (S (String.length a + 3))%nat.
    destruct (C (String.length a + 3)%nat ltac:(lia)) as [Et | [Hr Eo]];
      [rewrite Et | rewrite Eo]; discriminate.
Qed.

Print Assumptions parse_inst.

Theorem charlen_inst : forall L, inst_ok GirWasm.alloc L (PUn OCharLen) [YS] YI f_charlen.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [a [-> [-> [Pa Sa]]]]].
  pose proof Har as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  pose proof (fun F HF => charlen_call M k Hk F s st pa _ Ha HF) as C.
  rewrite list_byte_of_string_length, <- char_count_bytes in C.
  pose proof (ccount_bound (list_byte_of_string a)) as Cb.
  rewrite list_byte_of_string_length, <- char_count_bytes in Cb.
  assert (Rl : in_range (Z.of_nat (char_count a)) = true).
  { pose proof Ha as [_ [_ [Hb _]]]. rewrite list_byte_of_string_length in Hb.
    unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia. }
  cbn [rev List.app].
  change (prim_sem (PUn OCharLen) [GS a])
    with (if in_range (Z.of_nat (char_count a)) then Some (GI (Z.of_nat (char_count a))) else None).
  rewrite Rl.
  split.
  - apply call_spec_fuel with (N := (String.length a + 3)%nat).
    intros F HF. destruct F as [|F]; [lia |]. rewrite C by lia.
    apply (call_spec_same s st hp YI _ [V64 (wrap I64 (Z.of_nat (char_count a)))] Har).
    cbn [rflat]. split; [exact Rl | reflexivity].
  - intros v _. exists (S (String.length a + 2))%nat. rewrite C by lia. discriminate.
Qed.

Print Assumptions charlen_inst.

Theorem byte_at_inst : forall L, inst_ok GirWasm.alloc L (PBin OByte) [YS; YI] YI WasmByte.f_byte_at.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs _ Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YS _ _ _ _ A1) as [p [a [-> [-> [P S]]]]].
  destruct (rflat_YI _ _ _ _ A2) as [i [-> [-> Ri]]].
  pose proof Har as [g [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) p (list_byte_of_string a)).
  { rewrite <- (Z2N.id p) by lia. apply (str_at_bytes _ hp); assumption. }
  pose proof (fun F => WasmByte.byte_at_call M k Hk F s st p _ i Ha Ri) as C.
  rewrite list_byte_of_string_length, <- WasmByte.byte_at_spec in C.
  assert (R : in_range (str_byte a i) = true).
  { rewrite WasmByte.byte_at_spec. pose proof (WasmByte.at_byte_range (list_byte_of_string a) i).
    unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia. }
  change (prim_sem (PBin OByte) [GS a; GI i]) with
    (if in_range (str_byte a i) then Some (GI (str_byte a i)) else None).
  rewrite R. cbn [rev List.app]. split.
  - apply call_spec_fuel with (N := 2%nat). intros F HF. rewrite C by lia.
    apply (call_spec_same s st hp YI _ [V64 (wrap I64 (str_byte a i))] Har).
    cbn [rflat]. auto.
  - intros v _. exists 2%nat. rewrite C by lia. discriminate.
Qed.

Definition f_rowcmp_g (ts : list gty) : func := mk_func [I32; I32] [I64] [I32] [cmpb 1 0 1 2 ts].
Definition f_roweq_g (ts : list gty) : func := mk_func [I32; I32] [I32] [I32] [cmpb 1 0 1 2 ts; IEqz I64].

Section RowCall.
  Variables (L : prim_lib) (ts : list gty).
  Hypothesis Hl : nth_error (pl_funcs L) 0 = Some f_strcmp.
  Hypothesis Hts : forallb flat_col ts = true.

  (** Calling either function on two records below the arena top. *)
  Lemma row_call : forall (iseq : bool) M k s st hp pa pb x y,
    lib_prefix GirWasm.alloc L M ->
    nth_error (wm_funcs M) k = Some (if iseq then f_roweq_g ts else f_rowcmp_g ts) ->
    arena (s_globals s) (s_mem s) hp ->
    0 <= pa < 2 ^ 32 -> flds (rmem (mem_bytes (s_mem s)) hp) ts (Z.to_N pa) 0 x ->
    0 <= pb < 2 ^ 32 -> flds (rmem (mem_bytes (s_mem s)) hp) ts (Z.to_N pb) 0 y ->
    exists u w, decs x = Some u /\ decs y = Some w /\
      forall F, (N.to_nat hp + 3 <= F)%nat ->
      step M (exec F M) (ICall k) s (V32 pb :: V32 pa :: st) =
      ONormal (mk_state (s_locals s) (s_globals s) (s_mem s))
        ((if iseq then V32 (if vals_eqb u w then 1 else 0) else V64 (wrap I64 (cmp_int (vals_cmp u w)))) :: st).
  Proof.
    intros iseq M k s st hp pa pb x y Hpre Hk Har Pa Fx Pb Fy.
    pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
    pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
    destruct s as [locs gs m]. cbn [s_globals s_mem s_locals] in *.
    assert (Hlok : lok 0 1 2 pa pb [V32 pa; V32 pb; V32 0])
      by (split; [reflexivity | split; [reflexivity | eexists; reflexivity]]).
    destruct (cmpb_spec M 1 0 1 2 (N.to_nat hp + 1) Hstr ltac:(lia) ltac:(lia) pa pb m gs hp Pa Pb Hle H32
                ltac:(lia) ts _ x y [] Hlok Hts Fx Fy) as [u [w [z0 [Du [Dw _]]]]].
    exists u, w. split; [exact Du | split; [exact Dw |]].
    intros F HF. destruct F as [|[|F]]; try lia.
    destruct (cmpb_spec M 1 0 1 2 F Hstr ltac:(lia) ltac:(lia) pa pb m gs hp Pa Pb Hle H32
                ltac:(lia) ts _ x y [] Hlok Hts Fx Fy) as [u' [w' [z [Du' [Dw' E]]]]].
    rewrite Du in Du'. rewrite Dw in Dw'. injection Du' as <-. injection Dw' as <-.
    destruct iseq; unfold f_roweq_g, f_rowcmp_g in Hk; enter_call Hk; cbn [seq]; rewrite E.
    - cbn [seq step exec_basic as_t]. rewrite vals_eqb_cmp.
      destruct (vals_cmp u w); call_done.
    - call_done.
  Qed.
End RowCall.

Theorem rowcmp_inst : forall L ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb flat_col ts = true ->
  inst_ok GirWasm.alloc L (PRowCmp n) [YT ts; YT ts] YI (f_rowcmp_g ts).
Proof.
  intros L ts n Hl Hts. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YT _ _ _ _ _ A1) as [pa [x [-> [-> [Pa Fx]]]]].
  destruct (rflat_YT _ _ _ _ _ A2) as [pb [y [-> [-> [Pb Fy]]]]].
  destruct (row_call L ts Hl Hts false M k s st hp pa pb x y Hpre Hk Har Pa Fx Pb Fy) as [u [w [Du [Dw E]]]].
  cbn [rev List.app].
  change (prim_sem (PRowCmp n) [GT x; GT y])
    with (match decs x, decs y with Some u, Some w => Some (GI (cmp_int (vals_cmp u w))) | _, _ => None end).
  rewrite Du, Dw. split.
  - apply call_spec_fuel with (N := (N.to_nat hp + 3)%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_same s st hp YI _ [V64 (wrap I64 (cmp_int (vals_cmp u w)))] Har).
    cbn [rflat]. split; [apply cmp_int_range | reflexivity].
  - intros v _. exists (N.to_nat hp + 3)%nat. rewrite E by lia. discriminate.
Qed.

Theorem roweq_inst : forall L ts, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb flat_col ts = true ->
  inst_ok GirWasm.alloc L PRowEq [YT ts; YT ts] YB (f_roweq_g ts).
Proof.
  intros L ts Hl Hts. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YT _ _ _ _ _ A1) as [pa [x [-> [-> [Pa Fx]]]]].
  destruct (rflat_YT _ _ _ _ _ A2) as [pb [y [-> [-> [Pb Fy]]]]].
  destruct (row_call L ts Hl Hts true M k s st hp pa pb x y Hpre Hk Har Pa Fx Pb Fy) as [u [w [Du [Dw E]]]].
  cbn [rev List.app].
  change (prim_sem PRowEq [GT x; GT y])
    with (match decs x, decs y with Some u, Some w => Some (GB (vals_eqb u w)) | _, _ => None end).
  rewrite Du, Dw. split.
  - apply call_spec_fuel with (N := (N.to_nat hp + 3)%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_same s st hp YB _ [V32 (if vals_eqb u w then 1 else 0)] Har).
    cbn [rflat]. reflexivity.
  - intros v _. exists (N.to_nat hp + 3)%nat. rewrite E by lia. discriminate.
Qed.

(** String equality: 0 at once when the lengths differ; 1 at one address;
    four to eight bytes (a room's code) by their first and last four, which
    overlap; 0 when the first eight bytes of longer ones differ; else
    [f_strcmp] (word at a time), then whether it is 0. *)
Definition streq_pre : list instr := [ILocalGet 1; ILocalGet 3; IRel I32 RNe; IIf None [IConst I32 0; IReturn] []].

Definition streq_ends : list instr := [
  ILocalGet 0; ILoad I32 None 0; ILocalGet 2; ILoad I32 None 0; IRel I32 REq;
  IIf None [
    ILocalGet 0; ILocalGet 1; IConst I32 4; IBin I32 BSub; IBin I32 BAdd; ILoad I32 None 0;
    ILocalGet 2; ILocalGet 1; IConst I32 4; IBin I32 BSub; IBin I32 BAdd; ILoad I32 None 0;
    IRel I32 REq; IReturn] [];
  IConst I32 0; IReturn].

Definition streq_first : list instr := [
  ILocalGet 0; ILoad I64 None 0; ILocalGet 2; ILoad I64 None 0; IRel I64 RNe; IIf None [IConst I32 0; IReturn] []].

Definition streq_short : list instr := [
  ILocalGet 0; ILocalGet 2; IRel I32 REq; IIf None [IConst I32 1; IReturn] [];
  IConst I32 3; ILocalGet 1; IRel I32 RLtU;
  IIf None [ILocalGet 1; IConst I32 9; IRel I32 RLtU; IIf None streq_ends streq_first] []].

Section StrEq.
  Variables (M : wmodule) (pa pb : Z) (A B : list byte) (m : mem).
  Hypothesis HA : bytes_at m pa A.
  Hypothesis HB : bytes_at m pb B.
  Hypothesis HL : List.length A = List.length B.

  Local Notation la := (Z.of_nat (List.length A)).
  Local Notation L4 := [V32 pa; V32 la; V32 pb; V32 la].

  Ltac se := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val typeof vt_eqb block_out bt_arity exec_load
         access_width option_map fst snd mkval s_locals s_mem s_globals List.app Z.eqb Nat.eqb Datatypes.length];
    rewrite ?wrap_wrap;
    repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
    repeat match goal with H : (_ <? _) = _ |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  Lemma ends_eq : forall n, List.length A = n -> (4 <= n <= 8)%nat ->
    firstn 4 A = firstn 4 B -> firstn 4 (skipn (n - 4) A) = firstn 4 (skipn (n - 4) B) -> A = B.
  Proof.
    intros n Hn Hr E1 E2.
    assert (F : forall X : list byte, List.length X = n -> firstn 4 (skipn (n - 4) X) = skipn (n - 4) X).
    { intros X HX. apply firstn_all2. rewrite length_skipn. lia. }
    rewrite (F A Hn), (F B) in E2 by lia.
    assert (G : forall X : list byte, firstn (n - 4) X = firstn (n - 4) (firstn 4 X)).
    { intros X. rewrite firstn_firstn. f_equal. lia. }
    rewrite <- (firstn_skipn (n - 4) A), <- (firstn_skipn (n - 4) B), E2, (G A), (G B), E1. reflexivity.
  Qed.

  Lemma load_eq : forall k X Y, List.length X = List.length Y -> le_Z (firstn k X) = le_Z (firstn k Y) -> firstn k X = firstn k Y.
  Proof. intros k X Y E H. apply le_Z_inj; [rewrite !length_firstn, E; reflexivity | exact H]. Qed.

  (** It returns whether the strings are equal, or leaves the question. *)
  Lemma streq_short_spec : forall ei gs,
    (exists b st, seq (step M ei) streq_short (mk_state L4 gs m) [] = OReturn (mk_state L4 gs m) (V32 b :: st) /\
                  ((A = B /\ b = 1) \/ (A <> B /\ b = 0))) \/
    seq (step M ei) streq_short (mk_state L4 gs m) [] = ONormal (mk_state L4 gs m) [].
  Proof.
    intros ei gs. pose proof HA as [A0 [A1 [A2 A3]]]. pose proof HB as [B0 [B1 [B2 B3]]].
    assert (Wl : wrap I32 la = la) by (apply wrap_small; lia).
    assert (Wa : wrap I32 pa = pa) by (apply wrap_small; lia).
    assert (Wb : wrap I32 pb = pb) by (apply wrap_small; lia).
    assert (W3 : wrap I32 3 = 3) by reflexivity. assert (W9 : wrap I32 9 = 9) by reflexivity.
    assert (W4 : wrap I32 4 = 4) by reflexivity.
    assert (W0 : wrap I32 0 = 0) by reflexivity. assert (W1 : wrap I32 1 = 1) by reflexivity.
    unfold streq_short. se.
    destruct (Z.eqb_spec pa pb) as [Same | Other].
    { left. se. eexists 1, _. split; [reflexivity |]. left. split; [| reflexivity].
      apply (nth_ext _ _ x00 x00 HL). intros i Hi. rewrite <- (A3 i Hi), <- (B3 i ltac:(lia)), Same. reflexivity. }
    se. destruct (Z.ltb_spec 3 la) as [L3 | L3]; [| right; se; reflexivity].
    assert (Q3 : (3 <? la) = true) by (apply Z.ltb_lt; exact L3).
    destruct (half_at m pa A 0 HA ltac:(lia)) as [_ [Ia Ra]]. destruct (half_at m pb B 0 HB ltac:(lia)) as [_ [Ib Rb]].
    cbn [Z.of_nat skipn] in Ia, Ra, Ib, Rb. rewrite Z.add_0_r in Ia, Ra, Ib, Rb.
    assert (Va : wrap I32 (le_Z (firstn 4 A)) = le_Z (firstn 4 A)) by (rewrite <- Ra; apply wrap_wrap).
    assert (Vb : wrap I32 (le_Z (firstn 4 B)) = le_Z (firstn 4 B)) by (rewrite <- Rb; apply wrap_wrap).
    se. destruct (Z.ltb_spec la 9) as [L9 | L9].
    - assert (Q9 : (la <? 9) = true) by (apply Z.ltb_lt; exact L9). left. unfold streq_ends. se.
      destruct (Z.eqb_spec (le_Z (firstn 4 A)) (le_Z (firstn 4 B))) as [E4 | N4].
      + destruct (half_at m pa A (List.length A - 4) HA ltac:(lia)) as [Wpa [Ia' Ra']].
        destruct (half_at m pb B (List.length A - 4) HB ltac:(lia)) as [Wpb [Ib' Rb']].
        assert (O : wrap I32 (la - 4) = Z.of_nat (List.length A - 4)) by (rewrite wrap_small; lia).
        assert (Va' : wrap I32 (le_Z (firstn 4 (skipn (List.length A - 4) A))) = le_Z (firstn 4 (skipn (List.length A - 4) A))) by (rewrite <- Ra'; apply wrap_wrap).
        assert (Vb' : wrap I32 (le_Z (firstn 4 (skipn (List.length A - 4) B))) = le_Z (firstn 4 (skipn (List.length A - 4) B))) by (rewrite <- Rb'; apply wrap_wrap).
        se. eexists _, _. split; [reflexivity |].
        destruct (Z.eqb_spec (le_Z (firstn 4 (skipn (List.length A - 4) A))) (le_Z (firstn 4 (skipn (List.length A - 4) B)))) as [E8 | N8].
        * left. split; [| reflexivity]. apply (ends_eq (List.length A) eq_refl ltac:(lia)).
          -- exact (load_eq 4 A B HL E4).
          -- apply load_eq; [rewrite !length_skipn, HL; reflexivity | exact E8].
        * right. split; [| reflexivity]. intros E. apply N8. rewrite E. reflexivity.
      + se. eexists _, _. split; [reflexivity |]. right. split; [| reflexivity]. intros E. apply N4. rewrite E. reflexivity.
    - assert (Q9 : (la <? 9) = false) by (apply Z.ltb_ge; exact L9). unfold streq_first.
      destruct (word_at m pa A 0 HA ltac:(lia)) as [_ [Ja Sa]]. destruct (word_at m pb B 0 HB ltac:(lia)) as [_ [Jb Sb]].
      cbn [Z.of_nat skipn] in Ja, Sa, Jb, Sb. rewrite Z.add_0_r in Ja, Sa, Jb, Sb.
      assert (Ka : wrap I64 (le_Z (firstn 8 A)) = le_Z (firstn 8 A)) by (rewrite <- Sa; apply wrap_wrap).
      assert (Kb : wrap I64 (le_Z (firstn 8 B)) = le_Z (firstn 8 B)) by (rewrite <- Sb; apply wrap_wrap).
      se.
      destruct (Z.eqb_spec (le_Z (firstn 8 A)) (le_Z (firstn 8 B))) as [E8 | N8]; cbn [negb]; se; [right; reflexivity |].
      left. eexists 0, _. split; [reflexivity |]. right. split; [| reflexivity]. intros E. apply N8. rewrite E. reflexivity.
  Qed.
End StrEq.

Definition f_streq : func :=
  mk_func [I32; I32; I32; I32] [I32] [] (streq_pre ++ streq_short ++ [ILocalGet 0; ILocalGet 1; ILocalGet 2; ILocalGet 3; ICall 1; IEqz I32]).

Theorem streq_inst : forall L, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  inst_ok GirWasm.alloc L (PBin OEq) [YS; YS] YB f_streq.
Proof.
  intros L Hl. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [a [-> [-> [Pa Sa]]]]].
  destruct (rflat_YS _ _ _ _ A2) as [pb [b [-> [-> [Pb Sb]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hb : bytes_at (s_mem s) pb (list_byte_of_string b)).
  { rewrite <- (Z2N.id pb) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (La : (String.length a <= N.to_nat hp)%nat) by (destruct Sa as [I _]; unfold inb in I; lia).
  assert (E : forall F, (N.to_nat hp + 3 <= F)%nat ->
    step M (exec F M) (ICall k) s (rev ([V32 pa; V32 (Z.of_nat (String.length a))] ++
                                      [V32 pb; V32 (Z.of_nat (String.length b))]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s))
      (V32 (if value_eqb (VStr a) (VStr b) then 1 else 0) :: st)).
  { intros F HF. destruct F as [|[|F]]; try lia.
    destruct s as [locs gs m]. cbn [s_globals s_mem s_locals] in *.
    assert (Wla : wrap I32 (Z.of_nat (String.length a)) = Z.of_nat (String.length a)) by (destruct Ha as [? [? [? _]]]; rewrite list_byte_of_string_length in *; apply wrap_small; lia).
    assert (Wlb : wrap I32 (Z.of_nat (String.length b)) = Z.of_nat (String.length b)) by (destruct Hb as [? [? [? _]]]; rewrite list_byte_of_string_length in *; apply wrap_small; lia).
    unfold f_streq in Hk. enter_call Hk. rewrite seq_app.
    destruct (Nat.eq_dec (String.length a) (String.length b)) as [Lab | Lab].
    2: { assert (Nl : (Z.of_nat (String.length a) =? Z.of_nat (String.length b)) = false) by (apply Z.eqb_neq; lia).
         unfold streq_pre. cbn [seq step exec_basic nth_error as_t eval_rel bool_val negb block_out bt_arity mkval s_locals s_globals s_mem].
         rewrite Wla, Wlb, Nl. cbn [negb seq step exec_basic block_out bt_arity mkval Datatypes.length Nat.leb firstn List.app call_out s_locals s_globals s_mem].
         replace (value_eqb (VStr a) (VStr b)) with false; [reflexivity |].
         symmetry. apply Bool.not_true_iff_false. intros Q. apply value_eqb_eq in Q. injection Q as ->. lia. }
    assert (Nl : (Z.of_nat (String.length a) =? Z.of_nat (String.length b)) = true) by (apply Z.eqb_eq; lia).
    assert (P : seq (step M (exec (S F) M)) streq_pre
                  (mk_state [V32 pa; V32 (Z.of_nat (String.length a)); V32 pb; V32 (Z.of_nat (String.length b))] gs m) [] =
                ONormal (mk_state [V32 pa; V32 (Z.of_nat (String.length a)); V32 pb; V32 (Z.of_nat (String.length b))] gs m) []).
    { unfold streq_pre. cbn [seq step exec_basic nth_error as_t eval_rel bool_val negb block_out bt_arity mkval s_locals s_globals s_mem].
      rewrite Wla, Wlb, Nl. cbn [negb seq step exec_basic block_out bt_arity mkval Datatypes.length Nat.eqb List.app].
      change (wrap I32 0) with 0. reflexivity. }
    rewrite P. cbv beta iota. clear P. rewrite seq_app.
    assert (Hab : list_byte_of_string a = list_byte_of_string b <-> a = b).
    { split; [| congruence]. intros Q. rewrite <- (string_of_list_byte_of_string a), <- (string_of_list_byte_of_string b), Q. reflexivity. }
    assert (Ll : List.length (list_byte_of_string a) = List.length (list_byte_of_string b)) by (rewrite !list_byte_of_string_length; exact Lab).
    pose proof (streq_short_spec M pa pb _ _ m Ha Hb Ll (exec (S F) M) gs) as Sh. rewrite !list_byte_of_string_length in Sh.
    rewrite <- Lab. destruct Sh as [[v [st' [Sh Hv]]] | Sh]; rewrite Sh.
    { cbn [call_out Datatypes.length Nat.leb firstn List.app s_locals s_globals s_mem].
      destruct Hv as [[Q ->] | [Q ->]]; rewrite Hab in Q.
      - subst b. unfold value_eqb. destruct (value_eq_dec (VStr a) (VStr a)); [reflexivity | congruence].
      - replace (value_eqb (VStr a) (VStr b)) with false; [reflexivity |].
        symmetry. apply Bool.not_true_iff_false. intros X. apply value_eqb_eq in X. congruence. }
    clear Sh.
    change (seq ?e [ILocalGet 0; ILocalGet 1; ILocalGet 2; ILocalGet 3; ICall 1; IEqz I32] ?s ?t)
      with (seq e ([ILocalGet 0; ILocalGet 1; ILocalGet 2; ILocalGet 3] ++ [ICall 1; IEqz I32]) s t).
    rewrite seq_app.
    match goal with |- context [seq ?e (ICall ?k :: ?r)] => remember (seq e (ICall k :: r)) as REST eqn:HR end.
    cbn [seq step exec_basic nth_error s_locals]. subst REST. cbn [seq].
    pose proof (strcmp_str M F 1 (mk_state [V32 pa; V32 (Z.of_nat (String.length a)); V32 pb; V32 (Z.of_nat (String.length b))] gs m) [] pa pb a b Hstr Ha Hb ltac:(lia)) as Sc. rewrite <- Lab in Sc. rewrite Sc. clear Sc.
    cbn [seq step exec_basic as_t]. unfold cmp_val.
    replace (value_eqb (VStr a) (VStr b)) with (match str_cmp a b with Eq => true | _ => false end).
    - destruct (str_cmp a b); call_done.
    - destruct (str_cmp a b) eqn:C.
      + apply str_cmp_eq in C. subst b. symmetry. unfold value_eqb. destruct (value_eq_dec (VStr a) (VStr a)); congruence.
      + symmetry. apply Bool.not_true_iff_false. intros Q. apply value_eqb_eq in Q. injection Q as ->.
        rewrite str_cmp_refl in C. discriminate.
      + symmetry. apply Bool.not_true_iff_false. intros Q. apply value_eqb_eq in Q. injection Q as ->.
        rewrite str_cmp_refl in C. discriminate. }
  change (prim_sem (PBin OEq) [GS a; GS b]) with (Some (GB (value_eqb (VStr a) (VStr b)))).
  split.
  - apply call_spec_fuel with (N := (N.to_nat hp + 3)%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_same s st hp YB _ [V32 (if value_eqb (VStr a) (VStr b) then 1 else 0)] Har).
    cbn [rflat]. reflexivity.
  - intros v _. exists (N.to_nat hp + 3)%nat. rewrite E by lia. discriminate.
Qed.

(** Prefix compares the first [length a] bytes with the proved comparator. *)
Lemma substring0_length : forall n b,
  String.length (String.substring 0 n b) = Nat.min n (String.length b).
Proof. induction n as [|n IH]; intros [|c b]; cbn; auto. Qed.

Lemma substring0_bytes : forall n b,
  list_byte_of_string (String.substring 0 n b) = firstn n (list_byte_of_string b).
Proof. induction n as [|n IH]; intros [|c b]; cbn; auto; f_equal; apply IH. Qed.

Lemma bytes_at_firstn : forall m p bs n, bytes_at m p bs -> bytes_at m p (firstn n bs).
Proof.
  intros m p bs n [B0 [B1 [B2 B3]]]. unfold bytes_at. rewrite length_firstn.
  repeat split; try lia. intros j Hj. rewrite nth_firstn.
  replace (j <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). apply B3. lia.
Qed.

Lemma prefix_cmp : forall a b,
  String.prefix a b = match str_cmp a (String.substring 0 (String.length a) b) with Eq => true | _ => false end.
Proof.
  intros a b. destruct (str_cmp a (String.substring 0 (String.length a) b)) eqn:E.
  - apply String.prefix_correct. symmetry. apply str_cmp_eq. exact E.
  - apply Bool.not_true_iff_false. intros H. apply String.prefix_correct in H.
    rewrite H, str_cmp_refl in E. discriminate.
  - apply Bool.not_true_iff_false. intros H. apply String.prefix_correct in H.
    rewrite H, str_cmp_refl in E. discriminate.
Qed.

Lemma prefix_too_long : forall a b, (String.length b < String.length a)%nat -> String.prefix a b = false.
Proof.
  intros a b H. apply Bool.not_true_iff_false. intros E. apply String.prefix_correct in E.
  pose proof (f_equal String.length E) as El. rewrite substring0_length in El. lia.
Qed.

Definition prefix_pre : list instr := [ILocalGet 1; ILocalGet 3; IRel I32 RGtU; IIf None [IConst I32 0; IReturn] []].
Definition f_prefix : func :=
  mk_func [I32; I32; I32; I32] [I32] [] (prefix_pre ++ [ILocalGet 0; ILocalGet 1; ILocalGet 2; ILocalGet 1; ICall 1; IEqz I32]).

Theorem prefix_inst : forall L, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  inst_ok GirWasm.alloc L (PBin OPrefix) [YS; YS] YB f_prefix.
Proof.
  intros L Hl. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [a [-> [-> [Pa Sa]]]]].
  destruct (rflat_YS _ _ _ _ A2) as [pb [b [-> [-> [Pb Sb]]]]].
  pose proof Har as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hb : bytes_at (s_mem s) pb (list_byte_of_string b)).
  { rewrite <- (Z2N.id pb) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (E : forall F, (String.length a + 3 <= F)%nat ->
    step M (exec F M) (ICall k) s (rev ([V32 pa; V32 (Z.of_nat (String.length a))] ++
                                      [V32 pb; V32 (Z.of_nat (String.length b))]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s))
      (V32 (if String.prefix a b then 1 else 0) :: st)).
  { intros F HF. destruct F as [|[|F]]; try lia.
    destruct s as [locs gs m]. cbn [s_globals s_mem s_locals] in *.
    assert (Wla : wrap I32 (Z.of_nat (String.length a)) = Z.of_nat (String.length a)) by (destruct Ha as [? [? [? _]]]; rewrite list_byte_of_string_length in *; apply wrap_small; lia).
    assert (Wlb : wrap I32 (Z.of_nat (String.length b)) = Z.of_nat (String.length b)) by (destruct Hb as [? [? [? _]]]; rewrite list_byte_of_string_length in *; apply wrap_small; lia).
    unfold f_prefix in Hk. enter_call Hk. rewrite seq_app.
    destruct (Nat.le_gt_cases (String.length a) (String.length b)) as [Lab | Lab].
    2: { assert (Nl : (Z.of_nat (String.length b) <? Z.of_nat (String.length a)) = true) by (apply Z.ltb_lt; lia).
         unfold prefix_pre. cbn [seq step exec_basic nth_error as_t eval_rel bool_val negb block_out bt_arity mkval s_locals s_globals s_mem].
         rewrite Wla, Wlb, Nl. cbn [negb seq step exec_basic block_out bt_arity mkval Datatypes.length Nat.leb firstn List.app call_out s_locals s_globals s_mem].
         rewrite prefix_too_long by exact Lab. reflexivity. }
    assert (Nl : (Z.of_nat (String.length b) <? Z.of_nat (String.length a)) = false) by (apply Z.ltb_ge; lia).
    assert (P : seq (step M (exec (S F) M)) prefix_pre
                  (mk_state [V32 pa; V32 (Z.of_nat (String.length a)); V32 pb; V32 (Z.of_nat (String.length b))] gs m) [] =
                ONormal (mk_state [V32 pa; V32 (Z.of_nat (String.length a)); V32 pb; V32 (Z.of_nat (String.length b))] gs m) []).
    { unfold prefix_pre. cbn [seq step exec_basic nth_error as_t eval_rel bool_val negb block_out bt_arity mkval s_locals s_globals s_mem].
      rewrite Wla, Wlb, Nl. cbn [negb seq step exec_basic block_out bt_arity mkval Datatypes.length Nat.eqb List.app].
      change (wrap I32 0) with 0. reflexivity. }
    rewrite P. cbv beta iota.
    change (seq ?e [ILocalGet 0; ILocalGet 1; ILocalGet 2; ILocalGet 1; ICall 1; IEqz I32] ?s ?t)
      with (seq e ([ILocalGet 0; ILocalGet 1; ILocalGet 2; ILocalGet 1] ++ [ICall 1; IEqz I32]) s t).
    rewrite seq_app.
    match goal with |- context [seq ?e (ICall ?k :: ?r)] => remember (seq e (ICall k :: r)) as REST eqn:HR end.
    cbn [seq step exec_basic nth_error s_locals]. subst REST. cbn [seq].
    assert (Hb' : bytes_at m pb (list_byte_of_string (String.substring 0 (String.length a) b))).
    { rewrite substring0_bytes. apply bytes_at_firstn. exact Hb. }
    assert (Lsub : String.length (String.substring 0 (String.length a) b) = String.length a).
    { rewrite substring0_length, Nat.min_l by exact Lab. reflexivity. }
    pose proof (strcmp_str M F 1 (mk_state [V32 pa; V32 (Z.of_nat (String.length a)); V32 pb; V32 (Z.of_nat (String.length b))] gs m) [] pa pb a
      (String.substring 0 (String.length a) b) Hstr Ha Hb' ltac:(lia)) as C.
    rewrite Lsub in C. rewrite C.
    cbn [seq step exec_basic as_t]. unfold cmp_val. rewrite prefix_cmp.
    destruct (str_cmp a (String.substring 0 (String.length a) b)); call_done. }
  change (prim_sem (PBin OPrefix) [GS a; GS b]) with (Some (GB (String.prefix a b))).
  split.
  - apply call_spec_fuel with (N := (String.length a + 3)%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_same s st hp YB _ [V32 (if String.prefix a b then 1 else 0)] Har).
    cbn [rflat]. reflexivity.
  - intros v _. exists (String.length a + 3)%nat. rewrite E by lia. discriminate.
Qed.

Print Assumptions prefix_inst.

(** ** Header reads: [PLen] on arrays, [PArr] on input relations, string length *)

Lemma rflat_YA : forall m lim te ws v, rflat m lim (YA te) ws v ->
  exists p c l, ws = [V32 p; V32 c] /\ (v = GA l \/ exists loc, v = GRef loc l) /\ 0 <= p < 2 ^ 32 /\
    arr (rmem m lim te) (msize te) lim (Z.to_N p) c l.
Proof.
  intros m lim te ws v H. destruct ws as [|[p|z] [|[c|z'] [|]]]; destruct v; cbn [rflat] in H; try contradiction;
  destruct H as [P [_ A]]; exists p, c, l; eauto 6.
Qed.

Lemma rflat_YV : forall m lim te ws v, rflat m lim (YV te) ws v ->
  exists p c l, ws = [V32 p; V32 c] /\ v = GL l /\ 0 <= p < 2 ^ 32 /\ arr (rmem m lim te) (msize te) lim (Z.to_N p) c l.
Proof.
  intros m lim te ws v H. destruct ws as [|[p|z] [|[c|z'] [|]]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [P [_ A]]. exists p, c, l. auto.
Qed.

(** The count of an array whose elements take space fits 32 bits. *)
Lemma arr_count : forall R sz lim p c l, (0 < sz)%N -> (lim < 2 ^ 32)%N -> arr R sz lim p c l -> 0 <= c < 2 ^ 32.
Proof.
  intros R sz lim p c l Hsz H32 [[Ec Hc] [Hin _]]. subst c. lia.
Qed.

Definition f_len : func := mk_func [I32; I32] [I64] [] [ILocalGet 1; IExtendU].
Definition f_arr_id : func := mk_func [I32; I32] [I32; I32] [] [ILocalGet 0; ILocalGet 1].

Theorem len_inst : forall L te, (0 < msize te)%N -> inst_ok GirWasm.alloc L PLen [YA te] YI f_len.
Proof.
  intros L te Hsz. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YA _ _ _ _ _ A1) as [p [c [l [-> [Ev [P Ha]]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  pose proof (arr_count _ _ _ _ _ _ Hsz H32 Ha) as Hc. destruct Ha as [[Ec _] _].
  assert (Rl : in_range (Z.of_nat (List.length l)) = true).
  { unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia. }
  replace (prim_sem PLen [v1])
    with (if in_range (Z.of_nat (List.length l)) then Some (GI (Z.of_nat (List.length l))) else None)
    by (destruct Ev as [-> | [loc ->]]; reflexivity).
  rewrite Rl.
  assert (E : forall F, (1 <= F)%nat -> step M (exec F M) (ICall k) s (rev [V32 p; V32 c] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V64 (wrap I64 (Z.of_nat (List.length l))) :: st)).
  { intros F HF. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
    unfold f_len in Hk. enter_call Hk. cbn [seq step exec_basic nth_error s_locals].
    rewrite (wrap_small c) by lia. subst c. rewrite (wrap_small64 (Z.of_nat _)) by lia. call_done. }
  split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_same s st hp YI _ [V64 (wrap I64 (Z.of_nat (List.length l)))] Har).
    cbn [rflat]. split; [exact Rl | reflexivity].
  - intros v _. exists 1%nat. rewrite E by lia. discriminate.
Qed.

Theorem arr_id_inst : forall L te, inst_ok GirWasm.alloc L PArr [YV te] (YA te) f_arr_id.
Proof.
  intros L te. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YV _ _ _ _ _ A1) as [p [c [l [-> [-> [P Ha]]]]]].
  change (prim_sem PArr [GL l]) with (Some (GA l)).
  assert (E : forall F, (1 <= F)%nat -> step M (exec F M) (ICall k) s (rev [V32 p; V32 c] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 p; V32 c] ++ st)).
  { intros F HF. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
    unfold f_arr_id in Hk. enter_call Hk. cbn [seq step exec_basic nth_error s_locals]. call_done. }
  split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_same s st hp (YA te) _ [V32 p; V32 c] Har).
    exact A1.
  - intros v _. exists 1%nat. rewrite E by lia. discriminate.
Qed.

Theorem strlen_inst : forall L, inst_ok GirWasm.alloc L (PUn OStrLen) [YS] YI f_len.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YS _ _ _ _ A1) as [p [a [-> [-> [P Sa]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (La : Z.of_nat (String.length a) < 2 ^ 32) by (destruct Sa as [I _]; unfold inb in I; lia).
  assert (Rl : in_range (Z.of_nat (String.length a)) = true).
  { unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia. }
  change (prim_sem (PUn OStrLen) [GS a])
    with (if in_range (Z.of_nat (String.length a)) then Some (GI (Z.of_nat (String.length a))) else None).
  rewrite Rl.
  assert (E : forall F, (1 <= F)%nat -> step M (exec F M) (ICall k) s (rev [V32 p; V32 (Z.of_nat (String.length a))] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V64 (wrap I64 (Z.of_nat (String.length a))) :: st)).
  { intros F HF. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
    unfold f_len in Hk. enter_call Hk. cbn [seq step exec_basic nth_error s_locals].
    rewrite (wrap_small (Z.of_nat _)) by lia. rewrite (wrap_small64 (Z.of_nat _)) by lia. call_done. }
  split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_same s st hp YI _ [V64 (wrap I64 (Z.of_nat (String.length a)))] Har).
    cbn [rflat]. split; [exact Rl | reflexivity].
  - intros v _. exists 1%nat. rewrite E by lia. discriminate.
Qed.

(** ** Binary searches ([PRBsearch] on a key record, [PBsearch] on a first
    column), [WasmSearch] *)

Theorem rbs_inst : forall L ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb flat_col ts = true ->
  (0 < msize (YT ts))%N -> inst_ok GirWasm.alloc L (PRBsearch n) [YA (YT ts); YT ts] YI (f_rbs ts).
Proof.
  intros L ts n Hl Hts Hsz. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YA _ _ _ _ _ A1) as [p [c [l [-> [Ev [P Ha]]]]]].
  destruct (rflat_YT _ _ _ _ _ A2) as [pk [y [-> [-> [Pk Fy]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  pose proof (arr_count _ _ _ _ _ _ Hsz H32 Ha) as Hc. destruct Ha as [[Ec _] [Hin Hel]].
  assert (Hlen : Z.of_nat (List.length l) < 2 ^ 32) by lia.
  assert (Hps : prim_sem (PRBsearch n) [v1; GT y] = bs_result (gbs bs_fuel (row_below (GT y)) l 0 (List.length l)))
    by (destruct Ev as [-> | [loc ->]]; reflexivity).
  destruct (gbs_fuel_some (row_below (GT y)) l Hlen) as [r [Er Rr]].
  rewrite Hps, Er, bs_result_small by lia.
  set (pre := [V32 p; V32 c; V32 pk]).
  unfold inb in Hin.
  assert (Hb : forall F lo hi mid a z xr, (N.to_nat hp + 1 + 2 <= F)%nat -> nth_error l mid = Some xr ->
    exists a' z', seq (step M (exec F M)) (rbs_test 3 ts)
                    (mk_state (sloc pre (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat mid) a z) (s_globals s) (s_mem s)) [] =
                  ONormal (mk_state (sloc pre (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat mid) a' z') (s_globals s) (s_mem s))
                    [V32 (if row_below (GT y) xr then 1 else 0)]).
  { intros F lo hi mid a z xr HF Ex.
    assert (Hmid : (mid < List.length l)%nat) by (apply nth_error_Some; congruence).
    pose proof (elems_nth _ _ _ _ _ _ Hel Ex) as Rx.
    destruct xr as [| | | | xs | | | | | |]; cbn [rmem] in Rx; try contradiction.
    rewrite <- row_addr in Rx by lia.
    destruct (rbs_hb M F (sloc pre (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat mid) a z) (s_globals s) (s_mem s) hp p pk mid
                a z 3 ts xs y Hstr Hts Hle H32 ltac:(lia) ltac:(lia) eq_refl eq_refl eq_refl eq_refl eq_refl
                ltac:(lia) ltac:(lia) ltac:(nia) Pk Rx Fy) as [a' [z' E]].
    exists a', z'. rewrite E. reflexivity. }
  assert (E : forall F, (bs_fuel + N.to_nat hp + 5 <= F)%nat ->
    step M (exec F M) (ICall k) s (rev ([V32 p; V32 c] ++ [V32 pk]) ++ st) = ONormal s (V64 (Z.of_nat r) :: st)).
  { intros F HF. destruct F as [|F]; [lia |].
    exact (bs_call M (rbs_test 3 ts) (row_below (GT y)) l (s_globals s) (s_mem s) (N.to_nat hp + 1) pre
             [I32; I32; I32] Hlen ltac:(subst c; reflexivity) eq_refl Hb k F bs_fuel r s st Hk eq_refl eq_refl
             Er ltac:(lia)). }
  replace (V64 (Z.of_nat r)) with (V64 (wrap I64 (Z.of_nat r))) in E by (rewrite wrap_small64 by lia; reflexivity).
  split.
  - apply call_spec_fuel with (N := (bs_fuel + N.to_nat hp + 5)%nat). intros F HF. rewrite E by exact HF.
    destruct s as [locs gs m].
    apply (call_spec_same _ st hp YI _ [V64 (wrap I64 (Z.of_nat r))] Har).
    cbn [rflat]. split; [apply in_range_small; lia | reflexivity].
  - intros v _. exists (bs_fuel + N.to_nat hp + 5)%nat. rewrite E by lia. discriminate.
Qed.

Theorem pbs_inst : forall L t0 rest n upper, nth_error (pl_funcs L) 0 = Some f_strcmp -> flat_key t0 = true ->
  (0 < msize (YT (t0 :: rest)))%N ->
  inst_ok GirWasm.alloc L (PBsearch n upper) [YA (YT (t0 :: rest)); t0] YI (f_pbs (YT (t0 :: rest)) t0 upper).
Proof.
  intros L t0 rest n upper Hl Ht Hsz. split; [destruct t0; try discriminate; reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [kv [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YA _ _ _ _ _ A1) as [p [c [l [-> [Ev [P Ha]]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  pose proof (arr_count _ _ _ _ _ _ Hsz H32 Ha) as Hc. destruct Ha as [[Ec _] [Hin Hel]].
  assert (Hlen : Z.of_nat (List.length l) < 2 ^ 32) by lia.
  assert (Hps : prim_sem (PBsearch n upper) [v1; kv] = bs_result (gbs bs_fuel (first_below upper kv) l 0 (List.length l)))
    by (destruct Ev as [-> | [loc ->]]; reflexivity).
  destruct (gbs_fuel_some (first_below upper kv) l Hlen) as [r [Er Rr]].
  rewrite Hps, Er, bs_result_small by lia.
  pose proof (rflat_key_len _ _ _ _ _ Ht A2) as Elen.
  set (pre := V32 p :: V32 c :: w2).
  set (rs := Z.of_N (msize (YT (t0 :: rest)))).
  unfold inb in Hin.
  assert (Hk' : nth_error (wm_funcs M) k =
    Some (mk_func ([I32; I32] ++ flat t0) [I64] bs_locals
            (bs_body (List.length pre) (pbs_test (List.length pre) t0 rs upper)))).
  { rewrite Hk. unfold f_pbs, pre. cbn [List.length]. rewrite Elen. reflexivity. }
  assert (Hb : forall F lo hi mid a z xr, (N.to_nat hp + 1 + 2 <= F)%nat -> nth_error l mid = Some xr ->
    exists a' z', seq (step M (exec F M)) (pbs_test (List.length pre) t0 rs upper)
                    (mk_state (sloc pre (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat mid) a z) (s_globals s) (s_mem s)) [] =
                  ONormal (mk_state (sloc pre (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat mid) a' z') (s_globals s) (s_mem s))
                    [V32 (if first_below upper kv xr then 1 else 0)]).
  { intros F lo hi mid a z xr HF Ex.
    assert (Hmid : (mid < List.length l)%nat) by (apply nth_error_Some; congruence).
    pose proof (elems_nth _ _ _ _ _ _ Hel Ex) as Rx.
    destruct xr as [| | | | xs | | | | | |]; cbn [rmem] in Rx; try contradiction.
    destruct xs as [|x0 xs]; cbn [flds] in Rx; [contradiction |]. destruct Rx as [Rx _].
    rewrite <- row_addr in Rx by lia.
    unfold sloc.
    destruct (pbs_hb M F (pre ++ [V32 (Z.of_nat lo); V32 (Z.of_nat hi); V32 (Z.of_nat mid); V32 a; V32 z])
                (s_globals s) (s_mem s) hp p mid a z (List.length pre) t0 rs upper w2 kv x0 xs Hstr Ht Hle H32
                ltac:(lia) eq_refl ltac:(rewrite nth_app_len; reflexivity) ltac:(rewrite nth_app_len; reflexivity)
                ltac:(rewrite nth_app_len; reflexivity)
                ltac:(intros i w Ew; unfold pre; cbn [List.app nth_error Nat.add]; rewrite nth_error_app1;
                      [exact Ew | apply nth_error_Some; congruence])
                ltac:(unfold pre; cbn [List.length]; lia) ltac:(lia) ltac:(unfold rs; lia) ltac:(lia)
                ltac:(unfold rs; nia) Rx A2) as [a' [z' E]].
    exists a', z'. rewrite E, !upd_app_len. reflexivity. }
  assert (E : forall F, (bs_fuel + N.to_nat hp + 5 <= F)%nat ->
    step M (exec F M) (ICall k) s (rev ([V32 p; V32 c] ++ w2) ++ st) = ONormal s (V64 (Z.of_nat r) :: st)).
  { intros F HF. destruct F as [|F]; [lia |].
    exact (bs_call M (pbs_test (List.length pre) t0 rs upper) (first_below upper kv) l (s_globals s) (s_mem s)
             (N.to_nat hp + 1) pre ([I32; I32] ++ flat t0) Hlen ltac:(subst c; reflexivity)
             ltac:(cbn [List.app args_ok vt_eqb typeof andb]; exact (rflat_key_args _ _ _ _ _ Ht A2))
             Hb k F bs_fuel r s st Hk' eq_refl eq_refl Er ltac:(lia)). }
  replace (V64 (Z.of_nat r)) with (V64 (wrap I64 (Z.of_nat r))) in E by (rewrite wrap_small64 by lia; reflexivity).
  split.
  - apply call_spec_fuel with (N := (bs_fuel + N.to_nat hp + 5)%nat). intros F HF. rewrite E by exact HF.
    destruct s as [locs gs m].
    apply (call_spec_same _ st hp YI _ [V64 (wrap I64 (Z.of_nat r))] Har).
    cbn [rflat]. split; [apply in_range_small; lia | reflexivity].
  - intros v _. exists (bs_fuel + N.to_nat hp + 5)%nat. rewrite E by lia. discriminate.
Qed.

(** ** The library *)

Definition proved_funcs : list func := [f_strcmp].

Definition flat_row (a b : list gty) : bool := gty_eqb (YT a) (YT b) && forallb flat_col a.

Definition proved_inst (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PBin OConcat, [YS; YS] => Some (YS, f_concat 0)
  | PUn OShow, [YI] => Some (YS, f_show 0)
  | PUn OEscape, [YS] => Some (YS, f_escape 0)
  | PUn OJoin, [YL YS] => Some (YS, f_join 0)
  | PBin OEq, [YS; YS] => Some (YB, f_streq)
  | PBin OPrefix, [YS; YS] => Some (YB, f_prefix)
  | PRowCmp _, [YT a; YT b] => if flat_row a b then Some (YI, f_rowcmp_g a) else None
  | PRowEq, [YT a; YT b] => if flat_row a b then Some (YB, f_roweq_g a) else None
  | PLen, [YA te] => if (0 <? msize te)%N then Some (YI, f_len) else None
  | PArr, [YV te] => Some (YA te, f_arr_id)
  | PArr, [YL te] => if arr_list_ready te then Some (YA te, f_arr_list te) else None
  | PUn OStrLen, [YS] => Some (YI, f_len)
  | PUn OParseInt, [YS] => Some (YI, f_parse_int)
  | PUn OCharLen, [YS] => Some (YI, f_charlen)
  | PMergeRows _, [YV (YT a); YV (YT b)] =>
      if flat_row a b && (0 <? msize (YT a))%N && (msize (YT a) <? 2 ^ 32)%N
      then Some (YV (YT a), f_mergev false a) else None
  | PMinusRows _, [YV (YT a); YV (YT b)] =>
      if flat_row a b && (0 <? msize (YT a))%N && (msize (YT a) <? 2 ^ 32)%N
      then Some (YV (YT a), f_mergev true a) else None
  | PSortRows _, [YL (YT a)] =>
      if forallb flat_col a && (0 <? msize (YT a))%N && (msize (YT a) <? 2 ^ 31)%N
      then Some (YV (YT a), f_sortrows a) else None
  | PSortPairs _ _, [YL (YT [YT a; v])] =>
      if forallb flat_col a && flat_val v && (0 <? msize (YT [YT a; v]))%N && (msize (YT [YT a; v]) <? 2 ^ 31)%N
      then Some (YV (YT [YT a; v]), f_sortpairs a v) else None
  | PRBsearch _, [YA (YT a); YT b] => if flat_row a b && (0 <? msize (YT a))%N then Some (YI, f_rbs a) else None
  | PBsearch _ upper, [YA (YT (t0 :: rest)); kt] =>
      if gty_eqb t0 kt && flat_key t0 && (0 <? msize (YT (t0 :: rest)))%N
      then Some (YI, f_pbs (YT (t0 :: rest)) t0 upper) else None
  | _, _ => None
  end.

Definition proved_lib : prim_lib := mk_prim_lib proved_funcs proved_inst.

Lemma flat_row_eq : forall a b, flat_row a b = true -> b = a /\ forallb flat_col a = true.
Proof.
  intros a b H. unfold flat_row in H. apply andb_true_iff in H as [E F].
  apply GirWasmProof.gty_eqb_eq in E. injection E as <-. auto.
Qed.

Theorem proved_lib_ok : lib_ok GirWasm.alloc proved_lib.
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
  first [ apply concat_inst | apply show_inst | apply escape_inst | apply join_inst | apply streq_inst; reflexivity
        | apply prefix_inst; reflexivity
        | apply rowcmp_inst; [reflexivity | assumption]
        | apply roweq_inst; [reflexivity | assumption]
        | apply len_inst; apply N.ltb_lt; assumption
        | apply arr_id_inst | apply arr_list_inst; assumption | apply strlen_inst | apply parse_inst | apply charlen_inst
        | apply rbs_inst; [reflexivity | assumption | apply N.ltb_lt; assumption]
        | apply pbs_inst; [reflexivity | assumption | apply N.ltb_lt; assumption]
        | apply (mergev_inst _ false); [reflexivity | assumption | apply N.ltb_lt; assumption | apply N.ltb_lt; assumption]
        | apply (mergev_inst _ true); [reflexivity | assumption | apply N.ltb_lt; assumption | apply N.ltb_lt; assumption] 
        | apply sortrows_inst; [reflexivity | assumption | apply N.ltb_lt; assumption | apply N.ltb_lt; assumption] 
        | apply sortpairs_inst; [reflexivity | assumption | assumption | apply N.ltb_lt; assumption | apply N.ltb_lt; assumption] ].
Qed.

Print Assumptions proved_lib_ok.

(** ** The library for stateful carried steps

    [proved_lib] does not compile the generator's carried step for a
    program with a state relation (research_notes/wasm_backend.md,
    "Proved library: stateful steps"): [genh]'s [encs] read each carried
    table as a list ([PToList] on the array view [YA] of its header) and
    merge it with the rows of the tick's input facts ([PMergeRows] on a
    vector and a list), and [cg_head] builds from the untyped empty list
    ([PArr], [PMergeRows], [PMinusRows] with a [YL YBot] argument).
    [st_inst] has those instances and typed empty sorts, each proved ([WasmPrimToList],
    [WasmPrimNil], [WasmPrimMergeL], [PArr] on rows with list columns
    [WasmPrimArrPtr]), and the sort, merges and comparisons of rows
    with list columns (a [collect] view's rows: [WasmRowsList.cmpbL],
    [WasmPrimSortL], [WasmPrimMergeLL]); [proved_lib_st] answers
    [proved_inst] first, then [st_inst]. [proved_inst] itself is
    unchanged ([GirWasmCarriedProvedStep] relies on its refusals).
    [proved_lib_st_ok] is its [lib_ok]; the footprint companion is
    [WasmLibStFoot.proved_lib_st_okF]. *)
Definition st_inst (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PToList, [YA te] => Some (YV te, f_tolist)
  | PSortRows ts, [YL YBot] => Some (YV (YT (map ty_gty ts)), f_nil_vec)
  | PArr, [YL YBot] => Some (YA YBot, f_nil_arr)
  (* [join] of the untyped empty list: the empty string ([WasmPrimJoinNil]) *)
  | PUn OJoin, [YL YBot] => Some (YS, f_nil_arr)
  | PArr, [YL te] => if arr_ptr_ready te then Some (YA te, f_arr_list te) else None
  | PMergeRows _, [YL YBot; YV t] => Some (YV t, f_nil_l false)
  | PMinusRows _, [YL YBot; YV t] => Some (YV t, f_nil_l true)
  | PMergeRows _, [YV t; YL YBot] => Some (YV t, f_nil_r)
  | PMinusRows _, [YV t; YL YBot] => Some (YV t, f_nil_r)
  | PMergeRows _, [YL YBot; YL t] => Some (YL t, f_nil_ll false)
  | PMinusRows _, [YL YBot; YL t] => Some (YL t, f_nil_ll true)
  | PMergeRows _, [YL t; YL YBot] => Some (YL t, f_nil_rl)
  | PMinusRows _, [YL t; YL YBot] => Some (YL t, f_nil_rl)
  | PMergeRows _, [YV (YT a); YL (YT b)] =>
      if ml_ready a b then Some (YV (YT a), f_mergevl false a)
      else if mll_ready a b then Some (YV (YT a), f_mergevlL false a) else None
  | PMinusRows _, [YV (YT a); YL (YT b)] =>
      if ml_ready a b then Some (YV (YT a), f_mergevl true a)
      else if mll_ready a b then Some (YV (YT a), f_mergevlL true a) else None
  | PMergeRows _, [YL (YT a); YV (YT b)] =>
      if ml_ready a b then Some (YV (YT a), f_mergelv false a)
      else if mll_ready a b then Some (YV (YT a), f_mergelvL false a) else None
  | PMinusRows _, [YL (YT a); YV (YT b)] =>
      if ml_ready a b then Some (YV (YT a), f_mergelv true a)
      else if mll_ready a b then Some (YV (YT a), f_mergelvL true a) else None
  (* rows with list columns ([WasmRowsList.cmpbL]; [proved_inst] refuses them) *)
  | PSortRows ts, [YL (YT a)] =>
      if sortl_ready a then Some (YV (YT a), f_sortrowsL a)
      (* rows typed below the head's schema, a column built from [nil] only
         ([WasmPrimSortW]): sorted at the schema *)
      else if WasmPrimSortW.sortw_ready ts a then Some (YV (YT (map ty_gty ts)), f_sortrowsL (map ty_gty ts))
      else None
  | PMergeRows _, [YV (YT a); YV (YT b)] => if mll_ready a b then Some (YV (YT a), f_mergevvL false a) else None
  | PMinusRows _, [YV (YT a); YV (YT b)] => if mll_ready a b then Some (YV (YT a), f_mergevvL true a) else None
  | PRowCmp _, [YT a; YT b] => if cmp_row a b then Some (YI, f_rowcmpL a) else None
  | PRowEq, [YT a; YT b] => if cmp_row a b then Some (YB, f_roweqL a) else None
  (* the fusion pass's string builder ([WasmAppendPCall.append_inst]) *)
  | PAppend ps, YS :: ats => match WasmAppendP.f_append_p ps ats with Some f => Some (YS, f) | None => None end
  | PCmp, [YI; YI] => Some (YI, WasmPrimCmp.f_cmp_ii)
  (* two strings, by the library's comparator ([WasmPrimCmpStr]) *)
  | PCmp, [YS; YS] => Some (YI, WasmPrimCmpStr.f_cmp_ss)
  (* two pairs: the row comparison ([WasmPrimCmpRow.cmp_pair_inst]) *)
  | PCmp, [YT [ta; tb]; YT b] => if cmp_row [ta; tb] b then Some (YI, f_rowcmpL [ta; tb]) else None
  (* the fusion pass's group fold over a table, dense keys only ([WasmTabFoldPCall.tabfold_inst]) *)
  | PGroupFoldT _ _ _ _ _ _, _ => WasmTabFoldPCall.tabfold_st p ats
  (* the fusion pass's group fold over pairs [((k), (a, b))] ([WasmGroupFoldPCall.gfold_st]) *)
  | PGroupFold _ _ _ _, _ => WasmGroupFoldPCall.gfold_st p ats
  (* the reach pass's closure on rows of two integers, by breadth-first
     search ([WasmClosureInst]), the edges an array or a carried table *)
  | PClosure _, [YA (YT [YI; YI]); YA (YT [YI; YI]); YA (YT [YI; YI]); YI] =>
      Some (YA (YT [YI; YI]), WasmClosure2.f_closure2 false)
  | PClosure _, [YA (YT [YI; YI]); YA (YT [YI; YI]); YRef (YT [YI; YI]); YI] =>
      Some (YA (YT [YI; YI]), WasmClosure2.f_closure2 true)
  (* whether two tables hold the same rows, for the skip path's head flags
     ([WasmPrimTabEq.tabeq_st]: rows of [cmp_col] columns, or an empty-typed side) *)
  | PTabEq _, _ => WasmPrimTabEq.tabeq_st p ats
  (* the rows of a sorted table with a key, as a part of it ([WasmLookupInst.lookup_st]) *)
  | PLookup _, _ => WasmLookupInst.lookup_st p ats
  (* [chars] of a string: its one-byte strings, pointing into it ([WasmPrimChars]) *)
  | PUn OChars, [YS] => Some (YL YS, WasmPrimChars.f_chars)
  (* ASCII lower case ([WasmPrimLower]) *)
  | PUn OLower, [YS] => Some (YS, WasmPrimLower.f_lower)
  | PBin OByte, [YS; YI] => Some (YI, WasmByte.f_byte_at)
  (* a list compared with the untyped empty list ([WasmPrimListEq]) *)
  | PBin OEq, [YL _; YL _] => WasmPrimListEq.listeq_st p ats
  | _, _ => None
  end.

Definition proved_inst_st (p : prim) (ats : list gty) : option (gty * func) :=
  match proved_inst p ats with Some r => Some r | None => st_inst p ats end.

Definition proved_lib_st : prim_lib := mk_prim_lib proved_funcs proved_inst_st.

Theorem st_inst_ok : forall p ats rt f, st_inst p ats = Some (rt, f) ->
  inst_ok GirWasm.alloc proved_lib_st p ats rt f.
Proof.
  intros p ats rt f H. unfold st_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  try exact (WasmTabFoldPCall.tabfold_st_ok _ _ _ _ _ H);
  try exact (WasmGroupFoldPCall.gfold_st_ok proved_lib_st _ _ _ _ eq_refl H);
  try exact (WasmPrimTabEq.tabeq_st_ok proved_lib_st _ _ _ _ eq_refl H);
  try exact (WasmLookupInst.lookup_st_ok proved_lib_st _ _ _ _ eq_refl H);
  try exact (WasmPrimListEq.listeq_st_ok proved_lib_st _ _ _ _ H);
  injection H as <- <-;
  repeat match goal with E : ml_ready _ _ = true |- _ => apply ml_ready_spec in E as [-> [? [? ?]]] end;
  repeat match goal with E : arr_ptr_ready _ = true |- _ => apply arr_ptr_ready_spec in E as [? [? [? ?]]] end;
  repeat match goal with E : mll_ready _ _ = true |- _ => apply mll_ready_spec in E as [-> [? [? ?]]] end;
  repeat match goal with E : sortl_ready _ = true |- _ => apply sortl_ready_spec in E as [? [? ?]] end;
  repeat match goal with E : cmp_row _ _ = true |- _ => apply cmp_row_eq in E as [-> ?] end;
  first [ apply tolist_inst | apply nil_sort_inst | apply nil_arr_inst | apply joinnil_inst
        | apply arr_ptr_inst; assumption
        | apply (nil_l_inst _ false) | apply (nil_l_inst _ true)
        | apply (nil_r_inst _ false) | apply (nil_r_inst _ true)
        | apply (nil_ll_inst _ false) | apply (nil_ll_inst _ true)
        | apply (nil_rl_inst _ false) | apply (nil_rl_inst _ true)
        | apply (mergevl_inst _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergevl_inst _ true); [reflexivity | assumption | assumption | assumption]
        | apply (mergelv_inst _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergelv_inst _ true); [reflexivity | assumption | assumption | assumption]
        | apply (mergevlL_inst _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergevlL_inst _ true); [reflexivity | assumption | assumption | assumption]
        | apply (mergelvL_inst _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergelvL_inst _ true); [reflexivity | assumption | assumption | assumption]
        | apply sortrowsL_inst; [reflexivity | assumption | assumption | assumption]
        | apply (mergevvL_inst _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergevvL_inst _ true); [reflexivity | assumption | assumption | assumption]
        | apply rowcmpL_inst; [reflexivity | assumption]
        | apply roweqL_inst; [reflexivity | assumption]
        | apply WasmAppendPCall.append_inst; assumption
        | apply WasmPrimCmp.cmp_ii_inst
        | apply WasmPrimCmpRow.cmp_pair_inst; [reflexivity | assumption]
        | apply WasmClosureInst.closure_inst_arr | apply WasmClosureInst.closure_inst_ref
        | apply WasmPrimChars.chars_inst | apply WasmPrimLower.lower_inst | apply byte_at_inst
        | apply WasmPrimCmpStr.cmp_ss_inst; reflexivity
        | apply WasmPrimSortW.sortw_inst; [reflexivity | assumption] ].
Qed.

Theorem proved_lib_st_ok : lib_ok GirWasm.alloc proved_lib_st.
Proof.
  intros p ats rt f H. cbn [pl_inst proved_lib_st] in H. unfold proved_inst_st in H.
  destruct (proved_inst p ats) as [[rt' f'] |] eqn:E.
  - injection H as <- <-.
    apply (GirWasmLibFoot.inst_ok_funcs GirWasm.alloc proved_lib proved_lib_st); [reflexivity |].
    exact (proved_lib_ok p ats rt' f' E).
  - exact (st_inst_ok p ats rt f H).
Qed.

Print Assumptions st_inst_ok.
Print Assumptions proved_lib_st_ok.

(** ** The library the runtime can use: proved instances first

    [mixed_lib] answers each instance [proved_lib_st] has with the proved
    function ([proved_inst], then [st_inst], as [proved_inst_st] does,
    written out so that [proved_inst] unfolds as before), and the others
    with [GirWasmBench]'s unproved ones (which call only [alloc], so the
    extra library function [f_strcmp] does not disturb them). Carried
    insertion has its separate owned-buffer contract in [WasmInsRowsRun];
    it must not claim ordinary [inst_ok]. It is not [lib_ok]: the
    remaining bench entries are not proved. *)
Definition mixed_lib : prim_lib :=
  mk_prim_lib proved_funcs (fun p ats =>
    match p, ats with
    | PInsRows _, [YRef (YT ts); (YL _ | YV _) as tl] =>
        Some (YRef (YT ts), f_insrows tl ts)
    | _, _ =>
        match proved_inst p ats with
        | Some r => Some r
        | None => match st_inst p ats with Some r => Some r | None => GirWasmBench.bench_inst p ats end
        end
    end).
