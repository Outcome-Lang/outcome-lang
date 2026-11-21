(** * WasmPrimCmpStr: [PCmp] on two strings, proved

    [prim_sem PCmp [GS a; GS b]] is [cmp_int (str_cmp a b)] ([value_cmp]
    on strings). The fusion pass asks for it where it compares string keys
    (Friendzi's fused step: the only instance [wasm_compile_wf]'s code
    lacked at [proved_lib_st] once #291's instances were in). [f_cmp_ss]
    calls the library's comparator [f_strcmp] (module function 1, proved:
    [WasmPrims.strcmp_str]) and sign-extends its -1, 0 or 1 to 64 bits.

    Proved: [cmp_ss_inst] ([inst_ok]); the result is an integer, so
    [inst_okF] and [inst_okR] are [inst_okF_scalar] and [inst_okR_scalar]. *)

From Stdlib Require Import ZArith NArith List Bool Lia String.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Gir WasmSub WasmPrims GirWasm WasmBridge GirWasmLibFoot WasmPrimToList.
Import ListNotations.

Local Open Scope Z_scope.

Definition f_cmp_ss : func :=
  mk_func [I32; I32; I32; I32] [I64] [] [ILocalGet 0; ILocalGet 1; ILocalGet 2; ILocalGet 3; ICall 1; IExtendS].

Lemma cmp_ss_sem : forall a b, prim_sem PCmp [GS a; GS b] = Some (GI (cmp_int (str_cmp a b))).
Proof. reflexivity. Qed.

Lemma cmp_ss_val : forall c, wrap I64 (signed I32 (wrap I32 (cmp_z c))) = wrap I64 (cmp_int c).
Proof. intros []; reflexivity. Qed.

Lemma cmp_int_range : forall c, in_range (cmp_int c) = true.
Proof. intros []; reflexivity. Qed.

Theorem cmp_ss_inst : forall L, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  inst_ok GirWasm.alloc L PCmp [YS; YS] YI f_cmp_ss.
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
  rewrite cmp_ss_sem.
  assert (E : forall F, (String.length a + 3 <= F)%nat ->
    step M (exec F M) (ICall k) s (rev ([V32 pa; V32 (Z.of_nat (String.length a))] ++
                                      [V32 pb; V32 (Z.of_nat (String.length b))]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V64 (wrap I64 (cmp_int (str_cmp a b))) :: st)).
  { intros F HF. destruct F as [|[|F]]; try lia.
    destruct s as [locs gs m]. cbn [s_globals s_mem s_locals] in *.
    unfold f_cmp_ss in Hk. tl_enter Hk.
    change (seq ?e [ILocalGet 0; ILocalGet 1; ILocalGet 2; ILocalGet 3; ICall 1; IExtendS] ?s ?t)
      with (seq e ([ILocalGet 0; ILocalGet 1; ILocalGet 2; ILocalGet 3] ++ [ICall 1; IExtendS]) s t).
    rewrite seq_app.
    match goal with |- context [seq ?e (ICall ?k :: ?r)] => remember (seq e (ICall k :: r)) as REST eqn:HR end.
    cbn [seq step exec_basic nth_error s_locals]. subst REST. cbn [seq].
    rewrite (strcmp_str M F 1 (mk_state [V32 pa; V32 (Z.of_nat (String.length a)); V32 pb; V32 (Z.of_nat (String.length b))] gs m) [] pa pb a b Hstr Ha Hb ltac:(lia)).
    unfold cmp_val. cbn [seq step exec_basic]. rewrite cmp_ss_val.
    cbn [call_out Datatypes.length Nat.eqb List.app s_locals s_globals s_mem]. reflexivity. }
  split.
  - apply call_spec_fuel with (N := (String.length a + 3)%nat). intros F HF. rewrite E by exact HF.
    apply (tl_spec_same s st hp YI _ [V64 (wrap I64 (cmp_int (str_cmp a b)))] Har).
    cbn [rflat]. split; [apply cmp_int_range | reflexivity].
  - intros v _. exists (String.length a + 3)%nat. rewrite E by lia. discriminate.
Qed.

Theorem cmp_ss_instF : forall L, inst_okF GirWasm.alloc L PCmp [YS; YS] YI f_cmp_ss.
Proof. intros L. apply inst_okF_scalar. reflexivity. Qed.

Print Assumptions cmp_ss_inst.
