(** * WasmStrInst: the string primitives' instances ([inst_ok])

    [escape_inst] ([PUn OEscape] on [YS], [WasmEscape.f_escape 0]) and
    [join_inst] ([PUn OJoin] on [YL YS], [WasmJoin.f_join 0]): the call
    theorems of WasmEscape and WasmJoin with function 0 GirWasm's
    allocator ([WasmArenaAlloc.alloc_ok_0]), bridged to [call_spec] as
    WasmLib does for concat and show. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims WasmArena WasmArenaAlloc GirWasm WasmBridge WasmEscape WasmJoin.
From OC Require WasmSortCall.
Import ListNotations.

Local Open Scope Z_scope.

Theorem escape_inst : forall L, inst_ok GirWasm.alloc L (PUn OEscape) [YS] YS (f_escape 0).
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [a [-> [-> [Pa Sa]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hla : pa + Z.of_nat (List.length (list_byte_of_string a)) <= Z.of_N hp).
  { destruct Sa as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (fun F HF => escape_call M 0 k (alloc_ok_0 M H0) Hk F s st pa _ (Z.of_N hp) g' Eg Har' ltac:(lia) Ha Hla HF)
    as C.
  cbv zeta in C. rewrite <- escape_bytes in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  change (prim_sem (PUn OEscape) [GS a]) with (Some (GS (escape a))).
  split.
  - apply call_spec_fuel with (N := (String.length a + 4)%nat). intros F HF. destruct F as [|F]; try lia.
    destruct (C F ltac:(lia)) as [Et | [q [hp' [m' [Eo [Hbs [Q2 [Q1 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
      [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec].
    exists (GS (escape a)), (Z.to_N hp'), [V32 q; V32 (Z.of_nat (String.length (escape a)))].
    cbn [s_locals s_globals s_mem rev List.app tl]. rewrite Eg. cbn [tl].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply (arena_after (Z.of_N hp)); lia || exact Pg |].
    split; [lia |].
    split; [apply same_below_agree; exact Ag |].
    cbn [rflat].
    pose proof Hbs as [B0 [B1 [B2 _]]]. rewrite list_byte_of_string_length in B1, B2.
    split; [lia |]. split; [reflexivity |].
    apply bytes_str_at; [exact Hbs |]. rewrite Z2N.id by lia. lia.
  - intros v _. exists (S (String.length a + 3))%nat.
    destruct (C (String.length a + 3)%nat ltac:(lia)) as [Et | [q [hp' [m' [Eo _]]]]];
      [rewrite Et | rewrite Eo]; discriminate.
Qed.

Print Assumptions escape_inst.

(** ** Join *)

Lemma cells_YS : forall m lim c l, cells (rmem m lim YS) m lim c l -> exists ss, l = map GS ss.
Proof.
  intros m lim c l. revert c. induction l as [|x l IH]; intros c H; [exists []; reflexivity |].
  cbn [cells] in H. destruct H as [_ [_ [Hx H]]].
  destruct x as [| | | s | | | | | | |]; cbn [rmem] in Hx; try contradiction.
  destruct (IH _ H) as [ss ->]. exists (s :: ss). reflexivity.
Qed.

Lemma gstrs_map : forall ss, gstrs (map GS ss) = ss.
Proof. induction ss as [|s ss IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma join_sem : forall ss, prim_sem (PUn OJoin) [GL (map GS ss)] = Some (GS (String.concat "" ss)).
Proof.
  intros ss.
  assert (D : forall ss, (fix go (l : list gv) : option value :=
              match l with
              | [] => Some VNil
              | h :: t => match dec h, go t with Some x, Some y => Some (VCons x y) | _, _ => None end
              end) (map GS ss) = Some (fold_right (fun s v => VCons (VStr s) v) VNil ss)).
  { induction ss0 as [|s ss0 IH]; [reflexivity |]. cbn [map]. cbn [dec]. rewrite IH. reflexivity. }
  assert (S : forall ss, strs_of (fold_right (fun s v => VCons (VStr s) v) VNil ss) = Some ss).
  { induction ss0 as [|s ss0 IH]; [reflexivity |]. cbn [fold_right strs_of]. rewrite IH. reflexivity. }
  unfold prim_sem. cbn [dec]. rewrite D. cbn [eval_unop]. rewrite S. reflexivity.
Qed.

Theorem join_inst : forall L, inst_ok GirWasm.alloc L (PUn OJoin) [YL YS] YS (f_join 0).
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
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
  split.
  - apply call_spec_fuel with (N := (List.length l + 4)%nat). intros F HF. destruct F as [|F]; try lia.
    destruct (C F ltac:(lia)) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
      [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec].
    exists (GS r), (Z.to_N hp'), [V32 q; V32 (Z.of_nat (String.length r))].
    cbn [s_locals s_globals s_mem rev List.app tl]. rewrite Eg. cbn [tl].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply (arena_after (Z.of_N hp)); lia || exact Pg |].
    split; [lia |].
    split; [apply same_below_agree; exact Ag |].
    cbn [rflat].
    split; [lia |]. split; [reflexivity |].
    apply bytes_str_at; [exact Hbs |].
    rewrite Z2N.id by lia. lia.
  - intros v _. exists (S (List.length l + 3))%nat.
    destruct (C (List.length l + 3)%nat ltac:(lia)) as [Et | [q [hp' [m' [Eo _]]]]];
      [rewrite Et | rewrite Eo]; discriminate.
Qed.

Print Assumptions join_inst.

