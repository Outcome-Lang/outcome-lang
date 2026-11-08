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
From OC Require Import Types Order Expr Gir WasmSub WasmPrims WasmArena WasmShow WasmArenaAlloc GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Generic facts *)

(** A [call_spec] that holds from some fuel on holds for every fuel: below
    it the call either runs out of fuel or has the same outcome. *)
Lemma call_spec_fuel : forall M k s st0 st hp rt r N,
  (forall F, (N <= F)%nat -> call_spec (step M (exec F M) (ICall k) s st0) s st hp rt r) ->
  forall F, call_spec (step M (exec F M) (ICall k) s st0) s st hp rt r.
Proof.
  intros M k s st0 st hp rt r N H F.
  destruct (Nat.le_gt_cases N F) as [L|L]; [apply H; exact L |].
  destruct (step M (exec F M) (ICall k) s st0) eqn:E; try exact I;
    rewrite <- E, <- (step_mono F N) by (lia || (rewrite E; discriminate)); apply H; lia.
Qed.

Lemma lib_prefix_alloc : forall L M, lib_prefix GirWasm.alloc L M -> nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
Proof. intros L M [r E]. rewrite E. reflexivity. Qed.

Lemma lib_prefix_funcs : forall L M i f, lib_prefix GirWasm.alloc L M ->
  nth_error (pl_funcs L) i = Some f -> nth_error (wm_funcs M) (S i) = Some f.
Proof.
  intros L M i f [r E] H. rewrite E. cbn [nth_error]. rewrite nth_error_app1; [exact H |].
  apply nth_error_Some. congruence.
Qed.

Lemma read_bytes_spec : forall f bs a,
  (forall j, (j < List.length bs)%nat -> f (a + N.of_nat j)%N = nth j bs x00) ->
  read_bytes f a (List.length bs) = bs.
Proof.
  induction bs as [|b bs IH]; intros a H; cbn [List.length read_bytes]; [reflexivity |].
  f_equal.
  - specialize (H 0%nat ltac:(cbn; lia)). rewrite N.add_0_r in H. exact H.
  - apply IH. intros j Hj. change (nth j bs x00) with (nth (S j) (b :: bs) x00). rewrite <- H by (cbn; lia). f_equal. lia.
Qed.

Lemma read_bytes_nth : forall f bs a j, read_bytes f a (List.length bs) = bs ->
  (j < List.length bs)%nat -> f (a + N.of_nat j)%N = nth j bs x00.
Proof.
  induction bs as [|b bs IH]; intros a j H Hj; cbn [List.length read_bytes] in *; [lia |].
  injection H as H1 H2. destruct j as [|j].
  - rewrite N.add_0_r. exact H1.
  - replace (a + N.of_nat (S j))%N with (N.succ a + N.of_nat j)%N by lia.
    cbn [nth]. apply IH; [exact H2 | lia].
Qed.

Lemma str_bytes_lbs : forall s, str_bytes s = list_byte_of_string s.
Proof. reflexivity. Qed.

(** A string laid out below the arena top is at [bytes_at]. *)
Lemma str_at_bytes : forall m lim p s, (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
  str_at (mem_bytes m) lim p s -> bytes_at m (Z.of_N p) (list_byte_of_string s).
Proof.
  intros m lim p s Hl H32 [Hin Hr]. unfold inb in Hin.
  pose proof (list_byte_of_string_length s) as E.
  unfold bytes_at. rewrite E. repeat split; try lia.
  intros j Hj. rewrite N2Z.id. apply read_bytes_nth; [| lia].
  rewrite E. exact Hr.
Qed.

Lemma bytes_str_at : forall m p s lim, bytes_at m p (list_byte_of_string s) ->
  p + Z.of_nat (String.length s) <= Z.of_N lim ->
  str_at (mem_bytes m) lim (Z.to_N p) s.
Proof.
  intros m p s lim [H0 [H1 [H2 H3]]] Hl.
  pose proof (list_byte_of_string_length s) as E.
  split.
  - unfold inb. lia.
  - rewrite <- E. apply read_bytes_spec. exact H3.
Qed.

(** The arena after a primitive that returns with top [hp']. *)
Lemma arena_after : forall hp hp' g' m', 8 <= hp -> hp <= hp' -> hp' <= Z.of_N (mem_size m') -> hp' < 2 ^ 32 ->
  (mem_pages m' <= max_pages)%N -> arena (V32 hp' :: g') m' (Z.to_N hp').
Proof.
  intros hp hp' g' m' H8 Hle Hsz H32 Hpg. exists g'. rewrite Z2N.id by lia.
  repeat split; try lia; exact Hpg.
Qed.

Lemma same_below_agree : forall hp m m', agree_below (Z.to_N (Z.of_N hp)) m m' ->
  same_below hp (mem_bytes m) (mem_bytes m').
Proof. intros hp m m' [A _] x Hx. rewrite N2Z.id in A. apply A. exact Hx. Qed.

Lemma length_append : forall a b, String.length (a ++ b) = (String.length a + String.length b)%nat.
Proof. induction a as [|c a IH]; intros b; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

(** Arguments by their types. *)
Lemma rflats1 : forall m lim t ws vs, rflats m lim [t] ws vs ->
  exists v, vs = [v] /\ rflat m lim t ws v.
Proof.
  intros m lim t ws [|v [|v' vs]]; cbn [rflats]; try tauto.
  intros [A B]. exists v. split; [reflexivity |].
  rewrite <- (firstn_skipn (List.length (flat t)) ws), B, app_nil_r. exact A.
Qed.

Lemma rflats2 : forall m lim t1 t2 ws vs, rflats m lim [t1; t2] ws vs ->
  exists w1 w2 v1 v2, ws = w1 ++ w2 /\ vs = [v1; v2] /\ rflat m lim t1 w1 v1 /\ rflat m lim t2 w2 v2.
Proof.
  intros m lim t1 t2 ws [|v1 [|v2 [|v3 vs]]]; cbn [rflats]; try tauto.
  intros [A [B C]]. do 4 eexists. split; [| split; [reflexivity | split; [exact A | exact B]]].
  rewrite <- (firstn_skipn (List.length (flat t1)) ws) at 1. f_equal.
  rewrite <- (firstn_skipn (List.length (flat t2)) (skipn _ ws)) at 1. rewrite C, app_nil_r. reflexivity.
Qed.

Lemma rflat_YS : forall m lim ws v, rflat m lim YS ws v ->
  exists p s, ws = [V32 p; V32 (Z.of_nat (String.length s))] /\ v = GS s /\ 0 <= p < 2 ^ 32 /\ str_at m lim (Z.to_N p) s.
Proof.
  intros m lim [|[p|] [|[n|] [|]]] [] H; cbn [rflat] in H; try contradiction.
  destruct H as [P [-> S]]. exists p, s. auto.
Qed.

Lemma rflat_YI : forall m lim ws v, rflat m lim YI ws v ->
  exists n, ws = [V64 (wrap I64 n)] /\ v = GI n /\ in_range n = true.
Proof.
  intros m lim ws v H. destruct ws as [|[z0|z] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [R E]. subst. eexists. eauto.
Qed.

Lemma in_range_62 : forall z, in_range z = true -> - 2 ^ 62 <= z < 2 ^ 62.
Proof.
  intros z Rz. unfold in_range, int_min, int_max in Rz. apply andb_true_iff in Rz as [R1 R2].
  apply Z.leb_le in R1, R2. lia.
Qed.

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

(** ** The library *)

Definition proved_funcs : list func := [f_strcmp].

Definition proved_inst (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PBin OConcat, [YS; YS] => Some (YS, f_concat 0)
  | PUn OShow, [YI] => Some (YS, f_show 0)
  | _, _ => None
  end.

Definition proved_lib : prim_lib := mk_prim_lib proved_funcs proved_inst.

Theorem proved_lib_ok : lib_ok GirWasm.alloc proved_lib.
Proof.
  intros p ats rt f H. cbn [pl_inst proved_lib] in H. unfold proved_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => destruct x; try discriminate H
  end;
  injection H as <- <-;
  first [apply concat_inst | apply show_inst].
Qed.

Print Assumptions proved_lib_ok.
