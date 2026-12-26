(** * WasmLookupInst: the lookup as a library function ([Gir.PLookup])

    [f_lookup] on a table of rows [t0 :: rest] and a key of type [t0]
    (integer, boolean or string): the result is part of the table itself,
    so it holds what the table's rows hold, and touches no memory they do
    not. [lookup_st] is [WasmLib.st_inst]'s entry; [lookup_st_ok],
    [lookup_st_okF] and [lookup_st_okR] are its obligations. *)
From Stdlib Require Import ZArith NArith List Bool String Lia.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm GirWasmFoot GirWasmFootCons GirWasmLibFoot
  GirWasmRFoot GirWasmRFootCons GirWasmRLibFoot WasmBridge WasmRows WasmMerge WasmSearch.
From OC Require Import Lookup WasmLookup WasmLookupRun WasmLookupNum WasmLookupStr WasmLookupCall.
From OC Require GirWasmProof.
Import ListNotations.
Local Open Scope Z_scope.

Definition lookup_st (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PLookup _, [YA (YT (t0 :: rest)); t1] =>
      if gty_eqb t0 t1 && flat_key t0 && (0 <? msize (YT (t0 :: rest)))%N
      then Some (YA (YT (t0 :: rest)), f_lookup (YT (t0 :: rest)) t0) else None
  | _, _ => None
  end.

(** A table's words and its rows ([WasmLib.rflat_YA], which comes later). *)
Lemma rflat_arr : forall m lim te ws v, rflat m lim (YA te) ws v ->
  exists p c l, ws = [V32 p; V32 c] /\ (v = GA l \/ exists loc, v = GRef loc l) /\ 0 <= p < 2 ^ 32 /\
    arr (rmem m lim te) (msize te) lim (Z.to_N p) c l.
Proof.
  intros m lim te ws v H. destruct ws as [|[p|z] [|[c|z'] [|]]]; destruct v; cbn [rflat] in H; try contradiction;
  destruct H as [P [_ A]]; exists p, c, l; eauto 6.
Qed.

Lemma call_spec_view : forall s st hp rt v res,
  arena (s_globals s) (s_mem s) hp -> rflat (mem_bytes (s_mem s)) hp rt res v ->
  call_spec (ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev res ++ st)) s st hp rt (Some v).
Proof.
  intros s st hp rt v res Har Hr. cbn [call_spec]. exists v, hp, res. cbn [s_locals s_globals s_mem].
  repeat (split; [reflexivity |]). split; [exact Har |]. split; [lia |]. split; [intros x _; reflexivity | exact Hr].
Qed.

Section Inst.
  Variables (L : prim_lib) (n : nat) (t0 : gty) (rest : list gty).
  Hypothesis Hl : nth_error (pl_funcs L) 0 = Some f_strcmp.
  Hypothesis Ht : flat_key t0 = true.
  Hypothesis Hsz : (0 < msize (YT (t0 :: rest)))%N.
  Notation row := (YT (t0 :: rest)).

  (** What a call does, for all three obligations: its arguments are a
      table [p, c] of rows [l] and a key; its results are part of it. *)
  Lemma lookup_run : forall M k s st hp ws vs,
    lib_prefix GirWasm.alloc L M -> nth_error (wm_funcs M) k = Some (f_lookup row t0) ->
    arena (s_globals s) (s_mem s) hp -> rflats (mem_bytes (s_mem s)) hp [YA row; t0] ws vs ->
    exists p c l w2 v1 kv, ws = [V32 p; V32 c] ++ w2 /\ vs = [v1; kv] /\ (v1 = GA l \/ exists loc, v1 = GRef loc l) /\
      0 <= p /\ p + Z.of_nat (List.length l) * Z.of_N (msize row) < 2 ^ 32 /\
      prim_sem (PLookup n) vs = Some (GA (lookup_rows kv l)) /\
      exists N, forall F, (N <= F)%nat -> step M (exec F M) (ICall k) s (rev ws ++ st) =
        ONormal (mk_state (s_locals s) (s_globals s) (s_mem s))
          (rev [V32 (p + Z.of_nat (lookup_first kv l) * Z.of_N (msize row)); V32 (Z.of_nat (lookup_count kv l))] ++ st).
  Proof.
    intros M k s st hp ws vs Hpre Hk Har Hargs.
    pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
    destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [kv [-> [-> [A1 A2]]]]]]].
    destruct (rflat_arr _ _ _ _ _ A1) as [p [c [l [-> [Ev [P Ha]]]]]].
    destruct Har as [g' [Eg [Hle [H8 [H32 Hpg]]]]]. destruct Ha as [[Ec Hc] [Hin Hel]]. unfold inb in Hin.
    exists p, c, l, w2, v1, kv. split; [reflexivity |]. split; [reflexivity |]. split; [exact Ev |]. split; [lia |]. split; [nia |].
    assert (Rl : in_range (Z.of_nat (List.length l)) = true).
    { unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia. }
    split; [rewrite prim_lookup; destruct Ev as [-> | [loc ->]]; cbn [tab_rows]; rewrite Rl; reflexivity |].
    exists (List.length l + (N.to_nat hp + 3) + 13)%nat. intros F HF. subst c.
    pose proof (lookup_call M t0 rest kv l w2 s hp p Hstr Ht Hsz Hle H32 P ltac:(lia) Hel A2 k st F Hk HF) as E.
    cbn [List.app] in *. rewrite E. destruct s; reflexivity.
  Qed.

  Theorem lookup_inst : inst_ok GirWasm.alloc L (PLookup n) [YA row; t0] (YA row) (f_lookup row t0).
  Proof.
    split; [cbn [flat_map flat fn_params f_lookup]; rewrite app_nil_r; reflexivity | split; [reflexivity |]].
    intros M k s st hp ws vs Hpre Hk Har Hargs.
    destruct (lookup_run M k s st hp ws vs Hpre Hk Har Hargs) as [p [c [l [w2 [v1 [kv [-> [-> [Ev [Hp [Hfit [-> [N E]]]]]]]]]]]]].
    split; [| intros v _; exists N; rewrite E by lia; discriminate].
    apply call_spec_fuel with (N := N). intros F HF. rewrite E by exact HF.
    apply (call_spec_view s st hp (YA row) (GA (lookup_rows kv l)) _ Har).
    destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w3 [v1' [kv' [Ew [Evs [A1 _]]]]]]]. injection Evs as <- <-.
    destruct (rflat_arr _ _ _ _ _ A1) as [p' [c' [l' [-> [Ev' [P Ha]]]]]]. injection Ew as <- <- _.
    assert (l' = l) by (destruct Ev as [-> | [? ->]], Ev' as [Z | [? Z]]; congruence). subst l'.
    pose proof (lookup_count_le kv l) as Lc.
    split; [nia |]. split; [nia |]. exact (arr_part _ _ _ _ _ _ _ _ Hp Hsz Lc Ha).
  Qed.

  Theorem lookup_instF : inst_okF GirWasm.alloc L (PLookup n) [YA row; t0] (YA row) (f_lookup row t0).
  Proof.
    intros M k s st hp ws vs a b Hpre Hk Har Hb Hf.
    destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w3 [v1' [kv' [Ew [Evs [A1 _]]]]]]].
    destruct (lookup_run M k s st hp ws vs Hpre Hk Har (fsYs_rflats _ _ _ _ _ _ _ Hf))
      as [p [c [l [w2 [v1 [kv [-> [-> [Ev [Hp [Hfit [-> [N E]]]]]]]]]]]]].
    injection Evs as <- <-. apply call_specF_fuel with (N := N). intros F HF. rewrite E by exact HF.
    apply (call_specF_same s st hp); [exact Har |].
    pose proof (lookup_count_le kv l) as Lc.
    destruct w1 as [|[p'|z] [|[c'|z'] [|]]]; try (destruct v1; contradiction). injection Ew as <- <- _.
    assert (Ha : arr (rY a b (mem_bytes (s_mem s)) hp row) (msize row) hp (Z.to_N p) c l)
      by (destruct Ev as [-> | [? ->]]; exact (proj2 (proj2 A1))).
    split; [nia |]. split; [nia |]. exact (arr_part _ _ _ _ _ _ _ _ Hp Hsz Lc Ha).
  Qed.

  Theorem lookup_instR : inst_okR GirWasm.alloc L (PLookup n) [YA row; t0] (YA row) (f_lookup row t0).
  Proof.
    intros M k s st hp ws vs a b Hpre Hk Har Hb Hf.
    destruct (fsRs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w3 [v1' [kv' [Ew [Evs [A1 _]]]]]]].
    destruct (lookup_run M k s st hp ws vs Hpre Hk Har (fsRs_rflats _ _ _ _ _ _ _ Hf))
      as [p [c [l [w2 [v1 [kv [-> [-> [Ev [Hp [Hfit [-> [N E]]]]]]]]]]]]].
    injection Evs as <- <-. apply call_specR_fuel with (N := N). intros F HF. rewrite E by exact HF.
    apply (call_specR_same s st hp); [exact Har |].
    pose proof (lookup_count_le kv l) as Lc.
    destruct w1 as [|[p'|z] [|[c'|z'] [|]]]; try (destruct v1; contradiction). injection Ew as <- <- _.
    assert (Ha : arr (relt a b (mem_bytes (s_mem s)) hp row (rR a b (mem_bytes (s_mem s)) hp row)) (msize row) hp (Z.to_N p) c l)
      by (destruct Ev as [-> | [? ->]]; exact (proj2 (proj2 A1))).
    split; [nia |]. split; [nia |]. exact (arr_part _ _ _ _ _ _ _ _ Hp Hsz Lc Ha).
  Qed.
End Inst.

Lemma lookup_st_inv : forall p ats rt f, lookup_st p ats = Some (rt, f) ->
  exists n t0 rest, p = PLookup n /\ ats = [YA (YT (t0 :: rest)); t0] /\ rt = YA (YT (t0 :: rest)) /\
    f = f_lookup (YT (t0 :: rest)) t0 /\ flat_key t0 = true /\ (0 < msize (YT (t0 :: rest)))%N.
Proof.
  intros p ats rt f H. unfold lookup_st in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end.
  injection H as <- <-. repeat match goal with E : _ && _ = true |- _ => apply andb_true_iff in E as [? ?] end.
  match goal with E : gty_eqb _ _ = true |- _ => apply GirWasmProof.gty_eqb_eq in E; subst end.
  match goal with E : (_ <? _)%N = true |- _ => apply N.ltb_lt in E end.
  do 3 eexists. repeat split; try reflexivity; assumption.
Qed.

Theorem lookup_st_ok : forall L p ats rt f, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  lookup_st p ats = Some (rt, f) -> inst_ok GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f Hl H. apply lookup_st_inv in H as [n [t0 [rest [-> [-> [-> [-> [Ht Hsz]]]]]]]].
  apply lookup_inst; assumption.
Qed.

Theorem lookup_st_okF : forall L p ats rt f, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  lookup_st p ats = Some (rt, f) -> inst_okF GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f Hl H. apply lookup_st_inv in H as [n [t0 [rest [-> [-> [-> [-> [Ht Hsz]]]]]]]].
  apply lookup_instF; assumption.
Qed.

Theorem lookup_st_okR : forall L p ats rt f, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  lookup_st p ats = Some (rt, f) -> inst_okR GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f Hl H. apply lookup_st_inv in H as [n [t0 [rest [-> [-> [-> [-> [Ht Hsz]]]]]]]].
  apply lookup_instR; assumption.
Qed.

Print Assumptions lookup_st_ok.
Print Assumptions lookup_st_okF.
Print Assumptions lookup_st_okR.
