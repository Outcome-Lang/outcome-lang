(** * genw's tick on carried tables that are locations (#257)

    The Wasm step's reference semantics runs the step on [tagged rows]:
    carried table [j] is [GRef j rows_j], the table in place
    ([GirWasmCarriedStep.suffix_ready]: [ir_step] on [tagged (si_rows q)]),
    while [GirIndex.genwx_tick_spec] is stated for tables of rows ([GA]).
    As [GirFrame.genh_inplace_spec] does for genh: a step whose constants
    hold no carried table ([refree_prog], checked by [genwx_checked])
    computes on [GRef] tables what it computes on their rows, up to
    [erase] ([GirFrame.run_prog_erase]); so [genwx_tick_spec] gives
    [genwx_tagged_tick_spec]. [crepwr] is [crepwx] ([GirSkipW.crepw] on
    [ix_prog]) with ref-free tables: what the Wasm host's carried rows
    always are, and what [erase] gives. *)
From Stdlib Require Import List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Plan Gir GirFacts GirGen GirProof GirCarried GirInPlace GirFrame
  GirSkip GirSkipW GirIndex.
Import ListNotations.
Set Default Timeout 60.

(** [genwx], when its step's constants hold no carried table (genw's
    never do: they are booleans, integers, strings and units). *)
Definition genwx_checked (fuel : nat) (p : prog) : option gcodec :=
  match genwx fuel p with
  | Some g => if refree_prog (gk_step g) then Some g else None
  | None => None
  end.

Lemma genwx_checked_genwx : forall fuel p g, genwx_checked fuel p = Some g ->
  genwx fuel p = Some g /\ refree_prog (gk_step g) = true.
Proof.
  intros fuel p g H. unfold genwx_checked in H. destruct (genwx fuel p) as [g'|]; [| discriminate].
  destruct (refree_prog (gk_step g')) eqn:E; [injection H as <-; auto | discriminate].
Qed.

(** What the carried tables stand for, ref-free. *)
Definition crepwr (fuel : nat) (p : prog) (t : ctabs) (s : db) : Prop :=
  crepw fuel (ix_prog p) t s /\ forallb refree t = true.

Lemma refree_erase : forall g, refree (erase g) = true.
Proof.
  intros g. induction g as [| b | n | s | l IH | a IH | a IH | l IH | l IH | w | rn rl IHr] using gv_ind';
    try reflexivity.
  - rewrite erase_GT. cbn [refree]. rewrite refree_es.
    induction IH as [| x l Hx F IHF]; [reflexivity |]. cbn [map forallb]. rewrite Hx, IHF. reflexivity.
  - cbn [erase refree]. exact IH.
  - cbn [erase refree]. exact IH.
  - rewrite erase_GL. cbn [refree]. rewrite refree_es.
    induction IH as [| x l Hx F IHF]; [reflexivity |]. cbn [map forallb]. rewrite Hx, IHF. reflexivity.
  - rewrite erase_GA. cbn [refree]. rewrite refree_es.
    induction IH as [| x l Hx F IHF]; [reflexivity |]. cbn [map forallb]. rewrite Hx, IHF. reflexivity.
  - rewrite erase_GRef. cbn [refree]. rewrite refree_es.
    induction IHr as [| x l Hx F IHF]; [reflexivity |]. cbn [map forallb]. rewrite Hx, IHF. reflexivity.
Qed.

Lemma forallb_refree_erase : forall l, forallb refree (map erase l) = true.
Proof. induction l as [|x l IH]; [reflexivity |]. cbn [map forallb]. rewrite refree_erase, IH. reflexivity. Qed.

(** The carried rows of ref-free tables are ref-free. *)
Lemma erase_tagged : forall rows, forallb refree (map GA rows) = true -> map erase (tagged rows) = map GA rows.
Proof.
  intros rows H. unfold tagged. rewrite map_map. apply nth_error_ext. intros j. rewrite !nth_error_map.
  destruct (nth_error rows j) as [l|] eqn:Hj.
  - rewrite (nth_error_combine' (seq 0 (length rows)) rows j j l); [| | exact Hj].
    + cbn [option_map fst snd]. rewrite erase_GRef. f_equal. f_equal. apply map_erase_refree.
      rewrite forallb_forall in H. specialize (H (GA l)).
      assert (Hin : In (GA l) (map GA rows)) by (apply in_map; exact (nth_error_In _ _ Hj)).
      specialize (H Hin). cbn [refree] in H. rewrite refree_es in H. exact H.
    + apply nth_error_seq'. eapply nth_error_Some_length'; eauto.
  - destruct (nth_error (combine (seq 0 (length rows)) rows) j) eqn:E; [| reflexivity].
    exfalso. apply nth_error_None in Hj. apply nth_error_Some_length' in E.
    rewrite length_combine in E. lia.
Qed.

(** Erasing carried references preserves the result of any ref-free step. *)
Lemma genc_tick_erase_tagged : forall g rows inputs tabs' a dl outs,
  refree_prog (gk_step g) = true -> forallb refree (map GA rows) = true ->
  genc_tick g (tagged rows) inputs = Some (tabs', a, dl, outs) ->
  genc_tick g (map GA rows) inputs = Some (map erase tabs', a, dl, outs).
Proof.
  intros g rows inputs tabs' a dl outs Hr Hrf Ht.
  pose proof (erase_tagged rows Hrf) as Etag.
  unfold genc_tick in Ht. unfold ir_step, ir_step_ref in Ht.
  set (ins := split_rels (gk_rels g) (norm inputs)) in *.
  destruct (run_prog (gk_step g) (map raw_rows ins ++ tagged rows)) as [[| | | | res | | | | | | ]|] eqn:Hrun;
    try discriminate.
  cbv zeta in Ht. rewrite length_tagged in Ht.
  destruct (all_some (map unrows (firstn (length res - length rows) res))) as [rws|] eqn:Hrw; [| discriminate].
  cbv beta iota zeta in Ht. injection Ht as Htabs Ha Hdl Houts.
  pose proof (run_prog_erase _ _ _ Hr Hrun) as Hr'. rewrite map_app, Etag, erase_GT in Hr'.
  rewrite map_map in Hr'.
  replace (map (fun x => erase (raw_rows x)) ins) with (map raw_rows ins) in Hr'
    by (apply map_ext; intros; symmetry; apply raw_rows_refree).
  unfold genc_tick, ir_step, ir_step_ref. fold ins. rewrite Hr'. cbv zeta.
  rewrite !length_map, firstn_map, map_map.
  replace (map (fun x => unrows (erase x)) (firstn (length res - length rows) res))
    with (map unrows (firstn (length res - length rows) res)) by (apply map_ext; intros; symmetry; apply unrows_erase).
  rewrite Hrw. cbv beta iota zeta. rewrite <- Htabs, skipn_map, <- Ha, <- Hdl, <- Houts. reflexivity.
Qed.

(** A tick of [genwx_checked]'s code on carried tables in place: the
    program's tick, and the next tables (erased) stand for the next state. *)
Theorem genwx_tagged_tick_spec : forall fuel p g rows s inputs tabs' a dl outs,
  genwx_checked fuel p = Some g -> crepwr fuel p (map GA rows) s ->
  genc_tick g (tagged rows) (ix_strip inputs) = Some (tabs', a, dl, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepwr fuel p (map erase tabs') s' /\
    a = fresh s' s /\ dl = fresh s s'.
Proof.
  intros fuel p g rows s inputs tabs' a dl outs Hg [Hc Hrf] Ht.
  destruct (genwx_checked_genwx _ _ _ Hg) as [Hw Hr].
  pose proof (genc_tick_erase_tagged g rows (ix_strip inputs) tabs' a dl outs Hr Hrf Ht) as Hplain.
  destruct (genwx_tick_spec fuel p g (map GA rows) s inputs (map erase tabs') a dl outs Hw Hc Hplain)
    as [s' [Htick [Hc' [Ea Ed]]]].
  exists s'. split; [exact Htick |]. split; [split; [exact Hc' | apply forallb_refree_erase] |]. auto.
Qed.

Timeout 300 Print Assumptions genwx_tagged_tick_spec.
