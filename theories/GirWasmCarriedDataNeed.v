(** * Static data versus spare table capacity: why carried_ready has caps_apart

    [step_retained_bound] asks for every static data segment intact below
    the kept top after the step. The carried invariant WITHOUT [caps_apart]
    ([carried_ready_old] below: cinv_owned and self-payload separation) does
    not keep a table's reserved capacity apart from the static data, and the
    insertion contract ([pins_post], [pins_foot_post], [ins_payloads_out])
    lets an in-place insertion write anywhere in that capacity. The checked
    state below meets carried_ready_old and [pins_pre], and has a successor
    meeting every insertion postcondition, yet no top keeps its static data.
    So the data conjunct of [step_retained_bound] could not follow from
    [step_pre] and the four library/insertion contracts. The current
    [carried_ready] adds [caps_apart] (capacity/static-data disjointness),
    which this state violates ([dneed_not_ready]). This is a countermodel
    of the contract boundary, NOT a claim about [ins_fn]. *)
From Stdlib Require Import ZArith NArith List Bool Lia String Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmSim GirWasmFoot
  GirWasmFootUnion GirWasmCarried GirWasmCarriedLayout GirWasmCarriedHdr
  GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmCarriedOwn GirWasmCarriedStep.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** Table 0: header at 8 (ptr 32, count 1, capacity 2, low-water 1); its
    row at 32 is the string "(" at 64. The static data segment starts at
    heap_base 1 = 32 and its ninth byte is the first byte of the spare
    capacity [40, 48). *)
Definition dneed_old : N -> byte :=
  write_bytes
    (write_bytes
      (write_bytes
        (write_bytes
          (write_bytes
            (write_bytes
              (write_bytes (fun _ => x00) 8 (le_bytes 4 32))
              12 (le_bytes 4 1))
            16 (le_bytes 4 2))
          20 (le_bytes 4 1))
        32 (le_bytes 4 64))
      36 (le_bytes 4 1))
    64 [x28].

(** The insertion of no rows that scribbles in the spare capacity. *)
Definition dneed_new : N -> byte := write_bytes dneed_old 40 (le_bytes 4 7).
Definition dneed_rows : list gv := [GT [GS "("]].
Definition dneed_data : data := mk_data 32 [x40; x00; x00; x00; x01; x00; x00; x00; x00].
Definition dneed_module : wmodule := mk_wmodule [] [] 1 None [dneed_data] [].
Definition dneed_state (m : N -> byte) : state := mk_state [] [V32 80; V32 80] (mk_mem m 1).

Lemma dneed_old_table : ctab dneed_old 80 0 [TStr] dneed_rows.
Proof. vm_compute. intuition discriminate. Qed.

Lemma dneed_new_table : ctab dneed_new 80 0 [TStr] dneed_rows.
Proof. vm_compute. intuition discriminate. Qed.

Lemma dneed_old_foot : forall a b, outs a b 32 8 -> outs a b 64 1 ->
  ctabF a b dneed_old 80 0 [TStr] dneed_rows.
Proof.
  intros a b Hr Hs.
  change ((0 <= 8 < 2 ^ 32)%Z /\ 8 = 8 /\ 8 + 12 <= 80 /\ (1 <= 2)%Z /\ 32 + 8 * 2 <= 80 /\
    ((1 = 1 /\ 1 < 2 ^ 32)%Z /\ 32 + 8 * 1 <= 80 /\
      (((32 + 8 <= 80 /\ (64 + 1 <= 80 /\ [x28] = [x28]) /\ (1 = 1)%Z) /\
        outs a b 32 8 /\ outs a b 64 1) /\ True) /\ True)).
  repeat split; try lia; assumption.
Qed.

Lemma dneed_old_owned : cown [[TStr]] [dneed_rows] dneed_old 80.
Proof.
  split.
  - intros [|j] tys l Et El; [| destruct j; discriminate].
    injection Et as <-. injection El as <-.
    apply dneed_old_foot; unfold outs, tab_base, heap_base, tab_hdr; cbn; intros; lia.
  - split.
    + intros [|j] tys Et; [| destruct j; discriminate]. injection Et as <-.
      change (outs 8 32 32 16). unfold outs. intros; lia.
    + split; intros [|i] [|j] ti tj; try (destruct i; discriminate); try (destruct j; discriminate).
      * intros _ _ Ne. contradiction.
      * intros l _ _ _ Ne. contradiction.
Qed.

Lemma dneed_payloads : forall m, m = dneed_old \/ m = dneed_new -> ins_payloads_out m 0 [TStr] 1.
Proof.
  intros m Em i o x Hi Ho. assert (Ei : i = 0%nat) by lia. subst i.
  change (In o [0]) in Ho. destruct Ho as [<-|[]].
  destruct Em as [-> | ->].
  - change (64 <= x < 64 + 1 -> ~ (8 <= x < 8 + 16 \/ 32 <= x < 32 + 8 * 2)). lia.
  - change (64 <= x < 64 + 1 -> ~ (8 <= x < 8 + 16 \/ 32 <= x < 32 + 8 * 2)). lia.
Qed.

(** The carried invariant before [caps_apart] was added to [carried_ready]. *)
Definition carried_ready_old M sts rows g m :=
  cinv_owned M sts rows g m /\
  forall j tys rs, nth_error sts j = Some tys -> nth_error rows j = Some rs ->
    ins_payloads_out (mem_bytes m) j tys (List.length rs).

Lemma dneed_ready : carried_ready_old dneed_module [[TStr]] [dneed_rows] [V32 80; V32 80] (mk_mem dneed_old 1).
Proof.
  split; [split |].
  - exists 80, 80, []. split; [reflexivity |]. split.
    + exists [V32 80]. vm_compute. intuition discriminate.
    + split; [vm_compute; intuition discriminate |]. split.
      * constructor; [| constructor]. split; [vm_compute; intuition discriminate | vm_compute; reflexivity].
      * split; [reflexivity |]. intros [|j] tys l Et El; [| destruct j; discriminate].
        injection Et as <-. injection El as <-. exact dneed_old_table.
  - exists 80. split; [reflexivity | exact dneed_old_owned].
  - intros [|j] tys rs Et Er; [| destruct j; discriminate]. injection Et as <-. injection Er as <-.
    apply dneed_payloads; left; reflexivity.
Qed.

Lemma dneed_pre : pins_pre dneed_old 80 0 [TStr] (YL (tab_ty [TStr])) [V32 0] dneed_rows [].
Proof.
  unfold pins_pre. split; [reflexivity |]. split; [vm_compute; intuition discriminate |].
  split; [left; reflexivity |]. split; [exact dneed_old_table |].
  split; [vm_compute; intuition discriminate |]. split; [left; vm_compute; intuition discriminate |].
  split; [vm_compute; intuition discriminate |]. split.
  - apply dneed_payloads; left; reflexivity.
  - split; [repeat constructor |]. split; [constructor |]. split; [reflexivity |].
    repeat split; vm_compute; intuition discriminate.
Qed.

Lemma dneed_post : pins_post (dneed_state dneed_old) 80 0 [TStr] dneed_rows [] (dneed_state dneed_new).
Proof.
  unfold pins_post. cbn [dneed_state s_mem s_globals s_locals mem_bytes tl].
  exists 80. split.
  - exists [V32 80]. vm_compute. intuition discriminate.
  - split; [lia |]. split; [reflexivity |]. split; [reflexivity |]. split.
    + intros x Hx Hw. change (~ (8 <= x < 24 \/ 32 <= x < 48)) in Hw.
      unfold dneed_new. rewrite write4_out by lia. reflexivity.
    + split; [exact dneed_new_table |]. split; [repeat constructor |].
      change (32 = 32 /\ 2 = 2 /\ 1 <= 1 /\
        (forall x, 32 <= x < 32 + 8 * 1 -> dneed_new x = dneed_old x)).
      split; [reflexivity |]. split; [reflexivity |]. split; [lia |].
      intros x Hx. unfold dneed_new. apply write4_out. lia.
Qed.

(** The footprint companion's postconditions also hold for this step. *)
Lemma dneed_post_foot :
  pins_foot_post dneed_old 80 0 [TStr] (YL (tab_ty [TStr])) [V32 0] dneed_rows [] dneed_new 80 /\
  ins_payloads_out dneed_new 0 [TStr] (List.length (gmerge row_cmp dneed_rows [])).
Proof.
  split.
  - intros a b Hb Ho Hc Hins. change (gmerge row_cmp dneed_rows []) with dneed_rows.
    apply (ctabF_union_write a b 40 44 dneed_old dneed_new 80 0 [TStr] dneed_rows);
      [reflexivity | | | exact Hc |].
    + intros x Hx Ha Hcd. unfold dneed_new. apply write4_out. lia.
    + intros x Hx. unfold dneed_new. apply write4_out. unfold tab_hdr, tab_base in Hx. cbn [N.of_nat] in Hx. lia.
    + apply dneed_old_foot; unfold outs; intros; lia.
  - change (ins_payloads_out dneed_new 0 [TStr] 1). apply dneed_payloads; right; reflexivity.
Qed.

Lemma dneed_new_data : forall lim,
  ~ data_ok (d_offset dneed_data) (d_bytes dneed_data) dneed_new lim.
Proof. intros lim [_ R]. vm_compute in R. congruence. Qed.

Theorem carried_ready_need_data_apart :
  carried_ready_old dneed_module [[TStr]] [dneed_rows] [V32 80; V32 80] (mk_mem dneed_old 1) /\
  pins_pre dneed_old 80 0 [TStr] (YL (tab_ty [TStr])) [V32 0] dneed_rows [] /\
  pins_post (dneed_state dneed_old) 80 0 [TStr] dneed_rows [] (dneed_state dneed_new) /\
  pins_foot_post dneed_old 80 0 [TStr] (YL (tab_ty [TStr])) [V32 0] dneed_rows [] dneed_new 80 /\
  ins_payloads_out dneed_new 0 [TStr] (List.length (gmerge row_cmp dneed_rows [])) /\
  forall lim, ~ Forall (fun dt => data_ok (d_offset dt) (d_bytes dt) dneed_new lim) (wm_data dneed_module).
Proof.
  split; [exact dneed_ready |]. split; [exact dneed_pre |]. split; [exact dneed_post |].
  split; [exact (proj1 dneed_post_foot) |]. split; [exact (proj2 dneed_post_foot) |].
  intros lim H. inversion H as [| dt ds Hd _ E]. exact (dneed_new_data lim Hd).
Qed.

(** The strengthened invariant excludes the countermodel: its spare
    capacity [32, 48) overlaps the static data [32, 41). *)
Lemma dneed_not_apart : ~ caps_apart dneed_module [[TStr]] dneed_old.
Proof.
  intros H. pose proof (H 0%nat [TStr] dneed_data eq_refl (or_introl eq_refl) 32) as X.
  assert (Eb : cbuf dneed_old 0 = 32) by (vm_compute; reflexivity).
  assert (Ee : cend dneed_old 0 [TStr] = 48) by (vm_compute; reflexivity).
  rewrite Eb, Ee in X. change (d_offset dneed_data) with 32 in X.
  change (N.of_nat (List.length (d_bytes dneed_data))) with 9 in X.
  destruct (X ltac:(lia) ltac:(lia)); lia.
Qed.

Corollary dneed_not_ready :
  ~ carried_ready dneed_module [[TStr]] [dneed_rows] [V32 80; V32 80] (mk_mem dneed_old 1).
Proof. intros H. exact (dneed_not_apart (proj2 (proj2 H))). Qed.

Timeout 300 Print Assumptions carried_ready_need_data_apart.
Timeout 300 Print Assumptions dneed_not_apart.
Timeout 300 Print Assumptions dneed_not_ready.
