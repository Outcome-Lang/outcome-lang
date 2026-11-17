(** * A missing obligation at the insertion boundary

    Value equality plus a write frame does not preserve payload provenance:
    a returned string may have the right bytes while pointing into a table
    header. The checked example below satisfies the round-3 [pins_pre] and
    [pins_post], starting with ownership, but loses the header footprint.
    This is a countermodel of the contract, NOT a claim about [ins_fn]. *)
From Stdlib Require Import ZArith NArith List Bool Lia String Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmFootUnion GirWasmCarried GirWasmCarriedLayout GirWasmCarriedHdr
  GirWasmCarriedIns GirWasmCarriedOwn GirWasmCarriedInsCopy.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition alias_old : N -> byte :=
  write_bytes
    (write_bytes
      (write_bytes
        (write_bytes
          (write_bytes
            (write_bytes
              (write_bytes (fun _ => x00) 8 (le_bytes 4 40))
              12 (le_bytes 4 1))
            16 (le_bytes 4 1))
          20 (le_bytes 4 1))
        40 (le_bytes 4 64))
      44 (le_bytes 4 1))
    64 [x28].

Definition alias_new : N -> byte :=
  write_bytes (write_bytes alias_old 40 (le_bytes 4 8)) 20 (le_bytes 4 0).
Definition alias_rows : list gv := [GT [GS "("]].
Definition alias_state (m : N -> byte) : state := mk_state [] [V32 80; V32 80] (mk_mem m 1).

Lemma alias_old_table : ctab alias_old 80 0 [TStr] alias_rows.
Proof. vm_compute. intuition discriminate. Qed.

Lemma alias_new_table : ctab alias_new 80 0 [TStr] alias_rows.
Proof. vm_compute. intuition discriminate. Qed.

Lemma alias_old_foot : ctabF tab_base (heap_base 1) alias_old 80 0 [TStr] alias_rows.
Proof.
  change ((0 <= 8 < 2 ^ 32)%Z /\ 8 = 8 /\ 8 + 12 <= 80 /\ (1 <= 1)%Z /\
    40 + 8 * 1 <= 80 /\ ((1 = 1 /\ 1 < 2 ^ 32)%Z /\ 40 + 8 * 1 <= 80 /\
      (((40 + 8 <= 80 /\ (64 + 1 <= 80 /\ [x28] = [x28]) /\ (1 = 1)%Z) /\
        outs 8 32 40 8 /\ outs 8 32 64 1) /\ True) /\ True)).
  repeat split; try lia; unfold outs; intros; lia.
Qed.

Lemma alias_old_owned : cown [[TStr]] [alias_rows] alias_old 80.
Proof.
  split.
  - intros [|j] tys l Et El; [| destruct j; discriminate].
    injection Et as <-. injection El as <-. exact alias_old_foot.
  - split.
    + intros [|j] tys Et; [| destruct j; discriminate]. injection Et as <-.
      change (outs 8 32 40 8). unfold outs. intros; lia.
    + split; intros [|i] [|j] ti tj; try (destruct i; discriminate); try (destruct j; discriminate).
      * intros _ _ Ne. contradiction.
      * intros l _ _ _ Ne. contradiction.
Qed.

Lemma alias_pre : pins_pre alias_old 80 0 [TStr] (YL (tab_ty [TStr])) [V32 0] alias_rows [].
Proof.
  unfold pins_pre. split; [reflexivity |]. split; [vm_compute; intuition discriminate |]. split; [left; reflexivity |].
  split; [exact alias_old_table |]. split; [vm_compute; intuition discriminate |]. split; [left; vm_compute; intuition discriminate |].
  split; [vm_compute; intuition discriminate |]. split.
  - intros i o x Hi Ho. assert (Ei : i = 0%nat) by (cbn [alias_rows List.length] in Hi; lia). subst i.
    change (In o [0]) in Ho. destruct Ho as [<-|[]].
    change (64 <= x < 64 + 1 -> ~ (8 <= x < 8 + 16 \/ 40 <= x < 40 + 8 * 1)). lia.
  - split; [repeat constructor |]. split; [constructor |]. split; [reflexivity |].
    repeat split; vm_compute; intuition discriminate.
Qed.

Lemma alias_post : pins_post (alias_state alias_old) 80 0 [TStr] alias_rows [] (alias_state alias_new).
Proof.
  unfold pins_post. cbn [alias_state s_mem s_globals s_locals mem_bytes tl].
  exists 80. split.
  - exists [V32 80]. vm_compute. intuition discriminate.
  - split; [lia |]. split; [reflexivity |]. split; [reflexivity |]. split.
    + intros x Hx Hw. change (~ (8 <= x < 24 \/ 40 <= x < 48)) in Hw.
      unfold alias_new. rewrite !write4_out by lia. reflexivity.
    + split; [exact alias_new_table |]. split; [repeat constructor |].
      change (40 = 40 /\ 1 = 1 /\ 0 <= 1 /\ (forall x, 40 <= x < 40 + 8 * 0 -> alias_new x = alias_old x)).
      repeat split; intros; lia.
Qed.

Lemma alias_new_not_foot : ~ cfoot [[TStr]] [alias_rows] alias_new 80.
Proof.
  intros H. specialize (H 0%nat [TStr] alias_rows eq_refl eq_refl).
  change ((0 <= 8 < 2 ^ 32)%Z /\
    (8 = 8 /\ 8 + 12 <= 80 /\ (1 <= 1)%Z /\ 40 + 8 * 1 <= 80 /\
    ((1 = 1 /\ 1 < 2 ^ 32)%Z /\ 40 + 8 * 1 <= 80 /\
      (((40 + 8 <= 80 /\ (8 + 1 <= 80 /\ [x28] = [x28]) /\ (1 = 1)%Z) /\
        outs 8 32 40 8 /\ outs 8 32 8 1) /\ True) /\ True))) in H.
  assert (Bad : outs 8 32 8 1) by tauto.
  specialize (Bad 8 ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem pins_post_need_footprint :
  cown [[TStr]] [alias_rows] alias_old 80 /\
  pins_pre alias_old 80 0 [TStr] (YL (tab_ty [TStr])) [V32 0] alias_rows [] /\
  pins_post (alias_state alias_old) 80 0 [TStr] alias_rows [] (alias_state alias_new) /\
  ~ cfoot [[TStr]] [alias_rows] alias_new 80.
Proof. exact (conj alias_old_owned (conj alias_pre (conj alias_post alias_new_not_foot))). Qed.

(** The actual scan cannot repair this countermodel: keep_str skips the
    header pointer because it is below global 1. This is a normal Wasm
    execution with well-typed, distinct scratch locals, not just an
    observation about the pure transition function. *)
Lemma alias_keep_tab_no_repair : forall M,
  seq (step M (exec 8 M)) (keep_tab 1 2 3 4 5 6 0 [TStr])
    (mk_state [V32 96; V32 0; V32 0; V32 0; V32 0; V32 80; V32 0]
      [V32 80; V32 80] (mk_mem alias_new 1)) [] =
  ONormal (mk_state [V32 96; V32 48; V32 48; V32 8; V32 0; V32 80; V32 0]
    [V32 80; V32 80] (mk_mem alias_new 1)) [].
Proof. intros. reflexivity. Qed.

(** Required additional footprint postcondition for the primitive piece.
    All protected intervals are below old hp. The old reserved buffer must
    avoid the interval; old-row and inserted-row reads avoid it too. The
    new table must then retain that footprint at the post-call arena top.
    This is a Prop, not a proof/axiom or an assertion about [ins_fn]. *)
Definition pins_foot_post (m : N -> byte) (hp : N) (j : nat) (tys : list ty)
    (tl : gty) (ws : list val) (old ins : list gv) (m' : N -> byte) (hp' : N) : Prop :=
  forall a b, b <= hp -> outs a b (cbuf m j) (cend m j tys - cbuf m j) ->
    ctabF a b m hp j tys old -> fsY a b m hp tl ws (GL ins) ->
    ctabF a b m' hp' j tys (gmerge row_cmp old ins).

(** Companion of [pinsrows_frame], analogous to [lib_okF]. It additionally
    keeps a table's own string payloads out of its new writable capacity
    (the next insertion needs that fact in its [pins_pre]), and says where
    each merged row comes from ([ins_result_copies]: a byte copy of an old
    row or of an inserted row). Region footprints cannot say that no
    string of the merged table straddles global 1 (the keep's [lwf1] when
    there is no gap); the rows' origins carry it from the old and the
    inserted rows. *)
Definition pinsrows_frameF (L : prim_lib) : Prop :=
  forall tys tl f M k F s st hp j ws old ins s' st',
    pl_inst L (PInsRows tys) [YRef (tab_ty tys); tl] = Some (YRef (tab_ty tys), f) ->
    lib_prefix alloc L M -> nth_error (wm_funcs M) k = Some f ->
    arena (s_globals s) (s_mem s) hp -> pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old ins ->
    step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st' ->
    forall hp', arena (s_globals s') (s_mem s') hp' ->
      pins_foot_post (mem_bytes (s_mem s)) hp j tys tl ws old ins (mem_bytes (s_mem s')) hp' /\
      ins_payloads_out (mem_bytes (s_mem s')) j tys (List.length (gmerge row_cmp old ins)) /\
      ins_result_copies (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) hp j tys tl ws old ins.

Timeout 300 Print Assumptions alias_old_table.
Timeout 300 Print Assumptions alias_new_table.
Timeout 300 Print Assumptions alias_old_foot.
Timeout 300 Print Assumptions alias_old_owned.
Timeout 300 Print Assumptions alias_pre.
Timeout 300 Print Assumptions alias_post.
Timeout 300 Print Assumptions alias_new_not_foot.
Timeout 300 Print Assumptions pins_post_need_footprint.
Timeout 300 Print Assumptions alias_keep_tab_no_repair.
