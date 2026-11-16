(** * WasmClosureGroup: one key of [clq_group]

    The table's rows of the key: their nodes' seen bytes set ([tab_ok]);
    the delta's rows of the key: their nodes queued ([del_ok]); the
    search ([WasmClosureSearch.search_ok]); then the key's rows emitted
    from the seen bytes, in order, each byte cleared ([emit_ok]). *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted Permutation.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop WasmClosureBase WasmClosureRows WasmClosureBfs.
From OC Require WasmMerge WasmBridge GirWasmProof.
From OC Require Import WasmClosureScan.
Import ListNotations.

Local Open Scope Z_scope.

Definition tab_body (b : nat) : list instr :=
  [ILocalGet (b + 11); ILocalGet 1; IRel I32 RGeU; IBrIf 1;
   ILocalGet 0; ILocalGet (b + 11); IConst I32 4; IBin I32 BShl; IBin I32 BAdd;
   ILocalTee (b + 25); ILoad I64 None 0; ILocalGet (b + 13); IRel I64 RNe; IBrIf 1;
   ILocalGet (b + 9); ILocalGet (b + 25); ILoad I64 None 8; ILocalGet (b + 3); IBin I64 BSub; IWrap; IBin I32 BAdd;
   IConst I32 1; IStore I32 (Some P8) 0;
   ILocalGet (b + 19); IConst I32 1; IBin I32 BAdd; ILocalSet (b + 19);
   ILocalGet (b + 11); IConst I32 1; IBin I32 BAdd; ILocalSet (b + 11); IBr 0].

Definition del_body (b : nat) : list instr :=
  [ILocalGet (b + 12); ILocalGet 3; IRel I32 RGeU; IBrIf 1;
   ILocalGet 2; ILocalGet (b + 12); IConst I32 4; IBin I32 BShl; IBin I32 BAdd;
   ILocalTee (b + 25); ILoad I64 None 0; ILocalGet (b + 13); IRel I64 RNe; IBrIf 1;
   ILocalGet (b + 25); ILoad I64 None 8; ILocalGet (b + 3); IBin I64 BSub; IWrap; ILocalSet (b + 24);
   ILocalGet (b + 10); ILocalGet (b + 15); IConst I32 2; IBin I32 BShl; IBin I32 BAdd; ILocalGet (b + 24);
   IStore I32 None 0;
   ILocalGet (b + 15); IConst I32 1; IBin I32 BAdd; ILocalSet (b + 15);
   ILocalGet (b + 12); IConst I32 1; IBin I32 BAdd; ILocalSet (b + 12); IBr 0].

Definition key_code (b : nat) : list instr :=
  [ILocalGet (b + 11); ILocalGet 1; IRel I32 RLtU;
   IIf None [ILocalGet 0; ILocalGet (b + 11); IConst I32 4; IBin I32 BShl; IBin I32 BAdd; ILoad I64 None 0;
             ILocalSet (b + 13)]
            [IConst I64 clq_max64; ILocalSet (b + 13)];
   ILocalGet (b + 12); ILocalGet 3; IRel I32 RLtU;
   IIf None [ILocalGet 2; ILocalGet (b + 12); IConst I32 4; IBin I32 BShl; IBin I32 BAdd; ILoad I64 None 0;
             ILocalTee (b + 5); ILocalGet (b + 13); IRel I64 RLtS; IIf None [ILocalGet (b + 5); ILocalSet (b + 13)] []] [];
   IConst I32 0; ILocalSet (b + 19); IConst I32 0; ILocalSet (b + 17); IConst I32 0; ILocalSet (b + 14);
   IConst I32 0; ILocalSet (b + 15)].

Definition emit_body (b : nat) : list instr :=
  [ILocalGet (b + 2); ILocalGet (b + 7); IRel I32 RGeU; IBrIf 1;
   ILocalGet (b + 9); ILocalGet (b + 2); IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0;
   IIf None [ILocalGet (b + 25); ILocalGet (b + 13); IStore I64 None 0;
             ILocalGet (b + 25); ILocalGet (b + 2); IExtendU; ILocalGet (b + 3); IBin I64 BAdd; IStore I64 None 8;
             ILocalGet (b + 25); IConst I32 16; IBin I32 BAdd; ILocalSet (b + 25);
             ILocalGet (b + 9); ILocalGet (b + 2); IBin I32 BAdd; IConst I32 0; IStore I32 (Some P8) 0] [];
   ILocalGet (b + 2); IConst I32 1; IBin I32 BAdd; ILocalSet (b + 2); IBr 0].

Definition emit_pre (b : nat) : list instr :=
  [ILocalGet (b + 19); IConst I32 4; IBin I32 BShl; ICall 0; ILocalSet (b + 25);
   ILocalGet (b + 21); ILocalGet (b + 19); IBin I32 BAdd; ILocalSet (b + 21);
   IConst I32 0; ILocalSet (b + 2)].

Lemma group_split : forall b, clq_group b =
  key_code b ++ [IBlock None [ILoop None (tab_body b)]; IBlock None [ILoop None (del_body b)]] ++ clq_bfs b ++
  [ILocalGet (b + 17); ILocalGet (b + 18); IRel I32 RGtU; IIf None [ILocalGet (b + 17); ILocalSet (b + 18)] []] ++
  emit_pre b ++ [IBlock None [ILoop None (emit_body b)]].
Proof. reflexivity. Qed.

Lemma keep_wr' : forall m1 mb pg R sa qa dc m a bs, (Z.to_N (qa + 4 * (R + Z.of_nat dc)) <= pg * page_size)%N ->
  keep m1 mb pg R sa qa dc m -> (Z.to_N sa <= a)%N -> (a + N.of_nat (length bs) <= Z.to_N (qa + 4 * (R + Z.of_nat dc)))%N ->
  keep m1 mb pg R sa qa dc (wr m a bs).
Proof. intros. apply (keep_wr m1 mb pg [] R sa qa dc [] H ltac:(cbn; lia)); assumption. Qed.

(** ** The table's rows of the key *)

Definition nodes (rows : list (Z * Z)) (i c : nat) : list Z := map snd (firstn c (skipn i rows)).

Lemma nodes_S : forall rows i c, (i + c < length rows)%nat -> nodes rows i (S c) = nodes rows i c ++ [snd (rnth rows (i + c))].
Proof.
  intros rows i c H. unfold nodes. rewrite (WasmMerge.firstn_S_nth _ c (0, 0)) by (rewrite length_skipn; lia).
  rewrite map_app. cbn [map]. rewrite nth_skipn. reflexivity.
Qed.

Lemma nodes_len : forall rows i c, (i + c <= length rows)%nat -> length (nodes rows i c) = c.
Proof. intros rows i c H. unfold nodes. rewrite length_map, length_firstn, length_skipn. lia. Qed.

Lemma nodes_in : forall rows i c z, In z (nodes rows i c) -> exists j, (i <= j < i + c)%nat /\ (j < length rows)%nat /\ snd (rnth rows j) = z.
Proof.
  intros rows i c z H. unfold nodes in H. apply in_map_iff in H as [r [<- Hr]].
  apply In_nth with (d := (0, 0)) in Hr as [p [Hp Ep]]. rewrite length_firstn, length_skipn in Hp.
  rewrite nth_firstn in Ep. destruct (Nat.ltb_spec p c); [| lia]. rewrite nth_skipn in Ep.
  exists (i + p)%nat. split; [lia |]. split; [lia |]. unfold rnth. rewrite Ep. reflexivity.
Qed.

Lemma in_nodes : forall rows i c j, (i <= j < i + c)%nat -> (j < length rows)%nat -> In (snd (rnth rows j)) (nodes rows i c).
Proof.
  intros rows i c j H Hj. unfold nodes. apply in_map. replace (rnth rows j) with (nth (j - i) (firstn c (skipn i rows)) (0, 0)).
  - apply nth_In. rewrite length_firstn, length_skipn. lia.
  - rewrite nth_firstn. destruct (Nat.ltb_spec (j - i) c); [| lia]. rewrite nth_skipn. unfold rnth. f_equal. lia.
Qed.


Section Tab.
  Variables (M : wmodule) (P : list val) (g : list val) (m1 mb : mem) (pg : N).
  Variables (lo R sa qa : Z) (dc : nat).
  Variables (rows : list (Z * Z)) (pr : Z).
  Hypothesis Hip : nth_error P 0 = Some (V32 pr).
  Hypothesis Hic : nth_error P 1 = Some (V32 (Z.of_nat (length rows))).
  Hypothesis Hpr : 0 <= pr.
  Hypothesis Hrows : pr + 16 * Z.of_nat (length rows) <= sa.
  Hypothesis RA : rows_at (mem_bytes m1) pr rows.
  Hypothesis RI : Forall rinr rows.
  Hypothesis Hsa : 0 <= sa.
  Hypothesis Hqa : sa + R <= qa.
  Hypothesis HR : 0 <= R <= 2 ^ 24.
  Hypothesis Hqe : qa + 4 * (R + Z.of_nat dc) < 2 ^ 32.
  Hypothesis Hsz : (Z.to_N (qa + 4 * (R + Z.of_nat dc)) <= pg * page_size)%N.
  Hypothesis Rr : forall i, (i < length rows)%nat -> lo <= snd (rnth rows i) < lo + R.
  Hypothesis Hlo : - 2 ^ 63 <= lo < 2 ^ 63.

  Lemma keep_row : forall m i a, keep m1 mb pg R sa qa dc m -> (i < length rows)%nat -> a = pr + Z.of_nat i * 16 ->
    ld (mem_bytes m) (Z.to_N a + 0) 8 = wrap I64 (fst (rnth rows i)) /\
    ld (mem_bytes m) (Z.to_N a + 8) 8 = wrap I64 (snd (rnth rows i)).
  Proof.
    intros m i a [K _] Hi ->. destruct (RA i Hi) as [A B]. split.
    - rewrite <- A. apply GirWasmProof.ld_ext. intros x Hx. apply K. lia.
    - rewrite <- B. apply GirWasmProof.ld_ext. intros x Hx. apply K. lia.
  Qed.

  Variables (k : Z) (fb : nat -> Z) (ti : nat).
  Hypothesis Fb : fb kSeen = sa /\ fb kLo = wrap I64 lo /\ fb kKey = wrap I64 k /\ fb kTi = Z.of_nat ti /\ fb kCnt = 0.
  Hypothesis Hti : (ti <= length rows)%nat.
  Hypothesis Rk : - 2 ^ 63 <= k < 2 ^ 63.

  Definition tab_ks : list nat := [kP; kCnt; kTi].

  Definition TI (c : nat) (s : state) : Prop :=
    exists f m, s = mk_state (P ++ enc f) g m /\ agree fb f tab_ks /\ (ti + c <= length rows)%nat /\
      f kTi = Z.of_nat (ti + c) /\ f kCnt = Z.of_nat c /\
      (forall i, (ti <= i < ti + c)%nat -> fst (rnth rows i) = k) /\
      seen_at lo R sa (mem_bytes m) (nodes rows ti c) /\ keep m1 mb pg R sa qa dc m.

  Definition TQ (s : state) : Prop :=
    exists f m c, s = mk_state (P ++ enc f) g m /\ agree fb f tab_ks /\ (ti + c <= length rows)%nat /\
      f kTi = Z.of_nat (ti + c) /\ f kCnt = Z.of_nat c /\
      (forall i, (ti <= i < ti + c)%nat -> fst (rnth rows i) = k) /\
      ((ti + c)%nat = length rows \/ fst (rnth rows (ti + c)) <> k) /\
      seen_at lo R sa (mem_bytes m) (nodes rows ti c) /\ keep m1 mb pg R sa qa dc m.

  Lemma tab_body_ok : forall F c s, TI c s ->
    wpx False M (exec F M) (tab_body (length P)) s [] (lnormal TQ) (lbc TI TQ (length rows - ti) c).
  Proof.
    intros F c s [f [m [-> [Ag [Hc [Fti [Fc [Hk [Se Kp]]]]]]]]].
    destruct Fb as [Fsa [Flo [Fk [Fti0 Fc0]]]].
    pose proof (keep_size m1 mb pg R sa qa dc Hsz m Kp) as Hm.
    unfold tab_body. cbn [app].
    do 4 stp.
    - bools. set (i := (ti + c)%nat) in *. assert (Ei : i = (ti + c)%nat) by reflexivity. clearbody i.
      pose proof (rinr_b rows i RI ltac:(lia)) as [B1 B2].
      destruct (keep_row m i (pr + Z.of_nat i * 16) Kp ltac:(lia) eq_refl) as [A0 A8].
      pose proof (Rr i ltac:(lia)) as Rz.
      do 10 stp.
      + bools. do 18 stp. cbn [lbc]. split; [lia |].
        eexists _, _. split; [reflexivity |]. split; [unfold tab_ks; agr |]. split; [lia |].
        split; [fget |]. split; [fget |].
        split; [intros j Hj; destruct (Nat.eq_dec j i) as [->|Nj]; [lia | apply Hk; lia] |].
        split.
        * rewrite nodes_S by lia. replace (ti + c)%nat with i by lia. change (le_bytes 1 1) with [x01].
          apply (seen_mark lo R sa); [lia | exact Se | exact Rz | lia].
        * apply keep_wr'; [exact Hsz | exact Kp | lia | rewrite GirWasmProof.le_bytes_length; lia].
      + (* another key *)
        bools. cbn [lbc]. eexists _, m, c. split; [reflexivity |]. split; [unfold tab_ks; agr |]. split; [lia |].
        split; [fget |]. split; [fget |]. split; [intros j Hj; apply Hk; lia |]. split; [right; subst i; exact H0 |].
        split; [exact Se | exact Kp].
    - bools. cbn [lbc]. exists f, m, c. split; [reflexivity |]. split; [exact Ag |]. split; [lia |].
      split; [exact Fti |]. split; [exact Fc |]. split; [exact Hk |]. split; [left; lia |].
      split; [exact Se | exact Kp].
  Qed.

  Lemma tab_ok : forall F m rest st Q B, (length rows - ti <= F)%nat ->
    seen_at lo R sa (mem_bytes m) [] -> keep m1 mb pg R sa qa dc m ->
    (forall s', TQ s' -> wpx False M (exec F M) rest s' st Q B) ->
    wpx False M (exec F M) (IBlock None [ILoop None (tab_body (length P))] :: rest) (mk_state (P ++ enc fb) g m) st Q B.
  Proof.
    intros F m rest st Q B HF Se Kp K. destruct Fb as [Fsa [Flo [Fk [Fti0 Fc0]]]].
    eapply (wpx_loop_total_count M _ TI TQ 0 (length rows - ti) F 0); [| | lia | exact K].
    - intros F' j' s' _ HI. apply tab_body_ok. exact HI.
    - exists fb, m. split; [reflexivity |]. split; [intros ? ?; reflexivity |]. split; [lia |].
      split; [rewrite Nat.add_0_r; exact Fti0 |]. split; [exact Fc0 |]. split; [intros i Hi; lia |].
      split; [exact Se | exact Kp].
  Qed.
End Tab.

(** ** The delta's rows of the key *)

Section Del.
  Variables (M : wmodule) (P : list val) (g : list val) (m1 mb : mem) (pg : N).
  Variables (lo R sa qa : Z) (dc : nat).
  Variables (rows : list (Z * Z)) (pr : Z).
  Hypothesis Hip : nth_error P 2 = Some (V32 pr).
  Hypothesis Hic : nth_error P 3 = Some (V32 (Z.of_nat (length rows))).
  Hypothesis Hdc : length rows = dc.
  Hypothesis Hpr : 0 <= pr.
  Hypothesis Hrows : pr + 16 * Z.of_nat (length rows) <= sa.
  Hypothesis RA : rows_at (mem_bytes m1) pr rows.
  Hypothesis RI : Forall rinr rows.
  Hypothesis Hsa : 0 <= sa.
  Hypothesis Hqa : sa + R <= qa.
  Hypothesis HR : 0 <= R <= 2 ^ 24.
  Hypothesis Hqe : qa + 4 * (R + Z.of_nat dc) < 2 ^ 32.
  Hypothesis Hsz : (Z.to_N (qa + 4 * (R + Z.of_nat dc)) <= pg * page_size)%N.
  Hypothesis Rr : forall i, (i < length rows)%nat -> lo <= snd (rnth rows i) < lo + R.
  Hypothesis Hlo : - 2 ^ 63 <= lo < 2 ^ 63.

  Lemma keep_rowd : forall m i a, keep m1 mb pg R sa qa dc m -> (i < length rows)%nat -> a = pr + Z.of_nat i * 16 ->
    ld (mem_bytes m) (Z.to_N a + 0) 8 = wrap I64 (fst (rnth rows i)) /\
    ld (mem_bytes m) (Z.to_N a + 8) 8 = wrap I64 (snd (rnth rows i)).
  Proof.
    intros m i a [K _] Hi ->. destruct (RA i Hi) as [A B]. split.
    - rewrite <- A. apply GirWasmProof.ld_ext. intros x Hx. apply K. lia.
    - rewrite <- B. apply GirWasmProof.ld_ext. intros x Hx. apply K. lia.
  Qed.

  Variables (k : Z) (fb : nat -> Z) (di : nat).
  Hypothesis Fb : fb kQ = qa /\ fb kLo = wrap I64 lo /\ fb kKey = wrap I64 k /\ fb kDi = Z.of_nat di /\ fb kQt = 0.
  Hypothesis Hdi : (di <= length rows)%nat.
  Hypothesis Rk : - 2 ^ 63 <= k < 2 ^ 63.

  Definition del_ks : list nat := [kP; kZ; kQt; kDi].

  Definition DI (c : nat) (s : state) : Prop :=
    exists f m, s = mk_state (P ++ enc f) g m /\ agree fb f del_ks /\ (di + c <= length rows)%nat /\
      f kDi = Z.of_nat (di + c) /\ f kQt = Z.of_nat c /\
      (forall i, (di <= i < di + c)%nat -> fst (rnth rows i) = k) /\
      q_at qa (mem_bytes m) (map (fun z => z - lo) (nodes rows di c)) /\ keep m1 mb pg R sa qa dc m.

  Definition DQ (s : state) : Prop :=
    exists f m c, s = mk_state (P ++ enc f) g m /\ agree fb f del_ks /\ (di + c <= length rows)%nat /\
      f kDi = Z.of_nat (di + c) /\ f kQt = Z.of_nat c /\
      (forall i, (di <= i < di + c)%nat -> fst (rnth rows i) = k) /\
      ((di + c)%nat = length rows \/ fst (rnth rows (di + c)) <> k) /\
      q_at qa (mem_bytes m) (map (fun z => z - lo) (nodes rows di c)) /\ keep m1 mb pg R sa qa dc m.

  Lemma del_body_ok : forall F c s, DI c s ->
    wpx False M (exec F M) (del_body (length P)) s [] (lnormal DQ) (lbc DI DQ (length rows - di) c).
  Proof.
    intros F c s [f [m [-> [Ag [Hc [Fdi [Fq [Hk [Qa Kp]]]]]]]]].
    destruct Fb as [Fqa [Flo [Fk [Fdi0 Fq0]]]].
    pose proof (keep_size m1 mb pg R sa qa dc Hsz m Kp) as Hm.
    unfold del_body. cbn [app].
    do 4 stp.
    - bools. set (i := (di + c)%nat) in *. assert (Ei : i = (di + c)%nat) by reflexivity. clearbody i.
      pose proof (rinr_b rows i RI ltac:(lia)) as [B1 B2].
      destruct (keep_rowd m i (pr + Z.of_nat i * 16) Kp ltac:(lia) eq_refl) as [A0 A8].
      pose proof (Rr i ltac:(lia)) as Rz.
      do 10 stp.
      + bools. do 22 stp. cbn [lbc]. split; [lia |].
        eexists _, _. split; [reflexivity |]. split; [unfold del_ks; agr |]. split; [lia |].
        split; [fget |]. split; [fget |].
        split; [intros j Hj; destruct (Nat.eq_dec j i) as [->|Nj]; [lia | apply Hk; lia] |].
        split.
        * rewrite nodes_S by lia. replace (di + c)%nat with i by lia. rewrite map_app. cbn [map].
          apply (q_push R sa qa); [lia | lia | lia | exact Qa | lia | rewrite length_map, nodes_len; lia].
        * apply keep_wr'; [exact Hsz | exact Kp | lia | rewrite GirWasmProof.le_bytes_length; lia].
      + bools. cbn [lbc]. eexists _, m, c. split; [reflexivity |]. split; [unfold del_ks; agr |]. split; [lia |].
        split; [fget |]. split; [fget |]. split; [intros j Hj; apply Hk; lia |]. split; [right; subst i; exact H0 |].
        split; [exact Qa | exact Kp].
    - bools. cbn [lbc]. exists f, m, c. split; [reflexivity |]. split; [exact Ag |]. split; [lia |].
      split; [exact Fdi |]. split; [exact Fq |]. split; [exact Hk |]. split; [left; lia |].
      split; [exact Qa | exact Kp].
  Qed.

  Lemma del_ok : forall F m rest st Q B, (length rows - di <= F)%nat -> keep m1 mb pg R sa qa dc m ->
    (forall s', DQ s' -> wpx False M (exec F M) rest s' st Q B) ->
    wpx False M (exec F M) (IBlock None [ILoop None (del_body (length P))] :: rest) (mk_state (P ++ enc fb) g m) st Q B.
  Proof.
    intros F m rest st Q B HF Kp K. destruct Fb as [Fqa [Flo [Fk [Fdi0 Fq0]]]].
    eapply (wpx_loop_total_count M _ DI DQ 0 (length rows - di) F 0); [| | lia | exact K].
    - intros F' j' s' _ HI. apply del_body_ok. exact HI.
    - exists fb, m. split; [reflexivity |]. split; [intros ? ?; reflexivity |]. split; [lia |].
      split; [rewrite Nat.add_0_r; exact Fdi0 |]. split; [exact Fq0 |]. split; [intros i Hi; lia |].
      split; [intros p Hp; cbn in Hp; lia | exact Kp].
  Qed.
End Del.
