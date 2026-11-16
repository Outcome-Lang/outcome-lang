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

  Variables (k : Z) (fb : nat -> Z) (di : nat) (m00 : mem).
  Hypothesis Fb : fb kQ = qa /\ fb kLo = wrap I64 lo /\ fb kKey = wrap I64 k /\ fb kDi = Z.of_nat di /\ fb kQt = 0.
  Hypothesis Hdi : (di <= length rows)%nat.
  Hypothesis Rk : - 2 ^ 63 <= k < 2 ^ 63.

  Definition del_ks : list nat := [kP; kZ; kQt; kDi].

  Definition DI (c : nat) (s : state) : Prop :=
    exists f m, s = mk_state (P ++ enc f) g m /\ agree fb f del_ks /\ (di + c <= length rows)%nat /\
      f kDi = Z.of_nat (di + c) /\ f kQt = Z.of_nat c /\
      (forall i, (di <= i < di + c)%nat -> fst (rnth rows i) = k) /\
      q_at qa (mem_bytes m) (map (fun z => z - lo) (nodes rows di c)) /\ keep m1 mb pg R sa qa dc m /\
      same_below (Z.to_N qa) (mem_bytes m00) (mem_bytes m).

  Definition DQ (s : state) : Prop :=
    exists f m c, s = mk_state (P ++ enc f) g m /\ agree fb f del_ks /\ (di + c <= length rows)%nat /\
      f kDi = Z.of_nat (di + c) /\ f kQt = Z.of_nat c /\
      (forall i, (di <= i < di + c)%nat -> fst (rnth rows i) = k) /\
      ((di + c)%nat = length rows \/ fst (rnth rows (di + c)) <> k) /\
      q_at qa (mem_bytes m) (map (fun z => z - lo) (nodes rows di c)) /\ keep m1 mb pg R sa qa dc m /\
      same_below (Z.to_N qa) (mem_bytes m00) (mem_bytes m).

  Lemma del_body_ok : forall F c s, DI c s ->
    wpx False M (exec F M) (del_body (length P)) s [] (lnormal DQ) (lbc DI DQ (length rows - di) c).
  Proof.
    intros F c s [f [m [-> [Ag [Hc [Fdi [Fq [Hk [Qa [Kp S0]]]]]]]]]].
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
        * split; [apply keep_wr'; [exact Hsz | exact Kp | lia | rewrite GirWasmProof.le_bytes_length; lia] |].
          apply same_below_wr; [exact S0 | lia].
      + bools. cbn [lbc]. eexists _, m, c. split; [reflexivity |]. split; [unfold del_ks; agr |]. split; [lia |].
        split; [fget |]. split; [fget |]. split; [intros j Hj; apply Hk; lia |]. split; [right; subst i; exact H0 |].
        split; [exact Qa | split; [exact Kp | exact S0]].
    - bools. cbn [lbc]. exists f, m, c. split; [reflexivity |]. split; [exact Ag |]. split; [lia |].
      split; [exact Fdi |]. split; [exact Fq |]. split; [exact Hk |]. split; [left; lia |].
      split; [exact Qa | split; [exact Kp | exact S0]].
  Qed.

  Lemma del_ok : forall F rest st Q B, (length rows - di <= F)%nat -> keep m1 mb pg R sa qa dc m00 ->
    (forall s', DQ s' -> wpx False M (exec F M) rest s' st Q B) ->
    wpx False M (exec F M) (IBlock None [ILoop None (del_body (length P))] :: rest) (mk_state (P ++ enc fb) g m00) st Q B.
  Proof.
    intros F rest st Q B HF Kp K. destruct Fb as [Fqa [Flo [Fk [Fdi0 Fq0]]]].
    eapply (wpx_loop_total_count M _ DI DQ 0 (length rows - di) F 0); [| | lia | exact K].
    - intros F' j' s' _ HI. apply del_body_ok. exact HI.
    - exists fb, m00. split; [reflexivity |]. split; [intros ? ?; reflexivity |]. split; [lia |].
      split; [rewrite Nat.add_0_r; exact Fdi0 |]. split; [exact Fq0 |]. split; [intros i Hi; lia |].
      split; [intros p Hp; cbn in Hp; lia | split; [exact Kp | intros x _; reflexivity]].
  Qed.
End Del.

(** ** The key's rows from the seen bytes *)

Lemma seen_ext : forall lo R sa m L L', seen_at lo R sa m L -> (forall z, In z L <-> In z L') -> seen_at lo R sa m L'.
Proof.
  intros lo R sa m L L' S E i Hi. rewrite (S i Hi).
  replace (existsb (Z.eqb (lo + i)) L') with (existsb (Z.eqb (lo + i)) L); [reflexivity |].
  destruct (existsb (Z.eqb (lo + i)) L) eqn:A; symmetry.
  - apply existsb_exists in A as [x [Hx Ex]]. apply existsb_exists. exists x. split; [apply E, Hx | exact Ex].
  - apply Bool.not_true_iff_false. intros B. apply existsb_exists in B as [x [Hx Ex]].
    apply Bool.not_true_iff_false in A. apply A, existsb_exists. exists x. split; [apply E, Hx | exact Ex].
Qed.

Lemma last_in : forall (l : list (Z * Z)) d, l <> [] -> In (last l d) l.
Proof.
  induction l as [|x l IH]; intros d H; [contradiction |]. destruct l as [|y l]; [left; reflexivity |].
  cbn [last]. right. apply IH. discriminate.
Qed.

Lemma existsb_filter_le : forall L a c lo, c <= a - lo ->
  existsb (Z.eqb a) (filter (fun z => c <=? z - lo) L) = existsb (Z.eqb a) L.
Proof.
  induction L as [|x L IH]; intros a c lo H; [reflexivity |]. cbn [filter existsb].
  destruct (Z.eqb_spec a x) as [->|Nx].
  - rewrite (proj2 (Z.leb_le _ _)) by lia. cbn [existsb]. rewrite Z.eqb_refl. reflexivity.
  - destruct (c <=? x - lo); cbn [existsb orb]; try rewrite (proj2 (Z.eqb_neq _ _) Nx); cbn [orb]; apply IH; exact H.
Qed.

Lemma rows_snoc : forall m p rows a b, rows_at (mem_bytes m) p rows -> 0 <= p ->
  rows_at (mem_bytes (wr (wr m (Z.to_N (p + 16 * Z.of_nat (length rows))) (le_bytes 8 (wrap I64 a)))
                         (Z.to_N (p + 16 * Z.of_nat (length rows)) + 8) (le_bytes 8 (wrap I64 b)))) p (rows ++ [(a, b)]).
Proof.
  intros m p rows a b Ra Hp i Hi. rewrite length_app in Hi. cbn [length] in Hi.
  destruct (Nat.eq_dec i (length rows)) as [->|Ni].
  - unfold rnth. rewrite nth_middle. cbn [fst snd].
    replace (p + Z.of_nat (length rows) * 16) with (p + 16 * Z.of_nat (length rows)) by ring.
    split.
    + rewrite N.add_0_r, ld_wr_out by (rewrite GirWasmProof.le_bytes_length; lia).
      rewrite ld_wr_same. apply Z.mod_mod. lia.
    + rewrite ld_wr_same. apply Z.mod_mod. lia.
  - destruct (Ra i ltac:(lia)) as [A B]. unfold rnth in *. rewrite app_nth1 by lia.
    split; rewrite !ld_wr_out by (rewrite GirWasmProof.le_bytes_length; lia); assumption.
Qed.

Section Emit.
  Variables (M : wmodule) (P : list val) (g : list val) (lo R sa oa k : Z) (L : list Z) (nout : nat) (fb : nat -> Z).
  Hypothesis Hsa : 0 <= sa.
  Hypothesis HR : 0 <= R <= 2 ^ 24.
  Hypothesis Hoa : sa + R <= oa.
  Hypothesis RL : forall z, In z L -> lo <= z < lo + R.
  Hypothesis NL : NoDup L.
  Hypothesis Hlo : - 2 ^ 63 <= lo < 2 ^ 63.
  Hypothesis Ht : oa + 16 * Z.of_nat (nout + length L) < 2 ^ 32.
  Hypothesis Fb : fb kSeen = sa /\ fb kLo = wrap I64 lo /\ fb kKey = wrap I64 k /\ fb kR = R /\
    fb kP = oa + 16 * Z.of_nat nout.

  Definition sig (j : nat) : bool := existsb (Z.eqb (lo + Z.of_nat j)) L.
  Definition blk (c : nat) : list (Z * Z) := map (fun j => (k, Z.of_nat j + lo)) (filter sig (List.seq 0 c)).

  Lemma blk_S : forall c, blk (S c) = blk c ++ (if sig c then [(k, Z.of_nat c + lo)] else []).
  Proof.
    intros c. unfold blk. rewrite seq_S, filter_app. cbn [filter]. rewrite Nat.add_0_l.
    destruct (sig c); rewrite map_app; reflexivity.
  Qed.

  Lemma blk_in : forall c a b, In (a, b) (blk c) <-> a = k /\ lo <= b < lo + Z.of_nat c /\ In b L.
  Proof.
    intros c a b. unfold blk. rewrite in_map_iff. split.
    - intros [j [E Hj]]. injection E as <- <-. apply filter_In in Hj as [Hj S]. apply in_seq in Hj.
      unfold sig in S. apply existsb_exists in S as [x [Hx Ex]]. apply Z.eqb_eq in Ex. subst x.
      split; [reflexivity |]. split; [lia |]. replace (Z.of_nat j + lo) with (lo + Z.of_nat j) by ring. exact Hx.
    - intros [-> [Hb Hl]]. exists (Z.to_nat (b - lo)). split; [f_equal; lia |].
      apply filter_In. split; [apply in_seq; lia |]. unfold sig. apply existsb_exists. exists b.
      split; [exact Hl | apply Z.eqb_eq; lia].
  Qed.

  Lemma blk_len : forall c, (length (blk c) <= length L)%nat.
  Proof.
    intros c. replace (length (blk c)) with (length (map snd (blk c))) by apply length_map.
    apply NoDup_incl_length.
    - unfold blk. rewrite map_map. cbn [snd]. apply FinFun.Injective_map_NoDup; [intros x y E; lia |].
      apply NoDup_filter, seq_NoDup.
    - intros z Hz. apply in_map_iff in Hz as [[a b] [<- Hb]]. apply blk_in in Hb. apply Hb.
  Qed.

  Lemma blk_all : length (blk (Z.to_nat R)) = length L.
  Proof.
    apply Nat.le_antisymm; [apply blk_len |].
    replace (length (blk (Z.to_nat R))) with (length (map snd (blk (Z.to_nat R)))) by apply length_map.
    apply NoDup_incl_length; [exact NL |]. intros z Hz. apply in_map_iff. exists (k, z). split; [reflexivity |].
    apply blk_in. split; [reflexivity |]. split; [pose proof (RL z Hz); lia | exact Hz].
  Qed.

  Lemma blk_sorted : forall c, Sorted plt (blk c).
  Proof.
    intros c. induction c as [|c IH]; [constructor |]. rewrite blk_S. destruct (sig c); [| rewrite app_nil_r; exact IH].
    apply (sorted_snoc _ _ _ (0, 0) IH). intros Ne.
    assert (I : In (last (blk c) (0, 0)) (blk c)).
    { apply last_in. exact Ne. }
    destruct (last (blk c) (0, 0)) as [a b] eqn:El. apply blk_in in I as [-> [Hb _]]. unfold plt. cbn. lia.
  Qed.

  Definition emit_ks : list nat := [kI; kP].

  Variables (m0 : mem) (g' : list val).
  Hypothesis Hg : g = V32 (Z.of_N (Z.to_N (oa + 16 * Z.of_nat (nout + length L)))) :: g'.

  Definition EI2 (out : list (Z * Z)) (c : nat) (s : state) : Prop :=
    exists f m, s = mk_state (P ++ enc f) g m /\ agree fb f emit_ks /\ Z.of_nat c <= R /\
      f kI = Z.of_nat c /\ f kP = oa + 16 * Z.of_nat (nout + length (blk c)) /\
      rows_at (mem_bytes m) oa (out ++ blk c) /\ length out = nout /\
      seen_at lo R sa (mem_bytes m) (filter (fun z => Z.of_nat c <=? z - lo) L) /\
      same_below (Z.to_N sa) (mem_bytes m0) (mem_bytes m) /\
      (Z.to_N (oa + 16 * Z.of_nat (nout + length L)) <= mem_size m)%N /\ mem_pages m = mem_pages m0.

  Definition EQ2 (out : list (Z * Z)) (s : state) : Prop :=
    exists f m, s = mk_state (P ++ enc f) g m /\ agree fb f emit_ks /\
      rows_at (mem_bytes m) oa (out ++ blk (Z.to_nat R)) /\ seen_at lo R sa (mem_bytes m) [] /\
      same_below (Z.to_N sa) (mem_bytes m0) (mem_bytes m) /\ mem_pages m = mem_pages m0.

  Lemma emit_body_ok : forall F out c s, EI2 out c s ->
    wpx False M (exec F M) (emit_body (length P)) s [] (lnormal (EQ2 out)) (lbc (EI2 out) (EQ2 out) (Z.to_nat R) c).
  Proof.
    intros F out c s [f [m [-> [Ag [Hc [Fi [Fp [Ra [Lo [Se [Sb [Hm Pg]]]]]]]]]]]].
    destruct Fb as [Fsa [Flo [Fk [FR Fp0]]]].
    pose proof (blk_len c) as Bl.
    unfold emit_body. cbn [app].
    do 4 stp.
    - bools.
      assert (S0 : ld (mem_bytes m) (Z.to_N (sa + Z.of_nat c) + 0) 1 = if sig c then 1 else 0).
      { rewrite ld1, N.add_0_r. rewrite (Se (Z.of_nat c)) by lia. unfold sig.
        rewrite existsb_filter_le by lia. destruct (existsb (Z.eqb (lo + Z.of_nat c)) L); reflexivity. }
      do 4 stp.
      match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?rest) (mk_state (P ++ enc ?f1) ?gg ?mm) (_ :: ?st) ?PP ?BB =>
        assert (Post : forall f' m', agree f1 f' [kP] -> f' kP = oa + 16 * Z.of_nat (nout + length (blk (S c))) ->
          rows_at (mem_bytes m') oa (out ++ blk (S c)) ->
          seen_at lo R sa (mem_bytes m') (filter (fun z => Z.of_nat (S c) <=? z - lo) L) ->
          same_below (Z.to_N sa) (mem_bytes m0) (mem_bytes m') -> mem_size m' = mem_size m -> mem_pages m' = mem_pages m ->
          wpx o MM run rest (mk_state (P ++ enc f') gg m') st PP BB) end.
      { intros f' m' Ag' Fp' Ra' Se' Sb' Hm' Pg'. do 5 stp. cbn [lbc]. split; [lia |].
        eexists _, m'. split; [reflexivity |]. split; [unfold emit_ks; agr |]. split; [lia |].
        split; [fget |]. split; [fget |]. split; [exact Ra' |]. split; [exact Lo |]. split; [exact Se' |].
        split; [exact Sb' |]. split; [rewrite Hm'; exact Hm | rewrite Pg'; exact Pg]. }
      stp.
      + (* a seen node: its row, the byte cleared *)
        set (p := oa + 16 * Z.of_nat (nout + length (blk c))) in *.
        pose proof (blk_len (S c)) as Bl2. rewrite blk_S, H0, length_app in Bl2. cbn [length] in Bl2.
        assert (Hp : p + 16 <= oa + 16 * Z.of_nat (nout + length L)) by (unfold p; lia).
        do 19 stp. try change (le_bytes 1 0) with [x00].
        assert (Bs : blk (S c) = blk c ++ [(k, Z.of_nat c + lo)]) by (rewrite blk_S; rewrite H0; reflexivity).
        apply Post.
        * unfold emit_ks. agr.
        * fget. rewrite Bs, length_app. cbn [length]. unfold p. lia.
        * rewrite Bs, app_assoc, N.add_0_r.
          replace p with (oa + 16 * Z.of_nat (length (out ++ blk c))) by (unfold p; rewrite length_app; lia).
          pose proof (rows_snoc m oa (out ++ blk c) k (Z.of_nat c + lo) Ra ltac:(lia)) as R2.
          apply (rows_at_frame _ _ _ _ R2 ltac:(lia)).
          intros x Hx. apply byte_wr_out. cbn [length]. lia.
        * apply (seen_ext lo R sa _ (filter (fun x => negb (x =? lo + Z.of_nat c)) (filter (fun z => Z.of_nat c <=? z - lo) L))).
          -- apply (seen_clear lo R sa); [lia | | lia | lia].
             apply (seen_frame lo R sa) with (m := mem_bytes m); [lia | lia | exact Se |].
             intros x Hx. rewrite !byte_wr_out by (rewrite GirWasmProof.le_bytes_length; unfold p in *; lia). reflexivity.
          -- intros z. rewrite !filter_In. rewrite Bool.negb_true_iff, Z.eqb_neq, !Z.leb_le.
             split; [intros [[A B] C]; split; [exact A | lia] | intros [A B]; split; [split; [exact A | lia] | lia]].
        * intros x Hx. rewrite !byte_wr_out by (first [rewrite GirWasmProof.le_bytes_length | cbn [length]]; unfold p in *; lia).
          apply Sb, Hx.
        * reflexivity.
        * reflexivity.
      + (* not seen *)
        stp. apply Post; [intros ? ?; reflexivity | | | | exact Sb | reflexivity | reflexivity].
        * fget. rewrite blk_S, H0, app_nil_r. lia.
        * rewrite blk_S, H0, app_nil_r. exact Ra.
        * apply (seen_ext lo R sa _ _ _ Se). intros z. rewrite !filter_In, !Z.leb_le.
          split; [| intros [A B]; split; [exact A | lia]].
          intros [Hz Hc']. split; [exact Hz |]. destruct (Z.eq_dec z (lo + Z.of_nat c)) as [->|Nz]; [| lia].
          exfalso. unfold sig in H0. apply Bool.not_true_iff_false in H0. apply H0, existsb_exists.
          exists (lo + Z.of_nat c). split; [exact Hz | apply Z.eqb_refl].
    - bools. cbn [lbc]. exists f, m. split; [reflexivity |]. split; [exact Ag |].
      replace (Z.to_nat R) with c by lia. split; [exact Ra |]. split; [| split; [exact Sb | exact Pg]].
      apply (seen_ext lo R sa _ _ _ Se). intros z. rewrite filter_In, Z.leb_le. split; [| intros []].
      intros [Hz Hc']. pose proof (RL z Hz). lia.
  Qed.

  Lemma emit_loop_ok : forall F m out rest st Q B, (Z.to_nat R <= F)%nat -> fb kI = 0 ->
    rows_at (mem_bytes m) oa out -> length out = nout -> seen_at lo R sa (mem_bytes m) L ->
    same_below (Z.to_N sa) (mem_bytes m0) (mem_bytes m) ->
    (Z.to_N (oa + 16 * Z.of_nat (nout + length L)) <= mem_size m)%N -> mem_pages m = mem_pages m0 ->
    (forall s', EQ2 out s' -> wpx False M (exec F M) rest s' st Q B) ->
    wpx False M (exec F M) (IBlock None [ILoop None (emit_body (length P))] :: rest) (mk_state (P ++ enc fb) g m) st Q B.
  Proof.
    intros F m out rest st Q B HF Fi Ra Lo Se Sb Hm Pg K.
    destruct Fb as [Fsa [Flo [Fk [FR Fp0]]]].
    eapply (wpx_loop_total_count M _ (EI2 out) (EQ2 out) 0 (Z.to_nat R) F 0); [| | lia | exact K].
    - intros F' j' s' _ HI. apply emit_body_ok. exact HI.
    - exists fb, m. split; [reflexivity |]. split; [intros ? ?; reflexivity |]. split; [lia |].
      split; [exact Fi |]. split; [cbn; rewrite Nat.add_0_r; exact Fp0 |].
      split; [cbn; rewrite app_nil_r; exact Ra |]. split; [exact Lo |].
      split; [apply (seen_ext lo R sa _ _ _ Se); intros z; rewrite filter_In, Z.leb_le;
              split; [intros Hz; split; [exact Hz | pose proof (RL z Hz); lia] | intros [Hz _]; exact Hz] |].
      split; [exact Sb |]. split; [exact Hm | exact Pg].
  Qed.
End Emit.

(** ** The key: the least of the next rows' first columns *)

Definition kmin (tz dz : list (Z * Z)) (ti di : nat) : Z :=
  let k0 := if Nat.ltb ti (length tz) then fst (rnth tz ti) else clq_max64 in
  if Nat.ltb di (length dz) && (fst (rnth dz di) <? k0) then fst (rnth dz di) else k0.

Definition key_ks : list nat := [kKey; kX; kCnt; kLv; kQh; kQt].

Section Key.
  Variables (M : wmodule) (P : list val) (g : list val) (m : mem) (tz dz : list (Z * Z)) (tp dp : Z).
  Hypothesis H0 : nth_error P 0 = Some (V32 tp).
  Hypothesis H1 : nth_error P 1 = Some (V32 (Z.of_nat (length tz))).
  Hypothesis H2 : nth_error P 2 = Some (V32 dp).
  Hypothesis H3 : nth_error P 3 = Some (V32 (Z.of_nat (length dz))).
  Hypothesis Htp : 0 <= tp. Hypothesis Hdp : 0 <= dp.
  Hypothesis Htz : (Z.to_N tp + 16 * N.of_nat (length tz) <= mem_size m)%N.
  Hypothesis Hdz : (Z.to_N dp + 16 * N.of_nat (length dz) <= mem_size m)%N.
  Hypothesis Ht32 : tp + 16 * Z.of_nat (length tz) < 2 ^ 32.
  Hypothesis Hd32 : dp + 16 * Z.of_nat (length dz) < 2 ^ 32.
  Hypothesis RT : rows_at (mem_bytes m) tp tz.
  Hypothesis RD : rows_at (mem_bytes m) dp dz.
  Hypothesis IT : Forall rinr tz.
  Hypothesis ID : Forall rinr dz.

  Lemma key_ok : forall F f ti di rest st Q B, f kTi = Z.of_nat ti -> f kDi = Z.of_nat di ->
    (ti <= length tz)%nat -> (di <= length dz)%nat ->
    (forall f', agree f f' key_ks -> f' kKey = wrap I64 (kmin tz dz ti di) -> f' kCnt = 0 -> f' kLv = 0 ->
       f' kQh = 0 -> f' kQt = 0 -> wpx False M (exec F M) rest (mk_state (P ++ enc f') g m) st Q B) ->
    wpx False M (exec F M) (key_code (length P) ++ rest) (mk_state (P ++ enc f) g m) st Q B.
  Proof.
    intros F f ti di rest st Q B Fti Fdi Hti Hdi K.
    unfold key_code. cbn [app]. do 3 stp.
    match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?REST) (mk_state (P ++ enc _) ?gg ?mm) (_ :: ?st0) ?QQ ?BB =>
      assert (Post : forall f1 k0, agree f f1 [kKey] -> f1 kKey = wrap I64 k0 ->
        k0 = (if Nat.ltb ti (length tz) then fst (rnth tz ti) else clq_max64) ->
        wpx o MM run REST (mk_state (P ++ enc f1) gg mm) st0 QQ BB) end.
    { intros f1 k0 Ag1 F1 E0.
      assert (R0 : - 2 ^ 63 <= k0 < 2 ^ 63).
      { rewrite E0. destruct (Nat.ltb_spec ti (length tz)); [| unfold clq_max64; lia].
        pose proof (rinr_b tz ti IT ltac:(lia)) as [A _]. lia. }
      do 3 stp.
      match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?REST) (mk_state (P ++ enc _) ?gg ?mm) (_ :: ?st0) ?QQ ?BB =>
        assert (Post2 : forall f2, agree f1 f2 [kKey; kX] -> f2 kKey = wrap I64 (kmin tz dz ti di) ->
          wpx o MM run REST (mk_state (P ++ enc f2) gg mm) st0 QQ BB) end.
      { intros f2 Ag2 F2. do 8 stp. apply K; [unfold key_ks; agr | fget | fget | fget | fget | fget]. }
      stp.
      - bools. pose proof (rinr_b dz di ID ltac:(lia)) as [A _].
        assert (L0 : ld (mem_bytes m) (Z.to_N (dp + Z.of_nat di * 16) + 0) 8 = wrap I64 (fst (rnth dz di)))
          by (apply (proj1 (RD di ltac:(lia)))).
        do 11 stp. stp.
        + bools. do 3 stp. apply Post2; [agr | fget]. unfold kmin. cbn zeta. rewrite <- E0.
          rewrite (proj2 (Nat.ltb_lt di (length dz))) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
        + bools. do 2 stp. apply Post2; [agr | fget]. unfold kmin. cbn zeta. rewrite <- E0.
          rewrite (proj2 (Nat.ltb_lt di (length dz))) by lia. rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
      - bools. stp. apply Post2; [agr | fget]. unfold kmin. cbn zeta. rewrite <- E0.
        rewrite (proj2 (Nat.ltb_ge di (length dz))) by lia. reflexivity. }
    stp.
    - bools. pose proof (rinr_b tz ti IT ltac:(lia)) as [A _].
      assert (L0 : ld (mem_bytes m) (Z.to_N (tp + Z.of_nat ti * 16) + 0) 8 = wrap I64 (fst (rnth tz ti)))
        by (apply (proj1 (RT ti ltac:(lia)))).
      do 8 stp. apply (Post _ (fst (rnth tz ti))); [agr | fget |].
      rewrite (proj2 (Nat.ltb_lt ti (length tz))) by lia. reflexivity.
    - bools. do 3 stp. apply (Post _ clq_max64); [agr | fget |].
      rewrite (proj2 (Nat.ltb_ge ti (length tz))) by lia. reflexivity.
  Qed.
End Key.
