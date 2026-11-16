(** * WasmClosureBfs: [clq_bfs], the search for one key

    For key [k]: [T] the table's nodes of [k] (their seen bytes set), [D]
    the delta's nodes of [k] (queued); the search marks and queues each
    unseen successor of a queued node, level by level. The marked nodes
    [W] are kept in queue order: the queue holds [D ++ W] (as [z - lo]),
    the seen bytes [T ++ W]. Here: the memory of the seen bytes and the
    queue, and the edge loop ([edge_ok]). *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted Permutation.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop WasmClosureBase WasmClosureRows.
From OC Require WasmMerge WasmBridge GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

Definition edge_body (b : nat) : list instr :=
  [ILocalGet (b + 22); ILocalGet (b + 23); IRel I32 RGeU; IBrIf 1;
   ILocalGet (b + 22); ILoad I64 None 8; ILocalGet (b + 3); IBin I64 BSub; IWrap; ILocalTee (b + 24);
   ILocalGet (b + 9); IBin I32 BAdd; ILocalTee (b + 25); ILoad I32 (Some (P8, SX_U)) 0; IEqz I32;
   IIf None [ILocalGet (b + 25); IConst I32 1; IStore I32 (Some P8) 0;
             ILocalGet (b + 19); IConst I32 1; IBin I32 BAdd; ILocalSet (b + 19);
             ILocalGet (b + 10); ILocalGet (b + 15); IConst I32 2; IBin I32 BShl; IBin I32 BAdd; ILocalGet (b + 24);
             IStore I32 None 0;
             ILocalGet (b + 15); IConst I32 1; IBin I32 BAdd; ILocalSet (b + 15)] [];
   ILocalGet (b + 22); IConst I32 16; IBin I32 BAdd; ILocalSet (b + 22); IBr 0].

Definition inner_body (b : nat) : list instr :=
  [ILocalGet (b + 14); ILocalGet (b + 16); IRel I32 RGeU; IBrIf 1;
   ILocalGet (b + 10); ILocalGet (b + 14); IConst I32 2; IBin I32 BShl; IBin I32 BAdd; ILoad I32 None 0;
   ILocalGet (b + 31); IBin I32 BSub; ILocalTee (b + 24); ILocalGet (b + 30); IRel I32 RLtU;
   IIf None
     [ILocalGet (b + 8); ILocalGet (b + 24); IConst I32 3; IBin I32 BShl; IBin I32 BAdd; ILocalSet (b + 25);
      ILocalGet (b + 25); ILoad I32 None 0; IConst I32 4; IBin I32 BShl; ILocalGet b; IBin I32 BAdd; ILocalSet (b + 22);
      ILocalGet (b + 25); ILoad I32 None 4; IConst I32 4; IBin I32 BShl; ILocalGet b; IBin I32 BAdd; ILocalSet (b + 23)]
     [IConst I32 0; ILocalSet (b + 22); IConst I32 0; ILocalSet (b + 23)];
   ILocalGet (b + 14); IConst I32 1; IBin I32 BAdd; ILocalSet (b + 14);
   IBlock None [ILoop None (edge_body b)];
   IBr 0].

Definition outer_body (b : nat) : list instr :=
  [ILocalGet (b + 14); ILocalGet (b + 15); IRel I32 RGeU; IBrIf 1;
   ILocalGet (b + 15); ILocalSet (b + 16);
   IBlock None [ILoop None (inner_body b)];
   ILocalGet (b + 15); ILocalGet (b + 16); IRel I32 RGtU;
   IIf None [ILocalGet (b + 17); IConst I32 1; IBin I32 BAdd; ILocalSet (b + 17)] [];
   IBr 0].

Lemma bfs_split : forall b, clq_bfs b = [IBlock None [ILoop None (outer_body b)]].
Proof. reflexivity. Qed.

(** ** Seen bytes and the queue *)

Section Mem.
  Variables (lo R sa qa : Z).

  Definition seen_at (m : N -> byte) (L : list Z) : Prop :=
    forall i, 0 <= i < R -> m (Z.to_N (sa + i)) = if existsb (Z.eqb (lo + i)) L then x01 else x00.

  Definition q_at (m : N -> byte) (Q : list Z) : Prop :=
    forall p, (p < length Q)%nat -> ld m (Z.to_N (qa + Z.of_nat p * 4) + 0) 4 = nth p Q 0.

  Hypothesis Hsa : 0 <= sa.
  Hypothesis Hqa : sa + R <= qa.
  Hypothesis HR : 0 <= R.

  Lemma seen_ld : forall m L z a, seen_at m L -> lo <= z < lo + R -> a = z - lo + sa ->
    ld m (Z.to_N a + 0) 1 = if existsb (Z.eqb z) L then 1 else 0.
  Proof.
    intros m L z a S Hz ->. rewrite ld1. rewrite N.add_0_r.
    specialize (S (z - lo) ltac:(lia)). replace (lo + (z - lo)) with z in S by ring.
    replace (z - lo + sa) with (sa + (z - lo)) by ring. rewrite S. destruct (existsb (Z.eqb z) L); reflexivity.
  Qed.

  Lemma seen_mark : forall m L z a, seen_at (mem_bytes m) L -> lo <= z < lo + R -> a = z - lo + sa ->
    seen_at (mem_bytes (wr m (Z.to_N a + 0) [x01])) (L ++ [z]).
  Proof.
    intros m L z a S Hz -> i Hi. rewrite existsb_app. cbn [existsb]. rewrite orb_false_r.
    destruct (Z.eqb_spec (lo + i) z) as [E|E].
    - subst z. rewrite orb_true_r. unfold wr. cbn [mem_bytes]. unfold write_bytes.
      replace ((Z.to_N (lo + i - lo + sa) + 0 <=? Z.to_N (sa + i))%N && (Z.to_N (sa + i) <? Z.to_N (lo + i - lo + sa) + 0 + N.of_nat (length [x01]))%N)
        with true; [| symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; cbn [length]; lia].
      replace (N.to_nat (Z.to_N (sa + i) - (Z.to_N (lo + i - lo + sa) + 0))) with 0%nat by lia. reflexivity.
    - rewrite orb_false_r. rewrite byte_wr_out by (cbn [length]; lia). apply S, Hi.
  Qed.

  Lemma existsb_filter_ne : forall a z L, a <> z ->
    existsb (Z.eqb a) (filter (fun x => negb (Z.eqb x z)) L) = existsb (Z.eqb a) L.
  Proof.
    intros a z L N. induction L as [|x L IH]; [reflexivity |]. cbn [filter existsb].
    destruct (Z.eqb_spec x z) as [->|Nx]; cbn [negb existsb].
    - replace (a =? z) with false by (symmetry; apply Z.eqb_neq; exact N). exact IH.
    - rewrite IH. reflexivity.
  Qed.

  Lemma seen_clear : forall m L z a, seen_at (mem_bytes m) L -> lo <= z < lo + R -> a = sa + (z - lo) ->
    seen_at (mem_bytes (wr m (Z.to_N a + 0) [x00])) (filter (fun x => negb (Z.eqb x z)) L).
  Proof.
    intros m L z a S Hz -> i Hi.
    destruct (Z.eqb_spec (lo + i) z) as [E|E].
    - subst z. unfold wr. cbn [mem_bytes]. unfold write_bytes.
      replace ((Z.to_N (sa + (lo + i - lo)) + 0 <=? Z.to_N (sa + i))%N && (Z.to_N (sa + i) <? Z.to_N (sa + (lo + i - lo)) + 0 + N.of_nat (length [x00]))%N)
        with true; [| symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; cbn [length]; lia].
      replace (N.to_nat (Z.to_N (sa + i) - (Z.to_N (sa + (lo + i - lo)) + 0))) with 0%nat by lia.
      replace (existsb (Z.eqb (lo + i)) (filter (fun x => negb (x =? lo + i)) L)) with false; [reflexivity |].
      symmetry. apply Bool.not_true_iff_false. intros Ex. apply existsb_exists in Ex as [x [Hx Ex]].
      apply filter_In in Hx as [_ Hx]. apply Z.eqb_eq in Ex. subst x. rewrite Z.eqb_refl in Hx. discriminate.
    - rewrite byte_wr_out by (cbn [length]; lia). rewrite (S i Hi). rewrite existsb_filter_ne by exact E. reflexivity.
  Qed.

  Lemma seen_frame : forall m m' L, seen_at m L -> (forall x, (Z.to_N sa <= x < Z.to_N (sa + R))%N -> m' x = m x) ->
    seen_at m' L.
  Proof. intros m m' L S E i Hi. rewrite E by lia. apply S, Hi. Qed.

  Lemma q_push : forall m Q v a, q_at (mem_bytes m) Q -> 0 <= v < 2 ^ 32 -> a = qa + Z.of_nat (length Q) * 4 ->
    q_at (mem_bytes (wr m (Z.to_N a + 0) (le_bytes 4 v))) (Q ++ [v]).
  Proof.
    intros m Q v a H Hv -> p Hp. rewrite length_app in Hp. cbn [length] in Hp.
    destruct (Nat.eq_dec p (length Q)) as [->|Np].
    - rewrite ld_wr_same, nth_middle. cbn. apply Z.mod_small. lia.
    - rewrite ld_wr_out by (rewrite GirWasmProof.le_bytes_length; cbn; lia). rewrite app_nth1 by lia. apply H. lia.
  Qed.

  Lemma q_frame : forall m m' Q, q_at m Q -> qa >= 0 ->
    (forall x, (Z.to_N qa <= x < Z.to_N (qa + Z.of_nat (length Q) * 4))%N -> m' x = m x) -> q_at m' Q.
  Proof.
    intros m m' Q H Hq E p Hp. rewrite <- (H p Hp). apply GirWasmProof.ld_ext. intros x Hx. apply E. lia.
  Qed.
End Mem.

Lemma le_bytes_length' : forall k z, length (le_bytes k z) = k.
Proof. intros. apply GirWasmProof.le_bytes_length. Qed.


Lemma nodup_snoc : forall (l : list Z) x, NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof. intros l x N H. apply (Permutation_NoDup (Permutation_cons_append l x)). constructor; assumption. Qed.

Lemma nodup_range_len : forall lo R l, 0 <= R -> NoDup l -> (forall x, In x l -> lo <= x < lo + R) -> Z.of_nat (length l) <= R.
Proof.
  intros lo R l Hr Nd H.
  - assert (I : incl l (map (fun i => lo + Z.of_nat i) (List.seq 0 (Z.to_nat R)))).
    { intros x Hx. apply in_map_iff. exists (Z.to_nat (x - lo)). specialize (H x Hx).
      split; [lia | apply in_seq; lia]. }
    pose proof (NoDup_incl_length Nd I) as L. rewrite length_map, length_seq in L. lia.
Qed.

(** ** The edge loop: the successors of one queued node *)

Section Edge.
  Variables (M : wmodule) (P : list val) (g : list val) (m1 mb : mem) (pg : N).
  Variables (ez : list (Z * Z)) (ep lo R sa qa : Z) (dc : nat) (T D : list Z).
  Hypothesis Hep : 0 <= ep.
  Hypothesis Hez : ep + 16 * Z.of_nat (length ez) <= sa.
  Hypothesis RA : rows_at (mem_bytes m1) ep ez.
  Hypothesis Hsa : 0 <= sa.
  Hypothesis Hqa : sa + R <= qa.
  Hypothesis HR : 0 <= R <= 2 ^ 24.
  Hypothesis Hqe : qa + 4 * (R + Z.of_nat dc) < 2 ^ 32.
  Hypothesis Hsz : (Z.to_N (qa + 4 * (R + Z.of_nat dc)) <= pg * page_size)%N.
  Hypothesis Rez : forall i, (i < length ez)%nat -> lo <= snd (rnth ez i) < lo + R.
  Hypothesis RT : forall z, In z T -> lo <= z < lo + R.
  Hypothesis HD : (length D <= dc)%nat.
  Hypothesis Hlo : - 2 ^ 63 <= lo < 2 ^ 63.

  Definition keep (m : mem) : Prop :=
    same_below (Z.to_N sa) (mem_bytes m1) (mem_bytes m) /\
    (forall x, (Z.to_N (qa + 4 * (R + Z.of_nat dc)) <= x)%N -> mem_bytes m x = mem_bytes mb x) /\
    mem_pages m = pg.

  Lemma keep_wr : forall m a bs, keep m -> (Z.to_N sa <= a)%N ->
    (a + N.of_nat (length bs) <= Z.to_N (qa + 4 * (R + Z.of_nat dc)))%N -> keep (wr m a bs).
  Proof.
    intros m a bs [K1 [K2 K3]] H1 H2. split; [| split].
    - intros x Hx. rewrite byte_wr_out by lia. apply K1, Hx.
    - intros x Hx. rewrite byte_wr_out by lia. apply K2, Hx.
    - exact K3.
  Qed.

  Lemma keep_size : forall m, keep m -> (Z.to_N (qa + 4 * (R + Z.of_nat dc)) <= mem_size m)%N.
  Proof. intros m [_ [_ K3]]. unfold mem_size. rewrite K3. exact Hsz. Qed.

  Lemma keep_ez : forall m i a, keep m -> (i < length ez)%nat -> a = ep + Z.of_nat i * 16 ->
    ld (mem_bytes m) (Z.to_N a + 8) 8 = wrap I64 (snd (rnth ez i)).
  Proof.
    intros m i a [K _] Hi ->. rewrite <- (proj2 (RA i Hi)). apply GirWasmProof.ld_ext. intros x Hx. apply K. lia.
  Qed.

  Definition wfs (W : list Z) : Prop := NoDup (T ++ W) /\ forall z, In z W -> lo <= z < lo + R.

  Variables (bg en : Z) (W0 : list Z) (fb : nat -> Z).
  Hypothesis Hbg : 0 <= bg <= en.
  Hypothesis Hen : en <= Z.of_nat (length ez).
  Hypothesis Fje : fb kJend = en * 16 + ep.
  Hypothesis Flo : fb kLo = wrap I64 lo.
  Hypothesis Fsa : fb kSeen = sa.
  Hypothesis Fqa : fb kQ = qa.

  Definition edge_ks : list nat := [kJ; kZ; kP; kCnt; kQt].

  Definition ESI (c : nat) (s : state) : Prop :=
    exists f m W, s = mk_state (P ++ enc f) g m /\ agree fb f edge_ks /\
      bg + Z.of_nat c <= en /\ f kJ = (bg + Z.of_nat c) * 16 + ep /\
      f kCnt = Z.of_nat (length T + length (W0 ++ W)) /\ f kQt = Z.of_nat (length D + length (W0 ++ W)) /\
      seen_at lo R sa (mem_bytes m) (T ++ W0 ++ W) /\ q_at qa (mem_bytes m) (map (fun z => z - lo) (D ++ W0 ++ W)) /\
      keep m /\ wfs (W0 ++ W) /\
      (forall z, In z W -> exists i, bg <= i < bg + Z.of_nat c /\ z = snd (rnth ez (Z.to_nat i))) /\
      (forall i, bg <= i < bg + Z.of_nat c -> In (snd (rnth ez (Z.to_nat i))) (T ++ W0 ++ W)).

  Definition ESQ (s : state) : Prop :=
    exists f m W, s = mk_state (P ++ enc f) g m /\ agree fb f edge_ks /\
      f kCnt = Z.of_nat (length T + length (W0 ++ W)) /\ f kQt = Z.of_nat (length D + length (W0 ++ W)) /\
      seen_at lo R sa (mem_bytes m) (T ++ W0 ++ W) /\ q_at qa (mem_bytes m) (map (fun z => z - lo) (D ++ W0 ++ W)) /\
      keep m /\ wfs (W0 ++ W) /\
      (forall z, In z W -> exists i, bg <= i < en /\ z = snd (rnth ez (Z.to_nat i))) /\
      (forall i, bg <= i < en -> In (snd (rnth ez (Z.to_nat i))) (T ++ W0 ++ W)).

  Lemma edge_body_ok : forall F c s, ESI c s ->
    wpx False M (exec F M) (edge_body (length P)) s [] (lnormal ESQ) (lbc ESI ESQ (Z.to_nat (en - bg)) c).
  Proof.
    intros F c s [f [m [W [-> [Ag [Hc [Fj [Fc [Fq [Se [Qa [Kp [Wf [Hn Hd]]]]]]]]]]]]]].
    pose proof (keep_size m Kp) as Hm.
    unfold edge_body. cbn [app].
    do 4 stp.
    - (* an edge *)
      bools. set (i := bg + Z.of_nat c) in *.
      set (z := snd (rnth ez (Z.to_nat i))).
      assert (Hz : lo <= z < lo + R) by (apply Rez; lia).
      assert (A8 : ld (mem_bytes m) (Z.to_N (i * 16 + ep) + 8) 8 = wrap I64 z)
        by (apply (keep_ez m (Z.to_nat i)); [exact Kp | lia | lia]).
      assert (S1 : ld (mem_bytes m) (Z.to_N (z - lo + sa) + 0) 1 = if existsb (Z.eqb z) (T ++ W0 ++ W) then 1 else 0)
        by (apply (seen_ld lo R sa); [exact Se | lia | reflexivity]).
      do 11 stp.
      match goal with |- wpx ?o ?MM ?run (IIf None _ _ :: ?rest) (mk_state (P ++ enc ?f1) ?gg ?mm) (_ :: ?st) ?PP ?BB =>
        assert (Post : forall f' m' W', agree f1 f' [kCnt; kQt; kP] ->
          f' kCnt = Z.of_nat (length T + length (W0 ++ W')) -> f' kQt = Z.of_nat (length D + length (W0 ++ W')) ->
          seen_at lo R sa (mem_bytes m') (T ++ W0 ++ W') -> q_at qa (mem_bytes m') (map (fun z => z - lo) (D ++ W0 ++ W')) ->
          keep m' -> wfs (W0 ++ W') ->
          (forall z, In z W' -> exists i, bg <= i < bg + Z.of_nat (S c) /\ z = snd (rnth ez (Z.to_nat i))) ->
          (forall i, bg <= i < bg + Z.of_nat (S c) -> In (snd (rnth ez (Z.to_nat i))) (T ++ W0 ++ W')) ->
          wpx o MM run rest (mk_state (P ++ enc f') gg m') st PP BB) end.
      { intros f' m' W' Ag' Fc' Fq' Se' Qa' Kp' Wf' Hn' Hd'. do 5 stp. cbn [lbc]. split; [lia |].
        exists (fupd f' kJ ((bg + Z.of_nat c) * 16 + ep + 16)), m', W'. split; [reflexivity |].
        split; [unfold edge_ks; agr |]. split; [lia |]. split; [cbn [fupd Nat.eqb]; lia |].
        split; [cbn [fupd Nat.eqb]; exact Fc' |]. split; [cbn [fupd Nat.eqb]; exact Fq' |].
        auto 10. }
      stp.
      + (* unseen: mark and queue *)
        bools.
        assert (Nz : ~ In z (T ++ W0 ++ W)).
        { intros Hin. assert (E : existsb (Z.eqb z) (T ++ W0 ++ W) = true)
            by (apply existsb_exists; exists z; split; [exact Hin | apply Z.eqb_refl]). congruence. }
        assert (Wf2 : wfs (W0 ++ W ++ [z])).
        { destruct Wf as [N1 R1]. split.
          - rewrite (app_assoc W0 W [z]), (app_assoc T (W0 ++ W) [z]). apply nodup_snoc; [exact N1 | exact Nz].
          - intros x Hx. rewrite app_assoc in Hx. apply in_app_or in Hx as [Hx | [<- | []]]; [apply R1, Hx | exact Hz]. }
        assert (L1 : Z.of_nat (length (T ++ W0 ++ W ++ [z])) <= R).
        { apply (nodup_range_len lo); [lia | exact (proj1 Wf2) |].
          intros x Hx. apply in_app_or in Hx as [Hx | Hx]; [apply RT, Hx | apply (proj2 Wf2), Hx]. }
        rewrite !length_app in L1. cbn [length] in L1. rewrite !length_app in Fc, Fq.
        do 19 stp.
        change (le_bytes 1 1) with [x01].
        apply (Post _ _ (W ++ [z])).
        * unfold edge_ks. agr.
        * cbn [fupd Nat.eqb]. rewrite !length_app in *. cbn [length]. lia.
        * cbn [fupd Nat.eqb]. rewrite !length_app in *. cbn [length]. lia.
        * apply (seen_frame lo R sa) with (m := mem_bytes (wr m (Z.to_N (z - lo + sa) + 0) [x01])); [lia | lia | |].
          -- rewrite (app_assoc W0 W [z]), (app_assoc T (W0 ++ W) [z]).
             apply (seen_mark lo R sa); [lia | exact Se | exact Hz | reflexivity].
          -- intros x Hx. apply byte_wr_out. rewrite GirWasmProof.le_bytes_length. lia.
        * rewrite (app_assoc W0 W [z]), (app_assoc D (W0 ++ W) [z]), map_app. cbn [map].
          apply (q_push R sa qa); [lia | lia | lia | | lia | rewrite length_map, !length_app; lia].
          apply (q_frame qa (mem_bytes m)); [exact Qa | lia |].
          intros x Hx. apply byte_wr_out. cbn [length]. lia.
        * apply keep_wr; [apply keep_wr; [exact Kp | lia | cbn [length]; lia] | lia |].
          rewrite GirWasmProof.le_bytes_length. lia.
        * exact Wf2.
        * intros x Hx. apply in_app_or in Hx as [Hx | [<- | []]].
          -- destruct (Hn x Hx) as [i' [Hi' E]]. exists i'. split; [lia | exact E].
          -- exists i. split; [lia | reflexivity].
        * intros i' Hi'. rewrite (app_assoc W0 W [z]), (app_assoc T (W0 ++ W) [z]). apply in_or_app.
          destruct (Z.eq_dec i' i) as [->|Ni]; [right; left; reflexivity |]. left. apply Hd. lia.
      + bools. stp.
        apply (Post _ m W); [intros ? ?; reflexivity | exact Fc | exact Fq | exact Se | exact Qa | exact Kp | exact Wf | |].
        * intros x Hx. destruct (Hn x Hx) as [i' [Hi' E]]. exists i'. split; [lia | exact E].
        * intros i' Hi'. destruct (Z.eq_dec i' i) as [->|Ni]; [| apply Hd; lia].
          apply existsb_exists in H0 as [x [Hx Ex]]. apply Z.eqb_eq in Ex. subst x. exact Hx.
    - (* done *)
      bools. cbn [lbc]. exists f, m, W. split; [reflexivity |]. split; [exact Ag |].
      assert (E : bg + Z.of_nat c = en) by lia. rewrite E in Hn, Hd. auto 10.
  Qed.

  Lemma edge_ok : forall F m rest st Q B, fb kJ = bg * 16 + ep ->
    fb kCnt = Z.of_nat (length T + length W0) -> fb kQt = Z.of_nat (length D + length W0) ->
    seen_at lo R sa (mem_bytes m) (T ++ W0) -> q_at qa (mem_bytes m) (map (fun z => z - lo) (D ++ W0)) ->
    keep m -> wfs W0 -> (Z.to_nat (en - bg) <= F)%nat ->
    (forall s', ESQ s' -> wpx False M (exec F M) rest s' st Q B) ->
    wpx False M (exec F M) (IBlock None [ILoop None (edge_body (length P))] :: rest) (mk_state (P ++ enc fb) g m) st Q B.
  Proof.
    intros F m rest st Q B Fj Fc Fq Se Qa Kp Wf HF K.
    eapply (wpx_loop_total_count M _ ESI ESQ 0 (Z.to_nat (en - bg)) F 0); [| | lia | exact K].
    - intros F' j' s' _ HI. apply edge_body_ok. exact HI.
    - exists fb, m, []. rewrite !app_nil_r. split; [reflexivity |]. split; [intros ? ?; reflexivity |].
      split; [lia |]. split; [lia |]. split; [exact Fc |]. split; [exact Fq |].
      split; [exact Se |]. split; [exact Qa |]. split; [exact Kp |]. split; [exact Wf |].
      split; [intros z [] |]. intros i Hi. lia.
  Qed.
End Edge.
