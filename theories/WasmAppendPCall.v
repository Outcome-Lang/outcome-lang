(** * WasmAppendPCall: [WasmAppendP.f_append_p] meets [GirWasm.inst_ok] and
    [GirWasmLibFoot.inst_okF] for [PAppend]

    The arguments as the pieces see them ([pok]: a string's address and
    length in the parameters and its bytes below the arena top, a number's
    i64, a boolean's i32), the pieces in order ([pieces_run]), the
    reservation and the start ([pre_run]: in place or copied), then the
    call ([append_call]): a trap, or the accumulator's bytes then the
    pieces' at the result, the arena top past them, nothing below the old
    top changed, the result in place of the accumulator or above the old
    top. [append_inst], [append_instF] are the library obligations. *)

From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Gir WasmSub GirWasm GirWasmBench WasmPrims WasmArena WasmShow WasmEscape.
From OC Require Import WasmBridge GirWasmSim GirWasmFoot GirWasmFootCons GirWasmLibFoot.
From OC Require GirWasmAlloc.
From OC Require Import WasmAppendP WasmAppendPRun WasmAppendPShow.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Arguments *)

Lemma rflats_shape : forall m lim ts ws vs, rflats m lim ts ws vs -> map typeof ws = flat_map flat ts.
Proof.
  induction ts as [|t ts IH]; intros ws vs H; destruct vs as [|v vs]; cbn [rflats] in H; try contradiction.
  - subst. reflexivity.
  - destruct H as [H1 H2]. rewrite <- (firstn_skipn (List.length (flat t)) ws), map_app. cbn [flat_map].
    rewrite (rflat_shape _ _ _ _ _ H1), (IH _ _ H2). reflexivity.
Qed.

Lemma args_ok_typeof : forall ws, args_ok (map typeof ws) ws = true.
Proof. induction ws as [|w ws IH]; [reflexivity |]. cbn [map args_ok]. rewrite IH. destruct w; reflexivity. Qed.

Lemma rflats_len : forall m lim ts ws vs, rflats m lim ts ws vs -> List.length ws = List.length (flat_map flat ts).
Proof. intros m lim ts ws vs H. rewrite <- (rflats_shape _ _ _ _ _ H), length_map. reflexivity. Qed.

Lemma arg_at : forall m lim ats ws args pre, rflats m lim ats ws args ->
  forall a t, nth_error ats a = Some t -> exists v, nth_error args a = Some v /\
    rflat m lim t (firstn (nflat t) (skipn (nth a (arg_offs (List.length pre) ats) O) (pre ++ ws))) v.
Proof.
  induction ats as [|t0 ats IH]; intros ws args pre H a t Ha; [destruct a; discriminate |].
  destruct args as [|v0 args]; cbn [rflats] in H; [contradiction |]. destruct H as [H1 H2].
  destruct a as [|a]; cbn [nth_error arg_offs nth] in Ha |- *.
  - injection Ha as <-. exists v0. split; [reflexivity |].
    rewrite skipn_app, Nat.sub_diag, skipn_all. cbn [List.app]. exact H1.
  - pose proof (rflat_length _ _ _ _ _ H1) as L1. rewrite length_firstn in L1.
    destruct (IH (skipn (List.length (flat t0)) ws) args (pre ++ firstn (List.length (flat t0)) ws) H2 a t Ha)
      as [v [E R]].
    exists v. split; [exact E |].
    rewrite length_app, length_firstn, L1, <- app_assoc, firstn_skipn in R.
    replace (Nat.min (List.length (flat t0)) (List.length ws)) with (nflat t0) in R by (unfold nflat in *; lia).
    exact R.
Qed.

Lemma fs_nth2 : forall (l : list val) o x y, firstn 2 (skipn o l) = [x; y] ->
  nth_error l o = Some x /\ nth_error l (S o) = Some y.
Proof.
  induction l as [|z l IH]; intros o x y H.
  - rewrite skipn_nil in H. discriminate.
  - destruct o as [|o]; cbn [skipn] in H.
    + destruct l as [|z' l]; cbn in H; [discriminate |]. injection H as -> ->. split; reflexivity.
    + exact (IH o x y H).
Qed.

Lemma fs_nth1 : forall (l : list val) o x, firstn 1 (skipn o l) = [x] -> nth_error l o = Some x.
Proof.
  induction l as [|z l IH]; intros o x H.
  - rewrite skipn_nil in H. discriminate.
  - destruct o as [|o]; cbn [skipn] in H.
    + cbn in H. injection H as ->. reflexivity.
    + exact (IH o x H).
Qed.

(** What a piece needs of its argument. *)
Definition pok (P : list val) (m : mem) (hp : Z) (pa : nat -> nat) (args : list gv) (p : rpiece) : Prop :=
  match p with
  | RLit _ => True
  | RStr a | REsc a =>
      exists ptr s, nth_error args a = Some (GS s) /\ nth_error P (pa a) = Some (V32 ptr) /\
        nth_error P (S (pa a)) = Some (V32 (Z.of_nat (String.length s))) /\
        bytes_at m ptr (list_byte_of_string s) /\ ptr + Z.of_nat (String.length s) <= hp
  | RShow a => exists z, nth_error args a = Some (GI z) /\ nth_error P (pa a) = Some (V64 (wrap I64 z)) /\ in_range z = true
  | RIf a _ _ => exists b : bool, nth_error args a = Some (GB b) /\ nth_error P (pa a) = Some (V32 (if b then 1 else 0))
  end.

Lemma pok_str_wrote : forall m m' d bs (ptr : Z) s hp, bytes_at m ptr (list_byte_of_string s) ->
  ptr + Z.of_nat (String.length s) <= hp -> wrote m m' d bs -> hp <= d -> bytes_at m' ptr (list_byte_of_string s).
Proof.
  intros m m' d bs ptr s hp B L W Hd. pose proof B as [B0 _].
  apply (bytes_at_wrote m m' d bs ptr _ W); [lia | rewrite list_byte_of_string_length; lia | exact B].
Qed.

Lemma pok_wrote : forall P m m' hp pa args p d bs, pok P m hp pa args p -> wrote m m' d bs -> hp <= d ->
  pok P m' hp pa args p.
Proof.
  intros P m m' hp pa args p d bs H W Hd. destruct p; cbn [pok] in *; try exact H.
  - destruct H as [ptr [s [E1 [E2 [E3 [B L]]]]]]. exists ptr, s. repeat (split; [assumption |]).
    split; [apply (pok_str_wrote m m' d bs ptr s hp); assumption | exact L].
  - destruct H as [ptr [s [E1 [E2 [E3 [B L]]]]]]. exists ptr, s. repeat (split; [assumption |]).
    split; [apply (pok_str_wrote m m' d bs ptr s hp); assumption | exact L].
Qed.

Lemma pok_str_same : forall m m' (ptr : Z) s hp, bytes_at m ptr (list_byte_of_string s) ->
  ptr + Z.of_nat (String.length s) <= hp ->
  (forall x, (x < Z.to_N hp)%N -> mem_bytes m' x = mem_bytes m x) -> hp <= Z.of_N (mem_size m') ->
  bytes_at m' ptr (list_byte_of_string s).
Proof.
  intros m m' ptr s hp [B0 [B1 [B2 B3]]] L Hs Hz. rewrite list_byte_of_string_length in *.
  unfold bytes_at. rewrite list_byte_of_string_length.
  split; [lia |]. split; [lia |]. split; [lia |].
  intros j Hj. rewrite ?list_byte_of_string_length in Hj. rewrite Hs by lia.
  apply B3. rewrite ?list_byte_of_string_length. exact Hj.
Qed.

(** Bytes below [hp] stay; the memory is no smaller. *)
Lemma pok_same : forall P m m' hp pa args p, pok P m hp pa args p ->
  (forall x, (x < Z.to_N hp)%N -> mem_bytes m' x = mem_bytes m x) -> hp <= Z.of_N (mem_size m') ->
  pok P m' hp pa args p.
Proof.
  intros P m m' hp pa args p H Hs Hz. destruct p; cbn [pok] in *; try exact H.
  - destruct H as [ptr [s [E1 [E2 [E3 [B L]]]]]]. exists ptr, s. repeat (split; [assumption |]).
    split; [apply (pok_str_same m m' ptr s hp); assumption | exact L].
  - destruct H as [ptr [s [E1 [E2 [E3 [B L]]]]]]. exists ptr, s. repeat (split; [assumption |]).
    split; [apply (pok_str_same m m' ptr s hp); assumption | exact L].
Qed.

Lemma rflat_YB : forall m lim ws v, rflat m lim YB ws v -> exists b : bool, ws = [V32 (if b then 1 else 0)] /\ v = GB b.
Proof.
  intros m lim ws v H. destruct ws as [|[z|z] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  subst. exists b. split; reflexivity.
Qed.

(** The pieces' arguments, from the call's. *)
Lemma pok_of : forall m hp ats ws args accp accl p,
  (Z.of_N hp <= Z.of_N (mem_size m))%Z -> (hp < 2 ^ 32)%N ->
  rflats (mem_bytes m) hp ats ws args -> piece_ty ats p = true ->
  pok ([V32 accp; V32 accl] ++ ws) m (Z.of_N hp) (fun a => nth a (arg_offs 2 ats) O) args p.
Proof.
  intros m hp ats ws args accp accl p Hs H32 H Hp.
  pose proof (arg_at (mem_bytes m) hp ats ws args [V32 accp; V32 accl] H) as A. cbn [List.length] in A.
  destruct p as [s0 | a | a | a | a s1 s2]; cbn [piece_ty pok] in Hp |- *; try exact I.
  - destruct (nth_error ats a) as [[] |] eqn:E; try discriminate.
    destruct (A a YS E) as [v [Ev R]]. destruct (rflat_YS _ _ _ _ R) as [ptr [s [Ew [-> [Pp Sa]]]]].
    apply fs_nth2 in Ew as [N1 N2]. exists ptr, s. split; [exact Ev | split; [exact N1 | split; [exact N2 | split]]].
    + rewrite <- (Z2N.id ptr) by lia. apply (str_at_bytes _ hp); [lia | exact H32 | exact Sa].
    + destruct Sa as [I _]. unfold inb in I. lia.
  - destruct (nth_error ats a) as [[] |] eqn:E; try discriminate.
    destruct (A a YI E) as [v [Ev R]]. destruct (rflat_YI _ _ _ _ R) as [z [Ew [-> Rz]]].
    apply fs_nth1 in Ew. exists z. repeat split; assumption.
  - destruct (nth_error ats a) as [[] |] eqn:E; try discriminate.
    destruct (A a YS E) as [v [Ev R]]. destruct (rflat_YS _ _ _ _ R) as [ptr [s [Ew [-> [Pp Sa]]]]].
    apply fs_nth2 in Ew as [N1 N2]. exists ptr, s. split; [exact Ev | split; [exact N1 | split; [exact N2 | split]]].
    + rewrite <- (Z2N.id ptr) by lia. apply (str_at_bytes _ hp); [lia | exact H32 | exact Sa].
    + destruct Sa as [I _]. unfold inb in I. lia.
  - destruct (nth_error ats a) as [[] |] eqn:E; try discriminate.
    destruct (A a YB E) as [v [Ev R]]. destruct (rflat_YB _ _ _ _ R) as [b [Ew ->]].
    apply fs_nth1 in Ew. exists b. split; assumption.
Qed.

(** ** The pieces *)

(** A piece's reservation. *)
Definition presv (args : list gv) (p : rpiece) : Z :=
  match p with
  | RStr a => match nth_error args a with Some (GS s) => Z.of_nat (String.length s) | _ => 0 end
  | REsc a => match nth_error args a with Some (GS s) => 6 * Z.of_nat (String.length s) | _ => 0 end
  | _ => lit_max p
  end.

Definition psum (args : list gv) (ps : list rpiece) : Z := fold_right Z.add 0 (map (presv args) ps).

Lemma presv_nonneg : forall args p, 0 <= presv args p.
Proof.
  intros args p. destruct p; cbn [presv lit_max]; try lia;
    try (destruct (nth_error args a) as [[] |]; lia).
Qed.

Lemma show_int_len : forall z, in_range z = true -> (String.length (show_int z) <= 20)%nat.
Proof.
  intros z Hr. pose proof (in_range_62 z Hr) as Hz. rewrite <- list_byte_of_string_length, show_int_digits by lia.
  rewrite length_app, length_map. pose proof (dd_len_le 18 (Z.abs z)).
  destruct (z <? 0); cbn [List.length]; lia.
Qed.

Lemma escape_len : forall s, (String.length (escape s) <= 6 * String.length s)%nat.
Proof.
  intros s. rewrite <- !list_byte_of_string_length, escape_bytes, <- outp_all. apply outp_len_le.
Qed.

Lemma piece_len : forall P m hp pa args p s, pok P m hp pa args p -> piece args p = Some s ->
  Z.of_nat (String.length s) <= presv args p.
Proof.
  intros P m hp pa args p s H E. destruct p as [s0 | a | a | a | a s1 s2]; cbn [pok piece presv lit_max] in *.
  - injection E as <-. lia.
  - destruct H as [ptr [s' [E1 _]]]. rewrite E1 in E |- *. injection E as <-. lia.
  - destruct H as [z [E1 [_ R]]]. rewrite E1 in E. injection E as <-. pose proof (show_int_len z R). lia.
  - destruct H as [ptr [s' [E1 _]]]. rewrite E1 in E |- *. injection E as <-. pose proof (escape_len s'). lia.
  - destruct H as [b [E1 _]]. rewrite E1 in E. injection E as <-. destruct b; lia.
Qed.

Section Pieces.
  Variable M : wmodule.

  Lemma piece_run : forall F P pa args p w base d x t cnt q i ch gs m hp s,
    pok P m hp pa args p -> piece args p = Some s -> hp <= d -> 0 <= hp ->
    d + presv args p <= Z.of_N (mem_size m) -> d + presv args p < 2 ^ 32 -> (Z.to_nat hp + 20 <= F)%nat ->
    pdone (seq (step M (exec F M)) (ap_piece (List.length P) pa p) (mk_state (P ++ SL w base d x t cnt q i ch) gs m) [])
      P w base d gs m (list_byte_of_string s).
  Proof.
    intros F P pa args p w base d x t cnt q i ch gs m hp s H E Hd Hhp Hs H32 HF.
    destruct p as [s0 | a | a | a | a s1 s2]; cbn [pok piece presv lit_max ap_piece] in *.
    - injection E as <-. apply lit_piece; lia.
    - destruct H as [ptr [s' [E1 [E2 [E3 [B L]]]]]]. rewrite E1 in E, Hs, H32. injection E as <-.
      apply (str_piece M _ (pa a) ptr s' P); try assumption; lia.
    - destruct H as [z [E1 [E2 R]]]. rewrite E1 in E. injection E as <-.
      apply (show_piece M F P (pa a) z); try assumption; lia.
    - destruct H as [ptr [s' [E1 [E2 [E3 [B L]]]]]]. rewrite E1 in E, Hs, H32. injection E as <-.
      pose proof B as [B0 _].
      apply (esc_piece M F P (pa a) ptr s'); try assumption; lia.
    - destruct H as [b [E1 E2]]. rewrite E1 in E. injection E as <-.
      apply (if_piece M _ (pa a) b s1 s2 P); try assumption; lia.
  Qed.

  Lemma pieces_run : forall ps F P pa args w base d x t cnt q i ch gs m hp out,
    Forall (pok P m hp pa args) ps -> render args ps = Some out -> hp <= d -> 0 <= hp ->
    d + psum args ps <= Z.of_N (mem_size m) -> d + psum args ps < 2 ^ 32 -> (Z.to_nat hp + 20 <= F)%nat ->
    pdone (seq (step M (exec F M)) (flat_map (ap_piece (List.length P) pa) ps) (mk_state (P ++ SL w base d x t cnt q i ch) gs m) [])
      P w base d gs m (list_byte_of_string out).
  Proof.
    induction ps as [|p ps IH]; intros F P pa args w base d x t cnt q i ch gs m hp out Hok Hr Hd Hhp Hs H32 HF.
    - injection Hr as <-. exists x, t, cnt, q, i, ch, m. cbn [flat_map seq list_byte_of_string List.length].
      rewrite Z.add_0_r. split; [reflexivity | apply wrote_nil].
    - inversion Hok as [|? ? Hp Hps]; subst. cbn [render] in Hr.
      destruct (piece args p) as [sx |] eqn:Ep; [| discriminate].
      destruct (render args ps) as [sy |] eqn:Er; [| discriminate]. injection Hr as <-.
      cbn [psum fold_right map] in Hs, H32. fold (psum args ps) in Hs, H32.
      pose proof (presv_nonneg args p). pose proof (piece_len P m hp pa args p sx Hp Ep) as Lx.
      assert (Ps : 0 <= psum args ps).
      { clear. induction ps as [|p ps IH]; cbn [psum fold_right map]; [lia |]. fold (psum args ps). pose proof (presv_nonneg args p). lia. }
      cbn [flat_map]. rewrite seq_app.
      destruct (piece_run F P pa args p w base d x t cnt q i ch gs m hp sx Hp Ep Hd Hhp ltac:(lia) ltac:(lia) HF)
        as [x1 [t1 [c1 [q1 [i1 [h1 [m1 [E1 W1]]]]]]]].
      rewrite E1. rewrite list_byte_of_string_length.
      assert (Sz : mem_size m1 = mem_size m) by exact (wrote_size _ _ _ _ W1).
      destruct (IH F P pa args w base (d + Z.of_nat (String.length sx)) x1 t1 c1 q1 i1 h1 gs m1 hp sy)
        as [x2 [t2 [c2 [q2 [i2 [h2 [m2 [E2 W2]]]]]]]]; try lia.
      { apply Forall_forall. intros p' Hp'. apply (pok_wrote P m m1 hp pa args p' d (list_byte_of_string sx)).
        - exact (proj1 (Forall_forall _ _) Hps p' Hp').
        - exact W1.
        - exact Hd. }
      { exact Er. }
      rewrite E2. exists x2, t2, c2, q2, i2, h2, m2.
      rewrite list_byte_of_string_app, length_app, Nat2Z.inj_add, Z.add_assoc, !list_byte_of_string_length.
      split; [reflexivity |].
      apply wrote_app with m1; [lia | exact W1 |].
      rewrite list_byte_of_string_length. exact W2.
  Qed.
End Pieces.

(** ** The reservation and the start *)

Definition dynv (args : list gv) (p : rpiece) : Z :=
  match p with
  | RStr a => match nth_error args a with Some (GS s) => Z.of_nat (String.length s) | _ => 0 end
  | REsc a => match nth_error args a with Some (GS s) => 6 * Z.of_nat (String.length s) | _ => 0 end
  | _ => 0
  end.

Definition dsum (args : list gv) (ps : list rpiece) : Z := fold_right Z.add 0 (map (dynv args) ps).

Lemma psum_split : forall args ps, psum args ps = ap_lits ps + dsum args ps.
Proof.
  intros args ps. induction ps as [|p ps IH]; [reflexivity |].
  unfold psum, ap_lits, dsum in *. cbn [map fold_right]. rewrite IH.
  destruct p; cbn [presv dynv lit_max]; lia.
Qed.

Lemma ap_lits_nonneg : forall ps, 0 <= ap_lits ps.
Proof.
  induction ps as [|p ps IH]; [unfold ap_lits; cbn; lia |]. unfold ap_lits in *. cbn [map fold_right].
  destruct p; cbn [lit_max]; lia.
Qed.

Lemma dynv_bound : forall P m hp pa args p, pok P m hp pa args p -> hp < 2 ^ 32 -> 0 <= dynv args p <= 6 * 2 ^ 32.
Proof.
  intros P m hp pa args p H Hh. destruct p; cbn [pok dynv] in *; try lia;
    destruct H as [ptr [s [E1 [_ [_ [B L]]]]]]; rewrite E1; destruct B as [B0 _]; lia.
Qed.

Lemma dsum_bound : forall P m hp pa args ps, Forall (pok P m hp pa args) ps -> hp < 2 ^ 32 ->
  0 <= dsum args ps <= 6 * 2 ^ 32 * Z.of_nat (List.length ps).
Proof.
  intros P m hp pa args ps H Hh. induction H as [|p ps Hp Hps IH]; [unfold dsum; cbn; lia |].
  unfold dsum in *. cbn [map fold_right List.length]. pose proof (dynv_bound P m hp pa args p Hp Hh). lia.
Qed.

Section Pre.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome).

  Lemma dyn_run : forall ps P pa args m0 hp S gs m c,
    Forall (pok P m0 hp pa args) ps -> hp < 2 ^ 32 -> 0 <= c -> c + 6 * 2 ^ 32 * Z.of_nat (List.length ps) < 2 ^ 63 ->
    seq (step M run) (flat_map (ap_dyn pa) ps) (mk_state (P ++ S) gs m) [V64 c] =
      ONormal (mk_state (P ++ S) gs m) [V64 (c + dsum args ps)].
  Proof.
    induction ps as [|p ps IH]; intros P pa args m0 hp S gs m c Hok Hh Hc Hb.
    - cbn [flat_map seq]. unfold dsum. cbn. rewrite Z.add_0_r. reflexivity.
    - inversion Hok as [|? ? Hp Hps]; subst. cbn [flat_map List.length] in *. rewrite seq_app.
      pose proof (dynv_bound P m0 hp pa args p Hp Hh) as Db.
      unfold dsum. cbn [map fold_right]. fold (dsum args ps).
      assert (Wc : wrap I64 c = c) by (apply wrap_small64; lia).
      destruct p as [s0 | a | a | a | a s1 s2]; cbn [ap_dyn dynv pok] in *.
      + cbn [seq]. rewrite (IH P pa args m0 hp S gs m c Hps Hh Hc ltac:(lia)). match goal with |- ONormal _ [V64 ?x] = ONormal _ [V64 ?y] => replace y with x by lia; reflexivity end.
      + destruct Hp as [ptr [s [E1 [E2 [E3 [[B0 _] L]]]]]]. rewrite E1 in Db |- *.
        set (l := Z.of_nat (String.length s)) in *.
        assert (Wl : wrap I32 l = l) by (apply wrap_small; lia).
        assert (Wl64 : wrap I64 l = l) by (apply wrap_small64; lia).
        assert (Wcl : wrap I64 (c + l) = c + l) by (apply wrap_small64; lia).
        unfold get. ap_red.
        rewrite (IH P pa args m0 hp S gs m (c + l) Hps Hh ltac:(lia) ltac:(lia)). match goal with |- ONormal _ [V64 ?x] = ONormal _ [V64 ?y] => replace y with x by lia; reflexivity end.
      + cbn [seq]. rewrite (IH P pa args m0 hp S gs m c Hps Hh Hc ltac:(lia)). match goal with |- ONormal _ [V64 ?x] = ONormal _ [V64 ?y] => replace y with x by lia; reflexivity end.
      + destruct Hp as [ptr [s [E1 [E2 [E3 [[B0 _] L]]]]]]. rewrite E1 in Db |- *.
        set (l := Z.of_nat (String.length s)) in *.
        assert (Wl : wrap I32 l = l) by (apply wrap_small; lia).
        assert (Wl64 : wrap I64 l = l) by (apply wrap_small64; lia).
        assert (W6 : wrap I64 6 = 6) by reflexivity.
        assert (Wl6 : wrap I64 (l * 6) = l * 6) by (apply wrap_small64; lia).
        assert (Wcl : wrap I64 (c + l * 6) = c + l * 6) by (apply wrap_small64; lia).
        unfold get, i64. ap_red.
        rewrite (IH P pa args m0 hp S gs m (c + l * 6) Hps Hh ltac:(lia) ltac:(lia)). match goal with |- ONormal _ [V64 ?x] = ONormal _ [V64 ?y] => replace y with x by lia; reflexivity end.
      + cbn [seq]. rewrite (IH P pa args m0 hp S gs m c Hps Hh Hc ltac:(lia)). match goal with |- ONormal _ [V64 ?x] = ONormal _ [V64 ?y] => replace y with x by lia; reflexivity end.
  Qed.
End Pre.

(** After the start: the cursor [d] past the accumulator's bytes [A] at
    [base], the reservation's room after it, nothing below the old top
    changed, the result in place or above the old top. *)
Definition pre_ok (m0 : mem) (hp accp : Z) (A : list byte) (W base d : Z) (m2 : mem) : Prop :=
  d = base + Z.of_nat (List.length A) /\ hp <= d /\ d + W <= Z.of_N (mem_size m2) /\ d + W < 2 ^ 32 /\
  (mem_pages m2 <= max_pages)%N /\ (mem_size m0 <= mem_size m2)%N /\
  (forall x, (x < Z.to_N hp)%N -> mem_bytes m2 x = mem_bytes m0 x) /\ bytes_at m2 base A /\
  ((base = accp /\ accp + Z.of_nat (List.length A) = hp) \/ hp <= base).

Lemma mem_size_max : forall m, (mem_pages m <= max_pages)%N -> Z.of_N (mem_size m) <= 2 ^ 32.
Proof. intros m H. unfold mem_size, page_size, max_pages in *. lia. Qed.

Lemma pre_run : forall M F P pa ps args accp A hp g' m,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
  nth_error P 0 = Some (V32 accp) -> nth_error P 1 = Some (V32 (Z.of_nat (List.length A))) ->
  bytes_at m accp A -> accp + Z.of_nat (List.length A) <= hp ->
  arena (V32 hp :: g') m (Z.to_N hp) -> 0 <= hp ->
  Forall (pok P m hp pa args) ps -> Z.of_nat (List.length ps) < 2 ^ 20 -> ap_lits ps < 2 ^ 31 -> (1 <= F)%nat ->
  seq (step M (exec F M)) (ap_pre (List.length P) pa ps) (mk_state (P ++ SL 0 0 0 0 0 0 0 0 0) (V32 hp :: g') m) [] = OTrap \/
  exists g0 base d m2,
    seq (step M (exec F M)) (ap_pre (List.length P) pa ps) (mk_state (P ++ SL 0 0 0 0 0 0 0 0 0) (V32 hp :: g') m) [] =
      ONormal (mk_state (P ++ SL (psum args ps) base d 0 0 0 0 0 0) (V32 g0 :: g') m2) [] /\
    pre_ok m hp accp A (psum args ps) base d m2.
Proof.
  intros M F P pa ps args accp A hp g' m Halloc Ha Hl HA HAh Har Hhp Hok Hn Hlit HF.
  pose proof Har as Har0. destruct Har0 as [g1 [Eg [Hle [H8 [H32 Hpg]]]]].
  injection Eg as _ <-.
  pose proof HA as [A0 [A1 [A2 A3]]].
  pose proof (mem_size_max m Hpg) as Hms.
  pose proof (ap_lits_nonneg ps) as Hl0.
  pose proof (dsum_bound P m hp pa args ps Hok ltac:(lia)) as Hd.
  set (la := Z.of_nat (List.length A)) in *.
  unfold ap_pre. rewrite seq_app.
  assert (Wl : wrap I64 (ap_lits ps) = ap_lits ps) by (apply wrap_small64; lia).
  cbn [seq step exec_basic mkval i64]. rewrite Wl. rewrite seq_app.
  rewrite (dyn_run M (exec F M) ps P pa args m hp _ (V32 hp :: g') m (ap_lits ps) Hok ltac:(lia) Hl0 ltac:(lia)).
  cbv iota beta. rewrite <- psum_split.
  pose proof (psum_split args ps) as PS. set (W := psum args ps) in *.
  remember (ICall 0) as CALL eqn:HC.
  assert (WW : wrap I64 W = W) by (apply wrap_small64; lia).
  assert (Wla : wrap I32 la = la) by (apply wrap_small; lia).
  assert (Wla64 : wrap I64 la = la) by (apply wrap_small64; lia).
  assert (WWla : wrap I64 (W + la) = W + la) by (apply wrap_small64; lia).
  assert (WlaW : wrap I64 (la + W) = la + W) by (apply wrap_small64; lia).
  assert (W31 : wrap I64 (2 ^ 31) = 2 ^ 31) by reflexivity.
  assert (Wacc : wrap I32 accp = accp) by (apply wrap_small; lia).
  assert (Wacl : wrap I32 (accp + la) = accp + la) by (apply wrap_small; lia).
  assert (Whp : wrap I32 hp = hp) by (apply wrap_small; lia).
  assert (Whp64 : wrap I64 hp = hp) by (apply wrap_small64; lia).
  assert (WhW : wrap I64 (hp + W) = hp + W) by (apply wrap_small64; lia).
  assert (Wpg : wrap I32 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m)) by (apply wrap_small; unfold max_pages in Hpg; lia).
  assert (Wpg64 : wrap I64 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m)) by (apply wrap_small64; unfold max_pages in Hpg; lia).
  assert (W16 : wrap I64 16 = 16) by reflexivity.
  assert (Wsh : wrap I64 (Z.shiftl (Z.of_N (mem_pages m)) (16 mod width I64)) = Z.of_N (mem_size m)).
  { change (16 mod width I64) with 16. rewrite Z.shiftl_mul_pow2 by lia. unfold mem_size, page_size in *.
    rewrite wrap_small64; unfold max_pages in Hpg; lia. }
  unfold set, get, add32, i64, i32, sub32. ap_red.
  destruct (Z.leb_spec (2 ^ 31) (W + la)) as [Big|Small]; ap_red.
  { left. reflexivity. }
  assert (WW32 : wrap I32 W = W) by (apply wrap_small; lia).
  assert (WlaW32 : wrap I32 (la + W) = la + W) by (apply wrap_small; lia).
  destruct (Z.eqb_spec (accp + la) hp) as [Eq|Ne]; ap_red.
  - (* in place *)
    destruct (Z.leb_spec (Z.of_N (mem_size m)) (hp + W)) as [Grow|NoGrow]; ap_red.
    + subst CALL.
      match goal with |- context [step M (exec F M) (ICall 0) ?s1 [V32 W]] =>
        pose proof (GirWasmAlloc.alloc_spec M F s1 W [] (Z.to_N hp) Halloc ltac:(exact Har) ltac:(lia)) as AS;
        pose proof (GirWasmAlloc.alloc_fuel M F s1 W [] Halloc ltac:(lia)) as AF;
        destruct (step M (exec F M) (ICall 0) s1 [V32 W]) as [s' st' | | | |] eqn:EA end;
        try contradiction; [| left; reflexivity].
      destruct AS as [Est [Hloc [Har' [Htl [Hsame Hsz]]]]].
      destruct s' as [l' gl' m']. cbn [s_locals s_globals s_mem] in *. subst st' l'.
      destruct Har' as [g2 [Eg2 [Hle2 [H82 [H322 Hpg2]]]]]. subst gl'. cbn [tl] in Htl. subst g2.
      ap_red. right. eexists _, accp, hp, m'. split; [reflexivity |].
      unfold pre_ok. split; [lia |]. split; [lia |]. split; [lia |]. split; [lia |]. split; [exact Hpg2 |].
      split; [exact Hsz |]. split; [intros x Hx; apply Hsame; lia |].
      split; [| left; split; [reflexivity | exact Eq]].
      split; [lia |]. split; [lia |]. split; [lia |].
      intros j Hj. rewrite Hsame by lia. apply A3. exact Hj.
    + right. exists hp, accp, hp, m. split; [reflexivity |].
      unfold pre_ok. split; [lia |]. split; [lia |]. split; [lia |]. split; [lia |]. split; [exact Hpg |].
      split; [lia |]. split; [intros x Hx; reflexivity |]. split; [exact HA |]. left. split; [reflexivity | exact Eq].
  - (* copied *)
    subst CALL.
    match goal with |- context [step M (exec F M) (ICall 0) ?s1 [V32 (la + W)]] =>
      pose proof (GirWasmAlloc.alloc_spec M F s1 (la + W) [] (Z.to_N hp) Halloc ltac:(exact Har) ltac:(lia)) as AS;
      pose proof (GirWasmAlloc.alloc_fuel M F s1 (la + W) [] Halloc ltac:(lia)) as AF;
      destruct (step M (exec F M) (ICall 0) s1 [V32 (la + W)]) as [s' st' | | | |] eqn:EA end;
      try contradiction; [| left; reflexivity].
    destruct AS as [Est [Hloc [Har' [Htl [Hsame Hsz]]]]].
    destruct s' as [l' gl' m']. cbn [s_locals s_globals s_mem] in *. subst st' l'.
    destruct Har' as [g2 [Eg2 [Hle2 [H82 [H322 Hpg2]]]]]. subst gl'. cbn [tl] in Htl. subst g2.
    rewrite Z2N.id in * by lia.
    assert (Whla : wrap I32 (hp + la) = hp + la) by (apply wrap_small; lia).
    assert (Ib : in_bounds m' (Z.to_N hp) (Z.to_N la) && in_bounds m' (Z.to_N accp) (Z.to_N la) = true)
      by (apply andb_true_iff; split; unfold in_bounds; apply N.leb_le; lia).
    ap_red. rewrite Ib. ap_red.
    right. eexists _, hp, (hp + la), (mk_mem (copy_bytes (mem_bytes m') (Z.to_N hp) (Z.to_N accp) (Z.to_N la)) (mem_pages m')).
    split; [reflexivity |].
    assert (Sz2 : mem_size (mk_mem (copy_bytes (mem_bytes m') (Z.to_N hp) (Z.to_N accp) (Z.to_N la)) (mem_pages m')) = mem_size m')
      by reflexivity.
    unfold pre_ok. rewrite Sz2. repeat split; try lia; try exact Hpg2.
    + intros x Hx. cbn [mem_bytes]. unfold copy_bytes.
      destruct (N.leb_spec (Z.to_N hp) x); cbn [andb]; [lia |]. apply Hsame. lia.
    + intros j Hj. cbn [mem_bytes]. unfold copy_bytes.
      destruct (N.leb_spec (Z.to_N hp) (Z.to_N hp + N.of_nat j)); destruct (N.ltb_spec (Z.to_N hp + N.of_nat j) (Z.to_N hp + Z.to_N la));
        cbn [andb]; try lia.
      rewrite Hsame by lia. replace (Z.to_N accp + (Z.to_N hp + N.of_nat j - Z.to_N hp))%N with (Z.to_N accp + N.of_nat j)%N by lia.
      apply A3. exact Hj.
Qed.

(** ** The call *)

Lemma call_enter : forall M F k fn s ws st,
  nth_error (wm_funcs M) k = Some fn -> List.length (fn_params fn) = List.length ws -> args_ok (fn_params fn) ws = true ->
  step M (exec F M) (ICall k) s (rev ws ++ st) =
    call_out s (List.length (fn_results fn)) st
      (exec F M (fn_body fn) (mk_state (ws ++ map default_val (fn_locals fn)) (s_globals s) (s_mem s)) []).
Proof.
  intros M F k fn s ws st Hk Hl Ha. cbn [step]. rewrite Hk. cbv zeta. rewrite Hl.
  replace (Nat.leb (List.length ws) (List.length (rev ws ++ st))) with true
    by (symmetry; apply Nat.leb_le; rewrite length_app, length_rev; lia).
  rewrite firstn_app, length_rev, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by (rewrite length_rev; lia).
  rewrite rev_involutive, Ha.
  rewrite skipn_app, length_rev, Nat.sub_diag, skipn_O, skipn_all2 by (rewrite length_rev; lia).
  reflexivity.
Qed.

Lemma render_some : forall P m hp pa args ps, Forall (pok P m hp pa args) ps -> exists out, render args ps = Some out.
Proof.
  intros P m hp pa args ps H. induction H as [|p ps Hp Hps [out IH]]; [exists EmptyString; reflexivity |].
  cbn [render]. rewrite IH.
  destruct p as [s0 | a | a | a | a s1 s2]; cbn [pok piece] in *.
  - eexists. reflexivity.
  - destruct Hp as [ptr [s [E1 _]]]. rewrite E1. eexists. reflexivity.
  - destruct Hp as [z [E1 _]]. rewrite E1. eexists. reflexivity.
  - destruct Hp as [ptr [s [E1 _]]]. rewrite E1. eexists. reflexivity.
  - destruct Hp as [b [E1 _]]. rewrite E1. eexists. reflexivity.
Qed.

Lemma forallb_Forall' : forall {A} (f : A -> bool) (P : A -> Prop) l, forallb f l = true ->
  (forall x, f x = true -> P x) -> Forall P l.
Proof.
  intros A f P l H HP. apply Forall_forall. intros x Hx. apply HP. exact (proj1 (forallb_forall f l) H x Hx).
Qed.

Theorem append_call : forall L ps ats f M k s st hp ws acc args,
  f_append_p ps ats = Some f -> lib_prefix GirWasm.alloc L M -> nth_error (wm_funcs M) k = Some f ->
  arena (s_globals s) (s_mem s) hp -> rflats (mem_bytes (s_mem s)) hp (YS :: ats) ws (GS acc :: args) ->
  exists out, render args ps = Some out /\
  forall F, (N.to_nat hp + 25 <= F)%nat ->
    step M (exec F M) (ICall k) s (rev ws ++ st) = OTrap \/
    exists base d' m', step M (exec F M) (ICall k) s (rev ws ++ st) =
       ONormal (mk_state (s_locals s) (V32 d' :: tl (s_globals s)) m')
         (V32 (Z.of_nat (String.length (acc ++ out))) :: V32 base :: st) /\
       Z.of_N hp <= d' /\ d' <= Z.of_N (mem_size m') /\ d' < 2 ^ 32 /\ (mem_pages m' <= max_pages)%N /\
       same_below hp (mem_bytes (s_mem s)) (mem_bytes m') /\
       0 <= base /\ base + Z.of_nat (String.length (acc ++ out)) <= d' /\
       bytes_at m' base (list_byte_of_string (acc ++ out)) /\
       (Z.of_N hp <= base \/
        (firstn 2 ws = [V32 base; V32 (Z.of_nat (String.length acc))] /\ base + Z.of_nat (String.length acc) = Z.of_N hp)).
Proof.
  intros L ps ats f M k s st hp ws acc args Hf Hpre Hk Har Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as Halloc.
  pose proof (rflats_shape _ _ _ _ _ Hargs) as Hsh. pose proof (rflats_len _ _ _ _ _ Hargs) as Hlen.
  unfold f_append_p in Hf. destruct (ap_ok ats ps) eqn:Hok; [| discriminate]. injection Hf as <-.
  unfold ap_ok in Hok. apply andb_true_iff in Hok as [Hok Hlit]. apply andb_true_iff in Hok as [Hty Hn].
  apply Z.ltb_lt in Hn, Hlit.
  cbn [rflats] in Hargs. destruct Hargs as [A1 A2]. change (List.length (flat YS)) with 2%nat in A1, A2.
  destruct (rflat_YS _ _ _ _ A1) as [accp [acc' [Ew [Ev [Pa Sa]]]]]. injection Ev as <-.
  set (ws' := skipn 2 ws) in *.
  assert (Ews : ws = [V32 accp; V32 (Z.of_nat (String.length acc))] ++ ws') by (rewrite <- Ew; symmetry; apply firstn_skipn).
  pose proof Har as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  set (pa := fun a => nth a (arg_offs 2 ats) O).
  assert (Hpok : Forall (pok ws (s_mem s) (Z.of_N hp) pa args) ps).
  { apply (forallb_Forall' (piece_ty ats)); [exact Hty |]. intros p Hp. rewrite Ews.
    apply pok_of; [lia | exact H32 | exact A2 | exact Hp]. }
  destruct (render_some _ _ _ _ _ _ Hpok) as [out Er]. exists out. split; [exact Er |].
  intros F HF.
  assert (HA : bytes_at (s_mem s) accp (list_byte_of_string acc)).
  { rewrite <- (Z2N.id accp) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (HAh : accp + Z.of_nat (String.length acc) <= Z.of_N hp) by (destruct Sa as [I _]; unfold inb in I; lia).
  assert (Hargs_ok : args_ok ([I32; I32] ++ flat_map flat ats) ws = true).
  { replace ([I32; I32] ++ flat_map flat ats) with (map typeof ws) by (rewrite Hsh; reflexivity). apply args_ok_typeof. }
  rewrite (call_enter M F k _ s ws st Hk ltac:(cbn [fn_params]; rewrite Hlen; reflexivity) Hargs_ok).
  cbn [fn_body fn_locals fn_results List.length ap_locals map default_val mkval].
  change (wrap I64 0) with 0. change (wrap I32 0) with 0.
  change [V64 0; V32 0; V32 0; V64 0; V64 0; V32 0; V32 0; V32 0; V32 0] with (SL 0 0 0 0 0 0 0 0 0).
  assert (Hnp : S (S (List.length (flat_map flat ats))) = List.length ws) by (rewrite Hlen; reflexivity).
  rewrite Hnp. fold pa.
  destruct F as [|F1]; [lia |]. rewrite exec_S. unfold ap_body. rewrite seq_app. rewrite Eg.
  destruct (pre_run M F1 ws pa ps args accp (list_byte_of_string acc) (Z.of_N hp) g' (s_mem s) Halloc)
    as [Et | [g0 [base [d [m2 [Ep Pok]]]]]].
  { rewrite Ews. reflexivity. }
  { rewrite Ews, list_byte_of_string_length. reflexivity. }
  { exact HA. }
  { rewrite list_byte_of_string_length. exact HAh. }
  { rewrite N2Z.id, <- Eg. exact Har. }
  { lia. }
  { exact Hpok. }
  { exact Hn. }
  { exact Hlit. }
  { lia. }
  { left. rewrite Et. reflexivity. }
  rewrite Ep. cbv iota beta. rewrite seq_app.
  destruct Pok as [Ed [Hd [Hs [H32' [Hpg2 [Hsz [Hsame [HA2 Horg]]]]]]]].
  rewrite list_byte_of_string_length in Ed, Horg.
  assert (Hpok2 : Forall (pok ws m2 (Z.of_N hp) pa args) ps).
  { apply Forall_forall. intros p Hp. apply (pok_same ws (s_mem s) m2 (Z.of_N hp) pa args p).
    - exact (proj1 (Forall_forall _ _) Hpok p Hp).
    - intros x Hx. apply Hsame. exact Hx.
    - lia. }
  pose proof (pieces_run M ps F1 ws pa args (psum args ps) base d 0 0 0 0 0 0 (V32 g0 :: g') m2 (Z.of_N hp) out
                Hpok2 Er Hd ltac:(lia) Hs H32' ltac:(lia)) as PR.
  destruct PR as [x1 [t1 [c1 [q1 [i1 [h1 [m3 [E3 W3]]]]]]]].
  rewrite E3, list_byte_of_string_length.
  set (d' := d + Z.of_nat (String.length out)) in *.
  pose proof (piece_len ws m2 (Z.of_N hp) pa args) as PL.
  assert (Hout : Z.of_nat (String.length out) <= psum args ps).
  { clear -Hpok2 Er. revert out Er. induction Hpok2 as [|p ps Hp Hps IH]; intros out Er.
    - injection Er as <-. cbn. lia.
    - cbn [render] in Er. destruct (piece args p) as [x |] eqn:Ep; [| discriminate].
      destruct (render args ps) as [y |] eqn:Ery; [| discriminate]. injection Er as <-.
      rewrite length_append. pose proof (piece_len _ _ _ _ _ _ _ Hp Ep). specialize (IH y eq_refl).
      unfold psum in *. cbn [map fold_right]. lia. }
  assert (Sz3 : mem_size m3 = mem_size m2) by exact (wrote_size _ _ _ _ W3).
  assert (Wd' : wrap I32 d' = d') by (apply wrap_small; lia).
  assert (Wb : wrap I32 base = base) by (apply wrap_small; destruct HA2 as [B0 _]; lia).
  assert (Wdb : wrap I32 (d' - base) = d' - base) by (apply wrap_small; destruct HA2 as [B0 _]; lia).
  unfold ap_post, get, sub32. ap_red. unfold with_globals. ap_red.
  cbn [call_out List.length Nat.eqb List.app s_locals s_globals s_mem].
  right. exists base, d', m3.
  assert (Elen : d' - base = Z.of_nat (String.length (acc ++ out))) by (rewrite length_append; unfold d'; lia).
  rewrite Elen. split; [try rewrite Eg; reflexivity |].
  pose proof HA2 as [B0 [B1 [B2 B3]]].
  split; [lia |]. split; [rewrite Sz3; lia |]. split; [lia |].
  split; [destruct W3 as [Pg3 _]; rewrite Pg3; exact Hpg2 |].
  split.
  { intros x Hx. rewrite (wrote_out m2 m3 d (list_byte_of_string out) x) by (rewrite ?list_byte_of_string_length; (exact W3 || lia)).
    apply Hsame. lia. }
  split; [lia |]. split; [rewrite length_append; unfold d'; lia |].
  split.
  { rewrite list_byte_of_string_app. unfold bytes_at. rewrite length_app, !list_byte_of_string_length, Sz3.
    repeat split; try lia.
    intros j Hj. destruct (Nat.ltb_spec j (String.length acc)) as [Lj|Lj].
    - rewrite app_nth1 by (rewrite list_byte_of_string_length; lia).
      rewrite (wrote_out m2 m3 d (list_byte_of_string out)) by (rewrite ?list_byte_of_string_length; (exact W3 || lia)).
      apply B3. rewrite list_byte_of_string_length. exact Lj.
    - rewrite app_nth2 by (rewrite list_byte_of_string_length; lia). rewrite list_byte_of_string_length.
      replace (Z.to_N base + N.of_nat j)%N with (Z.to_N d + N.of_nat (j - String.length acc))%N by lia.
      apply (wrote_in m2 m3 d); [exact W3 | lia | rewrite list_byte_of_string_length; lia]. }
  destruct Horg as [[-> Eh] | Hge]; [right | left; lia].
  split; [exact Ew | lia].
Qed.

Theorem append_inst : forall L ps ats f, f_append_p ps ats = Some f ->
  inst_ok GirWasm.alloc L (PAppend ps) (YS :: ats) YS f.
Proof.
  intros L ps ats f Hf.
  assert (Ef : fn_params f = [I32; I32] ++ flat_map flat ats /\ fn_results f = [I32; I32]).
  { unfold f_append_p in Hf. destruct (ap_ok ats ps); [injection Hf as <-; split; reflexivity | discriminate]. }
  split; [exact (proj1 Ef) | split; [exact (proj2 Ef) |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct vs as [|v0 args]; [cbn [rflats] in Hargs; contradiction |].
  assert (Ev : exists acc, v0 = GS acc).
  { cbn [rflats] in Hargs. destruct Hargs as [A1 _]. destruct (rflat_YS _ _ _ _ A1) as [? [acc [_ [-> _]]]]. eauto. }
  destruct Ev as [acc ->].
  pose proof Har as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  destruct (append_call L ps ats f M k s st hp ws acc args Hf Hpre Hk Har Hargs) as [out [Er C]].
  change (prim_sem (PAppend ps) (GS acc :: args))
    with (match render args ps with Some x => Some (GS (acc ++ x)) | None => None end).
  rewrite Er. split.
  - apply call_spec_fuel with (N := (N.to_nat hp + 25)%nat). intros F HF.
    destruct (C F HF) as [Et | [base [d' [m' [Eo [Q1 [Q2 [Q3 [Q4 [Q5 [Q6 [Q7 [Q8 _]]]]]]]]]]]]];
      [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec].
    exists (GS (acc ++ out)), (Z.to_N d'), [V32 base; V32 (Z.of_nat (String.length (acc ++ out)))].
    cbn [s_locals s_globals s_mem rev List.app tl].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply (arena_after (Z.of_N hp)); lia || exact Q4 |].
    split; [lia |]. split; [exact Q5 |].
    cbn [rflat]. split; [destruct Q8 as [B0 [B1 [B2 _]]]; lia |]. split; [reflexivity |].
    apply bytes_str_at; [exact Q8 | rewrite Z2N.id by lia; lia].
  - intros v _. exists (N.to_nat hp + 25)%nat.
    destruct (C _ (le_n _)) as [Et | [? [? [? [Eo _]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem append_instF : forall L ps ats f, f_append_p ps ats = Some f ->
  inst_okF GirWasm.alloc L (PAppend ps) (YS :: ats) YS f.
Proof.
  intros L ps ats f Hf M k s st hp ws vs a b Hpre Hk Har Hb Hfs.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hfs) as Hargs.
  destruct vs as [|v0 args]; [cbn [fsYs] in Hfs; contradiction |].
  cbn [fsYs] in Hfs. destruct Hfs as [F1 _]. change (List.length (flat YS)) with 2%nat in F1.
  destruct (firstn 2 ws) as [|[accp|] [|[accl|] [|]]] eqn:Ew; destruct v0; cbn [fsY] in F1; try contradiction.
  rename s0 into acc. destruct F1 as [[Pa [El Sa]] Oa]. subst accl.
  pose proof Har as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  destruct (append_call L ps ats f M k s st hp ws acc args Hf Hpre Hk Har Hargs) as [out [Er C]].
  change (prim_sem (PAppend ps) (GS acc :: args))
    with (match render args ps with Some x => Some (GS (acc ++ x)) | None => None end).
  rewrite Er.
  apply call_specF_fuel with (N := (N.to_nat hp + 25)%nat). intros F HF.
  destruct (C F HF) as [Et | [base [d' [m' [Eo [Q1 [Q2 [Q3 [Q4 [Q5 [Q6 [Q7 [Q8 Q9]]]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  change (V32 (Z.of_nat (String.length (acc ++ out))) :: V32 base :: st) with (rev [V32 base; V32 (Z.of_nat (String.length (acc ++ out)))] ++ st) in Est.
  apply res_inj in Est. subst res. injection Ev as <-.
  cbn [fsY]. split; [exact Hr |].
  intros x X1 X2. destruct Q9 as [Ge | [Ew2 Eh]].
  - right. lia.
  - rewrite Ew in Ew2. injection Ew2 as Eb. subst.
    destruct (N.ltb_spec x (Z.to_N base + N.of_nat (String.length acc))) as [Lx|Lx].
    + apply Oa; lia.
    + right. lia.
Qed.

Print Assumptions append_inst.
Print Assumptions append_instF.
