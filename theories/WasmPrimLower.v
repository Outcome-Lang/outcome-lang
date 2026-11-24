(** * WasmPrimLower: [PUn OLower] on strings, proved

    [lower s] ([Expr.lower]) maps ASCII A-Z to a-z and keeps every other
    byte. [f_lower] allocates [n] bytes and fills them from the last byte
    down: a byte [c] with [(c - 65) mod 2 ^ 32 < 26] (an upper-case letter)
    is stored as [c + 32], any other as it is. The code is
    [GirWasmBench.lower_fn]'s (which it replaces), the loop run downwards.

    Locals: 0 the string's address [p], 1 its length [n], 2 the result's
    address [q], 3 the index [i], 4 the byte.

    Proved: [lower_inst] ([inst_ok]) and [lower_instF] ([inst_okF]): the
    result is a fresh string (at or above the arena top the call starts
    with), so its footprint is outside every region below that top
    ([lower_call]). [inst_okR] follows by [WasmLibRFoot.inst_okR_of_F]
    (strings are [transparent]). *)

From Stdlib Require Import ZArith NArith List Bool Lia String Ascii.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Gir WasmSub WasmPrims GirWasm WasmBridge GirWasmProof GirWasmFoot GirWasmLibFoot
  WasmPrimToList WasmTabFoldP WasmPrimChars.
From OC Require GirWasmAlloc.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

Definition lw_pre : list instr :=
  [ILocalGet 1; ICall 0; ILocalSet 2; ILocalGet 1; ILocalSet 3].

Definition lw_body : list instr :=
  [ILocalGet 3; IEqz I32; IBrIf 1;
   ILocalGet 3; IConst I32 1; IBin I32 BSub; ILocalSet 3;
   ILocalGet 0; ILocalGet 3; IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0; ILocalSet 4;
   ILocalGet 4; IConst I32 65; IBin I32 BSub; IConst I32 26; IRel I32 RLtU;
   IIf None [ILocalGet 4; IConst I32 32; IBin I32 BAdd; ILocalSet 4] [];
   ILocalGet 2; ILocalGet 3; IBin I32 BAdd; ILocalGet 4; IStore I32 (Some P8) 0;
   IBr 0].

Definition f_lower : func :=
  mk_func [I32; I32] [I32; I32] [I32; I32; I32] (lw_pre ++ [IBlock None [ILoop None lw_body]; ILocalGet 2; ILocalGet 1]).

(** ** The value, byte by byte *)

Definition lowc (c : ascii) : ascii :=
  match low_char c with Some (String c' _) => c' | _ => c end.

Lemma low_char_one : forall c,
  match low_char c with Some t => list_ascii_of_string t | None => [c] end = [lowc c].
Proof. intros [[] [] [] [] [] [] [] []]; reflexivity. Qed.

Lemma lower_chars : forall s, list_ascii_of_string (lower s) = map lowc (list_ascii_of_string s).
Proof.
  intros s. unfold lower, str_rewrite. rewrite list_ascii_of_string_of_list_ascii.
  induction (list_ascii_of_string s) as [|c l IH]; [reflexivity |].
  cbn [flat_map map]. rewrite low_char_one, IH. reflexivity.
Qed.

Lemma lower_length : forall s, String.length (lower s) = String.length s.
Proof. intros s. rewrite <- !ch_len, lower_chars, length_map. reflexivity. Qed.

Lemma lower_sem : forall s, prim_sem (PUn OLower) [GS s] = Some (GS (lower s)).
Proof. reflexivity. Qed.

(** The byte the loop stores for a byte of value [z]. *)
Definition lowz (z : Z) : Z := if wrap I32 (z - 65) <? 26 then z + 32 else z.

Lemma lowz_byte : forall c, le_bytes 1 (wrap I32 (lowz (Z_of_byte (byte_of_ascii c)))) = [byte_of_ascii (lowc c)].
Proof. intros [[] [] [] [] [] [] [] []]; vm_compute; reflexivity. Qed.

Lemma lowz_range : forall c, 0 <= lowz (Z_of_byte (byte_of_ascii c)) < 2 ^ 32.
Proof. intros [[] [] [] [] [] [] [] []]; vm_compute; split; congruence. Qed.

Lemma byte_range : forall b, 0 <= Z_of_byte b < 256.
Proof. intros b. unfold Z_of_byte. pose proof (Byte.to_N_bounded b). lia. Qed.

(** ** One byte loads and stores *)

Lemma load8u : forall s a st off, 0 <= a < 2 ^ 32 -> (Z.to_N a + off + 1 <= mem_size (s_mem s))%N ->
  exec_load s (V32 a :: st) I32 (Some (P8, SX_U)) off =
    ONormal s (V32 (Z_of_byte (mem_bytes (s_mem s) (Z.to_N a + off))) :: st).
Proof.
  intros s a st off Ha Hb. unfold exec_load. cbn [access_width option_map fst]. rewrite wrap32_id by exact Ha.
  unfold in_bounds. replace ((Z.to_N a + off + N.of_nat 1 <=? mem_size (s_mem s))%N) with true
    by (symmetry; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
  cbn [mkval read_bytes le_Z]. rewrite Z.mul_0_r, Z.add_0_r.
  pose proof (byte_range (mem_bytes (s_mem s) (Z.to_N a + off))). rewrite wrap32_id by lia. reflexivity.
Qed.

Lemma store8 : forall s a v st off, 0 <= a < 2 ^ 32 -> (Z.to_N a + off + 1 <= mem_size (s_mem s))%N ->
  exec_store s (V32 v :: V32 a :: st) I32 (Some P8) off =
    ONormal (with_mem s (mk_mem (write_bytes (mem_bytes (s_mem s)) (Z.to_N a + off) (le_bytes 1 (wrap I32 v)))
                                (mem_pages (s_mem s)))) st.
Proof.
  intros s a v st off Ha Hb. unfold exec_store. cbn [access_width as_t]. rewrite wrap32_id by exact Ha.
  unfold in_bounds. replace ((Z.to_N a + off + N.of_nat 1 <=? mem_size (s_mem s))%N) with true
    by (symmetry; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
  reflexivity.
Qed.

(** ** The loop *)

Lemma wb1 : forall f a b, write_bytes f a [b] a = b.
Proof.
  intros f a b. unfold write_bytes. rewrite N.leb_refl. cbn [andb List.length N.of_nat Pos.of_succ_nat].
  replace ((a <? a + 1)%N) with true by (symmetry; apply N.ltb_lt; lia).
  rewrite N.sub_diag. reflexivity.
Qed.

Definition LL (p n q i c : Z) : list val := [V32 p; V32 n; V32 q; V32 i; V32 c].

Ltac lw_go := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_rel eval_bin WasmSub.bool_val set_val typeof vt_eqb
       block_out bt_arity with_locals with_mem with_globals mkval s_locals s_mem s_globals List.app LL
       Nat.eqb Nat.leb negb Datatypes.length firstn andb mem_bytes mem_pages];
  try unfold with_locals, with_mem, with_globals, WasmSub.bool_val;
  rewrite ?wrapw, ?wsub_l, ?wsub_r, ?wadd_l, ?wadd_r, ?wmul_l;
  repeat match goal with
  | |- context [exec_load ?s (V32 ?a :: ?st) I32 (Some (P8, SX_U)) ?off] => rewrite (load8u s a st off) by ch_side
  | |- context [exec_store ?s (V32 ?v :: V32 ?a :: ?st) I32 (Some P8) ?off] => rewrite (store8 s a v st off) by ch_side
  end;
  repeat match goal with
  | |- context [wrap I32 ?c] => rewrite (wrap32_id c) by lia
  end;
  repeat match goal with
  | |- context [Z.eqb ?a ?b] => first [ rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia ]
  end)).

Lemma lw_exit : forall M run gs p n q m c,
  seq (step M run) lw_body (mk_state (LL p n q 0 c) gs m) [] = OBranch 1 (mk_state (LL p n q 0 c) gs m) [].
Proof. intros M run gs p n q m c. unfold lw_body. lw_go. reflexivity. Qed.

(** One pass, on byte [j]: the byte of [c] stored lowered at [q + j]. *)
Lemma lw_iter : forall M run gs p n q m j c0 c,
  0 <= p -> p + n < 2 ^ 32 -> 0 <= q -> q + n < 2 ^ 32 -> 0 <= j < n ->
  (Z.to_N (q + n) <= mem_size m)%N -> (Z.to_N (p + n) <= mem_size m)%N ->
  mem_bytes m (Z.to_N (p + j)) = byte_of_ascii c ->
  exists m' c', seq (step M run) lw_body (mk_state (LL p n q (j + 1) c0) gs m) [] =
    OBranch 0 (mk_state (LL p n q j c') gs m') [] /\
    mem_pages m' = mem_pages m /\
    (forall x, x <> Z.to_N (q + j) -> mem_bytes m' x = mem_bytes m x) /\
    mem_bytes m' (Z.to_N (q + j)) = byte_of_ascii (lowc c).
Proof.
  intros M run gs p n q m j c0 c Hp Hpn Hq Hqn Hj Hm Hm2 Hc.
  unfold lw_body. lw_go.
  replace (j + 1 - 1) with j by lia. rewrite N.add_0_r, Hc.
  pose proof (byte_range (byte_of_ascii c)) as Br.
  pose proof (lowz_byte c) as Lb. pose proof (lowz_range c) as Lr. unfold lowz in Lb, Lr.
  destruct (wrap I32 (Z_of_byte (byte_of_ascii c) - 65) <? 26) eqn:Lt; lw_go.
  - rewrite N.add_0_r. eexists _, _. split; [reflexivity |]. split; [reflexivity |]. split.
    + intros x Hx. cbn [mem_bytes]. rewrite write_out_le by (cbn [N.of_nat Pos.of_succ_nat]; lia). reflexivity.
    + cbn [mem_bytes]. rewrite wrap32_id in Lb by lia. rewrite Lb. apply wb1.
  - rewrite N.add_0_r. eexists _, _. split; [reflexivity |]. split; [reflexivity |]. split.
    + intros x Hx. cbn [mem_bytes]. rewrite write_out_le by (cbn [N.of_nat Pos.of_succ_nat]; lia). reflexivity.
    + cbn [mem_bytes]. rewrite wrap32_id in Lb by lia. rewrite Lb. apply wb1.
Qed.

Lemma lw_loop : forall M gs p n q (cs : list ascii) k F m c,
  0 <= p -> p + n <= q -> q + n < 2 ^ 32 -> Z.of_nat (List.length cs) = n ->
  (k <= List.length cs)%nat -> (k + 1 <= F)%nat ->
  (Z.to_N (q + n) <= mem_size m)%N ->
  (forall j, (j < List.length cs)%nat -> mem_bytes m (Z.to_N (p + Z.of_nat j)) = byte_of_ascii (nth j cs Ascii.zero)) ->
  (forall j, (k <= j < List.length cs)%nat ->
     mem_bytes m (Z.to_N (q + Z.of_nat j)) = byte_of_ascii (lowc (nth j cs Ascii.zero))) ->
  exists m1 c1, step M (exec F M) (ILoop None lw_body) (mk_state (LL p n q (Z.of_nat k) c) gs m) [] =
    OBranch 0 (mk_state (LL p n q 0 c1) gs m1) [] /\
    mem_pages m1 = mem_pages m /\
    (forall x, (x < Z.to_N q)%N -> mem_bytes m1 x = mem_bytes m x) /\
    (forall j, (j < List.length cs)%nat ->
       mem_bytes m1 (Z.to_N (q + Z.of_nat j)) = byte_of_ascii (lowc (nth j cs Ascii.zero))).
Proof.
  intros M gs p n q cs k. induction k as [|k IH]; intros F m c Hp Hpq Hqn Hl Hk HF Hm Src Done; rewrite ch_step_loop.
  - cbn [Z.of_nat]. rewrite lw_exit. cbn [block_out bt_arity].
    exists m, c. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    intros j Hj. apply Done. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r.
    destruct (lw_iter M (exec F M) gs p n q m (Z.of_nat k) c (nth k cs Ascii.zero) Hp ltac:(lia) ltac:(lia) Hqn
                ltac:(lia) Hm ltac:(lia) ltac:(apply Src; lia)) as [m2 [c2 [E1 [P1 [B1 C1]]]]].
    rewrite E1.
    destruct F as [|F]; [lia |]. rewrite exec_S, seq_one0.
    assert (Hm1 : (Z.to_N (q + n) <= mem_size m2)%N) by (unfold mem_size; rewrite P1; exact Hm).
    destruct (IH F m2 c2 Hp Hpq Hqn Hl ltac:(lia) ltac:(lia) Hm1) as [m3 [c3 [E [P [B C]]]]].
    + intros j Hj. rewrite B1 by lia. apply Src. exact Hj.
    + intros j Hj. destruct (Nat.eq_dec j k) as [-> | Nj]; [exact C1 |].
      rewrite B1 by lia. apply Done. lia.
    + exists m3, c3. split; [exact E |]. split; [congruence |]. split; [| exact C].
      intros x Hx. rewrite B by exact Hx. apply B1. lia.
Qed.

(** ** The call *)

Lemma lower_call : forall L M k s st hp pa str a b F,
  lib_prefix GirWasm.alloc L M -> nth_error (wm_funcs M) k = Some f_lower ->
  arena (s_globals s) (s_mem s) hp -> (b <= hp)%N ->
  0 <= pa < 2 ^ 32 -> str_at (mem_bytes (s_mem s)) hp (Z.to_N pa) str ->
  (String.length str + 3 <= F)%nat ->
  step M (exec F M) (ICall k) s (V32 (Z.of_nat (String.length str)) :: V32 pa :: st) = OTrap \/
  exists g1 m1 hp1 h,
    step M (exec F M) (ICall k) s (V32 (Z.of_nat (String.length str)) :: V32 pa :: st) =
      ONormal (mk_state (s_locals s) g1 m1) (V32 (Z.of_nat (String.length str)) :: V32 h :: st) /\
    arena g1 m1 hp1 /\ tl g1 = tl (s_globals s) /\ (hp <= hp1)%N /\
    same_below hp (mem_bytes (s_mem s)) (mem_bytes m1) /\
    fsY a b (mem_bytes m1) hp1 YS [V32 h; V32 (Z.of_nat (String.length str))] (GS (lower str)).
Proof.
  intros L M k s st hp pa str a b F Hpre Hk Har Hb Pa Sa HF.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  pose proof Har as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
  pose proof Sa as [Ia Ra]. unfold inb in Ia.
  set (n := Z.of_nat (String.length str)) in *.
  set (cs := list_ascii_of_string str) in *.
  assert (Hcs : Z.of_nat (List.length cs) = n) by (unfold cs, n; rewrite ch_len; reflexivity).
  destruct s as [locs gs m]. cbn [s_globals s_mem s_locals] in *. subst gs.
  destruct F as [|F]; [lia |].
  unfold f_lower in Hk. tl_enter Hk.
  rewrite seq_app. unfold lw_pre.
  remember (ICall 0) as CALL eqn:HC. remember (IBlock None [ILoop None lw_body]) as BLK eqn:HB.
  lw_go. subst CALL.
  match goal with |- context [step M (exec F M) (ICall 0) ?s1 [V32 ?W]] =>
    pose proof (GirWasmAlloc.alloc_spec M F s1 W [] hp H0 ltac:(cbn [s_globals s_mem]; exact Har) ltac:(lia)) as AS;
    pose proof (GirWasmAlloc.alloc_fuel M F s1 W [] H0 ltac:(lia)) as AF;
    destruct (step M (exec F M) (ICall 0) s1 [V32 W]) as [s2 st2 | | | |] eqn:EA end;
    try contradiction.
  2: { left. reflexivity. }
  destruct AS as [Est [Hloc [Har1 [Htl [Hsame Hsz]]]]].
  destruct s2 as [l1 g1 m1]. cbn [s_locals s_globals s_mem] in *. subst st2 l1.
  lw_go. subst BLK. remember (ILoop None lw_body) as LOOP eqn:HL.
  lw_go. subst LOOP.
  assert (Hqn : Z.of_N hp + n < 2 ^ 32).
  { pose proof Har1 as [_ [_ [_ [_ [H32x _]]]]]. lia. }
  assert (Hmsz : (Z.to_N (Z.of_N hp + n) <= mem_size m1)%N).
  { pose proof Har1 as [_ [_ [Hle1 _]]]. lia. }
  assert (Src : forall j, (j < List.length cs)%nat ->
            mem_bytes m1 (Z.to_N (pa + Z.of_nat j)) = byte_of_ascii (nth j cs Ascii.zero)).
  { intros j Hj. rewrite Hsame by lia.
    destruct (nth_error cs j) as [ch|] eqn:Ej; [| apply nth_error_None in Ej; lia].
    rewrite (nth_error_nth _ _ _ Ej).
    replace (Z.to_N (pa + Z.of_nat j)) with (Z.to_N pa + N.of_nat j)%N by lia.
    exact (ch_str_bytes _ _ _ _ _ _ Sa Ej). }
  replace [V32 pa; V32 n; V32 (Z.of_N hp); V32 n; V32 0] with (LL pa n (Z.of_N hp) (Z.of_nat (List.length cs)) 0)
    by (unfold LL; rewrite Hcs; reflexivity).
  destruct (lw_loop M g1 pa n (Z.of_N hp) cs (List.length cs) F m1 0 ltac:(lia) ltac:(lia) Hqn Hcs
              (le_n _) ltac:(lia) Hmsz Src ltac:(intros j Hj; lia)) as [m3 [c3 [E [P [B C]]]]].
  rewrite E. cbn [seq step block_out bt_arity Nat.leb Datatypes.length firstn List.app nth_error LL s_locals].
  cbn [call_out Datatypes.length Nat.eqb List.app s_globals s_mem].
  right. exists g1, m3, (hp + Z.to_N n)%N, (Z.of_N hp).
  split; [reflexivity |].
  pose proof Har1 as [g2 [Eg2 [Hle2 [H82 [H322 Hpg2]]]]].
  split; [exists g2; unfold mem_size in *; rewrite P; repeat split; assumption |].
  split; [exact Htl |]. split; [lia |].
  assert (Sb : same_below hp (mem_bytes m) (mem_bytes m3)).
  { intros x Hx. rewrite B by lia. apply Hsame. lia. }
  split; [exact Sb |].
  cbn [fsY]. rewrite lower_length. fold n. split; [split; [lia | split; [reflexivity |]] |].
  - unfold str_at. rewrite lower_length. split; [unfold inb; lia |].
    unfold str_bytes. rewrite lower_chars. fold cs.
    replace (String.length str) with (List.length (map Ascii.byte_of_ascii (map lowc cs)))
      by (rewrite !length_map; unfold cs; apply ch_len).
    apply read_bytes_spec. intros j Hj. rewrite !length_map in Hj.
    change x00 with (Ascii.byte_of_ascii (lowc Ascii.zero)).
    rewrite (map_nth Ascii.byte_of_ascii (map lowc cs) (lowc Ascii.zero) j), (map_nth lowc cs Ascii.zero j).
    replace (Z.to_N (Z.of_N hp) + N.of_nat j)%N with (Z.to_N (Z.of_N hp + Z.of_nat j)) by lia.
    exact (C j Hj).
  - apply outs_above. lia.
Qed.

(** ** The instance *)

Theorem lower_inst : forall L, inst_ok GirWasm.alloc L (PUn OLower) [YS] YS f_lower.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [str [-> [-> [Pa Sa]]]]].
  rewrite lower_sem. cbn [rev List.app].
  pose proof (fun F HF => lower_call L M k s st hp pa str hp hp F Hpre Hk Har (N.le_refl _) Pa Sa HF) as C.
  split.
  - apply call_spec_fuel with (N := (String.length str + 3)%nat). intros F HF.
    destruct (C F HF) as [Et | [g1 [m1 [hp1 [h [Eo [Ar [Tl [Hle [Sb Fs]]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec s_locals s_globals s_mem].
    exists (GS (lower str)), hp1, [V32 h; V32 (Z.of_nat (String.length str))].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [exact Tl |].
    split; [exact Ar |]. split; [exact Hle |]. split; [exact Sb |].
    exact (fsY_rflat _ _ _ _ _ _ _ Fs).
  - intros v _. exists (String.length str + 3)%nat.
    destruct (C _ (le_n _)) as [Et | [g1 [m1 [hp1 [h [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem lower_instF : forall L, inst_okF GirWasm.alloc L (PUn OLower) [YS] YS f_lower.
Proof.
  intros L M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (fsY_YS _ _ _ _ _ _ A1) as [pa [str [-> [-> [Pa [Sa Oa]]]]]].
  rewrite lower_sem. cbn [rev List.app].
  apply call_specF_fuel with (N := (String.length str + 3)%nat). intros F HF.
  destruct (lower_call L M k s st hp pa str a b F Hpre Hk Har Hb Pa Sa HF)
    as [Et | [g1 [m1 [hp1 [h [Eo [Ar [Tl [Hle [Sb Fs]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  rewrite (arena_hp_uniq _ _ _ _ Har2 Ar).
  change (V32 (Z.of_nat (String.length str)) :: V32 h :: st)
    with (rev [V32 h; V32 (Z.of_nat (String.length str))] ++ st) in Est.
  apply res_inj in Est. subst res.
  injection Ev as <-. exact Fs.
Qed.

Print Assumptions lower_call.
Print Assumptions lower_inst.
Print Assumptions lower_instF.
