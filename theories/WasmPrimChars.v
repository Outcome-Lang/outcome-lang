(** * WasmPrimChars: [PUn OChars] on strings, proved

    [chars s] ([Expr.chars_val]) is the list of the one-byte strings of
    [s]'s bytes. [f_chars] makes it with one allocation of 16 bytes per
    byte, a cell each (the next cell's address at 0, the string at
    [payload] = 8: its address and its length 1), each string pointing
    into [s] itself (whose bytes nothing writes), filled from the last
    byte down so that each cell links to the list built so far. Strings of
    [2 ^ 28] bytes or more trap (the cells' size would not fit 32 bits).
    The code is [GirWasmBench.chars_fn]'s (which it replaces), with the
    allocation hoisted out of the loop.

    Locals: 0 the string's address [p], 1 its length [n], 2 the cells'
    address [q], 3 the index [i], 4 the list built so far, 5 the cell.

    Proved: [chars_inst] ([inst_ok]) and [chars_instF] ([inst_okF]): the
    result's cells are fresh (at or above the arena top the call starts
    with) and its strings are the argument's bytes, so the footprint of the
    result is the argument's ([chars_call]). [inst_okR] follows by
    [WasmLibRFoot.inst_okR_of_F] (strings are [transparent]). *)

From Stdlib Require Import ZArith NArith List Bool Lia String Ascii.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Gir WasmSub WasmPrims GirWasm WasmBridge GirWasmProof GirWasmFoot GirWasmLibFoot
  WasmPrimToList WasmTabFoldP.
From OC Require GirWasmAlloc.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

Definition ch_pre : list instr :=
  [ILocalGet 1; IConst I32 268435456; IRel I32 RGeU; IIf None [IUnreachable] [];
   ILocalGet 1; IConst I32 16; IBin I32 BMul; ICall 0; ILocalSet 2;
   ILocalGet 1; ILocalSet 3].

Definition ch_body : list instr :=
  [ILocalGet 3; IEqz I32; IBrIf 1;
   ILocalGet 3; IConst I32 1; IBin I32 BSub; ILocalSet 3;
   ILocalGet 2; ILocalGet 3; IConst I32 16; IBin I32 BMul; IBin I32 BAdd; ILocalSet 5;
   ILocalGet 5; ILocalGet 4; IStore I32 None 0;
   ILocalGet 5; ILocalGet 0; ILocalGet 3; IBin I32 BAdd; IStore I32 None 8;
   ILocalGet 5; IConst I32 1; IStore I32 None 12;
   ILocalGet 5; ILocalSet 4;
   IBr 0].

Definition f_chars : func :=
  mk_func [I32; I32] [I32] [I32; I32; I32; I32] (ch_pre ++ [IBlock None [ILoop None ch_body]; ILocalGet 4]).

(** ** The value *)

Definition gs1 (c : ascii) : gv := GS (String c EmptyString).

Lemma enc_chars : forall l, enc (chars_val l) = Some (GL (map gs1 l)).
Proof. induction l as [|c l IH]; [reflexivity |]. cbn [chars_val enc map]. rewrite IH. reflexivity. Qed.

Lemma chars_sem : forall s, prim_sem (PUn OChars) [GS s] = Some (GL (map gs1 (list_ascii_of_string s))).
Proof. intros s. cbn [prim_sem dec eval_unop]. apply enc_chars. Qed.

(** ** The locals and the straight-line runs *)

Definition CL (p n q i acc c : Z) : list val := [V32 p; V32 n; V32 q; V32 i; V32 acc; V32 c].

Ltac ch_side := cbn [s_mem with_locals with_mem mem_size]; unfold mem_size, page_size in *; cbn [mem_pages] in *; lia.

Ltac ch_go := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_rel eval_bin WasmSub.bool_val set_val typeof vt_eqb
       block_out bt_arity with_locals with_mem with_globals mkval s_locals s_mem s_globals List.app CL
       Nat.eqb Nat.leb negb Datatypes.length firstn andb mem_bytes mem_pages];
  try unfold with_locals, with_mem, with_globals, WasmSub.bool_val;
  rewrite ?wrapw, ?wsub_l, ?wsub_r, ?wadd_l, ?wadd_r, ?wmul_l, ?ld_unf;
  repeat match goal with
  | |- context [exec_store ?s (V32 ?v :: V32 ?a :: ?st) I32 None ?off] => rewrite (store32 s a v st off) by ch_side
  end;
  repeat match goal with
  | |- context [wrap I32 ?c] => rewrite (wrap32_id c) by lia
  end;
  repeat match goal with
  | |- context [Z.eqb ?a ?b] => first [ rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia ]
  | |- context [Z.leb ?a ?b] => first [ rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia ]
  end)).


(** The list from cell [j] of [n]: 0 past the last. *)
Definition hd (n q j : Z) : Z := if j =? n then 0 else q + 16 * j.

(** Cell [j] as the loop writes it. *)
Definition cf (p n q : Z) (m : N -> byte) (j : Z) : Prop :=
  ld m (Z.to_N (q + 16 * j) + 0) 4 = hd n q (j + 1) /\ ld m (Z.to_N (q + 16 * j) + 8) 4 = p + j /\
  ld m (Z.to_N (q + 16 * j) + 12) 4 = 1.

Lemma ch_exit : forall M run gs p n q m acc c,
  seq (step M run) ch_body (mk_state (CL p n q 0 acc c) gs m) [] = OBranch 1 (mk_state (CL p n q 0 acc c) gs m) [].
Proof. intros M run gs p n q m acc c. unfold ch_body. ch_go. reflexivity. Qed.

Lemma ch_iter : forall M run gs p n q m j c,
  0 <= p -> p + n < 2 ^ 32 -> 0 <= q -> q + 16 * n < 2 ^ 32 -> 0 <= j < n ->
  (Z.to_N (q + 16 * n) <= mem_size m)%N ->
  exists m', seq (step M run) ch_body (mk_state (CL p n q (j + 1) (hd n q (j + 1)) c) gs m) [] =
    OBranch 0 (mk_state (CL p n q j (hd n q j) (q + 16 * j)) gs m') [] /\
    mem_pages m' = mem_pages m /\
    (forall x, (x < Z.to_N (q + 16 * j) \/ Z.to_N (q + 16 * j) + 16 <= x)%N -> mem_bytes m' x = mem_bytes m x) /\
    cf p n q (mem_bytes m') j.
Proof.
  intros M run gs p n q m j c Hp Hpn Hq Hqn Hj Hm.
  assert (Hh : 0 <= hd n q (j + 1) < 2 ^ 32) by (unfold hd; destruct (j + 1 =? n); lia).
  assert (Ehd : hd n q j = q + 16 * j) by (unfold hd; rewrite (proj2 (Z.eqb_neq j n)) by lia; reflexivity).
  unfold ch_body. ch_go.
  replace (j + 1 - 1) with j by lia. rewrite (Z.mul_comm j 16).
  eexists. split; [rewrite Ehd; unfold CL; reflexivity |].
  split; [reflexivity |]. split.
  - intros x Hx. cbn [mem_bytes]. rewrite !write_out_le by (cbn [N.of_nat Pos.of_succ_nat]; lia). reflexivity.
  - unfold cf. cbn [mem_bytes]. rewrite (ld_wout _ _ 4 _ (Z.to_N (q + 16 * j) + 0) 4) by (cbn [N.of_nat]; lia).
    rewrite (ld_wout _ _ 4 _ (Z.to_N (q + 16 * j) + 0) 4) by (cbn [N.of_nat]; lia).
    rewrite ld_wsame by (cbn [Z.of_nat Pos.of_succ_nat]; lia). split; [reflexivity |].
    rewrite (ld_wout _ _ 4 _ (Z.to_N (q + 16 * j) + 8) 4) by (cbn [N.of_nat]; lia).
    rewrite ld_wsame by (cbn [Z.of_nat Pos.of_succ_nat]; lia). split; [reflexivity |].
    rewrite ld_wsame by (cbn [Z.of_nat Pos.of_succ_nat]; lia). reflexivity.
Qed.

Lemma ch_step_loop : forall M run bt body s st,
  step M run (ILoop bt body) s st =
  match seq (step M run) body s [] with
  | OBranch O s' _ => run [ILoop bt body] s' st
  | o => block_out (bt_arity bt) st o
  end.
Proof. reflexivity. Qed.

Lemma cf_frame : forall p n q m m' j,
  (forall x, (Z.to_N (q + 16 * j) <= x < Z.to_N (q + 16 * j) + 16)%N -> m' x = m x) ->
  cf p n q m j -> cf p n q m' j.
Proof.
  intros p n q m m' j E [C0 [C8 C12]]. unfold cf.
  rewrite !(ld_ext m' m) by (intros i Hi; apply E; cbn [N.of_nat Pos.of_succ_nat] in Hi; lia).
  auto.
Qed.

(** The loop, from index [k] down: every cell written, nothing below [q] touched. *)
Lemma ch_loop : forall M gs p n q k F m c,
  0 <= p -> p + n < 2 ^ 32 -> 0 <= q -> q + 16 * n < 2 ^ 32 ->
  Z.of_nat k <= n -> (k + 1 <= F)%nat ->
  (Z.to_N (q + 16 * n) <= mem_size m)%N ->
  (forall j, Z.of_nat k <= j < n -> cf p n q (mem_bytes m) j) ->
  exists m' c', step M (exec F M) (ILoop None ch_body) (mk_state (CL p n q (Z.of_nat k) (hd n q (Z.of_nat k)) c) gs m) [] =
    OBranch 0 (mk_state (CL p n q 0 (hd n q 0) c') gs m') [] /\
    mem_pages m' = mem_pages m /\
    (forall x, (x < Z.to_N q)%N -> mem_bytes m' x = mem_bytes m x) /\
    (forall j, 0 <= j < n -> cf p n q (mem_bytes m') j).
Proof.
  intros M gs p n q k. induction k as [|k IH]; intros F m c Hp Hpn Hq Hqn Hk HF Hm Hc; rewrite ch_step_loop.
  - cbn [Z.of_nat]. rewrite ch_exit. cbn [block_out bt_arity].
    exists m, c. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    intros j Hj. apply Hc. cbn [Z.of_nat]. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r.
    destruct (ch_iter M (exec F M) gs p n q m (Z.of_nat k) c Hp Hpn Hq Hqn ltac:(lia) Hm) as [m1 [E1 [P1 [B1 C1]]]].
    rewrite E1.
    destruct F as [|F]; [lia |]. rewrite exec_S, seq_one0.
    assert (Hm1 : (Z.to_N (q + 16 * n) <= mem_size m1)%N) by (unfold mem_size; rewrite P1; exact Hm).
    destruct (IH F m1 (q + 16 * Z.of_nat k) Hp Hpn Hq Hqn ltac:(lia) ltac:(lia) Hm1) as [m' [c' [E [P [B C]]]]].
    + intros j Hj. destruct (Z.eq_dec j (Z.of_nat k)) as [-> | Nj]; [exact C1 |].
      apply (cf_frame p n q (mem_bytes m)); [| apply Hc; lia].
      intros x Hx. apply B1. lia.
    + exists m', c'. split; [exact E |]. split; [congruence |]. split; [| exact C].
      intros x Hx. rewrite B by exact Hx. apply B1. lia.
Qed.

(** ** The cells *)

Lemma ch_cells : forall p n q (m : N -> byte) lim a b (cs : list ascii),
  Z.of_nat (List.length cs) = n -> 0 <= p -> 8 <= q -> (b <= Z.to_N q)%N -> q + 16 * n < 2 ^ 32 ->
  (Z.to_N (q + 16 * n) <= lim)%N -> (Z.to_N p + Z.to_N n <= lim)%N ->
  (forall j, 0 <= j < n -> cf p n q m j) ->
  (forall j c, nth_error cs j = Some c -> m (Z.to_N p + N.of_nat j)%N = Ascii.byte_of_ascii c) ->
  outs a b (Z.to_N p) (Z.to_N n) ->
  forall d k, (List.length cs - k = d)%nat -> (k <= List.length cs)%nat ->
    cells (rY a b m lim YS) m lim (Z.to_N (hd n q (Z.of_nat k))) (map gs1 (skipn k cs)) /\
    cellsO (fun _ _ => True) a b m (Z.to_N (hd n q (Z.of_nat k))) (map gs1 (skipn k cs)).
Proof.
  intros p n q m lim a b cs Hl Hp Hq Hb Hqn Hlim Hpl Hc Hbytes Ho d.
  induction d as [|d IH]; intros k Hd Hk.
  - assert (Ek : k = List.length cs) by lia. subst k.
    rewrite skipn_all. unfold hd. rewrite Hl, Z.eqb_refl. cbn [map cells cellsO]. split; [reflexivity | exact I].
  - assert (Hk' : (k < List.length cs)%nat) by lia.
    destruct (nth_error cs k) as [c|] eqn:Ec; [| apply nth_error_None in Ec; lia].
    rewrite (skipn_nth_error cs k c Ec). cbn [map].
    assert (Ehd : hd n q (Z.of_nat k) = q + 16 * Z.of_nat k)
      by (unfold hd; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity).
    rewrite Ehd.
    destruct (Hc (Z.of_nat k) ltac:(lia)) as [C0 [C8 C12]].
    rewrite N.add_0_r in C0.
    assert (Hn1 : ldN m (Z.to_N (q + 16 * Z.of_nat k)) = Z.to_N (hd n q (Z.of_nat (S k))))
      by (unfold ldN; rewrite C0, Nat2Z.inj_succ, <- Z.add_1_r; reflexivity).
    assert (Hp8 : ldN m (Z.to_N (q + 16 * Z.of_nat k) + payload) = Z.to_N (p + Z.of_nat k))
      by (unfold ldN, payload; rewrite C8; reflexivity).
    destruct (IH (S k) ltac:(lia) ltac:(lia)) as [IC IO].
    split.
    + cbn [cells]. split; [lia |]. split; [unfold inb, payload; lia |]. split.
      * unfold gs1. cbn [rY]. rewrite Hp8. cbn [String.length N.of_nat Pos.of_succ_nat Z.of_nat].
        split; [split; [unfold inb, payload; lia |] | split].
        -- split.
           ++ unfold str_at. cbn [String.length]. split; [unfold inb; cbn [N.of_nat Pos.of_succ_nat]; lia |].
              cbn [read_bytes str_bytes String.list_ascii_of_string map].
              replace (Z.to_N (p + Z.of_nat k)) with (Z.to_N p + N.of_nat k)%N by lia.
              rewrite (Hbytes k c Ec). reflexivity.
           ++ unfold payload. replace (Z.to_N (q + 16 * Z.of_nat k) + 8 + 4)%N with (Z.to_N (q + 16 * Z.of_nat k) + 12)%N by lia.
              exact C12.
        -- apply outs_above. unfold payload. lia.
        -- apply (outs_sub a b (Z.to_N p) (Z.to_N n)); [lia | lia | exact Ho].
      * rewrite Hn1. exact IC.
    + cbn [cellsO]. split; [apply outs_above; lia |]. split; [exact I |]. rewrite Hn1. exact IO.
Qed.

(** ** The call *)
Lemma ch_len : forall s, List.length (list_ascii_of_string s) = String.length s.
Proof. induction s as [|c s IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

Lemma ch_str_bytes : forall m lim pa str j c, str_at m lim pa str ->
  nth_error (list_ascii_of_string str) j = Some c -> m (pa + N.of_nat j)%N = Ascii.byte_of_ascii c.
Proof.
  intros m lim pa str j c [_ Rb] E.
  assert (Hj : (j < String.length str)%nat) by (rewrite <- ch_len; apply nth_error_Some; congruence).
  rewrite <- (read_bytes_nth m pa (String.length str) j x00 Hj), Rb. unfold str_bytes.
  rewrite (nth_indep _ x00 (Ascii.byte_of_ascii Ascii.zero)) by (rewrite length_map, ch_len; exact Hj).
  rewrite map_nth. f_equal. apply nth_error_nth. exact E.
Qed.

Lemma chars_call : forall L M k s st hp pa str a b F,
  lib_prefix GirWasm.alloc L M -> nth_error (wm_funcs M) k = Some f_chars ->
  arena (s_globals s) (s_mem s) hp -> (b <= hp)%N ->
  0 <= pa < 2 ^ 32 -> str_at (mem_bytes (s_mem s)) hp (Z.to_N pa) str ->
  outs a b (Z.to_N pa) (N.of_nat (String.length str)) ->
  (String.length str + 3 <= F)%nat ->
  step M (exec F M) (ICall k) s (V32 (Z.of_nat (String.length str)) :: V32 pa :: st) = OTrap \/
  exists g' m' hp' h,
    step M (exec F M) (ICall k) s (V32 (Z.of_nat (String.length str)) :: V32 pa :: st) =
      ONormal (mk_state (s_locals s) g' m') (V32 h :: st) /\
    arena g' m' hp' /\ tl g' = tl (s_globals s) /\ (hp <= hp')%N /\
    same_below hp (mem_bytes (s_mem s)) (mem_bytes m') /\
    fsY a b (mem_bytes m') hp' (YL YS) [V32 h] (GL (map gs1 (list_ascii_of_string str))).
Proof.
  intros L M k s st hp pa str a b F Hpre Hk Har Hb Pa Sa Oa HF.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  pose proof Har as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  pose proof Sa as [Ia Ra]. unfold inb in Ia.
  set (n := Z.of_nat (String.length str)) in *.
  assert (Hn32 : (Z.to_N pa + Z.to_N n <= hp)%N) by (unfold n; lia).
  destruct s as [locs gs m]. cbn [s_globals s_mem s_locals] in *. subst gs.
  destruct F as [|F]; [lia |].
  unfold f_chars in Hk. tl_enter Hk.
  rewrite seq_app. unfold ch_pre.
  remember (ICall 0) as CALL eqn:HC. remember (IBlock None [ILoop None ch_body]) as BLK eqn:HB.
  destruct (Z.ltb_spec n 268435456) as [Hn | Hn].
  2: { left. ch_go. cbn [call_out]. reflexivity. }
  ch_go. subst CALL.
  match goal with |- context [step M (exec F M) (ICall 0) ?s1 [V32 ?W]] =>
    pose proof (GirWasmAlloc.alloc_spec M F s1 W [] hp H0 ltac:(cbn [s_globals s_mem]; exact Har) ltac:(lia)) as AS;
    pose proof (GirWasmAlloc.alloc_fuel M F s1 W [] H0 ltac:(lia)) as AF;
    destruct (step M (exec F M) (ICall 0) s1 [V32 W]) as [s' st' | | | |] eqn:EA end;
    try contradiction.
  2: { left. reflexivity. }
  destruct AS as [Est [Hloc [Har1 [Htl [Hsame Hsz]]]]].
  destruct s' as [l1 g1 m1]. cbn [s_locals s_globals s_mem] in *. subst st' l1.
  ch_go. subst BLK. remember (ILoop None ch_body) as LOOP eqn:HL.
  ch_go. subst LOOP.
  assert (Hq8 : 8 <= Z.of_N hp) by lia.
  assert (Hqn : Z.of_N hp + 16 * n < 2 ^ 32).
  { pose proof Har1 as [_ [_ [_ [_ [H32' _]]]]]. lia. }
  assert (Hmsz : (Z.to_N (Z.of_N hp + 16 * n) <= mem_size m1)%N).
  { pose proof Har1 as [_ [_ [Hle1 _]]]. lia. }
  replace [V32 pa; V32 n; V32 (Z.of_N hp); V32 n; V32 0; V32 0]
    with (CL pa n (Z.of_N hp) (Z.of_nat (String.length str)) (hd n (Z.of_N hp) (Z.of_nat (String.length str))) 0)
    by (unfold CL, hd; fold n; rewrite Z.eqb_refl; reflexivity).
  destruct (ch_loop M g1 pa n (Z.of_N hp) (String.length str) F m1 0 ltac:(lia) ltac:(lia) ltac:(lia) Hqn
              ltac:(lia) ltac:(lia) Hmsz ltac:(intros j Hj; lia)) as [m' [c' [E [P [B C]]]]].
  rewrite E. cbn [seq step block_out bt_arity Nat.leb Datatypes.length firstn List.app nth_error CL s_locals].
  cbn [call_out Datatypes.length Nat.eqb List.app s_globals s_mem].
  right. exists g1, m', (hp + Z.to_N (n * 16))%N, (hd n (Z.of_N hp) 0).
  split; [reflexivity |].
  pose proof Har1 as [g2 [Eg2 [Hle2 [H82 [H322 Hpg2]]]]].
  split; [exists g2; unfold mem_size in *; rewrite P; repeat split; assumption |].
  split; [exact Htl |]. split; [lia |].
  assert (Sb : same_below hp (mem_bytes m) (mem_bytes m')).
  { intros x Hx. rewrite B by lia. apply Hsame. lia. }
  split; [exact Sb |].
  cbn [fsY].
  destruct (ch_cells pa n (Z.of_N hp) (mem_bytes m') (hp + Z.to_N (n * 16))%N a b (list_ascii_of_string str)
              ltac:(rewrite ch_len; reflexivity) ltac:(lia) Hq8 ltac:(lia) Hqn ltac:(lia) ltac:(lia) C
              ltac:(intros j ch Ej; rewrite Sb by (pose proof (proj1 (nth_error_Some (list_ascii_of_string str) j) ltac:(congruence)); rewrite ch_len in *; lia);
                    exact (ch_str_bytes _ _ _ _ _ _ Sa Ej))
              ltac:(replace (Z.to_N n) with (N.of_nat (String.length str)) by lia; exact Oa)
              _ 0 eq_refl ltac:(lia)) as [Cc Co].
  cbn [Z.of_nat skipn] in Cc, Co.
  split; [split; [unfold hd; destruct (0 =? n); lia | exact Cc] | exact Co].
Qed.

(** ** The instance *)

Lemma fsY_YS : forall a b m lim ws v, fsY a b m lim YS ws v ->
  exists p s, ws = [V32 p; V32 (Z.of_nat (String.length s))] /\ v = GS s /\ 0 <= p < 2 ^ 32 /\
    str_at m lim (Z.to_N p) s /\ outs a b (Z.to_N p) (N.of_nat (String.length s)).
Proof.
  intros a b m lim [|[p|] [|[n|] [|]]] [] H; cbn [fsY] in H; try contradiction.
  destruct H as [[P [-> S]] O]. exists p, s. auto.
Qed.

Theorem chars_inst : forall L, inst_ok GirWasm.alloc L (PUn OChars) [YS] (YL YS) f_chars.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [str [-> [-> [Pa Sa]]]]].
  rewrite chars_sem. cbn [rev List.app].
  assert (Oa : outs hp hp (Z.to_N pa) (N.of_nat (String.length str))) by (intros x _ _; lia).
  pose proof (fun F HF => chars_call L M k s st hp pa str hp hp F Hpre Hk Har (N.le_refl _) Pa Sa Oa HF) as C.
  split.
  - apply call_spec_fuel with (N := (String.length str + 3)%nat). intros F HF.
    destruct (C F HF) as [Et | [g1 [m1 [hp1 [h [Eo [Ar [Tl [Hle [Sb Fs]]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec s_locals s_globals s_mem].
    exists (GL (map gs1 (list_ascii_of_string str))), hp1, [V32 h].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [exact Tl |].
    split; [exact Ar |]. split; [exact Hle |]. split; [exact Sb |].
    exact (fsY_rflat _ _ _ _ _ _ _ Fs).
  - intros v _. exists (String.length str + 3)%nat.
    destruct (C _ (le_n _)) as [Et | [g1 [m1 [hp1 [h [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem chars_instF : forall L, inst_okF GirWasm.alloc L (PUn OChars) [YS] (YL YS) f_chars.
Proof.
  intros L M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (fsY_YS _ _ _ _ _ _ A1) as [pa [str [-> [-> [Pa [Sa Oa]]]]]].
  rewrite chars_sem. cbn [rev List.app].
  apply call_specF_fuel with (N := (String.length str + 3)%nat). intros F HF.
  destruct (chars_call L M k s st hp pa str a b F Hpre Hk Har Hb Pa Sa Oa HF)
    as [Et | [g1 [m1 [hp1 [h [Eo [Ar [Tl [Hle [Sb Fs]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  rewrite (arena_hp_uniq _ _ _ _ Har2 Ar).
  change (V32 h :: st) with (rev [V32 h] ++ st) in Est. apply res_inj in Est. subst res.
  injection Ev as <-. exact Fs.
Qed.

Print Assumptions chars_call.
Print Assumptions chars_inst.
Print Assumptions chars_instF.
