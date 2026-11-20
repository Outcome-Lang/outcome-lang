(** * Delta states as overlay tables: the generator [gend] (step 3 of the
    compiled incremental maintenance design, docs/archive/research/wasm_backend.md)

    [GirSkipW.genw] keeps each state relation as one sorted table and
    rebuilds it by a whole merge whenever the relation changes: O(rows) per
    write. [gend] keeps genw's frame (carried tables only, read through
    views; the flags row; cached heads; [wstrata]; the next-state code of
    [GirSkip]) and carries each delta state (a state relation whose next
    rules [GirSkip.cgk_one] takes in its [KAnti] form, with flat columns:
    [is_delta]) as a base [B] and two overlays [P] (added rows) and [M]
    (removed base rows) ([GirDeltaSub]):
    - the strata read the table through [GirDeltaSub.dsub]: scans run over
      [B] between the overlays' rows; other reads merge;
    - the next state is the overlay update from the removed rows [R] and the
      added rows [A] that cgk_one's code computes: [P' = (P \ R) ∪ (A \ M)],
      [M' = (M ∪ (R \ P)) \ A], with [B] as it is, O(overlays + changes);
      once the overlays grow past about [2 √|B|] rows, a compaction merges
      them into a new base;
    - a tick whose inputs have facts of the relation computes its table and
      next table as cgk_one does (O(rows)), with empty overlays.

    The carried tables: genw's (each delta state's table is its base),
    then [P] and [M] of each delta state, named by more strings of '~'. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Incr IncrProof Gir GirFacts GirGen GirProof GirCarried GirInPlace GirSkip GirSkipW GirIndex GirDeltaSub.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** Which state relations are kept as overlays *)

Definition is_delta (p : prog) (h : rel) : bool :=
  let rs := next_rules p in
  match np_mode (nplan_of rs h), cols (decls p) h with
  | KAnti _, Some ts => anti_ok h (length ts) (np_keeps (nplan_of rs h)) && forallb flat_ty ts
  | _, _ => false
  end.

Definition delta_states (p : prog) : list rel := filter (is_delta p) (states_of p).

(** An empty table of these columns. *)
Definition empty_tab (ts : list ty) : ge := XPrim PArr [XPrim (PSortRows ts) [XNil]].

(** ** One delta state's next tables and deltas

    [cgk_one]'s code up to the removed rows [R] (through [dsub]), then the
    added rows [A] (rows of the generators the table lacks, by [omem]),
    then the next [P], [M], [B]. [o]: the tick's table ([B] where the plain
    code reads the table); [cb], [cp], [cm]: the carried tables (views);
    [i]: the relation's input rows. *)

(** Whether to compact: [(|P| + |M|)² > 4 |B| + 4096]. *)
Definition compact_test (b pa ma : nat) : ge :=
  XLet (XPrim (PBin OAdd) [XPrim PLen [XGlob pa]; XPrim PLen [XGlob ma]])
    (XPrim (PBin OLt) [XPrim (PBin OAdd) [XPrim (PBin OMul) [XConst (GI 4); XPrim PLen [XGlob b]]; XConst (GI 4096)];
                       XPrim (PBin OMul) [XVar 0; XVar 0]]).

(** cgk_one's code up to the removed rows, through [dsub] (definitions
    [g .. g + 4]: the generators' rows, the candidates, their table, the
    kept ones, the removed rows). *)
Definition cgd_core (D : list ovl) (ts : list ty) (eG eC eK : ge) (g : nat) : list ge :=
  map (dsub D) [eG; eC; XPrim PArr [XGlob (S g)]; eK;
                XPrim (PMinusRows ts) [XPrim (PMinusRows ts) [XGlob (S g); XGlob (S (S (S g)))]; XGlob g]].

(** cgk_one's next table (when the inputs have facts of the relation). *)
Definition cgd_full (b g : nat) (ts : list ty) : ge :=
  let gR := S (S (S (S g))) in
  XMatchL (XGlob gR) (XMatchL (XGlob (S gR)) (XGlob b)
    (XPrim PArr [XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [XPrim PToList [XGlob b]; XGlob gR]; XGlob g]]))
    (XPrim PArr [XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [XPrim PToList [XGlob b]; XGlob gR]; XGlob g]]).

(** The added rows, the next overlays, compaction, the next base
    (definitions [g + 5 .. g + 14]). *)
Definition cgd_upd (o : ovl) (ts : list ty) (i g : nat) : list ge :=
  let b := ov_b o in let pp := ov_p o in let mm := ov_m o in
  let gR := S (S (S (S g))) in let gA := S gR in
  let gPl := S gA in let gMl := S gPl in let gPa := S gMl in let gMa := S gPa in
  let gcp := S gMa in let gB' := S gcp in let gP' := S gB' in
  [onot_in o (XGlob g);
   XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [XPrim PToList [XGlob pp]; XGlob gR];
                          XPrim (PMinusRows ts) [XGlob gA; XPrim PToList [XGlob mm]]];
   XPrim (PMinusRows ts) [XPrim (PMergeRows ts) [XPrim PToList [XGlob mm];
                                                 XPrim (PMinusRows ts) [XGlob gR; XPrim PToList [XGlob pp]]];
                          XGlob gA];
   XPrim PArr [XGlob gPl];
   XPrim PArr [XGlob gMl];
   compact_test b gPa gMa;
   XMatchL (XGlob i)
     (XIf (XGlob gcp) (XPrim PArr [XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [XPrim PToList [XGlob b]; XGlob gMl];
                                                          XGlob gPl]])
          (XGlob b))
     (cgd_full b g ts);
   XMatchL (XGlob i) (XIf (XGlob gcp) (empty_tab ts) (XGlob gPa)) (empty_tab ts);
   XMatchL (XGlob i) (XIf (XGlob gcp) (empty_tab ts) (XGlob gMa)) (empty_tab ts);
   XPrim (PBin OAdd) [XPrim PLen [XGlob gB']; XPrim PLen [XGlob gP']]].

(** The added and removed rows. *)
Definition cgd_ad (ts : list ty) (cb cp cm i g : nat) : ge :=
  let gB' := S (S (S (S (S (S (S (S (S (S (S g)))))))))) in
  XMatchL (XGlob i) (dec_rows (XGlob (S (S (S (S (S g)))))) ts)
    (dec_rows (XPrim (PMinusRows ts) [flist (mk_ovl gB' (S gB') (S (S gB')) ts); flist (mk_ovl cb cp cm ts)]) ts).

Definition cgd_dl (ts : list ty) (cb cp cm i g : nat) : ge :=
  let gB' := S (S (S (S (S (S (S (S (S (S (S g)))))))))) in
  XMatchL (XGlob i) (dec_rows (XGlob (S (S (S (S g))))) ts)
    (dec_rows (XPrim (PMinusRows ts) [flist (mk_ovl cb cp cm ts); flist (mk_ovl gB' (S gB') (S (S gB')) ts)]) ts).

Definition cgd_one (C : cctx) (rs : list rule) (D : list ovl) (h : rel) (o : ovl) (cb cp cm i : nat) (s : gstate)
    : option (gstate * (nat * nat * nat * ge * ge)) :=
  let np := nplan_of rs h in
  match np_mode np, tyof C h, tabof C h with
  | KAnti cs, Some ts, Some T =>
      if negb (anti_ok h (length ts) (np_keeps np) && Nat.eqb T (ov_b o)) then None else
      do eG <- cg_merge (fun _ => C) ts (np_gens np) XNil;
      do eC <- cg_merge (fun _ => C) ts cs XNil;
      do eK <- cg_merge (fun _ => set_tab C h (S (S (gs_ng s)))) ts (keep_rules rs h) XNil;
      let g := gs_ng s in
      let gB' := S (S (S (S (S (S (S (S (S (S (S g)))))))))) in
      Some (mk_gstate (gs_defs s ++ cgd_core D ts eG eC eK g ++ cgd_upd o ts i g) (g + 15) (gs_ctx s),
            (gB', S gB', S (S gB'), cgd_ad ts cb cp cm i g, cgd_dl ts cb cp cm i g))
  | _, _, _ => None
  end.

(** ** All states' next tables

    [hs]: each state relation with its carried table's view and its input
    rows; [od]: for each delta state, its tick's overlays and the views of
    its carried [P] and [M]. A plain state relation gets [skip_next]'s
    block (through [dsub]); a delta state the block of [cgd_one]'s code.
    Each entry: the next table, the deltas' globals, and (delta states) the
    next [P] and [M]. *)
Fixpoint dnext (C : cctx) (gvalid : nat) (F : list (rel * nat)) (rs : list rule) (D : list ovl)
    (hs : list (rel * (nat * nat))) (od : list (rel * (ovl * (nat * nat)))) (s : gstate)
    (acc : list (nat * nat * nat * option (nat * nat))) : option (gstate * list (nat * nat * nat * option (nat * nat))) :=
  match hs with
  | [] => Some (s, acc)
  | (h, (c, i)) :: hs' =>
      let gd := gs_ng s in
      let s1 := add_def s (XIf (XGlob gvalid) (any_flag F (next_reads rs h)) gtrue) in
      match lookup od h with
      | Some (o, (cp, cm)) =>
          do r <- cgd_one C rs D h o c cp cm i s1;
          let '(s2, (gB', gP', gM', ad, dl)) := r in
          let ds := skipn (length (gs_defs s1)) (gs_defs s2) in
          let gb := gs_ng s1 in
          let s3 := add_def s1 (XIf (XGlob gd) (glets ds (XTup [XGlob gB'; XGlob gP'; XGlob gM'; ad; dl]))
                                    (XTup [XGlob c; XGlob cp; XGlob cm; XNil; XNil])) in
          let s4 := mk_gstate (gs_defs s3 ++ proj_defs 5 gb) (gs_ng s3 + 5) (gs_ctx s3) in
          dnext C gvalid F rs D hs' od s4
                (acc ++ [(gs_ng s3, S (S (S (gs_ng s3))), S (S (S (S (gs_ng s3)))), Some (S (gs_ng s3), S (S (gs_ng s3))))])
      | None =>
          do r <- cgk_one C rs h c i s1;
          match r with
          | (s2, [(gN, (ad, dl))]) =>
              let ds := skipn (length (gs_defs s1)) (gs_defs s2) in
              let gb := gs_ng s1 in
              let s3 := add_def s1 (dsub D (XIf (XGlob gd) (glets ds (XTup [XGlob gN; ad; dl])) (XTup [XGlob c; XNil; XNil]))) in
              let s4 := mk_gstate (gs_defs s3 ++ proj_defs 3 gb) (gs_ng s3 + 3) (gs_ctx s3) in
              dnext C gvalid F rs D hs' od s4 (acc ++ [(gs_ng s3, S (gs_ng s3), S (S (gs_ng s3)), None)])
          | _ => None
          end
      end
  end.

(** ** The generator *)

(** A relation's place in a list (first), an index map's entry, a type map's entry. *)
Fixpoint dindex (l : list rel) (r : rel) : nat :=
  match l with [] => 0 | x :: l' => if String.eqb x r then 0 else S (dindex l' r) end.
Definition lk0 (l : list (rel * nat)) (r : rel) : nat := match lookup l r with Some i => i | None => 0 end.
Definition tsof (tys : list (rel * list ty)) (r : rel) : list ty := match lookup tys r with Some ts => ts | None => [] end.

Definition gend (fuel : nat) (p : prog) : option gcodec :=
  let D := decls p in
  let R := rsort (map rname D) in
  if negb (wf_prog p && rstrict R && Nat.ltb 0 fuel && strata_sep (strata p) []) then None else
  let n := length R in
  do tys <- all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R);
  let outs := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R in
  let states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R in
  let k := length states in
  let H := wheads p in
  let m := length H in
  let DS := filter (is_delta p) states in
  let kd := length DS in
  let K := states ++ wnames (S m + 2 * kd) in
  if negb (rstrict K) then None else
  let nc := k + m + 1 + 2 * kd in
  do stys <- all_some (map (lookup tys) states);
  do htys <- all_some (map (lookup tys) H);
  let cidx := combine states (seq n k) in
  let ridx := combine R (seq 0 n) in
  do sins <- all_some (map (lookup ridx) states);
  (* each delta state: its relation index, its state index, its columns, its place among the delta states *)
  let i_of := lk0 ridx in
  let j_of := lk0 (combine states (seq 0 k)) in
  let ts_of := tsof tys in
  let jd_of := dindex DS in
  let cp0 := n + (k + m + 1) in
  let gv0 := n + nc + n in
  let gvp0 := gv0 + (k + m) in
  let grow := gvp0 + 2 * kd in
  let gvalid := S grow in
  let gf0 := S gvalid in
  let go0 := gf0 + n in
  (* the relations' tables: a delta state's is its carried base, or with input facts its whole table with them *)
  let encs := map (fun ir => if mem (fst ir) DS then
                               let r := fst ir in
                               XMatchL (XGlob (snd ir)) (XGlob (n + j_of r))
                                 (XPrim PArr [XPrim (PMergeRows (ts_of r))
                                                [flist (mk_ovl (n + j_of r) (cp0 + 2 * jd_of r) (S (cp0 + 2 * jd_of r)) (ts_of r));
                                                 enc_rows (snd ir) (ts_of r)]])
                             else enc_c tys cidx ir) ridx in
  let views := map (fun j => view (n + j)) (seq 0 (k + m)) ++ map (fun j => view (cp0 + j)) (seq 0 (2 * kd)) in
  let aux := [XPrim PGet [XGlob (n + (k + m)); XConst (GI 0)]; XProj (S n) n (XGlob grow)] in
  let bflags := map (fun q => XIf (XGlob gvalid) (gor (XProj (S n) q (XGlob grow)) (nonempty_in q)) gtrue) (seq 0 n) in
  (* the tick's overlays: the carried ones, or empty with input facts (after
     checking the length of the whole table) *)
  let ovls := flat_map (fun r => [XMatchL (XGlob (i_of r)) (XGlob (cp0 + 2 * jd_of r))
                                    (XLet (XPrim PLen [XGlob (n + nc + i_of r)]) (empty_tab (ts_of r)));
                                  XMatchL (XGlob (i_of r)) (XGlob (S (cp0 + 2 * jd_of r))) (empty_tab (ts_of r))]) DS in
  let Dov := flat_map (fun r => [mk_ovl (n + nc + i_of r) (go0 + 2 * jd_of r) (S (go0 + 2 * jd_of r)) (ts_of r);
                                 mk_ovl (gv0 + j_of r) (gvp0 + 2 * jd_of r) (S (gvp0 + 2 * jd_of r)) (ts_of r)]) DS in
  let od := map (fun r => (r, (mk_ovl (n + nc + i_of r) (go0 + 2 * jd_of r) (S (go0 + 2 * jd_of r)) (ts_of r),
                               (gvp0 + 2 * jd_of r, S (gvp0 + 2 * jd_of r))))) DS in
  let pre := encs ++ views ++ aux ++ bflags ++ ovls in
  let C0 := mk_cctx (combine R (seq (n + nc) n)) tys in
  let s0 := mk_gstate pre (go0 + 2 * kd) C0 in
  let ms0 := mk_mstate s0 (combine R (seq gf0 n)) (combine H (seq (gv0 + k) m)) gvalid in
  do ms1 <- wstrata fuel D ms0 (strata p);
  let s1 := ms_g ms1 in
  let ds1 := skipn (length pre) (gs_defs s1) in
  let s1' := mk_gstate (pre ++ map (dsub Dov) ds1) (gs_ng s1) (gs_ctx s1) in
  do s2n <- dnext (gs_ctx s1) gvalid (ms_flags ms1) (next_rules p) Dov (combine states (combine (seq gv0 k) sins)) od s1' [];
  let (s2, nexts) := s2n in
  do outt <- all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                     | Some T, Some ts => Some (T, ts) | _, _ => None end) outs);
  do hT <- all_some (map (tabof (gs_ctx s2)) H);
  let sidx := combine states nexts in
  let oflags := map (fun ir => match lookup sidx (fst ir) with
                               | Some (_, ga, gl, _) => gor (nonempty_in (snd ir))
                                                          (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                               | None => nonempty_in (snd ir)
                               end) ridx in
  let novs := flat_map (fun x => match snd x with Some (gp, gm) => [XGlob gp; XGlob gm] | None => [] end) nexts in
  let pad := nils (S m + 2 * kd) in
  (* as genw's: every next carried table a global, the flags row the last
     definition *)
  let step := mk_gprog (gs_defs s2 ++ [one_row (oflags ++ [gtrue])])
                (XTup (map (fun tt => dec_table (fst tt) (snd tt)) outt
                       ++ (map (fun x => let '(_, ga, _, _) := x in XGlob ga) nexts ++ pad)
                       ++ (map (fun x => let '(_, _, gl, _) := x in XGlob gl) nexts ++ pad)
                       ++ (map (fun x => let '(gN, _, _, _) := x in XGlob gN) nexts
                           ++ map XGlob hT ++ [XGlob (gs_ng s2)] ++ novs))) in
  (* the state tables from their facts (a delta state's as its base); the
     head tables empty; the flags row; the overlays empty: the carried
     tables, each a definition, in order; then each base's length (its
     range check) *)
  let load := mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys)
                        ++ map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys
                        ++ [one_row (map (fun _ => gtrue) R ++ [gfalse])]
                        ++ flat_map (fun r => [empty_tab (ts_of r); empty_tab (ts_of r)]) DS
                        ++ map (fun r => XPrim PLen [XGlob (nc + j_of r)]) DS)
                       (XTup (map XGlob (seq nc nc))) in
  let dump := mk_gprog []
                (XTup (map (fun jt => if mem (fst (snd jt)) DS then
                                        let r := fst (snd jt) in
                                        dec_rows (flist (mk_ovl (fst jt) (k + m + 1 + 2 * jd_of r) (S (k + m + 1 + 2 * jd_of r)) (ts_of r)))
                                                 (snd (snd jt))
                                      else dec_table (fst jt) (snd (snd jt))) (combine (seq 0 k) (combine states stys))
                       ++ nils (S m + 2 * kd))) in
  Some (mk_gcodec step load dump R outs K).

(** The column types of the carried tables, for the host: genw's, then
    each delta state's two overlays. *)
Definition gend_sts (p : prog) : option (list (list ty)) :=
  let D := decls p in
  match genw_sts p, all_some (map (cols D) (delta_states p)) with
  | Some l, Some dl => Some (l ++ flat_map (fun ts => [ts; ts]) dl)
  | _, _ => None
  end.

(** On the program with equality indexes, as [GirIndex.genwx]. *)
Definition gendx (fuel : nat) (p : prog) : option gcodec := if ix_hyg p then gend fuel (ix_prog p) else None.
Definition gendx_sts (p : prog) : option (list (list ty)) := gend_sts (ix_prog p).

(** * Proofs: one delta state's next tables *)


(** ** Membership through the overlays *)

Lemma oview_nil : forall B, oview B [] [] = B.
Proof. intros B. unfold oview. rewrite gminus_nil_r, gmerge_nil_r. reflexivity. Qed.

Lemma row_in_decoded : forall gs vss x vs, all_some (map row_args gs) = Some vss -> row_args x = Some vs ->
  (In vs vss <-> In x gs).
Proof.
  intros gs vss x vs Hg Hx. rewrite (decoded_in gs vss vs Hg). split.
  - intros [g [Hg' Rg]]. rewrite (row_args_inj x g vs Hx Rg). exact Hg'.
  - intros H. exists x. auto.
Qed.

Lemma mem_row_some : forall G E T ts gs x, nth_error G T = Some (GA gs) -> Forall good_row gs -> StronglySorted nlt gs ->
  in_range (Z.of_nat (length gs)) = true -> good_row x -> exists b, geval G (x :: E) (mem_row T ts) = Some b.
Proof.
  intros G E T ts gs x HT GS SS R [lx [vx [-> Hx]]]. unfold mem_row. rewrite geval_let.
  destruct (gbs_fuel_ok (row_below (GT lx)) gs R) as [r Hr].
  assert (Lr : r <= length gs).
  { destruct (gbs_spec bs_fuel (row_below (GT lx)) gs 0 (length gs) r) as [L _]; try lia; auto.
    - intros i j xi xj Hij Ei Ej Bj. unfold row_below in *. destruct (row_cmp xj (GT lx)) eqn:Ec; try discriminate.
      rewrite (row_cmp_htrans xi xj (GT lx) (forall_in _ _ _ GS (nth_error_In _ _ Ei)) (forall_in _ _ _ GS (nth_error_In _ _ Ej))
                 ltac:(exists lx, vx; auto) (snth' gs SS i j xi xj Hij Ei Ej) Ec). reflexivity.
    - intros i y Hi Hge. apply nth_error_Some_length' in Hi. lia. }
  assert (Er : geval G (GT lx :: E) (rbsearch T ts) = Some (GI (Z.of_nat r))).
  { unfold rbsearch. rewrite geval_prim. cbn [gevals geval nth_error]. rewrite HT, prim_rbsearch_GA, Hr. cbn [bs_result].
    rewrite (in_range_le _ _ R Lr). reflexivity. }
  rewrite Er. rewrite geval_if. cbn [geval nth_error]. rewrite HT. cbn [prim_sem]. rewrite R. cbn.
  destruct (Z.ltb (Z.of_nat r) (Z.of_nat (length gs))) eqn:Lt; cbn; [| eauto].
  apply Z.ltb_lt in Lt. rewrite (proj2 (Z.leb_le 0 (Z.of_nat r))) by lia. rewrite Nat2Z.id.
  destruct (nth_error gs r) as [y|] eqn:Ey; [| apply nth_error_None in Ey; lia].
  destruct (forall_in _ _ _ GS (nth_error_In _ _ Ey)) as [ly [vy [-> Hy]]]. cbn. rewrite Hy, Hx. cbn.
  destruct (vals_cmp vy vx); cbn; eauto.
Qed.

Lemma mem_val : forall G E T ts X x b, nth_error G T = Some (GA X) -> Forall good_row X -> StronglySorted nlt X -> good_row x ->
  geval G (x :: E) (mem_row T ts) = Some b -> exists bb, b = GB bb /\ (bb = true <-> In x X).
Proof.
  intros G E T ts X x b HT GX SX [lx [vx [Ex Hx]]] Hg.
  destruct (decoded_exists X GX) as [vss Hv].
  assert (Rx : row_args x = Some vx) by (rewrite Ex; exact Hx).
  rewrite (mem_row_ok G E T ts X vss x vx b HT Hv (rows_decoded_sorted X vss Hv SX) Rx Hg).
  eexists. split; [reflexivity |]. rewrite <- (row_in_decoded X vss x vx Hv Rx).
  destruct (in_dec (list_eq_dec value_eq_dec) vx vss); split; auto; discriminate.
Qed.

(** [omem] through the overlays is [mem_row] on the table they stand for. *)
Lemma omem_ok : forall Gd Gm E o ts B P M x w,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  nth_error Gm (ov_b o) = Some (GA (oview B P M)) -> oinv B P M -> good_row x ->
  geval Gd (x :: E) (omem o) = Some w -> geval Gm (x :: E) (mem_row (ov_b o) ts) = Some w.
Proof.
  intros Gd Gm E o ts B P M x w HB HP HM HF H Gx Hg.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB R]]]]]]]].
  destruct (oview_good B P M H) as [GF SF]. destruct (oview_range B P M H) as [RF RB].
  destruct (mem_row_some Gm E (ov_b o) ts _ x HF GF SF RF Gx) as [bF EF].
  destruct (mem_val Gm E (ov_b o) ts _ x bF HF GF SF Gx EF) as [cF [-> IF]].
  rewrite EF. f_equal. unfold omem in Hg. rewrite geval_if in Hg.
  destruct (geval Gd (x :: E) (mem_row (ov_p o) (ov_ts o))) as [bP|] eqn:EP; [| discriminate].
  destruct (mem_val Gd E (ov_p o) (ov_ts o) P x bP HP GP SP Gx EP) as [cP [-> IP]].
  assert (IFx : In x (oview B P M) <-> (In x B /\ ~ In x M) \/ In x P) by exact (oview_in B P M H x).
  destruct cP.
  - injection Hg as <-. f_equal. apply IF, IFx. right. apply IP. reflexivity.
  - rewrite geval_if in Hg.
    destruct (geval Gd (x :: E) (mem_row (ov_b o) (ov_ts o))) as [bB|] eqn:EB; [| discriminate].
    destruct (mem_val Gd E (ov_b o) (ov_ts o) B x bB HB GB SB Gx EB) as [cB [-> IB]].
    destruct cB.
    + rewrite geval_if in Hg.
      destruct (geval Gd (x :: E) (mem_row (ov_m o) (ov_ts o))) as [bM|] eqn:EM; [| discriminate].
      destruct (mem_val Gd E (ov_m o) (ov_ts o) M x bM HM GM SM Gx EM) as [cM [-> IM]].
      destruct cM; injection Hg as <-; f_equal.
      * destruct cF; [| reflexivity]. exfalso. destruct (proj1 IFx (proj1 IF eq_refl)) as [[_ Hn] | Hp].
        -- apply Hn, IM. reflexivity.
        -- apply IP in Hp. discriminate.
      * apply IF, IFx. left. split; [apply IB; reflexivity |]. intros Hm. apply IM in Hm. discriminate.
    + injection Hg as <-. f_equal. destruct cF; [| reflexivity]. exfalso.
      destruct (proj1 IFx (proj1 IF eq_refl)) as [[Hb _] | Hp]; [apply IB in Hb | apply IP in Hp]; discriminate.
Qed.

(** The rows a table lacks, through the overlays. *)
Lemma onot_in_ok : forall Gd Gm E o ts B P M l ml v,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  nth_error Gm (ov_b o) = Some (GA (oview B P M)) -> oinv B P M ->
  geval Gd E l = Some (GL ml) -> geval Gm E l = Some (GL ml) -> Forall good_row ml ->
  geval Gd E (onot_in o l) = Some v -> geval Gm E (not_in (ov_b o) ts l) = Some v.
Proof.
  intros Gd Gm E o ts B P M l ml v HB HP HM HF H Hld Hlm Gml Hg. unfold onot_in in Hg. unfold not_in.
  rewrite geval_foldr, Hld in Hg. rewrite geval_foldr, Hlm. cbn [geval] in Hg |- *. clear Hld Hlm.
  revert v Hg. induction ml as [|x ml IH]; intros v Hg; cbn [foldr_go] in Hg |- *; [exact Hg |].
  inversion Gml as [| ? ? Gx Gml']; subst.
  destruct (foldr_go Gd E (XIf (omem o) (XVar 1) (XCons (XVar 0) (XVar 1))) (GL []) ml) as [acc|] eqn:Ea; [| discriminate].
  rewrite (IH Gml' acc eq_refl). rewrite geval_if in Hg |- *.
  destruct (geval Gd (x :: acc :: E) (omem o)) as [w|] eqn:Ew; [| discriminate].
  rewrite (omem_ok Gd Gm (acc :: E) o ts B P M x w HB HP HM HF H Gx Ew).
  destruct w as [| [|] | | | | | | | | |]; try discriminate; cbn [geval nth_error] in Hg |- *; exact Hg.
Qed.

(** ** One delta state's next tables *)

Lemma cgd_one_shape : forall C rs D h o cb cp cm i s s2 e,
  cgd_one C rs D h o cb cp cm i s = Some (s2, e) ->
  exists cs0 ts eG eC eK,
    np_mode (nplan_of rs h) = KAnti cs0 /\ tyof C h = Some ts /\ tabof C h = Some (ov_b o) /\
    anti_ok h (length ts) (np_keeps (nplan_of rs h)) = true /\
    cg_merge (fun _ => C) ts (np_gens (nplan_of rs h)) XNil = Some eG /\
    cg_merge (fun _ => C) ts cs0 XNil = Some eC /\
    cg_merge (fun _ => set_tab C h (S (S (gs_ng s)))) ts (keep_rules rs h) XNil = Some eK /\
    s2 = mk_gstate (gs_defs s ++ cgd_core D ts eG eC eK (gs_ng s) ++ cgd_upd o ts i (gs_ng s)) (gs_ng s + 15) (gs_ctx s) /\
    e = (S (S (S (S (S (S (S (S (S (S (S (gs_ng s))))))))))), S (S (S (S (S (S (S (S (S (S (S (S (gs_ng s)))))))))))),
         S (S (S (S (S (S (S (S (S (S (S (S (S (gs_ng s))))))))))))),
         cgd_ad ts cb cp cm i (gs_ng s), cgd_dl ts cb cp cm i (gs_ng s)).
Proof.
  intros C rs D h o cb cp cm i s s2 e H. unfold cgd_one in H.
  destruct (np_mode (nplan_of rs h)) as [| cs0 |] eqn:Hm; try discriminate.
  destruct (tyof C h) as [ts|] eqn:Hts; [| discriminate]. destruct (tabof C h) as [T|] eqn:HT; [| discriminate].
  destruct (anti_ok h (length ts) (np_keeps (nplan_of rs h)) && Nat.eqb T (ov_b o)) eqn:Hok; [| discriminate].
  apply andb_true_iff in Hok as [Hok ET]. apply PeanoNat.Nat.eqb_eq in ET. subst T. cbn [negb] in H.
  destruct (cg_merge (fun _ => C) ts (np_gens (nplan_of rs h)) XNil) as [eG|] eqn:HeG; [| discriminate]. cbn [obind] in H.
  destruct (cg_merge (fun _ => C) ts cs0 XNil) as [eC|] eqn:HeC; [| discriminate]. cbn [obind] in H.
  destruct (cg_merge (fun _ => set_tab C h (S (S (gs_ng s)))) ts (keep_rules rs h) XNil) as [eK|] eqn:HeK; [| discriminate].
  cbn [obind] in H. injection H as <- <-.
  exists cs0, ts, eG, eC, eK. repeat split; assumption.
Qed.

Lemma orel_fresh : forall D Gd Gm k, orel D Gd Gm -> ovl_of D (length Gd + k) = None.
Proof.
  intros D Gd Gm k [_ [_ S]]. destruct (ovl_of D (length Gd + k)) as [o|] eqn:E; [| reflexivity].
  destruct (S _ o E) as [B [P [M [HB _]]]]. apply nth_error_Some_length' in HB. lia.
Qed.

Lemma orel_same : forall D Gd Gm i, orel D Gd Gm -> ovl_of D i = None -> nth_error Gd i = nth_error Gm i.
Proof. intros D Gd Gm i [_ [N _]] H. exact (N i H). Qed.

(** Evaluating [prim] of a merge or subtraction of lists. *)
Lemma minus_gl : forall G rho ts a b v, geval G rho (XPrim (PMinusRows ts) [a; b]) = Some v ->
  exists la lb, geval G rho a = Some (GL la) /\ geval G rho b = Some (GL lb) /\ v = GL (gminus row_cmp la lb).
Proof.
  intros G rho ts a b v H. rewrite geval_prim in H. cbn [gevals] in H.
  destruct (geval G rho a) as [[| | | | | | | la | | |]|]; try discriminate;
  destruct (geval G rho b) as [[| | | | | | | lb | | |]|]; try discriminate. injection H as <-. eauto.
Qed.

Lemma merge_gl : forall G rho ts a b v, geval G rho (XPrim (PMergeRows ts) [a; b]) = Some v ->
  exists la lb, geval G rho a = Some (GL la) /\ geval G rho b = Some (GL lb) /\ v = GL (gmerge row_cmp la lb).
Proof.
  intros G rho ts a b v H. rewrite geval_prim in H. cbn [gevals] in H.
  destruct (geval G rho a) as [[| | | | | | | la | | |]|]; try discriminate;
  destruct (geval G rho b) as [[| | | | | | | lb | | |]|]; try discriminate. injection H as <-. eauto.
Qed.

Lemma tolist_ga : forall G rho T L, nth_error G T = Some (GA L) -> geval G rho (XPrim PToList [XGlob T]) = Some (GL L).
Proof. intros G rho T L H. rewrite geval_prim. cbn [gevals geval]. rewrite H. reflexivity. Qed.

Lemma flist_ok : forall G rho o B P M, nth_error G (ov_b o) = Some (GA B) -> nth_error G (ov_p o) = Some (GA P) ->
  nth_error G (ov_m o) = Some (GA M) -> geval G rho (flist o) = Some (GL (oview B P M)).
Proof.
  intros G rho o B P M HB HP HM. unfold flist. repeat (rewrite geval_prim; cbn [gevals]). cbn [geval].
  rewrite HB, HP, HM. reflexivity.
Qed.

Lemma empty_tab_ok : forall G rho ts, geval G rho (empty_tab ts) = Some (GA []).
Proof. reflexivity. Qed.

Ltac step_def Hu v E :=
  rewrite run_defs_cons in Hu;
  match type of Hu with
  | context [match geval ?G [] ?d with Some _ => _ | None => None end] =>
      destruct (geval G [] d) as [v|] eqn:E; [| cbv beta iota in Hu; discriminate]
  end.

Lemma nth_len : forall {A} (G l : list A) k, nth_error (G ++ l) (length G + k) = nth_error l k.
Proof. intros A G l k. rewrite nth_error_app2 by lia. f_equal. lia. Qed.

Lemma compact_gb : forall G rho b pa ma w, geval G rho (compact_test b pa ma) = Some w -> exists bb, w = GB bb.
Proof.
  intros G rho b pa ma w H. unfold compact_test in H. rewrite geval_let in H.
  destruct (geval G rho _) as [x|]; [| discriminate]. rewrite geval_prim in H.
  destruct (gevals _ _ _) as [[|a [|c [|]]]|]; try discriminate. cbn [prim_sem] in H.
  destruct (dec a) as [va|]; [| discriminate]. destruct (dec c) as [vc|]; [| discriminate].
  destruct va; destruct vc; cbn in H; try discriminate. injection H as <-. eauto.
Qed.

Lemma cgd_full_val : forall G rho b g ts F lR lA lG,
  nth_error G b = Some (GA F) -> nth_error G (S (S (S (S g)))) = Some (GL lR) ->
  nth_error G (S (S (S (S (S g))))) = Some (GL lA) -> nth_error G g = Some (GL lG) ->
  geval G rho (cgd_full b g ts) = Some (GA (match lR, lA with [], [] => F | _, _ => gmerge row_cmp (gminus row_cmp F lR) lG end)).
Proof.
Proof.
  intros G rho b g ts F lR lA lG HF HR HA HG. unfold cgd_full. cbn [geval]. rewrite HR.
  destruct lR as [|r lR']; [destruct lA as [|a lA'] |]; cbn [geval]; rewrite ?HA; cbn [geval];
    repeat (rewrite geval_prim; cbn [gevals geval]); rewrite ?HF, ?HR, ?HG; reflexivity.
Qed.

Lemma in_good_dec : forall X x, Forall good_row X -> good_row x -> In x X \/ ~ In x X.
Proof.
  intros X x GX [lx [vx [Ex Hx]]]. destruct (decoded_exists X GX) as [vX HX].
  assert (Rx : row_args x = Some vx) by (rewrite Ex; exact Hx).
  destruct (in_dec (list_eq_dec value_eq_dec) vx vX) as [I | I]; [left | right]; rewrite <- (row_in_decoded X vX x vx HX Rx); exact I.
Qed.

Lemma good_merge : forall a b, Forall good_row a -> Forall good_row b -> Forall good_row (gmerge row_cmp a b).
Proof.
  intros a b Ga Gb. apply Forall_forall. intros z Hz. apply (gmerge_in row_cmp good_row row_cmp_heq a b Ga Gb z) in Hz as [Hz | Hz];
    [exact (forall_in _ _ _ Ga Hz) | exact (forall_in _ _ _ Gb Hz)].
Qed.

Lemma in_minus : forall a b z, Forall good_row a -> Forall good_row b -> StronglySorted nlt a -> StronglySorted nlt b ->
  In z (gminus row_cmp a b) <-> In z a /\ ~ In z b.
Proof. intros a b z Ga Gb Sa Sb. exact (gminus_in row_cmp good_row row_cmp_heq row_cmp_hrefl row_cmp_htrans a b Ga Gb Sa Sb z). Qed.

Lemma in_merge : forall a b z, Forall good_row a -> Forall good_row b -> In z (gmerge row_cmp a b) <-> In z a \/ In z b.
Proof. intros a b z Ga Gb. exact (gmerge_in row_cmp good_row row_cmp_heq a b Ga Gb z). Qed.

Lemma sorted_merge : forall a b, Forall good_row a -> Forall good_row b -> StronglySorted nlt a -> StronglySorted nlt b ->
  StronglySorted nlt (gmerge row_cmp a b).
Proof. intros a b Ga Gb Sa Sb. exact (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans a b Ga Gb Sa Sb). Qed.

Lemma sorted_minus : forall a b, StronglySorted nlt a -> StronglySorted nlt (gminus row_cmp a b).
Proof. intros a b Sa. exact (gminus_sorted row_cmp a b Sa). Qed.

Lemma oview_good2 : forall B P M, Forall good_row B -> Forall good_row P -> Forall good_row M ->
  StronglySorted nlt B -> StronglySorted nlt P -> StronglySorted nlt M ->
  Forall good_row (oview B P M) /\ StronglySorted nlt (oview B P M).
Proof.
  intros B P M GB GP GM SB SP SM. split.
  - apply good_merge; [exact (minus_good B M GB) | exact GP].
  - unfold oview. apply sorted_merge; [exact (minus_good B M GB) | exact GP | apply sorted_minus, SB | exact SP].
Qed.

(** The overlay update: from the removed rows [lR] (the table's rows the
    next table lacks) and the added rows [lA] (the next table's rows the
    table lacks), the next overlays stand for the next table. *)
Lemma ovl_update : forall B0 P0 M0 lR lA ol,
  Forall good_row B0 -> Forall good_row P0 -> Forall good_row M0 -> StronglySorted nlt B0 -> StronglySorted nlt P0 -> StronglySorted nlt M0 ->
  (forall x, In x M0 -> In x B0) -> (forall x, In x P0 -> ~ In x B0) ->
  Forall good_row lR -> Forall good_row lA -> Forall good_row ol -> StronglySorted nlt lR -> StronglySorted nlt lA -> StronglySorted nlt ol ->
  (forall x, In x lA <-> In x ol /\ ~ In x (oview B0 P0 M0)) ->
  (forall x, In x lR <-> In x (oview B0 P0 M0) /\ ~ In x ol) ->
  let lPl := gmerge row_cmp (gminus row_cmp P0 lR) (gminus row_cmp lA M0) in
  let lMl := gminus row_cmp (gmerge row_cmp M0 (gminus row_cmp lR P0)) lA in
  Forall good_row lPl /\ Forall good_row lMl /\ StronglySorted nlt lPl /\ StronglySorted nlt lMl /\
  (forall x, In x lMl -> In x B0) /\ (forall x, In x lPl -> ~ In x B0) /\ oview B0 lPl lMl = ol.
Proof.
  intros B0 P0 M0 lR lA ol GB GP GM SB SP SM MB PB GR GA' GO SR SA SO IA IR lPl lMl.
  assert (IF : forall x, In x (oview B0 P0 M0) <-> (In x B0 /\ ~ In x M0) \/ In x P0).
  { intros x. unfold oview. rewrite (in_merge _ _ x (minus_good B0 M0 GB) GP), (in_minus B0 M0 x GB GM SB SM). reflexivity. }
  assert (GPR : Forall good_row (gminus row_cmp P0 lR)) by exact (minus_good P0 lR GP).
  assert (GAM : Forall good_row (gminus row_cmp lA M0)) by exact (minus_good lA M0 GA').
  assert (GRP : Forall good_row (gminus row_cmp lR P0)) by exact (minus_good lR P0 GR).
  assert (GPl : Forall good_row lPl) by (apply good_merge; assumption).
  assert (GMR : Forall good_row (gmerge row_cmp M0 (gminus row_cmp lR P0))) by (apply good_merge; assumption).
  assert (GMl : Forall good_row lMl) by exact (minus_good _ lA GMR).
  assert (SPl : StronglySorted nlt lPl) by (apply sorted_merge; auto; apply sorted_minus; assumption).
  assert (SMR : StronglySorted nlt (gmerge row_cmp M0 (gminus row_cmp lR P0))) by (apply sorted_merge; auto; apply sorted_minus; assumption).
  assert (SMl : StronglySorted nlt lMl) by (apply sorted_minus; exact SMR).
  assert (IPl : forall x, In x lPl <-> (In x P0 /\ ~ In x lR) \/ (In x lA /\ ~ In x M0)).
  { intros x. unfold lPl. rewrite (in_merge _ _ x GPR GAM), (in_minus P0 lR x GP GR SP SR), (in_minus lA M0 x GA' GM SA SM). reflexivity. }
  assert (IMl : forall x, In x lMl <-> (In x M0 \/ (In x lR /\ ~ In x P0)) /\ ~ In x lA).
  { intros x. unfold lMl. rewrite (in_minus _ lA x GMR GA' SMR SA), (in_merge _ _ x GM GRP), (in_minus lR P0 x GR GP SR SP). reflexivity. }
  split; [exact GPl |]. split; [exact GMl |]. split; [exact SPl |]. split; [exact SMl |].
  split.
  { intros x Hx. apply IMl in Hx as [[Hm | [Hr Hp]] _]; [exact (MB x Hm) |].
    apply IR in Hr as [Hf _]. apply IF in Hf as [[Hb _] | Hp']; [exact Hb | contradiction]. }
  split.
  { intros x Hx Hb. apply IPl in Hx as [[Hp _] | [Ha Hm]]; [exact (PB x Hp Hb) |].
    apply IA in Ha as [_ Hn]. apply Hn, IF. left. split; assumption. }
  apply nlt_unique.
  - exact (proj1 (oview_good2 B0 lPl lMl GB GPl GMl SB SPl SMl)).
  - exact GO.
  - exact (proj2 (oview_good2 B0 lPl lMl GB GPl GMl SB SPl SMl)).
  - exact SO.
  - intros x. unfold oview. rewrite (in_merge _ _ x (minus_good B0 lMl GB) GPl), (in_minus B0 lMl x GB GMl SB SMl), IMl, IPl.
    split.
    + intros [[Hb Hn] | [[Hp Hr] | [Ha _]]].
      * assert (Gx : good_row x) by exact (forall_in _ _ _ GB Hb).
        destruct (in_good_dec ol x GO Gx) as [Ho | Ho]; [exact Ho |]. exfalso.
        destruct (in_good_dec M0 x GM Gx) as [Hm | Hm].
        -- apply Hn. split; [left; exact Hm |]. intros Ha. apply IA in Ha as [Ho' _]. exact (Ho Ho').
        -- apply Hn. split; [right; split |].
           ++ apply IR. split; [apply IF; left; split; assumption | exact Ho].
           ++ intros Hp. exact (PB x Hp Hb).
           ++ intros Ha. apply IA in Ha as [Ho' _]. exact (Ho Ho').
      * assert (Gx : good_row x) by exact (forall_in _ _ _ GP Hp).
        destruct (in_good_dec ol x GO Gx) as [Ho | Ho]; [exact Ho |]. exfalso. apply Hr, IR. split; [apply IF; right; exact Hp | exact Ho].
      * apply IA in Ha as [Ho _]. exact Ho.
    + intros Ho. assert (Gx : good_row x) by exact (forall_in _ _ _ GO Ho).
      destruct (in_good_dec (oview B0 P0 M0) x (proj1 (oview_good2 B0 P0 M0 GB GP GM SB SP SM)) Gx) as [Hf | Hf].
      * apply IF in Hf as [[Hb Hm] | Hp].
        -- left. split; [exact Hb |]. intros [[Hm' | [Hr _]] _]; [exact (Hm Hm') |]. apply IR in Hr as [_ Hn]. exact (Hn Ho).
        -- right; left. split; [exact Hp |]. intros Hr. apply IR in Hr as [_ Hn]. exact (Hn Ho).
      * assert (Ha : In x lA) by (apply IA; split; assumption).
        destruct (in_good_dec B0 x GB Gx) as [Hb | Hb].
        -- destruct (in_good_dec M0 x GM Gx) as [Hm | Hm].
           ++ left. split; [exact Hb |]. intros [_ Hna]. exact (Hna Ha).
           ++ exfalso. apply Hf, IF. left. split; assumption.
        -- right; right. split; [exact Ha |]. intros Hm. exact (Hb (MB x Hm)).
Qed.

Lemma dec_rows_same : forall G1 G2 rho e1 e2 ts, geval G1 rho e1 = geval G2 rho e2 ->
  geval G1 rho (dec_rows e1 ts) = geval G2 rho (dec_rows e2 ts).
Proof.
  intros G1 G2 rho e1 e2 ts H. unfold dec_rows. rewrite !geval_foldr, H. cbn [geval].
  destruct (geval G2 rho e2) as [[| | | | | | | l | | |]|]; try reflexivity.
Qed.

Lemma raw_rows_inj : forall a b, raw_rows a = raw_rows b -> a = b.
Proof. intros a b H. pose proof (unrows_raw a) as Ea. rewrite H, unrows_raw in Ea. injection Ea as ->. reflexivity. Qed.

Lemma chk_range : forall G rho a b la lb w, nth_error G a = Some (GA la) -> nth_error G b = Some (GA lb) ->
  geval G rho (XPrim (PBin OAdd) [XPrim PLen [XGlob a]; XPrim PLen [XGlob b]]) = Some w ->
  in_range (Z.of_nat (length la + length lb)) = true.
Proof.
  intros G rho a b la lb w Ha Hb H. rewrite geval_prim in H. cbn [gevals] in H. rewrite !geval_prim in H. cbn [gevals geval] in H.
  rewrite Ha, Hb in H. cbn [prim_sem] in H.
  destruct (in_range (Z.of_nat (length la))); [| discriminate]. destruct (in_range (Z.of_nat (length lb))); [| discriminate].
  cbn in H. rewrite Nat2Z.inj_add. destruct (in_range _); [reflexivity | discriminate].
Qed.

Lemma xglob_ok : forall G rho k v, nth_error G k = Some v -> geval G rho (XGlob k) = Some v.
Proof. intros G rho k v H. exact H. Qed.

Lemma arr_mm_ok : forall G rho b m p B M P ts, nth_error G b = Some (GA B) -> nth_error G m = Some (GL M) -> nth_error G p = Some (GL P) ->
  geval G rho (XPrim PArr [XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [XPrim PToList [XGlob b]; XGlob m]; XGlob p]]) = Some (GA (oview B P M)).
Proof. intros G rho b m p B M P ts Hb Hm Hp. repeat (rewrite geval_prim; cbn [gevals]). cbn [geval]. rewrite Hb, Hm, Hp. reflexivity. Qed.

Lemma raw_nil_cases : forall ivs, raw_rows ivs = GL [] <-> ivs = [].
Proof. intros [|v ivs]; cbn; split; intros H; try reflexivity; discriminate. Qed.

(** The block of a delta state, when it runs: the next base and overlays
    stand for the next rows, and the deltas are the change. *)
Lemma cgd_block : forall C rs D h o c i s s2 gB' gP' gM' ad dl ts Gd Gm d cs cvs ivs vblk oc,
  cgd_one C rs D h o c (ov_p oc) (ov_m oc) i s = Some (s2, (gB', gP', gM', ad, dl)) ->
  tyof C h = Some ts ->
  orel D Gd Gm -> length Gd = gs_ng s ->
  tabs_ok Gm C d -> arity_ok C d -> StronglySorted flt d ->
  ovl_of D (ov_b o) = Some o -> ovl_of D c = Some oc -> ovl_of D i = None ->
  nth_error Gm c = Some (GA cs) -> all_some (map row_args cs) = Some cvs -> StronglySorted rlt cvs ->
  nth_error Gd i = Some (raw_rows ivs) -> (forall vs, In (h, vs) d <-> In vs cvs \/ In vs ivs) ->
  (ivs <> [] -> nth_error Gd (ov_p o) = Some (GA []) /\ nth_error Gd (ov_m o) = Some (GA [])) ->
  geval Gd [] (glets (skipn (length (gs_defs s)) (gs_defs s2)) (XTup [XGlob gB'; XGlob gP'; XGlob gM'; ad; dl])) = Some vblk ->
  exists B' P' M' va vd ovs, vblk = GT [GA B'; GA P'; GA M'; raw_rows va; raw_rows vd] /\ oinv B' P' M' /\
    all_some (map row_args (oview B' P' M')) = Some ovs /\ StronglySorted rlt ovs /\ Forall (fun vs => length vs = length ts) ovs /\
    (forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) /\
    StronglySorted rlt va /\ (forall vs, In vs va <-> In vs ovs /\ ~ In vs cvs) /\
    StronglySorted rlt vd /\ (forall vs, In vs vd <-> In vs cvs /\ ~ In vs ovs).
Proof.
  intros C rs D h o c i s s2 gB' gP' gM' ad dl ts Gd Gm d cs cvs ivs vblk oc
         Hc Hts Hr LGd Ht Ha Sd Hob Hoc Hoi Hcs Hcvs Scvs Hi Hdh Hinp Hg.
  destruct (cgd_one_shape C rs D h o c (ov_p oc) (ov_m oc) i s s2 _ Hc)
    as [cs0 [ts0 [eG [eC [eK [Hm [Hts0 [HT [Hok [HeG [HeC [HeK [Es2 He]]]]]]]]]]]]].
  rewrite Hts in Hts0. injection Hts0 as <-. injection He as -> -> -> -> ->. subst s2.
  cbn [gs_defs] in Hg. rewrite skipn_defs in Hg.
  set (g := gs_ng s) in *.
  pose proof Hr as [LG _].
  assert (Him : nth_error Gm i = Some (raw_rows ivs)) by (rewrite <- (orel_same D Gd Gm i Hr Hoi); exact Hi).
  (* the overlays and the carried table *)
  pose proof Hr as [_ [_ Hs]].
  destruct (Hs _ o Hob) as [B0 [P0 [M0 [HB0 [HP0 [HM0 [HF0 H0]]]]]]].
  destruct (Hs _ oc Hoc) as [Bc [Pc [Mc [HBc [HPc [HMc [HFc Hc0]]]]]]].
  rewrite HFc in Hcs. injection Hcs as Ecs.
  pose proof H0 as [GB0 [GP0 [GM0 [SB0 [SP0 [SM0 [MB0 [PB0 R0]]]]]]]].
  destruct (oview_good B0 P0 M0 H0) as [GF0 SF0].
  assert (LB0 : ov_b o < g) by (apply nth_error_Some_length' in HB0; lia).
  assert (LP0 : ov_p o < g) by (apply nth_error_Some_length' in HP0; lia).
  assert (LM0 : ov_m o < g) by (apply nth_error_Some_length' in HM0; lia).
  assert (Lc : c < g) by (apply nth_error_Some_length' in HBc; lia).
  assert (Lpc : ov_p oc < g) by (apply nth_error_Some_length' in HPc; lia).
  assert (Lmc : ov_m oc < g) by (apply nth_error_Some_length' in HMc; lia).
  assert (Li : i < g) by (apply nth_error_Some_length' in Hi; lia).
  (* the core: the same values in both *)
  rewrite glets_ok, run_defs_app in Hg.
  destruct (run_defs Gd (cgd_core D ts eG eC eK g)) as [G5d|] eqn:H5; [| discriminate].
  set (core := [eG; eC; XPrim PArr [XGlob (S g)]; eK;
                XPrim (PMinusRows ts) [XPrim (PMinusRows ts) [XGlob (S g); XGlob (S (S (S g)))]; XGlob g]]) in *.
  destruct (dsub_defs D core Gd Gm G5d Hr H5) as [G5m [H5m [Hr5 [vs5 [E5d E5m]]]]].
  destruct (run_defs_nth core Gm G5m H5m) as [vs5' [E5m' [L5 Hv5]]]. rewrite E5m in E5m'. apply app_inv_head in E5m'. subst vs5'.
  assert (P5d : forall k v, nth_error vs5 k = Some v -> nth_error G5d (g + k) = Some v)
    by (intros k v Hk; rewrite E5d, <- LGd; rewrite nth_len; exact Hk).
  assert (P5m : forall k v, nth_error vs5 k = Some v -> nth_error G5m (g + k) = Some v)
    by (intros k v Hk; rewrite E5m; replace g with (length Gm) by lia; rewrite nth_len; exact Hk).
  assert (O5d : forall k v, k < g -> nth_error Gd k = Some v -> nth_error G5d k = Some v) by (intros; rewrite E5d; apply nth_error_app_l; auto).
  assert (O5m : forall k v, k < g -> nth_error Gm k = Some v -> nth_error G5m k = Some v) by (intros; rewrite E5m; apply nth_error_app_l; auto).
  (* the generators' rows *)
  destruct (Hv5 0 eG eq_refl) as [vG [HvG GvG]]. cbn [firstn] in GvG. rewrite app_nil_r in GvG.
  destruct (cg_merge_ok (fun _ => C) (fun _ => d) ts _ XNil eG Gm [] [] [] HeG
              ltac:(intros r Hr0; apply np_gens_iff in Hr0 as [_ [Hx _]]; rewrite Hx; auto) eq_refl eq_refl
              (SSorted_nil _) (Forall_nil _) vG GvG) as [lG [ovG [-> [HoG [SoG _]]]]].
  (* the removed rows *)
  destruct (Hv5 4 _ eq_refl) as [vR [HvR GvR]].
  destruct (minus_gl _ _ _ _ _ _ GvR) as [la [lb [_ [_ ->]]]]. set (lR := gminus row_cmp la lb) in *.
  (* the added rows *)
  unfold cgd_upd in Hg. cbv zeta in Hg.
  rewrite run_defs_cons in Hg.
  destruct (geval G5d [] (onot_in o (XGlob g))) as [vA|] eqn:EA; [| discriminate].
  assert (Gg5d : geval G5d [] (XGlob g) = Some (GL lG)) by (cbn [geval]; replace g with (g + 0) by lia; exact (P5d 0 _ HvG)).
  assert (Gg5m : geval G5m [] (XGlob g) = Some (GL lG)) by (cbn [geval]; replace g with (g + 0) by lia; exact (P5m 0 _ HvG)).
  assert (HB5d : nth_error G5d (ov_b o) = Some (GA B0)) by exact (O5d _ _ LB0 HB0).
  assert (HP5d : nth_error G5d (ov_p o) = Some (GA P0)) by exact (O5d _ _ LP0 HP0).
  assert (HM5d : nth_error G5d (ov_m o) = Some (GA M0)) by exact (O5d _ _ LM0 HM0).
  assert (HF5m : nth_error G5m (ov_b o) = Some (GA (oview B0 P0 M0))) by exact (O5m _ _ LB0 HF0).
  pose proof (onot_in_ok G5d G5m [] o ts B0 P0 M0 (XGlob g) lG vA HB5d HP5d HM5d HF5m H0 Gg5d Gg5m
                (good_rows lG ovG HoG) EA) as EAm.
  destruct (decoded_exists _ GF0) as [vF0 HvF0].
  destruct (not_in_ok G5m [] (ov_b o) ts (oview B0 P0 M0) vF0 (XGlob g) lG ovG vA HF5m HvF0
              (rows_decoded_sorted _ _ HvF0 SF0) Gg5m HoG EAm) as [lA [ovA [-> [HoA EoA]]]].
  (* the plain next-state code, run in the plain globals *)
  set (G6m := G5m ++ [GL lA]).
  assert (EN : geval G6m [] (cgd_full (ov_b o) g ts) =
               Some (GA (match lR, lA with [], [] => oview B0 P0 M0 | _, _ => gmerge row_cmp (gminus row_cmp (oview B0 P0 M0) lR) lG end))).
  { apply cgd_full_val.
    - unfold G6m. apply nth_error_app_l, HF5m.
    - unfold G6m. apply nth_error_app_l. replace (S (S (S (S g)))) with (g + 4) by lia. exact (P5m 4 _ HvR).
    - unfold G6m. rewrite E5m. replace (S (S (S (S (S g))))) with (length Gm + 5) by lia.
      rewrite <- app_assoc, nth_len. assert (L5' : length vs5 = 5) by (rewrite L5; reflexivity). rewrite nth_error_app2 by lia. rewrite L5'. reflexivity.
    - unfold G6m. apply nth_error_app_l. exact (proj1 (conj Gg5m Gg5m)). }
  set (vN := GA (match lR, lA with [], [] => oview B0 P0 M0 | _, _ => gmerge row_cmp (gminus row_cmp (oview B0 P0 M0) lR) lG end)) in EN.
  assert (Hrunm : run_defs Gm (core ++ [not_in (ov_b o) ts (XGlob g); cgd_full (ov_b o) g ts]) = Some (G6m ++ [vN])).
  { rewrite run_defs_app, H5m. cbn [run_defs]. rewrite EAm. fold G6m. rewrite EN. reflexivity. }
  (* cgk_one's theorem, on that run *)
  destruct (cgk_one C rs h c i s) as [[s' nexts]|] eqn:Hk.
  2:{ unfold cgk_one in Hk. change (gs_ng s) with g in Hk. rewrite Hm, Hts, Hok, HT in Hk. cbn [obind] in Hk. rewrite HeG, HeC, HeK in Hk. discriminate. }
  pose proof Hk as Hk'. unfold cgk_one in Hk'. change (gs_ng s) with g in Hk'. rewrite Hm, Hts, Hok, HT in Hk'. cbn [obind] in Hk'. rewrite HeG, HeC, HeK in Hk'.
  injection Hk' as Es' En.
  destruct (cgk_one_ok C rs h c i s s' nexts Hk) as [ds' [tl [Hds' [_ [_ [Hn [_ Hsem]]]]]]].
  rewrite <- Es' in Hds'. cbn [gs_defs] in Hds'. apply app_inv_head in Hds'.
  assert (Hrun' : run_defs Gm ds' = Some (G6m ++ [vN])) by (rewrite <- Hds'; exact Hrunm).
  assert (HFc' : nth_error Gm c = Some (GA cs)) by (rewrite HFc, Ecs; reflexivity).
  destruct (Hsem Gm d ltac:(lia) Ht Ha Sd (G6m ++ [vN]) Hrun' (G6m ++ [vN]) (ex_intro _ [] (eq_sym (app_nil_r _))) 0 h c i ts cs cvs ivs
             eq_refl Hts HFc' Hcvs Scvs Him Hdh) as [e [He Hent]].
  rewrite <- En in Hn. cbn [app] in Hn. subst tl. cbn in He. injection He as <-.
  destruct Hent as [ol [ovs [HN [Hod [So [Lo [Io [Hadd Hrem]]]]]]]]. cbn [fst snd] in *.
  set (G' := G6m ++ [vN]) in *.
  assert (LG6m : length G6m = g + 6) by (unfold G6m; rewrite length_app, E5m, length_app, L5; cbn; lia).
  assert (EvN : vN = GA ol).
  { assert (Hn' : nth_error G' (length G6m) = Some vN) by (unfold G'; rewrite nth_error_app2, PeanoNat.Nat.sub_diag by lia; reflexivity).
    replace (S (S (S (S (S (S g)))))) with (length G6m) in HN by lia. rewrite Hn' in HN. injection HN as E. unfold vN. rewrite E. reflexivity. }
  (* the next overlays and base *)
  assert (LG5d : length G5d = g + 5) by (rewrite E5d, length_app, L5; cbn; lia).
  assert (Q : forall k v, k < g -> nth_error Gd k = Some v -> forall l, nth_error (G5d ++ GL lA :: l) k = Some v).
  { intros q v Hq Hv l. apply nth_error_app_l, O5d; assumption. }
  assert (QR : forall l, nth_error (G5d ++ GL lA :: l) (S (S (S (S g)))) = Some (GL lR)).
  { intros l. apply nth_error_app_l. replace (S (S (S (S g)))) with (g + 4) by lia. exact (P5d 4 _ HvR). }
  assert (QA : forall l, nth_error (G5d ++ GL lA :: l) (S (S (S (S (S g))))) = Some (GL lA)).
  { intros l. rewrite nth_error_app2 by lia. replace (S (S (S (S (S g)))) - length G5d) with 0 by lia. reflexivity. }
  assert (QG : forall l, nth_error (G5d ++ GL lA :: l) g = Some (GL lG)).
  { intros l. apply nth_error_app_l. replace g with (g + 0) by lia. exact (P5d 0 _ HvG). }
  assert (QL : forall l k, nth_error (G5d ++ GL lA :: l) (g + 6 + k) = nth_error l k).
  { intros l k. rewrite nth_error_app2 by lia. replace (g + 6 + k - length G5d) with (S k) by lia. reflexivity. }
  step_def Hg vPl EPl.
  assert (EPl' : vPl = GL (gmerge row_cmp (gminus row_cmp P0 lR) (gminus row_cmp lA M0))).
  { destruct (merge_gl _ _ _ _ _ _ EPl) as [x1 [x2 [E1 [E2 ->]]]].
    destruct (minus_gl _ _ _ _ _ _ E1) as [y1 [y2 [F1 [F2 Ey]]]]. injection Ey as ->.
    destruct (minus_gl _ _ _ _ _ _ E2) as [z1 [z2 [K1 [K2 Ez]]]]. injection Ez as ->.
    rewrite (tolist_ga _ _ _ P0 (Q _ _ LP0 HP0 [])) in F1. injection F1 as <-.
    cbn [geval] in F2. rewrite (QR []) in F2. injection F2 as <-.
    cbn [geval] in K1. rewrite (QA []) in K1. injection K1 as <-.
    rewrite (tolist_ga _ _ _ M0 (Q _ _ LM0 HM0 [])) in K2. injection K2 as <-. reflexivity. }
  subst vPl. set (lPl := gmerge row_cmp (gminus row_cmp P0 lR) (gminus row_cmp lA M0)) in *.
  rewrite <- !app_assoc in Hg. cbn [app] in Hg. step_def Hg vMl EMl.
  assert (EMl' : vMl = GL (gminus row_cmp (gmerge row_cmp M0 (gminus row_cmp lR P0)) lA)).
  { destruct (minus_gl _ _ _ _ _ _ EMl) as [x1 [x2 [E1 [E2 ->]]]].
    destruct (merge_gl _ _ _ _ _ _ E1) as [y1 [y2 [F1 [F2 Ey]]]]. injection Ey as ->.
    destruct (minus_gl _ _ _ _ _ _ F2) as [z1 [z2 [K1 [K2 Ez]]]]. injection Ez as ->.
    rewrite (tolist_ga _ _ _ M0 (Q _ _ LM0 HM0 [GL lPl])) in F1. injection F1 as <-.
    cbn [geval] in K1. rewrite (QR [GL lPl]) in K1. injection K1 as <-.
    rewrite (tolist_ga _ _ _ P0 (Q _ _ LP0 HP0 [GL lPl])) in K2. injection K2 as <-.
    cbn [geval] in E2. rewrite (QA [GL lPl]) in E2. injection E2 as <-. reflexivity. }
  subst vMl. set (lMl := gminus row_cmp (gmerge row_cmp M0 (gminus row_cmp lR P0)) lA) in *.
  rewrite <- !app_assoc in Hg. cbn [app] in Hg.
  step_def Hg vPa EPa.
  assert (S6 : S (S (S (S (S (S g))))) = g + 6 + 0) by lia.
  assert (S7 : S (S (S (S (S (S (S g)))))) = g + 6 + 1) by lia.
  assert (S8 : S (S (S (S (S (S (S (S g))))))) = g + 6 + 2) by lia.
  assert (S9 : S (S (S (S (S (S (S (S (S g)))))))) = g + 6 + 3) by lia.
  assert (S10 : S (S (S (S (S (S (S (S (S (S g))))))))) = g + 6 + 4) by lia.
  assert (S11 : S (S (S (S (S (S (S (S (S (S (S g)))))))))) = g + 6 + 5) by lia.
  assert (S12 : S (S (S (S (S (S (S (S (S (S (S (S g))))))))))) = g + 6 + 6) by lia.
  assert (S13 : S (S (S (S (S (S (S (S (S (S (S (S (S g)))))))))))) = g + 6 + 7) by lia.
  assert (EPa' : vPa = GA lPl).
  { rewrite geval_prim in EPa. cbn [gevals geval] in EPa. rewrite S6, (QL [GL lPl; GL lMl] 0) in EPa. cbn in EPa. injection EPa as <-. reflexivity. }
  subst vPa.
  rewrite <- !app_assoc in Hg. cbn [app] in Hg. step_def Hg vMa EMa.
  assert (EMa' : vMa = GA lMl).
  { rewrite geval_prim in EMa. cbn [gevals geval] in EMa. rewrite S7, (QL [GL lPl; GL lMl; GA lPl] 1) in EMa. cbn in EMa. injection EMa as <-. reflexivity. }
  subst vMa.
  rewrite <- !app_assoc in Hg. cbn [app] in Hg. step_def Hg vcp Ecp.
  destruct (compact_gb _ _ _ _ _ _ Ecp) as [cpb ->].
  rewrite <- !app_assoc in Hg. cbn [app] in Hg. step_def Hg vB EB.
  rewrite <- !app_assoc in Hg. cbn [app] in Hg. step_def Hg vP EP.
  rewrite <- !app_assoc in Hg. cbn [app] in Hg. step_def Hg vM EM.
  rewrite <- !app_assoc in Hg. cbn [app] in Hg. step_def Hg vchk Echk.
  rewrite <- !app_assoc in Hg. cbn [app run_defs] in Hg.
  try (rewrite <- !app_assoc in EB, EP, EM, Echk). cbn [app] in EB, EP, EM, Echk.
  remember (G5d ++ [GL lA; GL lPl; GL lMl; GA lPl; GA lMl; GB cpb; vB; vP; vM; vchk]) as Gd' eqn:EGd'.
  assert (NB : nth_error Gd' (S (S (S (S (S (S (S (S (S (S (S g))))))))))) = Some vB) by (rewrite EGd', S11, QL; reflexivity).
  assert (NP : nth_error Gd' (S (S (S (S (S (S (S (S (S (S (S (S g)))))))))))) = Some vP) by (rewrite EGd', S12, QL; reflexivity).
  assert (NM : nth_error Gd' (S (S (S (S (S (S (S (S (S (S (S (S (S g))))))))))))) = Some vM) by (rewrite EGd', S13, QL; reflexivity).
  assert (NA' : nth_error Gd' (S (S (S (S (S g))))) = Some (GL lA)) by (rewrite EGd'; exact (QA _)).
  assert (NR' : nth_error Gd' (S (S (S (S g)))) = Some (GL lR)) by (rewrite EGd'; exact (QR _)).
  assert (NO' : forall k v, k < g -> nth_error Gd k = Some v -> nth_error Gd' k = Some v) by (intros q v Hq Hv; rewrite EGd'; exact (Q q v Hq Hv _)).
  rewrite geval_tup in Hg. cbn [gevals geval] in Hg. rewrite NB, NP, NM in Hg.
  destruct (geval Gd' [] (cgd_ad ts c (ov_p oc) (ov_m oc) i g)) as [va'|] eqn:Ead; [| discriminate].
  destruct (geval Gd' [] (cgd_dl ts c (ov_p oc) (ov_m oc) i g)) as [vd'|] eqn:Edl; [| discriminate].
  injection Hg as <-.
  (* positions in the plain run *)
  assert (LG5m : length G5m = g + 5) by (rewrite E5m, length_app, L5; cbn; lia).
  assert (G'm : forall k v, k < g -> nth_error Gm k = Some v -> nth_error G' k = Some v).
  { intros q v Hq Hv. unfold G', G6m. rewrite E5m, <- !app_assoc. apply nth_error_app_l, Hv. }
  assert (G'A : nth_error G' (S (S (S (S (S g))))) = Some (GL lA)).
  { unfold G', G6m. rewrite <- app_assoc. rewrite nth_error_app2 by lia. replace (S (S (S (S (S g)))) - length G5m) with 0 by lia. reflexivity. }
  assert (G'R : nth_error G' (S (S (S (S g)))) = Some (GL lR)).
  { unfold G', G6m. rewrite <- !app_assoc. apply nth_error_app_l. replace (S (S (S (S g)))) with (g + 4) by lia. exact (P5m 4 _ HvR). }
  assert (G'N : nth_error G' (S (S (S (S (S (S g)))))) = Some (GA ol)).
  { unfold G'. rewrite nth_error_app2 by lia. replace (S (S (S (S (S (S g))))) - length G6m) with 0 by lia. rewrite EvN. reflexivity. }
  (* the table of the tick, and the rows the plain code's table stands for *)
  destruct (Ht h (ov_b o) HT) as [gF [HgF [gsF [EgF HvF]]]]. rewrite HF0 in HgF. injection HgF as <-. injection EgF as <-.
  assert (GOl : Forall good_row ol) by exact (good_rows ol ovs Hod).
  assert (SOl : StronglySorted nlt ol) by exact (rows_native_sorted ol ovs Hod So).
  assert (Rgood : forall X vX x, all_some (map row_args X) = Some vX -> In x X -> exists rx, row_args x = Some rx /\ In rx vX).
  { intros X vX x HX Hx. destruct (all_some_in row_args X vX x HX Hx) as [rx [Rx Ix]]. eauto. }
  destruct (list_eq_dec (fun a b => list_eq_dec value_eq_dec a b) ivs []) as [Eiv | Niv].
  - (* no input facts of the relation: the overlay update *)
    subst ivs. cbn [raw_rows map] in Hi, Him.
    assert (Hiq : forall l, nth_error (G5d ++ GL lA :: l) i = Some (GL [])) by (intros l; exact (Q i _ Li Hi l)).
    (* the deltas, as the plain code's *)
    unfold cgd_ad in Ead. rewrite geval_matchl in Ead. cbn [geval] in Ead. rewrite (NO' i _ Li Hi) in Ead. cbv beta iota in Ead.
    unfold cgd_dl in Edl. rewrite geval_matchl in Edl. cbn [geval] in Edl. rewrite (NO' i _ Li Hi) in Edl. cbv beta iota in Edl.
    assert (Eadk : geval G' [] (XMatchL (XGlob i) (dec_rows (XGlob (S (S (S (S (S g)))))) ts)
                     (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob (S (S (S (S (S (S g))))))]; XPrim PToList [XGlob c]]) ts)) = Some va').
    { rewrite geval_matchl. cbn [geval]. rewrite (G'm i _ Li Him). cbv beta iota. rewrite <- Ead. apply dec_rows_same. cbn [geval]. rewrite G'A, NA'. reflexivity. }
    assert (Edlk : geval G' [] (XMatchL (XGlob i) (dec_rows (XGlob (S (S (S (S g))))) ts)
                     (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob c]; XPrim PToList [XGlob (S (S (S (S (S (S g))))))]]) ts)) = Some vd').
    { rewrite geval_matchl. cbn [geval]. rewrite (G'm i _ Li Him). cbv beta iota. rewrite <- Edl. apply dec_rows_same. cbn [geval]. rewrite G'R, NR'. reflexivity. }
    destruct (Hadd va' Eadk) as [va [-> [Sva Iva]]]. destruct (Hrem vd' Edlk) as [vd [-> [Svd Ivd]]].
    destruct (dec_rows_ok Gd' [] (XGlob (S (S (S (S (S g)))))) ts lA _ ltac:(exact NA') Ead) as [va2 [Eva2 HoA2]].
    apply raw_rows_inj in Eva2. subst va2.
    destruct (dec_rows_ok Gd' [] (XGlob (S (S (S (S g))))) ts lR _ ltac:(exact NR') Edl) as [vd2 [Evd2 HoR2]].
    apply raw_rows_inj in Evd2. subst vd2.
    assert (GlA : Forall good_row lA) by exact (good_rows lA va HoA2).
    assert (GlR : Forall good_row lR) by exact (good_rows lR vd HoR2).
    (* membership in the table of the tick and in the next table *)
    assert (InF : forall x rx, row_args x = Some rx -> (In x (oview B0 P0 M0) <-> In rx cvs)).
    { intros x rx Rx. rewrite <- (row_in_decoded _ _ x rx HvF Rx), in_slice, Hdh. cbn. tauto. }
    assert (InO : forall x rx, row_args x = Some rx -> (In x ol <-> In rx ovs)) by (intros x rx Rx; rewrite (row_in_decoded _ _ x rx Hod Rx); reflexivity).
    assert (IA : forall x, In x lA <-> In x ol /\ ~ In x (oview B0 P0 M0)).
    { intros x. split.
      - intros Hx. destruct (Rgood lA va x HoA2 Hx) as [rx [Rx Ix]]. apply Iva in Ix as [I1 I2].
        rewrite (InO x rx Rx), (InF x rx Rx). auto.
      - intros [Hx Hn]. destruct (Rgood ol ovs x Hod Hx) as [rx [Rx Ix]].
        rewrite <- (row_in_decoded lA va x rx HoA2 Rx). apply Iva. rewrite (InF x rx Rx) in Hn. auto. }
    assert (IR : forall x, In x lR <-> In x (oview B0 P0 M0) /\ ~ In x ol).
    { intros x. split.
      - intros Hx. destruct (Rgood lR vd x HoR2 Hx) as [rx [Rx Ix]]. apply Ivd in Ix as [I1 I2].
        rewrite (InO x rx Rx), (InF x rx Rx). auto.
      - intros [Hx Hn]. destruct (Rgood _ _ x HvF Hx) as [rx [Rx Ix]].
        rewrite <- (row_in_decoded lR vd x rx HoR2 Rx). apply Ivd. rewrite (InO x rx Rx) in Hn. rewrite <- (InF x rx Rx). auto. }
    destruct (ovl_update B0 P0 M0 lR lA ol GB0 GP0 GM0 SB0 SP0 SM0 MB0 PB0 GlR GlA GOl
                (rows_native_sorted lR vd HoR2 Svd) (rows_native_sorted lA va HoA2 Sva) SOl IA IR)
      as [GPl [GMl [SPl [SMl [MBl [PBl Eov]]]]]].
    fold lPl lMl in GPl, GMl, SPl, SMl, MBl, PBl, Eov.
    (* the next base and overlays *)
    assert (X6 : forall l rho, geval (G5d ++ GL lA :: l) rho (XGlob (S (S (S (S (S (S g))))))) = nth_error l 0)
      by (intros l rho; rewrite S6; exact (QL l 0)).
    assert (X8 : forall l rho, geval (G5d ++ GL lA :: l) rho (XGlob (S (S (S (S (S (S (S (S g))))))))) = nth_error l 2)
      by (intros l rho; rewrite S8; exact (QL l 2)).
    assert (X9 : forall l rho, geval (G5d ++ GL lA :: l) rho (XGlob (S (S (S (S (S (S (S (S (S g)))))))))) = nth_error l 3)
      by (intros l rho; rewrite S9; exact (QL l 3)).
    assert (X10 : forall l rho, geval (G5d ++ GL lA :: l) rho (XGlob (S (S (S (S (S (S (S (S (S (S g))))))))))) = nth_error l 4)
      by (intros l rho; rewrite S10; exact (QL l 4)).
    assert (XL : forall l rho k, geval (G5d ++ GL lA :: l) rho (XGlob (g + 6 + k)) = nth_error l k) by (intros l rho k; exact (QL l k)).
    rewrite geval_matchl, (xglob_ok _ _ _ _ (Hiq _)) in EB. rewrite geval_matchl, (xglob_ok _ _ _ _ (Hiq _)) in EP.
    rewrite geval_matchl, (xglob_ok _ _ _ _ (Hiq _)) in EM. cbv beta iota in EB, EP, EM.
    rewrite geval_if, X10 in EB. rewrite geval_if, X10 in EP. rewrite geval_if, X10 in EM.
    cbn [nth_error] in EB, EP, EM.
    destruct cpb; cbv beta iota in EB, EP, EM.
    + (* compaction: the next table as the base, empty overlays *)
      set (env5 := G5d ++ GL lA :: [GL lPl; GL lMl; GA lPl; GA lMl; GB true]) in EB.
      assert (Hb5 : nth_error env5 (ov_b o) = Some (GA B0)) by exact (Q _ _ LB0 HB0 _).
      assert (Hm5 : nth_error env5 (S (S (S (S (S (S (S g))))))) = Some (GL lMl)) by (rewrite S7; unfold env5; rewrite QL; reflexivity).
      assert (Hp5 : nth_error env5 (S (S (S (S (S (S g)))))) = Some (GL lPl)) by (rewrite S6; unfold env5; rewrite QL; reflexivity).
      rewrite (arr_mm_ok env5 [] _ _ _ B0 lMl lPl ts Hb5 Hm5 Hp5) in EB. injection EB as <-.
      rewrite empty_tab_ok in EP, EM. injection EP as <-. injection EM as <-.
      assert (Rchk : in_range (Z.of_nat (length (oview B0 lPl lMl) + length (@nil gv))) = true).
      { refine (chk_range _ [] _ _ _ _ _ _ _ Echk); [rewrite S11, QL; reflexivity | rewrite S12, QL; reflexivity]. }
      exists (oview B0 lPl lMl), [], [], va, vd, ovs. split; [reflexivity |].
      rewrite Eov in *. split.
      * split; [exact GOl |]. split; [constructor |]. split; [constructor |]. split; [exact SOl |].
        split; [constructor |]. split; [constructor |]. split; [intros x [] |]. split; [intros x [] |].
        exact Rchk.
      * rewrite oview_nil. split; [exact Hod |]. split; [exact So |]. split; [exact Lo |]. split; [exact Io |].
        split; [exact Sva |]. split; [exact Iva |]. split; [exact Svd | exact Ivd].
    + rewrite (xglob_ok _ _ _ _ (Q _ _ LB0 HB0 _)) in EB. injection EB as <-.
      rewrite X8 in EP. rewrite X9 in EM. cbn [nth_error] in EP, EM.
      injection EP as <-. injection EM as <-.
      assert (Rchk : in_range (Z.of_nat (length B0 + length lPl)) = true).
      { refine (chk_range _ [] _ _ _ _ _ _ _ Echk); [rewrite S11, QL; reflexivity | rewrite S12, QL; reflexivity]. }
      exists B0, lPl, lMl, va, vd, ovs. split; [reflexivity |]. split.
      * split; [exact GB0 |]. split; [exact GPl |]. split; [exact GMl |]. split; [exact SB0 |].
        split; [exact SPl |]. split; [exact SMl |]. split; [exact MBl |]. split; [exact PBl |].
        exact Rchk.
      * rewrite Eov. split; [exact Hod |]. split; [exact So |]. split; [exact Lo |]. split; [exact Io |].
        split; [exact Sva |]. split; [exact Iva |]. split; [exact Svd | exact Ivd].
  - (* input facts of the relation: the plain code's next table, empty overlays *)
    destruct (Hinp Niv) as [HP0' HM0']. rewrite HP0 in HP0'. injection HP0' as ->. rewrite HM0 in HM0'. injection HM0' as ->.
    rewrite oview_nil in *.
    destruct ivs as [|v0 ivs']; [contradiction |].
    assert (Hiq : forall l, nth_error (G5d ++ GL lA :: l) i = Some (raw_rows (v0 :: ivs'))) by (intros l; exact (Q i _ Li Hi l)).
    unfold raw_rows in Hiq. cbn [map] in Hiq.
    rewrite geval_matchl, (xglob_ok _ _ _ _ (Hiq _)) in EB. rewrite geval_matchl, (xglob_ok _ _ _ _ (Hiq _)) in EP.
    rewrite geval_matchl, (xglob_ok _ _ _ _ (Hiq _)) in EM. cbv beta iota in EB, EP, EM.
    rewrite (cgd_full_val _ _ (ov_b o) g ts B0 lR lA lG (Q _ _ LB0 HB0 _) (QR _) (QA _) (QG _)) in EB.
    injection EB as <-. unfold vN in EvN. rewrite oview_nil in EvN. injection EvN as EvN. rewrite EvN in *.
    rewrite empty_tab_ok in EP, EM. injection EP as <-. injection EM as <-.
    assert (Rchk : in_range (Z.of_nat (length ol + length (@nil gv))) = true).
    { refine (chk_range _ [] _ _ _ _ _ _ _ Echk); [rewrite S11, QL; reflexivity | rewrite S12, QL; reflexivity]. }
    (* the deltas, as the plain code's *)
    assert (Fl' : forall rho, geval Gd' rho (flist (mk_ovl (S (S (S (S (S (S (S (S (S (S (S g)))))))))))
                                       (S (S (S (S (S (S (S (S (S (S (S (S g))))))))))))
                                       (S (S (S (S (S (S (S (S (S (S (S (S (S g))))))))))))) ts)) = Some (GL ol)).
    { intros rho. rewrite (flist_ok Gd' rho (mk_ovl (S (S (S (S (S (S (S (S (S (S (S g))))))))))) (S (S (S (S (S (S (S (S (S (S (S (S g)))))))))))) (S (S (S (S (S (S (S (S (S (S (S (S (S g))))))))))))) ts) ol [] [] NB NP NM). rewrite oview_nil. reflexivity. }
    assert (Flc : forall rho, geval Gd' rho (flist (mk_ovl c (ov_p oc) (ov_m oc) ts)) = Some (GL cs)).
    { intros rho. rewrite (flist_ok Gd' rho (mk_ovl c (ov_p oc) (ov_m oc) ts) Bc Pc Mc (NO' _ _ Lc HBc) (NO' _ _ Lpc HPc) (NO' _ _ Lmc HMc)). rewrite Ecs. reflexivity. }
    assert (G'c : nth_error G' c = Some (GA cs)) by exact (G'm c _ Lc HFc').
    unfold cgd_ad in Ead. rewrite geval_matchl in Ead. cbn [geval] in Ead. rewrite (NO' i _ Li Hi) in Ead. cbn [raw_rows map] in Ead.
    cbv beta iota in Ead.
    unfold cgd_dl in Edl. rewrite geval_matchl in Edl. cbn [geval] in Edl. rewrite (NO' i _ Li Hi) in Edl. cbn [raw_rows map] in Edl.
    cbv beta iota in Edl.
    assert (Eadk : geval G' [] (XMatchL (XGlob i) (dec_rows (XGlob (S (S (S (S (S g)))))) ts)
                     (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob (S (S (S (S (S (S g))))))]; XPrim PToList [XGlob c]]) ts)) = Some va').
    { rewrite geval_matchl. cbn [geval]. rewrite (G'm i _ Li Him). cbn [raw_rows map]. cbv beta iota. rewrite <- Ead. apply dec_rows_same.
      repeat (rewrite geval_prim; cbn [gevals]). rewrite Fl', Flc. cbn [geval]. rewrite G'N, G'c. reflexivity. }
    assert (Edlk : geval G' [] (XMatchL (XGlob i) (dec_rows (XGlob (S (S (S (S g))))) ts)
                     (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob c]; XPrim PToList [XGlob (S (S (S (S (S (S g))))))]]) ts)) = Some vd').
    { rewrite geval_matchl. cbn [geval]. rewrite (G'm i _ Li Him). cbn [raw_rows map]. cbv beta iota. rewrite <- Edl. apply dec_rows_same.
      repeat (rewrite geval_prim; cbn [gevals]). rewrite Fl', Flc. cbn [geval]. rewrite G'N, G'c. reflexivity. }
    destruct (Hadd va' Eadk) as [va [-> [Sva Iva]]]. destruct (Hrem vd' Edlk) as [vd [-> [Svd Ivd]]].
    exists ol, [], [], va, vd, ovs. split; [reflexivity |]. split.
    + split; [exact GOl |]. split; [constructor |]. split; [constructor |]. split; [exact SOl |].
      split; [constructor |]. split; [constructor |]. split; [intros x [] |]. split; [intros x [] |].
      exact Rchk.
    + rewrite oview_nil. split; [exact Hod |]. split; [exact So |]. split; [exact Lo |]. split; [exact Io |].
      split; [exact Sva |]. split; [exact Iva |]. split; [exact Svd | exact Ivd].
Qed.


(** ** Every state relation's next tables *)

(** What a [dnext] entry gives: the next rows ([ovs]); the deltas; the next
    table, or (a delta state) the next base and overlays. *)
Definition dentry (rs : list rule) (d : db) (G' : list gv) (h : rel) (ts : list ty) (cvs : list (list value))
    (e : nat * nat * nat * option (nat * nat)) : Prop :=
  let '(gN, ga, gl, op) := e in
  exists ovs, StronglySorted rlt ovs /\ Forall (fun vs => length vs = length ts) ovs /\
    (forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) /\
    (exists va, nth_error G' ga = Some (raw_rows va) /\ StronglySorted rlt va /\ forall vs, In vs va <-> In vs ovs /\ ~ In vs cvs) /\
    (exists vd, nth_error G' gl = Some (raw_rows vd) /\ StronglySorted rlt vd /\ forall vs, In vs vd <-> In vs cvs /\ ~ In vs ovs) /\
    match op with
    | None => exists ol, nth_error G' gN = Some (GA ol) /\ all_some (map row_args ol) = Some ovs
    | Some (gp, gm) => exists B P M, nth_error G' gN = Some (GA B) /\ nth_error G' gp = Some (GA P) /\
        nth_error G' gm = Some (GA M) /\ oinv B P M /\ all_some (map row_args (oview B P M)) = Some ovs
    end.

(** A state relation's rows when nothing its next rules read changed. *)
Lemma unchanged_next : forall F rs h G d vb b0 cvs,
  (vb = true -> exists dfp, synced G F d dfp /\
     forall vs, In vs cvs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out dfp r)) ->
  vb = true -> b0 = false ->
  (b0 = false -> forall x, In x (next_reads rs h) -> exists f, lookup F x = Some f /\ nth_error G f = Some (GB false)) ->
  forall vs, In vs cvs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r).
Proof.
  intros F rs h G d vb b0 cvs Hpre Evb Eb0 Fb0. destruct (Hpre Evb) as [dfp [Hsy Hcv]].
  assert (Hsame : forall r, In r (rules_of rs h) -> same_on (rule_rels r) d dfp).
  { intros r Hr x ws Hx. destruct (Fb0 Eb0 x (next_reads_in rs h r x Hr Hx)) as [f [Hf' Gf']].
    exact (Hsy x f Hf' Gf' x ws eq_refl). }
  intros vs. rewrite Hcv. split; intros [r [Hr Hf]]; exists r; split; try exact Hr;
    apply rule_out_iff; apply rule_out_iff in Hf.
  - exact (proj2 (apply_rule_same d dfp r (h, vs) (Hsame r Hr)) Hf).
  - exact (proj1 (apply_rule_same d dfp r (h, vs) (Hsame r Hr)) Hf).
Qed.

Lemma orel_app_list : forall D Gd Gm l, orel D Gd Gm -> orel D (Gd ++ l) (Gm ++ l).
Proof.
  intros D Gd Gm l. revert Gd Gm. induction l as [|v l IHl]; intros Gd Gm Hr; [rewrite !app_nil_r; exact Hr |].
  replace (Gd ++ v :: l) with ((Gd ++ [v]) ++ l) by (rewrite <- app_assoc; reflexivity).
  replace (Gm ++ v :: l) with ((Gm ++ [v]) ++ l) by (rewrite <- app_assoc; reflexivity).
  apply IHl, orel_app, Hr.
Qed.

Lemma tup5_projs : forall G g a b c e f, nth_error G g = Some (GT [a; b; c; e; f]) ->
  run_defs G (proj_defs 5 g) = Some (G ++ [a; b; c; e; f]).
Proof. intros. apply proj_defs_ok; [assumption | reflexivity]. Qed.

Lemma tup3_projs : forall G g a b c, nth_error G g = Some (GT [a; b; c]) ->
  run_defs G (proj_defs 3 g) = Some (G ++ [a; b; c]).
Proof. intros. apply proj_defs_ok; [assumption | reflexivity]. Qed.

Theorem dnext_ok : forall C gvalid F rs D hs od s acc s' nexts,
  dnext C gvalid F rs D hs od s acc = Some (s', nexts) ->
  exists ds tl, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ gs_ctx s' = gs_ctx s /\
    nexts = acc ++ tl /\ length tl = length hs /\
    forall Gd Gm d vb, orel D Gd Gm -> length Gd = gs_ng s -> tabs_ok Gm C d -> arity_ok C d -> StronglySorted flt d ->
      flags_ok Gd F -> nth_error Gd gvalid = Some (GB vb) ->
      forall Gd', run_defs Gd ds = Some Gd' ->
      forall j h c i ts cs cvs ivs, nth_error hs j = Some (h, (c, i)) -> tyof C h = Some ts ->
        nth_error Gm c = Some (GA cs) -> all_some (map row_args cs) = Some cvs -> StronglySorted rlt cvs ->
        Forall (fun vs => length vs = length ts) cvs ->
        nth_error Gd i = Some (raw_rows ivs) -> ovl_of D i = None -> (forall vs, In (h, vs) d <-> In vs cvs \/ In vs ivs) ->
        (vb = true -> exists dfp, synced Gd F d dfp /\
           forall vs, In vs cvs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out dfp r)) ->
        (forall o cp cm, lookup od h = Some (o, (cp, cm)) ->
           ovl_of D (ov_b o) = Some o /\ (exists oc, ovl_of D c = Some oc /\ ov_p oc = cp /\ ov_m oc = cm) /\
           (ivs <> [] -> nth_error Gd (ov_p o) = Some (GA []) /\ nth_error Gd (ov_m o) = Some (GA []))) ->
        (lookup od h = None -> ovl_of D c = None) ->
        exists e, nth_error tl j = Some e /\ dentry rs d Gd' h ts cvs e.
Proof.
  intros C gvalid F rs D hs od. induction hs as [|[h [c i]] hs IH]; intros s acc s' nexts Hc; cbn [dnext] in Hc.
  - injection Hc as <- <-. exists [], []. rewrite !app_nil_r, PeanoNat.Nat.add_0_r. repeat split; auto.
    intros Gd Gm d vb _ _ _ _ _ _ _ Gd' _ j h c i ts cs cvs ivs Hj. destruct j; discriminate.
  - set (dn := XIf (XGlob gvalid) (any_flag F (next_reads rs h)) gtrue) in Hc.
    set (s1 := add_def s dn) in Hc.
    destruct (lookup od h) as [[o [cp cm]]|] eqn:Hod.
    + (* a delta state *)
      destruct (cgd_one C rs D h o c cp cm i s1) as [[s2 [[[[gB' gP'] gM'] ad] dl]]|] eqn:Hs2; cbn [obind] in Hc; [| discriminate].
      set (ds0 := skipn (length (gs_defs s1)) (gs_defs s2)) in Hc.
      set (blk := XIf (XGlob (gs_ng s)) (glets ds0 (XTup [XGlob gB'; XGlob gP'; XGlob gM'; ad; dl]))
                      (XTup [XGlob c; XGlob cp; XGlob cm; XNil; XNil])) in Hc.
      set (ent := (S (S (gs_ng s)), S (S (S (S (S (gs_ng s))))), S (S (S (S (S (S (gs_ng s)))))),
                   Some (S (S (S (gs_ng s))), S (S (S (S (gs_ng s))))))) in Hc.
      change (dnext C gvalid F rs D hs od (mk_gstate (((gs_defs s ++ [dn]) ++ [blk]) ++ proj_defs 5 (S (gs_ng s))) (S (S (gs_ng s)) + 5) (gs_ctx s))
                (acc ++ [ent]) = Some (s', nexts)) in Hc.
      destruct (IH _ _ s' nexts Hc) as [ds [tl [Hds [Hng [Hctx [Hn [Ltl Hsem]]]]]]].
      cbn [gs_defs gs_ng gs_ctx] in Hds, Hng, Hctx.
      exists ([dn; blk] ++ proj_defs 5 (S (gs_ng s)) ++ ds), (ent :: tl).
      split; [rewrite Hds, <- !app_assoc; reflexivity |].
      split; [rewrite Hng; unfold proj_defs; rewrite !length_app; cbn [length seq map]; lia |]. split; [exact Hctx |].
      split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |].
      intros Gd Gm d vb Hr LGd Ht Ha Sd Hfl Hvb Gd' HG' j h' c' i' ts' cs cvs ivs Hj Hts' HGc Hcs Scvs Lcvs HGi Hoi Hdh Hpre Hodf Hodn.
      rewrite run_defs_app in HG'. cbn [run_defs] in HG'.
      destruct (any_flag_ok Gd [] F (next_reads rs h) Hfl) as [b0 [Eb0 [Fb0 _]]].
      set (bd := if vb then b0 else true).
      assert (Ed : geval Gd [] dn = Some (GB bd)).
      { unfold dn. rewrite geval_if. replace (geval Gd [] (XGlob gvalid)) with (Some (GB vb)) by (symmetry; exact Hvb).
        unfold bd. destruct vb; [exact Eb0 | reflexivity]. }
      rewrite Ed in HG'.
      set (Gd1 := Gd ++ [GB bd]) in *. set (Gm1 := Gm ++ [GB bd]).
      assert (HGd1 : forall x v, nth_error Gd x = Some v -> nth_error Gd1 x = Some v) by (intros x v Hx; unfold Gd1; apply nth_error_app_l, Hx).
      assert (LGd1' : length Gd1 = S (gs_ng s)) by (unfold Gd1; rewrite length_app, LGd; cbn; lia).
      assert (Hr1 : orel D Gd1 Gm1) by exact (orel_app D Gd Gm (GB bd) Hr).
      pose proof Hr as [LG _].
      assert (LGd1 : length Gd1 = gs_ng s1) by (unfold Gd1, s1, add_def; rewrite length_app, LGd; cbn; lia).
      assert (HG1 : nth_error Gd1 (gs_ng s) = Some (GB bd)) by (unfold Gd1; rewrite nth_error_app2, LGd, PeanoNat.Nat.sub_diag by lia; reflexivity).
      destruct (geval Gd1 [] blk) as [vblk|] eqn:Eblk; cbv beta iota in HG'; [| discriminate].
      set (Gd2 := Gd1 ++ [vblk]) in *.
      destruct j as [|j]; cbn in Hj.
      * injection Hj as <- <- <-.
        destruct (Hodf o cp cm Hod) as [Hob [[oc [Hoc [Ecp Ecm]]] Hinp]].
        assert (Hblk : exists B' P' M' va vd ovs, vblk = GT [GA B'; GA P'; GA M'; raw_rows va; raw_rows vd] /\ oinv B' P' M' /\
                  all_some (map row_args (oview B' P' M')) = Some ovs /\ StronglySorted rlt ovs /\
                  Forall (fun vs => length vs = length ts') ovs /\
                  (forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) /\
                  StronglySorted rlt va /\ (forall vs, In vs va <-> In vs ovs /\ ~ In vs cvs) /\
                  StronglySorted rlt vd /\ (forall vs, In vs vd <-> In vs cvs /\ ~ In vs ovs)).
        { unfold blk in Eblk. rewrite geval_if in Eblk. replace (geval Gd1 [] (XGlob (gs_ng s))) with (Some (GB bd)) in Eblk by (symmetry; exact HG1).
          destruct bd eqn:Ebd.
          - (* the relation's next code *)
            subst cp cm.
            exact (cgd_block C rs D h o c i s1 s2 gB' gP' gM' ad dl ts' Gd1 Gm1 d cs cvs ivs vblk oc Hs2 Hts' Hr1 LGd1
                     (tabs_ok_app Gm _ C d Ht) Ha Sd Hob Hoc Hoi (nth_error_app_l _ _ _ _ HGc) Hcs Scvs
                     (nth_error_app_l _ _ _ _ HGi) Hdh
                     (fun N => let '(conj A B) := Hinp N in conj (nth_error_app_l _ _ _ _ A) (nth_error_app_l _ _ _ _ B)) Eblk).
          - (* nothing it reads changed: the carried base and overlays *)
            assert (Evb : vb = true) by (unfold bd in Ebd; destruct vb; [reflexivity | discriminate]).
            assert (Eb0' : b0 = false) by (unfold bd in Ebd; rewrite Evb in Ebd; exact Ebd).
            pose proof Hr as [_ [_ Hs]]. destruct (Hs c oc Hoc) as [Bc [Pc [Mc [HBc [HPc [HMc [HFc Hc0]]]]]]].
            rewrite HGc in HFc. injection HFc as Ecs. subst cp cm.
            rewrite geval_tup in Eblk. cbn [gevals geval] in Eblk.
            rewrite (HGd1 _ _ HBc), (HGd1 _ _ HPc), (HGd1 _ _ HMc) in Eblk.
            injection Eblk as <-.
            exists Bc, Pc, Mc, [], [], cvs. split; [reflexivity |]. split; [exact Hc0 |]. split; [rewrite <- Ecs; exact Hcs |].
            split; [exact Scvs |]. split; [exact Lcvs |].
            split; [exact (unchanged_next F rs h Gd d vb b0 cvs Hpre Evb Eb0' Fb0) |].
            split; [constructor |]. split; [intros vs; split; [intros [] | intros [A B]; contradiction] |].
            split; [constructor | intros vs; split; [intros [] | intros [A B]; contradiction]]. }
        destruct Hblk as [B' [P' [M' [va [vd [ovs [-> [Hoi' [Hod' [So [Lo [Io [Sva [Iva [Svd Ivd]]]]]]]]]]]]]]].
        rewrite run_defs_app, (tup5_projs Gd2 (S (gs_ng s)) _ _ _ _ _ ltac:(unfold Gd2; rewrite nth_error_app2, LGd1', PeanoNat.Nat.sub_diag by lia; reflexivity)) in HG'.
        destruct (run_defs_prefix ds _ _ HG') as [Gr HGr].
        assert (LG2 : length Gd2 = S (S (gs_ng s))) by (unfold Gd2; rewrite length_app, LGd1; unfold s1, add_def; cbn; lia).
        assert (Hat : forall k v, nth_error [GA B'; GA P'; GA M'; raw_rows va; raw_rows vd] k = Some v -> nth_error Gd' (S (S (gs_ng s)) + k) = Some v).
        { intros k v Hk. rewrite HGr. apply nth_error_app_l. rewrite nth_error_app2, LG2 by lia.
          replace (S (S (gs_ng s)) + k - S (S (gs_ng s))) with k by lia. exact Hk. }
        exists ent. split; [reflexivity |]. unfold ent, dentry. exists ovs.
        split; [exact So |]. split; [exact Lo |]. split; [exact Io |].
        split; [exists va; split; [replace (S (S (S (S (S (gs_ng s)))))) with (S (S (gs_ng s)) + 3) by lia; exact (Hat 3 _ eq_refl) | auto] |].
        split; [exists vd; split; [replace (S (S (S (S (S (S (gs_ng s))))))) with (S (S (gs_ng s)) + 4) by lia; exact (Hat 4 _ eq_refl) | auto] |].
        exists B', P', M'. split; [replace (S (S (gs_ng s))) with (S (S (gs_ng s)) + 0) by lia; exact (Hat 0 _ eq_refl) |].
        split; [replace (S (S (S (gs_ng s)))) with (S (S (gs_ng s)) + 1) by lia; exact (Hat 1 _ eq_refl) |].
        split; [replace (S (S (S (S (gs_ng s))))) with (S (S (gs_ng s)) + 2) by lia; exact (Hat 2 _ eq_refl) |].
        split; [exact Hoi' | exact Hod'].
      * (* the later relations *)
        rewrite run_defs_app in HG'.
        destruct (run_defs Gd2 (proj_defs 5 (S (gs_ng s)))) as [Gd3|] eqn:HG3; [| discriminate].
        destruct (run_defs_prefix _ _ _ HG3) as [G4 EG3].
        set (Gm3 := ((Gm ++ [GB bd]) ++ [vblk]) ++ G4).
        assert (Hr3 : orel D Gd3 Gm3).
        { rewrite EG3. unfold Gd2, Gd1, Gm3. apply orel_app_list, orel_app, orel_app, Hr. }
        assert (LG3 : length Gd3 = S (S (gs_ng s)) + 5)
          by (rewrite (run_defs_length _ _ _ HG3); unfold Gd2, Gd1, proj_defs; rewrite !length_app, LGd, length_map, length_seq; cbn; lia).
        assert (Hpref : forall x v, nth_error Gd x = Some v -> nth_error Gd3 x = Some v).
        { intros x v Hx. rewrite EG3. unfold Gd2, Gd1. apply nth_error_app_l, nth_error_app_l, nth_error_app_l, Hx. }
        assert (Hprefm : forall x v, nth_error Gm x = Some v -> nth_error Gm3 x = Some v).
        { intros x v Hx. unfold Gm3. apply nth_error_app_l, nth_error_app_l, nth_error_app_l, Hx. }
        refine (Hsem Gd3 Gm3 d vb Hr3 LG3 (fun r T ET => match Ht r T ET with ex_intro _ g (conj Hg Hr0) => ex_intro _ g (conj (Hprefm _ _ Hg) Hr0) end)
                  Ha Sd _ (Hpref _ _ Hvb) Gd' HG' j h' c' i' ts' cs cvs ivs Hj Hts' (Hprefm _ _ HGc) Hcs Scvs Lcvs (Hpref _ _ HGi) Hoi Hdh _ _ Hodn).
        -- intros x f Hf. destruct (Hfl x f Hf) as [b Hb]. exists b. exact (Hpref _ _ Hb).
        -- intros Evb. destruct (Hpre Evb) as [dfp [Hsy Hcv]]. exists dfp. split; [| exact Hcv].
           intros x f Hf Hff. apply (Hsy x f Hf). destruct (Hfl x f Hf) as [b Hb]. rewrite (Hpref _ _ Hb) in Hff. congruence.
        -- intros o' cp' cm' Ho'. destruct (Hodf o' cp' cm' Ho') as [A [B E]]. split; [exact A |]. split; [exact B |].
           intros N. destruct (E N) as [E1 E2]. split; [exact (Hpref _ _ E1) | exact (Hpref _ _ E2)].
    + (* a plain state relation: skip_next's block, through the overlays *)
      destruct (cgk_one C rs h c i s1) as [[s2 [|[gN [ad dl]] [|]]]|] eqn:Hs2; cbn [obind] in Hc; try discriminate.
      set (ds0 := skipn (length (gs_defs s1)) (gs_defs s2)) in Hc.
      set (pblk := XIf (XGlob (gs_ng s)) (glets ds0 (XTup [XGlob gN; ad; dl])) (XTup [XGlob c; XNil; XNil])) in Hc.
      set (ent := (S (S (gs_ng s)), S (S (S (gs_ng s))), S (S (S (S (gs_ng s)))), @None (nat * nat))) in Hc.
      change (dnext C gvalid F rs D hs od (mk_gstate (((gs_defs s ++ [dn]) ++ [dsub D pblk]) ++ proj_defs 3 (S (gs_ng s))) (S (S (gs_ng s)) + 3) (gs_ctx s))
                (acc ++ [ent]) = Some (s', nexts)) in Hc.
      destruct (IH _ _ s' nexts Hc) as [ds [tl [Hds [Hng [Hctx [Hn [Ltl Hsem]]]]]]].
      cbn [gs_defs gs_ng gs_ctx] in Hds, Hng, Hctx.
      exists ([dn; dsub D pblk] ++ proj_defs 3 (S (gs_ng s)) ++ ds), (ent :: tl).
      split; [rewrite Hds, <- !app_assoc; reflexivity |].
      split; [rewrite Hng; unfold proj_defs; rewrite !length_app; cbn [length seq map]; lia |]. split; [exact Hctx |].
      split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |].
      destruct (cgk_one_ok C rs h c i s1 s2 [(gN, (ad, dl))] Hs2) as [ds' [tl' [Hds' [Hng' [Hctx' [Hn' [Ltl' Hsem']]]]]]].
      cbn [app] in Hn'. subst tl'.
      assert (Eds : ds0 = ds') by (unfold ds0; rewrite Hds'; apply skipn_defs).
      intros Gd Gm d vb Hr LGd Ht Ha Sd Hfl Hvb Gd' HG' j h' c' i' ts' cs cvs ivs Hj Hts' HGc Hcs Scvs Lcvs HGi Hoi Hdh Hpre Hodf Hodn.
      rewrite run_defs_app in HG'. cbn [run_defs] in HG'.
      destruct (any_flag_ok Gd [] F (next_reads rs h) Hfl) as [b0 [Eb0 [Fb0 _]]].
      set (bd := if vb then b0 else true).
      assert (Ed : geval Gd [] dn = Some (GB bd)).
      { unfold dn. rewrite geval_if. replace (geval Gd [] (XGlob gvalid)) with (Some (GB vb)) by (symmetry; exact Hvb).
        unfold bd. destruct vb; [exact Eb0 | reflexivity]. }
      rewrite Ed in HG'.
      set (Gd1 := Gd ++ [GB bd]) in *. set (Gm1 := Gm ++ [GB bd]).
      assert (Hr1 : orel D Gd1 Gm1) by exact (orel_app D Gd Gm (GB bd) Hr).
      pose proof Hr as [LG _].
      assert (LGd1' : length Gd1 = S (gs_ng s)) by (unfold Gd1; rewrite length_app, LGd; cbn; lia).
      assert (LGm1 : length Gm1 = gs_ng s1) by (unfold Gm1, s1, add_def; rewrite length_app, <- LG, LGd; cbn; lia).
      assert (HGm1 : nth_error Gm1 (gs_ng s) = Some (GB bd)) by (unfold Gm1; rewrite nth_error_app2, <- LG, LGd, PeanoNat.Nat.sub_diag by lia; reflexivity).
      destruct (geval Gd1 [] (dsub D pblk)) as [vblk|] eqn:Eblk; cbv beta iota in HG'; [| discriminate].
      pose proof (dsub_ok D Gd1 Gm1 [] pblk vblk Hr1 Eblk) as Eblkm.
      set (Gd2 := Gd1 ++ [vblk]) in *.
      destruct j as [|j]; cbn in Hj.
      * injection Hj as <- <- <-.
        assert (HGc1 : nth_error Gm1 c = Some (GA cs)) by (unfold Gm1; apply nth_error_app_l, HGc).
        assert (HGim : nth_error Gm i = Some (raw_rows ivs)) by (rewrite <- (orel_same D Gd Gm i Hr Hoi); exact HGi).
        assert (Hblk : exists ol ovs va vd, vblk = GT [GA ol; raw_rows va; raw_rows vd] /\
                  all_some (map row_args ol) = Some ovs /\ StronglySorted rlt ovs /\ Forall (fun vs => length vs = length ts') ovs /\
                  (forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) /\
                  StronglySorted rlt va /\ (forall vs, In vs va <-> In vs ovs /\ ~ In vs cvs) /\
                  StronglySorted rlt vd /\ (forall vs, In vs vd <-> In vs cvs /\ ~ In vs ovs)).
        { unfold pblk in Eblkm. rewrite geval_if in Eblkm. replace (geval Gm1 [] (XGlob (gs_ng s))) with (Some (GB bd)) in Eblkm by (symmetry; exact HGm1).
          destruct bd eqn:Ebd.
          - rewrite glets_ok, Eds in Eblkm. destruct (run_defs Gm1 ds') as [G1'|] eqn:HG1'; [| discriminate].
            destruct (Hsem' Gm1 d LGm1 (tabs_ok_app Gm _ C d Ht) Ha Sd G1' HG1'
                        G1' (ex_intro _ [] (eq_sym (app_nil_r G1'))) 0 h c i ts' cs cvs ivs eq_refl Hts'
                        HGc1 Hcs Scvs (nth_error_app_l _ _ _ _ HGim) Hdh)
              as [e [He [ol [ovs [HN [Hol [So [Lo [Io [Hadd Hrem]]]]]]]]]].
            cbn in He. injection He as <-. cbn [fst snd] in *.
            rewrite geval_tup in Eblkm. cbn [gevals geval] in Eblkm. rewrite HN in Eblkm.
            destruct (geval G1' [] ad) as [va0|] eqn:Ea; [| discriminate]. destruct (geval G1' [] dl) as [vd0|] eqn:Edl; [| discriminate].
            injection Eblkm as <-.
            destruct (Hadd va0 eq_refl) as [va [-> [Sva Iva]]]. destruct (Hrem vd0 eq_refl) as [vd [-> [Svd Ivd]]].
            exists ol, ovs, va, vd. split; [reflexivity |]. split; [exact Hol |]. split; [exact So |]. split; [exact Lo |].
            split; [exact Io |]. split; [exact Sva |]. split; [exact Iva |]. split; [exact Svd | exact Ivd].
          - assert (Evb : vb = true) by (unfold bd in Ebd; destruct vb; [reflexivity | discriminate]).
            assert (Eb0' : b0 = false) by (unfold bd in Ebd; rewrite Evb in Ebd; exact Ebd).
            rewrite geval_tup in Eblkm. cbn [gevals geval] in Eblkm. rewrite HGc1 in Eblkm.
            injection Eblkm as <-.
            exists cs, cvs, [], []. split; [reflexivity |]. split; [exact Hcs |]. split; [exact Scvs |]. split; [exact Lcvs |].
            split; [exact (unchanged_next F rs h Gd d vb b0 cvs Hpre Evb Eb0' Fb0) |].
            split; [constructor |]. split; [intros vs; split; [intros [] | intros [A B]; contradiction] |].
            split; [constructor | intros vs; split; [intros [] | intros [A B]; contradiction]]. }
        destruct Hblk as [ol [ovs [va [vd [-> [Hol [So [Lo [Io [Sva [Iva [Svd Ivd]]]]]]]]]]]].
        rewrite run_defs_app, (tup3_projs Gd2 (S (gs_ng s)) _ _ _ ltac:(unfold Gd2; rewrite nth_error_app2, LGd1', PeanoNat.Nat.sub_diag by lia; reflexivity)) in HG'.
        destruct (run_defs_prefix ds _ _ HG') as [Gr HGr].
        assert (LG2 : length Gd2 = S (S (gs_ng s))) by (unfold Gd2; rewrite length_app, LGd1'; cbn; lia).
        assert (Hat : forall k v, nth_error [GA ol; raw_rows va; raw_rows vd] k = Some v -> nth_error Gd' (S (S (gs_ng s)) + k) = Some v).
        { intros k v Hk. rewrite HGr. apply nth_error_app_l. rewrite nth_error_app2, LG2 by lia.
          replace (S (S (gs_ng s)) + k - S (S (gs_ng s))) with k by lia. exact Hk. }
        exists ent. split; [reflexivity |]. unfold ent, dentry. exists ovs.
        split; [exact So |]. split; [exact Lo |]. split; [exact Io |].
        split; [exists va; split; [replace (S (S (S (gs_ng s)))) with (S (S (gs_ng s)) + 1) by lia; exact (Hat 1 _ eq_refl) | auto] |].
        split; [exists vd; split; [replace (S (S (S (S (gs_ng s))))) with (S (S (gs_ng s)) + 2) by lia; exact (Hat 2 _ eq_refl) | auto] |].
        exists ol. split; [replace (S (S (gs_ng s))) with (S (S (gs_ng s)) + 0) by lia; exact (Hat 0 _ eq_refl) | exact Hol].
      * rewrite run_defs_app in HG'.
        destruct (run_defs Gd2 (proj_defs 3 (S (gs_ng s)))) as [Gd3|] eqn:HG3; [| discriminate].
        destruct (run_defs_prefix _ _ _ HG3) as [G4 EG3].
        set (Gm3 := ((Gm ++ [GB bd]) ++ [vblk]) ++ G4).
        assert (Hr3 : orel D Gd3 Gm3).
        { rewrite EG3. unfold Gd2, Gd1, Gm3. apply orel_app_list, orel_app, orel_app, Hr. }
        assert (LG3 : length Gd3 = S (S (gs_ng s)) + 3)
          by (rewrite (run_defs_length _ _ _ HG3); unfold Gd2, Gd1, proj_defs; rewrite !length_app, LGd, length_map, length_seq; cbn; lia).
        assert (Hpref : forall x v, nth_error Gd x = Some v -> nth_error Gd3 x = Some v).
        { intros x v Hx. rewrite EG3. unfold Gd2, Gd1. apply nth_error_app_l, nth_error_app_l, nth_error_app_l, Hx. }
        assert (Hprefm : forall x v, nth_error Gm x = Some v -> nth_error Gm3 x = Some v).
        { intros x v Hx. unfold Gm3. apply nth_error_app_l, nth_error_app_l, nth_error_app_l, Hx. }
        refine (Hsem Gd3 Gm3 d vb Hr3 LG3 (fun r T ET => match Ht r T ET with ex_intro _ g (conj Hg Hr0) => ex_intro _ g (conj (Hprefm _ _ Hg) Hr0) end)
                  Ha Sd _ (Hpref _ _ Hvb) Gd' HG' j h' c' i' ts' cs cvs ivs Hj Hts' (Hprefm _ _ HGc) Hcs Scvs Lcvs (Hpref _ _ HGi) Hoi Hdh _ _ Hodn).
        -- intros x f Hf. destruct (Hfl x f Hf) as [b Hb]. exists b. exact (Hpref _ _ Hb).
        -- intros Evb. destruct (Hpre Evb) as [dfp [Hsy Hcv]]. exists dfp. split; [| exact Hcv].
           intros x f Hf Hff. apply (Hsy x f Hf). destruct (Hfl x f Hf) as [b Hb]. rewrite (Hpref _ _ Hb) in Hff. congruence.
        -- intros o' cp' cm' Ho'. destruct (Hodf o' cp' cm' Ho') as [A [B E]]. split; [exact A |]. split; [exact B |].
           intros N. destruct (E N) as [E1 E2]. split; [exact (Hpref _ _ E1) | exact (Hpref _ _ E2)].
Qed.


(** ** What the carried tables stand for *)

(** The carried tables with each delta state's base, overlays replaced by
    the table they stand for: genw's tables. *)
Definition mview (p : prog) (t : ctabs) : ctabs :=
  let k := length (states_of p) in let m := length (wheads p) in let DS := delta_states p in
  map (fun j => match nth_error t j with
                | Some x =>
                    match nth_error (states_of p) j with
                    | Some r =>
                        if mem r DS then
                          let o := k + m + 1 + 2 * dindex DS r in
                          match x, nth_error t o, nth_error t (S o) with
                          | GA B, Some (GA P), Some (GA M) => GA (oview B P M)
                          | _, _, _ => GU
                          end
                        else x
                    | None => x
                    end
                | None => GU
                end) (seq 0 (k + m + 1)).

Definition crepd (fuel : nat) (p : prog) (t : ctabs) (s : db) : Prop :=
  let k := length (states_of p) in let m := length (wheads p) in let DS := delta_states p in
  length t = k + m + 1 + 2 * length DS /\
  (forall r, In r DS -> exists j B P M, nth_error (states_of p) j = Some r /\ nth_error t j = Some (GA B) /\
     nth_error t (k + m + 1 + 2 * dindex DS r) = Some (GA P) /\ nth_error t (S (k + m + 1 + 2 * dindex DS r)) = Some (GA M) /\
     oinv B P M) /\
  crepw fuel p (mview p t) s.

Lemma crepd_sorted : forall fuel p t s, crepd fuel p t s -> StronglySorted flt s.
Proof. intros fuel p t s [_ [_ H]]. exact (crepw_sorted _ _ _ _ H). Qed.

(** ** Lists of relations *)

Lemma dindex_nth : forall l r, In r l -> nth_error l (dindex l r) = Some r.
Proof.
  induction l as [|x l IH]; intros r H; [destruct H |]. cbn [dindex].
  destruct (String.eqb x r) eqn:E; [apply String.eqb_eq in E; subst; reflexivity |].
  destruct H as [-> | H]; [rewrite String.eqb_refl in E; discriminate |]. exact (IH r H).
Qed.

Lemma dindex_lt : forall l r, In r l -> dindex l r < length l.
Proof. intros l r H. apply nth_error_Some_length' with (x := r). exact (dindex_nth l r H). Qed.

Lemma dindex_of : forall l j r, NoDup l -> nth_error l j = Some r -> dindex l r = j.
Proof.
  induction l as [|x l IH]; intros j r Nd Hj; [destruct j; discriminate |]. inversion Nd as [| ? ? Nx Nd']; subst.
  cbn [dindex]. destruct j as [|j]; cbn in Hj.
  - injection Hj as ->. rewrite String.eqb_refl. reflexivity.
  - destruct (String.eqb x r) eqn:E; [apply String.eqb_eq in E; subst; exfalso; apply Nx, (nth_error_In _ _ Hj) |].
    f_equal. exact (IH j r Nd' Hj).
Qed.

Lemma lk0_seq : forall l a j r, NoDup l -> nth_error l j = Some r -> lk0 (combine l (seq a (length l))) r = a + j.
Proof.
  intros l a j r Nd Hj. unfold lk0. rewrite (proj2 (lookup_combine_seq l a r Nd (a + j)) (ex_intro _ j (conj Hj eq_refl))). reflexivity.
Qed.

Lemma mem_in : forall x l, mem x l = true <-> In x l.
Proof.
  intros x l. induction l as [|y l IH]; cbn; [split; [discriminate | tauto] |].
  destruct (String.eqb x y) eqn:E; [apply String.eqb_eq in E; subst; tauto |]. rewrite IH.
  apply String.eqb_neq in E. split; [tauto |]. intros [-> | H]; [contradiction | exact H].
Qed.

(** ** The load *)

Lemma gend_shape : forall fuel p g, gend fuel p = Some g ->
  exists tys stys htys,
    all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))) = Some tys /\
    all_some (map (lookup tys) (states_of p)) = Some stys /\
    all_some (map (lookup tys) (wheads p)) = Some htys /\
    gk_states g = states_of p ++ wnames (S (length (wheads p)) + 2 * length (delta_states p)) /\
    rstrict (states_of p ++ wnames (S (length (wheads p)) + 2 * length (delta_states p))) = true /\
    rstrict (rsort (map rname (decls p))) = true /\
    gk_load g = mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 (length (states_of p))) stys)
                          ++ map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys
                          ++ [one_row (map (fun _ => gtrue) (rsort (map rname (decls p))) ++ [gfalse])]
                          ++ flat_map (fun r => [empty_tab (tsof tys r); empty_tab (tsof tys r)]) (delta_states p)
                          ++ map (fun r => XPrim PLen [XGlob (length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p)
                                                             + lk0 (combine (states_of p) (seq 0 (length (states_of p)))) r)]) (delta_states p))
                         (XTup (map XGlob (seq (length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p))
                                               (length (states_of p) + length (wheads p) + 1 + 2 * length (delta_states p))))).
Proof.
  intros fuel p g Hg. unfold gend in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate].
  cbn [negb] in Hg. apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [Hok _].
  apply andb_true_iff in Hok as [_ Hrs].
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))))
    as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  match type of Hg with context [rstrict ?K] =>
    match K with _ ++ _ => destruct (rstrict K) eqn:HK; [| discriminate] end end.
  cbn [negb] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|] eqn:Hstys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [htys|] eqn:Hhtys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|]; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [wstrata ?f ?D ?s0 ?ss] => destruct (wstrata f D s0 ss) as [ms1|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [dnext ?C ?gv ?F ?rs ?D ?hs ?od ?s ?a] =>
    destruct (dnext C gv F rs D hs od s a) as [[s2 nexts]|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [hT|]; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-.
  exists tys, stys, htys. repeat split; auto.
Qed.

Lemma nth_flat_map2 : forall {A B} (f : A -> list B) (l : list A) j x,
  (forall a, length (f a) = 2) -> nth_error l j = Some x ->
  nth_error (flat_map f l) (2 * j) = nth_error (f x) 0 /\ nth_error (flat_map f l) (S (2 * j)) = nth_error (f x) 1.
Proof.
  intros A B f l. induction l as [|a l IH]; intros j x L2 Hj; [destruct j; discriminate |].
  cbn [flat_map]. destruct j as [|j]; cbn in Hj.
  - injection Hj as ->. destruct (f x) as [|b0 [|b1 [|b2 r]]] eqn:E; pose proof (L2 x) as Lx; rewrite E in Lx; cbn in Lx; try lia.
    cbn. split; reflexivity.
  - destruct (IH j x L2 Hj) as [E1 E2]. pose proof (L2 a) as La.
    rewrite !nth_error_app2 by lia. rewrite La. replace (2 * S j - 2) with (2 * j) by lia. replace (S (2 * S j) - 2) with (S (2 * j)) by lia.
    split; assumption.
Qed.

Lemma length_flat_map2 : forall {A B} (f : A -> list B) (l : list A), (forall a, length (f a) = 2) -> length (flat_map f l) = 2 * length l.
Proof. intros A B f l L2. induction l as [|a l IH]; [reflexivity |]. cbn [flat_map]. rewrite length_app, IH, L2. cbn. lia. Qed.

Lemma delta_in_states : forall p r, In r (delta_states p) -> In r (states_of p).
Proof. intros p r H. unfold delta_states in H. apply filter_In in H as [H _]. exact H. Qed.

Lemma delta_nodup : forall p, rstrict (rsort (map rname (decls p))) = true -> NoDup (delta_states p) /\ NoDup (states_of p).
Proof.
  intros p R. pose proof (rstrict_sorted _ R) as SR.
  assert (SS : StronglySorted slt (states_of p)) by (apply (filter_sorted_sub _ _ SR)).
  split; [| exact (slt_nodup _ SS)]. apply slt_nodup. unfold delta_states. apply filter_sorted_sub, SS.
Qed.

Theorem gend_load_spec : forall fuel p g s t,
  gend fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepd fuel p t s.
Proof.
  intros fuel p g s t Hg Ss Hsr Hl.
  destruct (gend_shape fuel p g Hg) as [tys [stys [htys [Htys [Hstys [Hhtys [Hst [HK [Hrs Hload]]]]]]]]].
  set (states := states_of p) in *. set (k := length states) in *.
  set (R := rsort (map rname (decls p))) in *. set (H := wheads p) in *. set (m := length H) in *.
  set (DS := delta_states p) in *. set (kd := length DS) in *.
  set (nc := k + m + 1 + 2 * kd) in *.
  set (K := states ++ wnames (S m + 2 * kd)) in *.
  destruct (delta_nodup p Hrs) as [NdD NdS].
  assert (SK : StronglySorted slt K) by exact (rstrict_sorted _ HK).
  assert (LK : length K = nc) by (unfold K, nc; rewrite length_app, wnames_length; lia).
  assert (Lst : length stys = k) by exact (all_some_length' _ _ _ Hstys).
  assert (Lht : length htys = m) by exact (all_some_length' _ _ _ Hhtys).
  unfold genc_load in Hl. rewrite Hst, (split_rels_spec K s Ss SK), Hload in Hl.
  unfold ir_load, ir_load_ref, run_prog in Hl. cbn [gp_defs gp_main] in Hl.
  set (Gin := map raw_rows (map (fun r => rel_args r s) K)) in *.
  assert (LGin : length Gin = nc) by (unfold Gin; rewrite !length_map; exact LK).
  destruct (run_defs Gin _) as [G'|] eqn:HG'; [| discriminate].
  destruct (run_defs_nth _ Gin G' HG') as [vs [-> [Lvs Hvs]]].
  set (A := map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys)) in *.
  set (Hd := map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys) in *.
  set (fl := one_row (map (fun _ => gtrue) R ++ [gfalse])) in *.
  set (Em := flat_map (fun r => [empty_tab (tsof tys r); empty_tab (tsof tys r)]) DS) in *.
  set (Ck := map (fun r => XPrim PLen [XGlob (nc + lk0 (combine states (seq 0 k)) r)]) DS) in *.
  assert (LA : length A = k) by (unfold A; rewrite length_map, length_combine, length_seq, Lst; lia).
  assert (LHd : length Hd = m) by (unfold Hd; rewrite length_map; exact Lht).
  assert (LEm : length Em = 2 * kd) by (unfold Em; apply length_flat_map2; reflexivity).
  assert (Def : forall x e, nth_error (A ++ Hd ++ [fl] ++ Em ++ Ck) x = Some e ->
             exists v, nth_error vs x = Some v /\ geval (Gin ++ firstn x vs) [] e = Some v) by exact Hvs.
  assert (Pos : forall x, nth_error (A ++ Hd ++ [fl] ++ Em ++ Ck) (k + m + 1 + x) = nth_error (Em ++ Ck) x).
  { intros x. rewrite (app_assoc A Hd), (app_assoc (A ++ Hd) [fl]).
    rewrite nth_error_app2 by (rewrite !length_app, LA, LHd; cbn [length]; lia).
    rewrite !length_app, LA, LHd. cbn [length]. f_equal. lia. }
  rewrite geval_tup in Hl.
  set (L := map XGlob (seq nc nc)) in Hl.
  destruct (gevals (Gin ++ vs) [] L) as [tv|] eqn:Hev; [| discriminate].
  injection Hl as <-.
  assert (Ltv : length tv = nc) by (rewrite (gevals_length _ _ _ _ Hev); unfold L; rewrite length_map, length_seq; reflexivity).
  (* the carried tables are the first [nc] definitions *)
  assert (Htv : forall x v, x < nc -> nth_error vs x = Some v -> nth_error tv x = Some v).
  { intros x v Hx Hv. destruct (gevals_nth _ [] L tv x (XGlob (nc + x)) Hev) as [w [Hw Gw]].
    { unfold L. rewrite nth_error_map, nth_error_seq' by lia. reflexivity. }
    cbn [geval] in Gw. rewrite nth_error_app2 in Gw by lia. replace (nc + x - length Gin) with x in Gw by lia.
    rewrite Hv in Gw. injection Gw as <-. exact Hw. }
  (* each state relation's table *)
  assert (Hstate : forall j h, nth_error states j = Some h -> exists gs ts, nth_error tv j = Some (GA gs) /\
             lookup tys h = Some ts /\ all_some (map row_args gs) = Some (rel_args h s) /\
             Forall (fun vs => length vs = length ts) (rel_args h s)).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth (lookup tys) states stys j h Hstys Hj) as [ts [Hts Hsj]].
    destruct (Def j (XPrim PArr [enc_rows j ts])) as [v [Hv Gv]].
    { rewrite nth_error_app1 by lia. unfold A. rewrite nth_error_map.
      rewrite (nth_error_combine' (seq 0 k) stys j j ts); [reflexivity | | exact Hsj]. rewrite nth_error_seq' by lia. reflexivity. }
    assert (HKj : nth_error K j = Some h) by (unfold K; rewrite nth_error_app1 by lia; exact Hj).
    assert (HGi : nth_error (Gin ++ firstn j vs) j = Some (raw_rows (rel_args h s))).
    { rewrite nth_error_app1 by lia. unfold Gin. rewrite !nth_error_map, HKj. reflexivity. }
    destruct (enc_def_ok _ j ts (rel_args h s) v HGi Gv) as [gs [-> [Hgs Hl']]].
    exists gs, ts. split; [exact (Htv j _ ltac:(unfold nc; lia) Hv) |]. auto. }
  (* the overlays are empty *)
  assert (Hovl : forall r, In r DS -> nth_error tv (k + m + 1 + 2 * dindex DS r) = Some (GA []) /\
             nth_error tv (S (k + m + 1 + 2 * dindex DS r)) = Some (GA [])).
  { intros r Hr. pose proof (dindex_nth DS r Hr) as Hdi. pose proof (dindex_lt DS r Hr) as Ld. fold kd in Ld.
    destruct (nth_flat_map2 (fun r => [empty_tab (tsof tys r); empty_tab (tsof tys r)]) DS _ r (fun _ => eq_refl) Hdi) as [E1 E2].
    destruct (Def (k + m + 1 + 2 * dindex DS r) (empty_tab (tsof tys r))) as [v1 [Hv1 Gv1]].
    { rewrite Pos. rewrite nth_error_app1 by lia. exact E1. }
    destruct (Def (S (k + m + 1 + 2 * dindex DS r)) (empty_tab (tsof tys r))) as [v2 [Hv2 Gv2]].
    { replace (S (k + m + 1 + 2 * dindex DS r)) with (k + m + 1 + S (2 * dindex DS r)) by lia. rewrite Pos.
      rewrite nth_error_app1 by lia. exact E2. }
    rewrite empty_tab_ok in Gv1, Gv2. injection Gv1 as <-. injection Gv2 as <-.
    split; [exact (Htv (k + m + 1 + 2 * dindex DS r) _ ltac:(unfold nc; lia) Hv1) | exact (Htv (S (k + m + 1 + 2 * dindex DS r)) _ ltac:(unfold nc; lia) Hv2)]. }
  (* each base's length is a native integer *)
  assert (Hlen : forall r, In r DS -> forall j gs, nth_error states j = Some r -> nth_error tv j = Some (GA gs) ->
             in_range (Z.of_nat (length gs)) = true).
  { intros r Hr j gs Hj Htj. pose proof (dindex_nth DS r Hr) as Hdi. pose proof (dindex_lt DS r Hr) as Ld. fold kd in Ld.
    destruct (Def (nc + dindex DS r) (XPrim PLen [XGlob (nc + lk0 (combine states (seq 0 k)) r)])) as [v [Hv Gv]].
    { replace (nc + dindex DS r) with (k + m + 1 + (2 * kd + dindex DS r)) by (unfold nc; lia). rewrite Pos.
      rewrite nth_error_app2 by lia. rewrite LEm. replace (2 * kd + dindex DS r - 2 * kd) with (dindex DS r) by lia.
      unfold Ck. rewrite nth_error_map, Hdi. reflexivity. }
    change (lk0 (combine states (seq 0 k)) r) with (lk0 (combine states (seq 0 (length states))) r) in Gv.
    rewrite (lk0_seq states 0 j r NdS Hj) in Gv. cbn [Nat.add] in Gv.
    rewrite geval_prim in Gv. cbn [gevals geval] in Gv. rewrite nth_error_app2 in Gv by lia.
    replace (nc + j - length Gin) with j in Gv by lia. rewrite nth_error_firstn in Gv.
    assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    rewrite (proj2 (PeanoNat.Nat.ltb_lt j (nc + dindex DS r)) ltac:(unfold nc; lia)) in Gv.
    assert (Hvj : nth_error vs j = Some (GA gs)).
    { destruct (nth_error vs j) as [w|] eqn:Ew; [| apply nth_error_None in Ew; unfold nc in Lvs; rewrite !length_app in Lvs; lia].
      rewrite (Htv j w ltac:(unfold nc; lia) Ew) in Htj. injection Htj as ->. reflexivity. }
    rewrite Hvj in Gv. cbn [prim_sem] in Gv. destruct (in_range (Z.of_nat (length gs))); [reflexivity | discriminate]. }
  (* what the carried tables stand for *)
  assert (Emv : mview p tv = firstn (k + m + 1) tv).
  { unfold mview. fold states k H m DS.
    apply nth_error_ext. intros j. rewrite nth_error_map, nth_error_firstn.
    destruct (Compare_dec.lt_dec j (k + m + 1)) as [Lj | Lj].
    - rewrite nth_error_seq' by exact Lj. rewrite (proj2 (PeanoNat.Nat.ltb_lt _ _) Lj). cbn [option_map Nat.add].
      destruct (nth_error tv j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
      destruct (nth_error states j) as [r|] eqn:Er; [| reflexivity].
      destruct (mem r DS) eqn:Em'; [| reflexivity].
      apply mem_in in Em'. destruct (Hovl r Em') as [E1 E2].
      destruct (Hstate j r Er) as [gs [ts [Hgs _]]]. rewrite Ex in Hgs. injection Hgs as ->.
      rewrite E1, E2, oview_nil. reflexivity.
    - rewrite (proj2 (nth_error_None (seq 0 (k + m + 1)) j)) by (rewrite length_seq; lia).
      destruct (Nat.ltb_spec j (k + m + 1)); [lia | reflexivity]. }
  split; [exact Ltv |]. split.
  - intros r Hr. assert (Hrst : In r states) by exact (delta_in_states p r Hr).
    destruct (In_nth_error _ _ Hrst) as [j Hj]. destruct (Hstate j r Hj) as [gs [ts [Hgs [Hts [Hrows _]]]]].
    destruct (Hovl r Hr) as [E1 E2]. exists j, gs, [], []. split; [exact Hj |]. split; [exact Hgs |].
    split; [exact E1 |]. split; [exact E2 |].
    split; [exact (good_rows gs _ Hrows) |]. split; [constructor |]. split; [constructor |].
    split; [exact (rows_native_sorted gs _ Hrows (rel_args_sorted r s Ss)) |]. split; [constructor |]. split; [constructor |].
    split; [intros x [] |]. split; [intros x [] |]. rewrite PeanoNat.Nat.add_0_r. exact (Hlen r Hr j gs Hj Hgs).
  - rewrite Emv. set (tw := firstn (k + m + 1) tv).
    assert (Ltw : length tw = k + m + 1) by (unfold tw; rewrite length_firstn; unfold nc in Ltv; lia).
    assert (Htw : forall x v, x < k + m + 1 -> nth_error tv x = Some v -> nth_error tw x = Some v).
    { intros x v Hx Hv. unfold tw. rewrite nth_error_firstn, (proj2 (PeanoNat.Nat.ltb_lt _ _) Hx). exact Hv. }
    split; [exact Ltw |]. split.
    + split; [rewrite length_firstn, Ltw; unfold k, states; lia |]. split; [exact Ss |]. split; [exact Hsr |].
      intros j h Hj. fold states in Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
      destruct (Hstate j h Hj) as [gs [ts [Hgs [Hts [Hrows Hl']]]]].
      exists gs, ts. split.
      * rewrite nth_error_firstn, (proj2 (PeanoNat.Nat.ltb_lt j (length (states_of p))) ltac:(unfold k, states in Hjk; lia)).
        exact (Htw j _ ltac:(lia) Hgs).
      * split; [| auto]. rewrite <- (lookup_tys (decls p) _ tys Htys h); [exact Hts |].
        apply nth_error_In in Hj. unfold states, states_of in Hj. apply filter_In in Hj as [Hj _]. exact Hj.
    + exists (map (fun _ => true) R), false. split; [| split; [rewrite length_map; reflexivity | discriminate]].
      destruct (Def (k + m) fl) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. rewrite LA. replace (k + m - k) with m by lia.
        rewrite nth_error_app2 by lia. rewrite LHd, PeanoNat.Nat.sub_diag. reflexivity. }
      unfold fl in Gv. rewrite (one_row_ok _ _ (map GB (map (fun _ => true) R) ++ [GB false])) in Gv
        by (rewrite GirProof.gevals_app, gevals_trues; reflexivity).
      injection Gv as <-. exact (Htw (k + m) _ ltac:(lia) (Htv (k + m) _ ltac:(unfold nc; lia) Hv)).
Qed.


(** * Toward the tick theorem: the plain globals of a run, a delta state's table at a tick's start *)

(** ** The plain globals of a run: each overlaid table replaced by the table it stands for *)

Definition tabv (G : list gv) (x : nat) : list gv := match nth_error G x with Some (GA l) => l | _ => [] end.

Definition gupd (D : list ovl) (G : list gv) : list gv :=
  map (fun i => match ovl_of D i with
                | Some o => GA (oview (tabv G i) (tabv G (ov_p o)) (tabv G (ov_m o)))
                | None => nth i G GU
                end) (seq 0 (length G)).

Lemma gupd_len : forall D G, length (gupd D G) = length G.
Proof. intros D G. unfold gupd. rewrite length_map, length_seq. reflexivity. Qed.

Lemma gupd_none : forall D G i, ovl_of D i = None -> nth_error (gupd D G) i = nth_error G i.
Proof.
  intros D G i H. unfold gupd. rewrite nth_error_map.
  destruct (Compare_dec.lt_dec i (length G)) as [L | L].
  - rewrite nth_error_seq' by exact L. cbn [option_map Nat.add]. rewrite H. symmetry. apply nth_error_nth'. exact L.
  - rewrite (proj2 (nth_error_None (seq 0 (length G)) i)) by (rewrite length_seq; lia).
    symmetry. apply nth_error_None. lia.
Qed.

Lemma gupd_some : forall D G i o B P M, ovl_of D i = Some o -> nth_error G i = Some (GA B) ->
  nth_error G (ov_p o) = Some (GA P) -> nth_error G (ov_m o) = Some (GA M) ->
  nth_error (gupd D G) i = Some (GA (oview B P M)).
Proof.
  intros D G i o B P M Ho HB HP HM. unfold gupd. rewrite nth_error_map.
  assert (L : i < length G) by (apply nth_error_Some_length' in HB; exact HB).
  rewrite nth_error_seq' by exact L. cbn [option_map Nat.add]. rewrite Ho. unfold tabv. rewrite HB, HP, HM. reflexivity.
Qed.

Lemma gupd_orel : forall D G,
  (forall i o, ovl_of D i = Some o -> exists B P M, nth_error G i = Some (GA B) /\ nth_error G (ov_p o) = Some (GA P) /\
     nth_error G (ov_m o) = Some (GA M) /\ oinv B P M) ->
  orel D G (gupd D G).
Proof.
  intros D G H. split; [rewrite gupd_len; reflexivity |]. split.
  - intros i Hi. rewrite gupd_none by exact Hi. reflexivity.
  - intros i o Ho. destruct (H i o Ho) as [B [P [M [HB [HP [HM Hinv]]]]]].
    exists B, P, M. split; [exact HB |]. split; [exact HP |]. split; [exact HM |]. split; [| exact Hinv].
    exact (gupd_some D G i o B P M Ho HB HP HM).
Qed.

(** [ovl_of] on a list where every entry for [x] is [o]. *)
Lemma find_unique : forall (D : list ovl) x o, In o D -> ov_b o = x -> (forall o', In o' D -> ov_b o' = x -> o' = o) ->
  ovl_of D x = Some o.
Proof.
  intros D x o Ho Eb U. unfold ovl_of.
  destruct (find (fun o => Nat.eqb (ov_b o) x) D) as [o'|] eqn:E.
  - apply find_some in E as [I E]. apply PeanoNat.Nat.eqb_eq in E. rewrite (U o' I E). reflexivity.
  - exfalso. pose proof (find_none _ D E o Ho) as N. cbn in N. rewrite Eb, PeanoNat.Nat.eqb_refl in N. discriminate.
Qed.

Lemma find_absent : forall (D : list ovl) x, (forall o, In o D -> ov_b o <> x) -> ovl_of D x = None.
Proof.
  intros D x H. unfold ovl_of. destruct (find (fun o => Nat.eqb (ov_b o) x) D) as [o|] eqn:E; [| reflexivity].
  apply find_some in E as [I E]. apply PeanoNat.Nat.eqb_eq in E. exfalso. exact (H o I E).
Qed.

Lemma ovl_of_in : forall D x o, ovl_of D x = Some o -> In o D /\ ov_b o = x.
Proof. intros D x o H. unfold ovl_of in H. apply find_some in H as [I E]. apply PeanoNat.Nat.eqb_eq in E. auto. Qed.

(** A delta state's table at the start of a tick: its carried base, or with
    input facts its whole table with them. *)
Lemma enc_d_ok : forall G r i c cp cm ts inputs s B P M g,
  StronglySorted flt s -> nth_error G i = Some (raw_rows (rel_args r (norm inputs))) ->
  nth_error G c = Some (GA B) -> nth_error G cp = Some (GA P) -> nth_error G cm = Some (GA M) ->
  oinv B P M -> all_some (map row_args (oview B P M)) = Some (rel_args r s) ->
  geval G [] (XMatchL (XGlob i) (XGlob c) (XPrim PArr [XPrim (PMergeRows ts) [flist (mk_ovl c cp cm ts); enc_rows i ts]])) = Some g ->
  (rel_args r (norm inputs) = [] -> g = GA B) /\
  (rel_args r (norm inputs) <> [] -> exists gs, g = GA gs /\ all_some (map row_args gs) = Some (rel_args r (add_facts inputs s)) /\
     Forall good_row gs /\ StronglySorted nlt gs).
Proof.
  intros G r i c cp cm ts inputs s B P M g Ss Hi HB HP HM H HF Hg.
  set (d0 := add_facts inputs s).
  assert (Sd0 : StronglySorted flt d0) by (apply add_facts_sorted, Ss).
  assert (Sin : StronglySorted flt (norm inputs)) by exact (proj2 (norm_spec inputs)).
  rewrite geval_matchl, (xglob_ok _ _ _ _ Hi) in Hg. unfold raw_rows in Hg.
  destruct (rel_args r (norm inputs)) as [|vs0 rest] eqn:Er.
  - cbn [map] in Hg. cbv beta iota in Hg. rewrite (xglob_ok _ _ _ _ HB) in Hg. injection Hg as <-.
    split; [reflexivity | intros N; contradiction].
  - cbn [map] in Hg. cbv beta iota in Hg. split; [discriminate | intros _].
    set (env := GL (map GRaw vs0) :: GL (map (fun vs => GL (map GRaw vs)) rest) :: []) in Hg.
    rewrite geval_prim in Hg. cbn [gevals] in Hg.
    destruct (geval G env (XPrim (PMergeRows ts) [flist (mk_ovl c cp cm ts); enc_rows i ts])) as [w|] eqn:Ew; [| discriminate].
    destruct (merge_gl _ _ _ _ _ _ Ew) as [la [lb [E1 [E2 ->]]]].
    rewrite (flist_ok G env (mk_ovl c cp cm ts) B P M HB HP HM) in E1. injection E1 as <-.
    pose proof Hi as Hi'.
    destruct (enc_rows_ok G env i ts (vs0 :: rest) _ Hi' E2) as [gi [Egi [Hgi Li]]]. injection Egi as <-.
    cbn [prim_sem] in Hg. injection Hg as <-.
    destruct (merge_rows_ok (oview B P M) lb (rel_args r s) (vs0 :: rest) HF Hgi
                (rel_args_sorted r s Ss) ltac:(rewrite <- Er; apply rel_args_sorted, Sin)) as [vm [Hvm [Svm Ivm]]].
    exists (gmerge row_cmp (oview B P M) lb). split; [reflexivity |].
    assert (E : vm = rel_args r d0).
    { apply rlt_unique; [exact Svm | apply rel_args_sorted, Sd0 |].
      intros vs. unfold d0. rewrite Ivm, rel_args_add, Er. tauto. }
    rewrite <- E. split; [exact Hvm |]. split; [exact (good_rows _ _ Hvm) | exact (rows_native_sorted _ _ Hvm Svm)].
Qed.

Print Assumptions dnext_ok.
Print Assumptions gend_load_spec.
