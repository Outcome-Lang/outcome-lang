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

Definition cgd_one (C : cctx) (rs : list rule) (D : list ovl) (h : rel) (o : ovl) (cb cp cm i : nat) (s : gstate)
    : option (gstate * (nat * nat * nat * ge * ge)) :=
  let np := nplan_of rs h in
  let b := ov_b o in let pp := ov_p o in let mm := ov_m o in
  match np_mode np, tyof C h, tabof C h with
  | KAnti cs, Some ts, Some T =>
      if negb (anti_ok h (length ts) (np_keeps np) && Nat.eqb T b) then None else
      do eG <- cg_merge (fun _ => C) ts (np_gens np) XNil;
      do eC <- cg_merge (fun _ => C) ts cs XNil;
      do eK <- cg_merge (fun _ => set_tab C h (S (S (gs_ng s)))) ts (keep_rules rs h) XNil;
      let gG := gs_ng s in let gC := S gG in let gK := S (S (S gG)) in
      let gR := S gK in let gA := S gR in
      let gPl := S gA in let gMl := S gPl in let gPa := S gMl in let gMa := S gPa in
      let gcp := S gMa in let gB' := S gcp in let gP' := S gB' in let gM' := S gP' in
      let full := XPrim PArr [XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [XPrim PToList [XGlob b]; XGlob gR]; XGlob gG]] in
      let core := map (dsub D) [eG; eC; XPrim PArr [XGlob gC]; eK;
                                XPrim (PMinusRows ts) [XPrim (PMinusRows ts) [XGlob gC; XGlob gK]; XGlob gG]] in
      let upd := [onot_in o (XGlob gG);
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
                    (XMatchL (XGlob gR) (XMatchL (XGlob gA) (XGlob b) full) full);
                  XMatchL (XGlob i) (XIf (XGlob gcp) (empty_tab ts) (XGlob gPa)) (empty_tab ts);
                  XMatchL (XGlob i) (XIf (XGlob gcp) (empty_tab ts) (XGlob gMa)) (empty_tab ts);
                  XPrim (PBin OAdd) [XPrim PLen [XGlob gB']; XPrim PLen [XGlob gP']]] in
      let fl' := flist (mk_ovl gB' gP' gM' ts) in
      let flc := flist (mk_ovl cb cp cm ts) in
      Some (mk_gstate (gs_defs s ++ core ++ upd) (gs_ng s + 15) (gs_ctx s),
            (gB', gP', gM',
             XMatchL (XGlob i) (dec_rows (XGlob gA) ts) (dec_rows (XPrim (PMinusRows ts) [fl'; flc]) ts),
             XMatchL (XGlob i) (dec_rows (XGlob gR) ts) (dec_rows (XPrim (PMinusRows ts) [flc; fl']) ts)))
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
  do dtys <- all_some (map (lookup tys) DS);
  let cidx := combine states (seq n k) in
  let ridx := combine R (seq 0 n) in
  do sins <- all_some (map (lookup ridx) states);
  do dins <- all_some (map (lookup ridx) DS);
  do djs <- all_some (map (lookup cidx) DS);
  let cp0 := n + (k + m + 1) in
  let gv0 := n + nc + n in
  let gvp0 := gv0 + (k + m) in
  let grow := gvp0 + 2 * kd in
  let gvalid := S grow in
  let gf0 := S gvalid in
  let go0 := gf0 + n in
  (* each delta state: its relation index, its carried base, its column types, its place among the delta states *)
  let dinfo := combine DS (combine dins (combine djs (combine dtys (seq 0 kd)))) in
  (* the relations' tables: a delta state's is its carried base, or with input facts its whole table with them *)
  let encs := map (fun ir => match lookup dinfo (fst ir) with
                             | Some (_, (cb, (ts, j))) =>
                                 XMatchL (XGlob (snd ir)) (XGlob cb)
                                   (XPrim PArr [XPrim (PMergeRows ts) [flist (mk_ovl cb (cp0 + 2 * j) (S (cp0 + 2 * j)) ts);
                                                                       enc_rows (snd ir) ts]])
                             | None => enc_c tys cidx ir
                             end) ridx in
  let views := map (fun j => view (n + j)) (seq 0 (k + m)) ++ map (fun j => view (cp0 + j)) (seq 0 (2 * kd)) in
  let aux := [XPrim PGet [XGlob (n + (k + m)); XConst (GI 0)]; XProj (S n) n (XGlob grow)] in
  let bflags := map (fun q => XIf (XGlob gvalid) (gor (XProj (S n) q (XGlob grow)) (nonempty_in q)) gtrue) (seq 0 n) in
  (* the tick's overlays: the carried ones, or empty with input facts *)
  let ovls := flat_map (fun x => let '(_, (i, (_, (ts, j)))) := x in
                         [XMatchL (XGlob i) (XGlob (cp0 + 2 * j)) (empty_tab ts);
                          XMatchL (XGlob i) (XGlob (S (cp0 + 2 * j))) (empty_tab ts)]) dinfo in
  let Dov := flat_map (fun x => let '(_, (i, (cb, (ts, j)))) := x in
                        [mk_ovl (n + nc + i) (go0 + 2 * j) (S (go0 + 2 * j)) ts;
                         mk_ovl (gv0 + (cb - n)) (gvp0 + 2 * j) (S (gvp0 + 2 * j)) ts]) dinfo in
  let od := map (fun x => let '(r, (i, (cb, (ts, j)))) := x in
                  (r, (mk_ovl (n + nc + i) (go0 + 2 * j) (S (go0 + 2 * j)) ts, (gvp0 + 2 * j, S (gvp0 + 2 * j))))) dinfo in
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
  let step := mk_gprog (gs_defs s2)
                (XTup (map (fun tt => dec_table (fst tt) (snd tt)) outt
                       ++ (map (fun x => let '(_, ga, _, _) := x in XGlob ga) nexts ++ pad)
                       ++ (map (fun x => let '(_, _, gl, _) := x in XGlob gl) nexts ++ pad)
                       ++ (map (fun x => let '(gN, _, _, _) := x in XGlob gN) nexts
                           ++ map XGlob hT ++ [one_row (oflags ++ [gtrue])] ++ novs))) in
  (* the state tables from their facts (a delta state's as its base); the
     head tables and the overlays empty *)
  let load := mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys)
                        ++ map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys
                        ++ flat_map (fun ts => [empty_tab ts; empty_tab ts]) dtys
                        ++ map (fun x => let '(_, (_, (cb, _))) := x in XPrim PLen [XGlob (nc + (cb - n))]) dinfo)
                       (XTup (map XGlob (seq nc (k + m)) ++ [one_row (map (fun _ => gtrue) R ++ [gfalse])]
                              ++ map XGlob (seq (nc + k + m) (2 * kd)))) in
  let dump := mk_gprog []
                (XTup (map (fun jt => match lookup dinfo (fst (snd jt)) with
                                      | Some (_, (_, (ts, j))) =>
                                          dec_rows (flist (mk_ovl (fst jt) (k + m + 1 + 2 * j) (S (k + m + 1 + 2 * j)) ts)) ts
                                      | None => dec_table (fst jt) (snd (snd jt))
                                      end) (combine (seq 0 k) (combine states stys)) ++ nils (S m + 2 * kd))) in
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
