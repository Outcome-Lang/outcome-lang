(** * Reads of a table kept as a base and two overlays (gend, step 3)

    A delta state's rows are carried as three flat sorted tables: the base
    [B] (unchanged between compactions), the rows added since [P] and the
    base rows removed since [M]. The table they stand for is
    [F = gmerge (gminus B M) P] ([oview]); [ovl_inv]: all three strictly
    sorted good rows, [M] within [B], [P] apart from [B], and [|B| + |P|]
    a native integer.

    The code generator ([GirGen]) reads a relation's table as one global.
    [dsub D] rewrites code written against the tables [F] (one global per
    entry of [D]) into code that reads [B], [P] and [M] instead:
    - a scan of the table's rows (all of them, or the rows a first-column
      search finds: the two loops [GirGen.cg_plan] writes for an atom and a
      negated atom), whose body does not read the row's index, becomes a
      scan over [B]'s rows in index ranges between the overlays' rows
      ([ocore]): the rows of [P] and [M] in the same window, merged, are
      the events; each event's place in [B] is a binary search; a removed
      row is skipped and an added row runs the body once. The rows reach
      the body in [F]'s order, so the scan computes what the plain scan
      computes;
    - any other read of the global gets [F] itself ([mat]: a merge, O(rows)).

    [dsub_ok]: in globals where each entry's [B], [P], [M] stand where the
    plain code has [F] ([orel]), when the rewritten code returns, the
    plain code returns the same value. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Plan Gir GirFacts GirGen.
From OC Require GirFuse.
Import ListNotations.

(** ** The overlays of a table *)

(** An entry: where the plain code reads the table ([ov_b], which holds [B]
    in the rewritten code's globals), where [P] and [M] are, and the
    columns. *)
Record ovl : Type := mk_ovl { ov_b : nat; ov_p : nat; ov_m : nat; ov_ts : list ty }.

Definition ovl_of (D : list ovl) (i : nat) : option ovl := find (fun o => Nat.eqb (ov_b o) i) D.

(** The table's rows, as a list. *)
Definition flist (o : ovl) : ge :=
  XPrim (PMergeRows (ov_ts o))
    [XPrim (PMinusRows (ov_ts o)) [XPrim PToList [XGlob (ov_b o)]; XPrim PToList [XGlob (ov_m o)]];
     XPrim PToList [XGlob (ov_p o)]].

(** The table itself. *)
Definition mat (o : ovl) : ge := XPrim PArr [flist o].

(** [i] renamed past [s] new locals at [c]. *)
Definition shf (c s i : nat) : nat := if Nat.ltb i c then i else i + s.

(** A window bound of table [T] in the scan's environment shifted by [sh]
    locals: the keys are locals [sh + 2] (low) and [sh + 1] (high);
    without keys, the whole table. *)
Definition obnd (kd : option nat) (T : nat) (upper : bool) (sh : nat) : ge :=
  match kd with
  | Some n => XPrim (PBsearch n upper) [XGlob T; XVar (if upper then S sh else S (S sh))]
  | None => if upper then XPrim PLen [XGlob T] else XConst (GI 0)
  end.

(** The rows of table [T] in an index range, as a list. *)
Definition rlist (T : nat) (lo hi : ge) : ge := XRange lo hi XNil (XCons (XPrim PGet [XGlob T; XVar 0]) (XVar 1)).

(** The events: the overlays' rows in the window, merged. *)
Definition oevents (o : ovl) (kd : option nat) : ge :=
  XPrim (PMergeRows (ov_ts o))
    [rlist (ov_p o) (obnd kd (ov_p o) false 0) (obnd kd (ov_p o) true 0);
     rlist (ov_m o) (obnd kd (ov_m o) false 0) (obnd kd (ov_m o) true 0)].

(** The body over [B]'s rows [lo, hi) from accumulator [acc]. *)
Definition seg (b : nat) (lo hi acc bd : ge) : ge := XRange lo hi acc (XLet (XPrim PGet [XGlob b; XVar 0]) bd).

(** Whether the row at local 1 is [B]'s row at index local 0. *)
Definition at_b (b : nat) (ts : list ty) : ge :=
  XIf (XPrim (PBin OLt) [XVar 0; XPrim PLen [XGlob b]])
      (XPrim (PBin OEq) [XPrim (PRowCmp ts) [XPrim PGet [XGlob b; XVar 0]; XVar 1]; XConst (GI 0)])
      (XConst (GB false)).

(** One event (local 0), the state (local 1: the accumulator and the
    lowest index of [B] done so far): [B]'s rows from the event's place to
    that index, then the event's row if it is an added row; the event's
    place is the new lowest index. The scan's environment is past the
    state ([E0 = vi :: vh :: vl :: rho]). *)
Definition oev (o : ovl) (body : ge) : ge :=
  let b := ov_b o in
  XLet (XPrim (PRBsearch (ov_ts o)) [XGlob b; XVar 0])
    (XIf (at_b b (ov_ts o))
         (XTup [seg b (XPrim (PBin OAdd) [XVar 0; XConst (GI 1)]) (XProj 2 1 (XVar 2)) (XProj 2 0 (XVar 2))
                    (GirFuse.ren (shf 3 6) body); XVar 0])
         (XTup [XLet (seg b (XVar 0) (XProj 2 1 (XVar 2)) (XProj 2 0 (XVar 2)) (GirFuse.ren (shf 3 6) body))
                     (GirFuse.ren (fun i => match i with 0 => 2 | 1 => 1 | 2 => 0 | S (S (S j)) => j + 7 end) body);
                XVar 0])).

(** The scan, in the environment [vi :: vh :: vl :: rho] (the initial
    accumulator, the high key, the low key). *)
Definition ocore (o : ovl) (kd : option nat) (body : ge) : ge :=
  XLet (XFoldR (oevents o kd) (XTup [XVar 0; obnd kd (ov_b o) true 0]) (oev o body))
       (seg (ov_b o) (obnd kd (ov_b o) false 1) (XProj 2 1 (XVar 0)) (XProj 2 0 (XVar 0)) (GirFuse.ren (shf 3 4) body)).

(** The scan with its keys and initial accumulator evaluated. *)
Definition oscan (o : ovl) (kd : option nat) (kl kh i body : ge) : ge :=
  XLet kl (XLet (GirFuse.ren S kh) (XLet (GirFuse.ren (shf 0 2) i) (ocore o kd body))).

(** ** The rewrite *)

Fixpoint dsub (D : list ovl) (e : ge) {struct e} : ge :=
  match e with
  | XGlob i => match ovl_of D i with Some o => mat o | None => e end
  | XVar _ | XConst _ | XNil | XBail => e
  | XLet a b => XLet (dsub D a) (dsub D b)
  | XWith es b => XWith (map (dsub D) es) (dsub D b)
  | XIf a b c => XIf (dsub D a) (dsub D b) (dsub D c)
  | XTup es => XTup (map (dsub D) es)
  | XProj n i a => XProj n i (dsub D a)
  | XInl a => XInl (dsub D a)
  | XInr a => XInr (dsub D a)
  | XCase a l r => XCase (dsub D a) (dsub D l) (dsub D r)
  | XCons a b => XCons (dsub D a) (dsub D b)
  | XFoldR l i b => XFoldR (dsub D l) (dsub D i) (dsub D b)
  | XRange lo hi i b =>
      let dflt := XRange (dsub D lo) (dsub D hi) (dsub D i) (dsub D b) in
      match b with
      | XLet (XPrim PGet [XGlob t; XVar O]) body =>
          match ovl_of D t with
          | Some o =>
              if GirFuse.uses 1 body then dflt else
              match lo, hi with
              | XConst (GI Z0), XPrim PLen [XGlob t'] =>
                  if Nat.eqb t t' then oscan o None (XConst GU) (XConst GU) (dsub D i) (dsub D body) else dflt
              | XLet kl (XPrim (PBsearch n false) [XGlob t1; XVar O]), XLet kh (XPrim (PBsearch _ true) [XGlob t2; XVar O]) =>
                  if Nat.eqb t t1 && Nat.eqb t t2 then oscan o (Some n) (dsub D kl) (dsub D kh) (dsub D i) (dsub D body)
                  else dflt
              | _, _ => dflt
              end
          | None => dflt
          end
      | _ => dflt
      end
  | XWhile n s c b => XWhile (dsub D n) (dsub D s) (dsub D c) (dsub D b)
  | XGLet a b => XGLet (dsub D a) (dsub D b)
  | XMatchL l n c => XMatchL (dsub D l) (dsub D n) (dsub D c)
  | XPrim p es => XPrim p (map (dsub D) es)
  end.

(** Whether the row at local 0 is in the table: in [B] and not in [M], or
    in [P]. *)
Definition omem (o : ovl) : ge :=
  XIf (mem_row (ov_p o) (ov_ts o)) (XConst (GB true))
      (XIf (mem_row (ov_b o) (ov_ts o)) (XIf (mem_row (ov_m o) (ov_ts o)) (XConst (GB false)) (XConst (GB true)))
           (XConst (GB false))).

(** The rows of list [l] that the table does not have ([GirGen.not_in]). *)
Definition onot_in (o : ovl) (l : ge) : ge :=
  XFoldR l XNil (XIf (omem o) (XVar 1) (XCons (XVar 0) (XVar 1))).
