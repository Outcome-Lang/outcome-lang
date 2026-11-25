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
      computes. That code has the body five times (the base's window
      alone, and between the events), so a scan whose body is long
      ([ocap]) is [ocore1] instead: one loop over the events' items, each
      a range of [B] whose lowest index stands for the event's own row,
      with the body written once. In a program with many delta states
      ([olean]) every such scan is [olist], a fold over the window's rows
      of [B] less [M] merged with [P], and a scan of one key is [okey],
      the same over [B]'s window less all of [M], merged with all of [P],
      each row's first column tested against the key: the fewest Wasm
      locals (the step is one Wasm function, and wasmtime refuses one of
      more than 50,000 locals);
    - any other read of the global gets [F] itself ([mat]: a merge, O(rows)).

    [dsub_ok]: in globals where each entry's [B], [P], [M] stand where the
    plain code has [F] ([orel]), when the rewritten code returns, the
    plain code returns the same value. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Plan Gir GirFacts GirGen GirProof.
From OC Require GirFuse GirFuseResp.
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

(** The scan between the events, in the environment [vi :: vh :: vl :: rho]
    (the initial accumulator, the high key, the low key). *)
Definition ocore_ev (o : ovl) (kd : option nat) (body : ge) : ge :=
  XLet (XFoldR (oevents o kd) (XTup [XVar 0; obnd kd (ov_b o) true 0]) (oev o body))
       (seg (ov_b o) (obnd kd (ov_b o) false 1) (XProj 2 1 (XVar 0)) (XProj 2 0 (XVar 0)) (GirFuse.ren (shf 3 4) body)).

(** Whether both overlays' windows are empty. *)
Definition owin_empty (o : ovl) (kd : option nat) : ge :=
  XIf (XPrim (PBin OEq) [obnd kd (ov_p o) false 0; obnd kd (ov_p o) true 0])
      (XPrim (PBin OEq) [obnd kd (ov_m o) false 0; obnd kd (ov_m o) true 0])
      (XConst (GB false)).

(** The scan: when no overlay row is in the window (a keyed probe of a key
    no write touched since the last compaction), the base's window as the
    plain code scans it; else between the events. *)
Definition ocore (o : ovl) (kd : option nat) (body : ge) : ge :=
  XIf (owin_empty o kd)
      (seg (ov_b o) (obnd kd (ov_b o) false 0) (obnd kd (ov_b o) true 0) (XVar 0) (GirFuse.ren (shf 3 3) body))
      (ocore_ev o kd body).

(** ** The scan with its body once

    [ocore] writes the body five times; inside a scan's body, another
    scan's code is then five times the code. [ocore1] computes the same
    with the body once, in one loop over items [0..k] ([k] events: the
    overlays' rows in the window, merged, as an array), from the highest:
    item [j >= 1] is event [j - 1], a range of [B]'s indices from the
    event's place (past it when it is a removed row) to the next event's
    place (the window's high end past the last event), whose lowest index
    stands for the event's own row when it is an added row ([orow] picks
    each index's row); item 0 is [B]'s rows from the window's low end to
    the lowest event's place. Per row: one more integer comparison than
    [ocore]'s scan; per event, two binary searches of [B]. Few
    constructs, so few Wasm locals: the step function's locals are
    bounded (wasmtime refuses more than 50,000). *)

(** The larger of two integers. *)
Definition omax (a b : ge) : ge := XIf (XPrim (PBin OLt) [a; b]) b a.

Local Notation osub1 a := (XPrim (PBin OSub) [a; XConst (GI 1)]).
Local Notation oadd1 a := (XPrim (PBin OAdd) [a; XConst (GI 1)]).
Local Notation oeqx a b := (XPrim (PBin OEq) [a; b]).

(** The events in the window, as an array: none when no overlay row is in
    the window ([owin_empty]: a keyed probe of a key no write touched since
    the last compaction). Each branch makes its own array: the library's
    merge returns an array-backed list, which the compiler does not join
    with [XNil]. *)
Definition oevarr (o : ovl) (kd : option nat) : ge :=
  XIf (owin_empty o kd) (XPrim PArr [XNil]) (XPrim PArr [oevents o kd]).

(** The event's own row of item local 6 (the item's index), in the inner
    range's environment (the events at local 10). *)
Definition oxe : ge := XPrim PGet [XVar 10; osub1 (XVar 6)].

(** The row at index local 0: the event's own row at index [xi] (local
    2), else [B]'s row. *)
Definition orow (b : nat) : ge :=
  XIf (oeqx (XVar 0) (XVar 2)) oxe (XPrim PGet [XGlob b; XVar 0]).

(** Item local 0 (the accumulator local 1; the window's high and low ends
    locals 2 and 3; the events local 4): the event's place [r] (the low end
    less one for item 0), whether it is a removed row [d] (true for item 0),
    the next event's place [p], the index standing for the event's own row
    [xi] (none: -1), then the range. *)
Definition oitem (o : ovl) (body : ge) : ge :=
  let b := ov_b o in
  XLet (XIf (oeqx (XVar 0) (XConst (GI 0))) (osub1 (XVar 3))
            (XPrim (PRBsearch (ov_ts o)) [XGlob b; XPrim PGet [XVar 4; osub1 (XVar 0)]]))
  (XLet (XIf (oeqx (XVar 1) (XConst (GI 0))) (XConst (GB true))
             (XLet (XPrim PGet [XVar 5; osub1 (XVar 1)]) (XLet (XVar 1) (at_b b (ov_ts o)))))
  (XLet (XIf (oeqx (XVar 2) (XPrim PLen [XVar 6])) (XVar 4)
             (XPrim (PRBsearch (ov_ts o)) [XGlob b; XPrim PGet [XVar 6; XVar 2]]))
  (XLet (XIf (XVar 1) (XConst (GI (-1))) (osub1 (XVar 2)))
  (XRange (XIf (XVar 2) (oadd1 (XVar 3)) (osub1 (XVar 3))) (XIf (XVar 2) (XVar 1) (omax (XVar 1) (XVar 3))) (XVar 5)
          (XLet (orow b) (GirFuse.ren (shf 3 12) body)))))).

(** The scan, in [ocore]'s environment: the events, the window's low and
    high ends in [B], then the items. *)
Definition ocore1 (o : ovl) (kd : option nat) (body : ge) : ge :=
  XLet (oevarr o kd)
  (XLet (obnd kd (ov_b o) false 1)
  (XLet (obnd kd (ov_b o) true 2)
  (XRange (XConst (GI 0)) (oadd1 (XPrim PLen [XVar 2])) (XVar 3) (oitem o body)))).

(** ** The scan as a fold over the window's rows

    [ocore1] still takes about a hundred Wasm locals per scan: the compiler
    gives every construct locals of its own (an integer operation four, an
    array read three). A program with hundreds of scans over delta states
    (Friendzi: about 430) cannot afford that, since wasmtime refuses a
    function with more than 50,000 locals. [olist] folds the body over the
    window's rows, [B]'s less [M]'s merged with [P]'s, made by the
    library's merges: 8 locals for a whole table, 35 for a keyed window
    (a plain scan: 11), the body once. Each scan copies the window's rows
    (into the two merges' arrays) and compares them with the overlays'
    rows: still O(window + overlays), not O(table), for a keyed probe. *)

(** Table [T]'s rows in the window, as a list: the whole table's rows
    without keys, else the rows between the keys' searches. *)
Definition owl (kd : option nat) (T : nat) : ge :=
  match kd with
  | None => XPrim PToList [XGlob T]
  | Some _ => rlist T (obnd kd T false 0) (obnd kd T true 0)
  end.

(** The window of the table the overlays stand for. *)
Definition olrows (o : ovl) (kd : option nat) : ge :=
  XPrim (PMergeRows (ov_ts o)) [XPrim (PMinusRows (ov_ts o)) [owl kd (ov_b o); owl kd (ov_m o)]; owl kd (ov_p o)].

(** The body's locals in the fold's environment: the row, (the index,
    which the body does not read), the accumulator, then past the scan's
    initial accumulator and keys. *)
Definition lsh (i : nat) : nat := match i with 0 => 0 | 1 => 1 | 2 => 1 | S (S (S j)) => j + 5 end.

Definition olist (o : ovl) (kd : option nat) (body : ge) : ge :=
  XFoldR (olrows o kd) (XVar 0) (GirFuse.ren lsh body).

(** ** A keyed scan with the overlays whole

    [olist]'s keyed window lists three windows, each a loop of its own (9
    Wasm locals each, 35 for the scan). A scan of one key (its low and
    high keys the same local, as every scan [GirGen.cg_plan] writes) can
    take [M] and [P] whole: [okey] folds the body over the base's window
    less [M], merged with [P], and runs the body on a row only when its
    first column is the key. A row of [M] outside the window is no row of
    the base's window, and a row of [P] outside it fails the test. Each
    such scan reads all of [P] and [M] (fewer than [sqrt (4|B| + 4096)]
    rows between compactions). *)
Definition okrows (o : ovl) (n : nat) : ge :=
  XPrim (PMergeRows (ov_ts o))
    [XPrim (PMinusRows (ov_ts o)) [owl (Some n) (ov_b o); XPrim PToList [XGlob (ov_m o)]];
     XPrim PToList [XGlob (ov_p o)]].

(** The body in the fold's environment (the row, the accumulator, the
    initial accumulator, the high key, the low key) when the row's first
    column is the (high) key, else the accumulator. *)
Definition okey (o : ovl) (n : nat) (body : ge) : ge :=
  XFoldR (okrows o n) (XVar 0)
    (XIf (XPrim (PBin OEq) [XProj (length (ov_ts o)) 0 (XVar 0); XVar 3]) (GirFuse.ren lsh body) (XVar 1)).

(** The four forms of a scan over an overlaid table. *)
Inductive oform : Type := OFive | OOnce | OList | OKey.

Definition ocoref (f : oform) (o : ovl) (kd : option nat) (body : ge) : ge :=
  match f with
  | OFive => ocore o kd body
  | OOnce => ocore1 o kd body
  | OList => olist o kd body
  | OKey => match kd with Some n => okey o n body | None => olist o kd body end
  end.

(** The scan with its keys and initial accumulator evaluated. *)
Definition oscan (f : oform) (o : ovl) (kd : option nat) (kl kh i body : ge) : ge :=
  XLet kl (XLet (GirFuse.ren S kh) (XLet (GirFuse.ren (shf 0 2) i) (ocoref f o kd body))).

(** ** The rewrite *)

(** Expression size: for the induction, and the scans' size guard. *)
Fixpoint gsize (e : ge) : nat :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => 1
  | XLet a b | XCons a b | XGLet a b => S (gsize a + gsize b)
  | XWith es b => S (list_sum (map gsize es) + gsize b)
  | XIf a b c | XCase a b c | XFoldR a b c | XMatchL a b c => S (gsize a + gsize b + gsize c)
  | XTup es | XPrim _ es => S (list_sum (map gsize es))
  | XProj _ _ a | XInl a | XInr a => S (gsize a)
  | XRange a b c d | XWhile a b c d => S (gsize a + gsize b + gsize c + gsize d)
  end.

(** A scan's body longer than this is scanned by [ocore1] (the body once)
    instead of [ocore] (five times): nested scans would otherwise grow the
    code exponentially. *)
Definition ocap : nat := 300.

(** A program with more overlaid tables than this (two per delta state)
    reads them all with [olist], the form with the fewest Wasm locals:
    the step function is one Wasm function, and every scan's code adds to
    its locals. The bench programs have at most four state relations,
    Friendzi 23. *)
Definition olean : nat := 16.

Definition oform_of (D : list ovl) (db : ge) : oform :=
  if Nat.ltb olean (length D) then OList else if Nat.ltb ocap (gsize db) then OOnce else OFive.

(** A keyed scan whose low and high keys are the same local is [okey]
    where it would be [olist]. *)
Definition var_of (e : ge) : option nat := match e with XVar a => Some a | _ => None end.

Definition same_key (kl kh : ge) : bool :=
  match var_of kl, var_of kh with Some a, Some b => Nat.eqb a b | _, _ => false end.

Definition okform (D : list ovl) (kl kh db : ge) : oform :=
  match oform_of D db with OList => if same_key kl kh then OKey else OList | f => f end.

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
      match b with
      | XLet (XPrim PGet [XGlob t; XVar O]) body =>
          (* the body rewritten once: the extracted code would otherwise
             rewrite it again for each use, exponentially in the nesting *)
          let db := dsub D body in
          match ovl_of D t with
          | Some o =>
              let dflt := XRange (dsub D lo) (dsub D hi) (dsub D i) (XLet (XPrim PGet [mat o; XVar O]) db) in
              if GirFuse.uses 1 body || GirFuse.uses 1 db then dflt else
              match lo, hi with
              | XConst (GI Z0), XPrim PLen [XGlob t'] =>
                  if Nat.eqb t t' then oscan (oform_of D db) o None (XConst GU) (XConst GU) (dsub D i) db else dflt
              | XLet kl (XPrim (PBsearch n false) [XGlob t1; XVar O]), XLet kh (XPrim (PBsearch _ true) [XGlob t2; XVar O]) =>
                  if Nat.eqb t t1 && Nat.eqb t t2 then oscan (okform D kl kh db) o (Some n) (dsub D kl) (dsub D kh) (dsub D i) db
                  else dflt
              | _, _ => dflt
              end
          | None => XRange (dsub D lo) (dsub D hi) (dsub D i) (XLet (XPrim PGet [XGlob t; XVar O]) db)
          end
      | _ => XRange (dsub D lo) (dsub D hi) (dsub D i) (dsub D b)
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

(** * Proofs *)

(** ** The table the overlays stand for *)

Definition oview (B P M : list gv) : list gv := gmerge row_cmp (gminus row_cmp B M) P.

Definition oinv (B P M : list gv) : Prop :=
  Forall good_row B /\ Forall good_row P /\ Forall good_row M /\
  StronglySorted nlt B /\ StronglySorted nlt P /\ StronglySorted nlt M /\
  (forall x, In x M -> In x B) /\ (forall x, In x P -> ~ In x B) /\
  in_range (Z.of_nat (length B + length P)) = true.

Lemma good_cmp_cases : forall a b, good_row a -> good_row b -> nlt a b \/ a = b \/ nlt b a.
Proof.
  intros a b Ga Gb. unfold nlt. destruct (row_cmp a b) eqn:E.
  - right; left. exact (row_cmp_heq a b Ga Gb E).
  - left; reflexivity.
  - right; right. rewrite (row_cmp_hanti a b Ga Gb), E. reflexivity.
Qed.

Lemma nlt_irrefl : forall a, good_row a -> ~ nlt a a.
Proof. intros a Ga H. unfold nlt in H. rewrite row_cmp_hrefl in H by exact Ga. discriminate. Qed.

Lemma nlt_trans : forall a b c, good_row a -> good_row b -> good_row c -> nlt a b -> nlt b c -> nlt a c.
Proof. intros a b c Ga Gb Gc H1 H2. unfold nlt in *. exact (row_cmp_htrans a b c Ga Gb Gc H1 H2). Qed.

Lemma nlt_asym : forall a b, good_row a -> good_row b -> nlt a b -> ~ nlt b a.
Proof. intros a b Ga Gb H1 H2. apply (nlt_irrefl a Ga). exact (nlt_trans a b a Ga Gb Ga H1 H2). Qed.

Lemma forall_in : forall {A} (P : A -> Prop) l x, Forall P l -> In x l -> P x.
Proof. intros A P l x F H. exact (proj1 (Forall_forall P l) F x H). Qed.

Lemma minus_good : forall B M, Forall good_row B -> Forall good_row (gminus row_cmp B M).
Proof. intros B M GB. apply Forall_forall. intros z Hz. exact (forall_in _ _ _ GB (gminus_incl row_cmp B M z Hz)). Qed.

Lemma oview_in : forall B P M, oinv B P M -> forall y, In y (oview B P M) <-> (In y B /\ ~ In y M) \/ In y P.
Proof.
  intros B P M [GB [GP [GM [SB [SP [SM _]]]]]] y. unfold oview.
  rewrite (gmerge_in row_cmp good_row row_cmp_heq _ P (minus_good B M GB) GP y).
  rewrite (gminus_in row_cmp good_row row_cmp_heq row_cmp_hrefl row_cmp_htrans B M GB GM SB SM y). reflexivity.
Qed.

Lemma oview_good : forall B P M, oinv B P M -> Forall good_row (oview B P M) /\ StronglySorted nlt (oview B P M).
Proof.
  intros B P M H. pose proof H as [GB [GP [GM [SB [SP [SM _]]]]]]. split.
  - apply Forall_forall. intros z Hz. apply (oview_in B P M H) in Hz as [[Hz _] | Hz];
      [exact (forall_in _ _ _ GB Hz) | exact (forall_in _ _ _ GP Hz)].
  - unfold oview. apply (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans);
      [exact (minus_good B M GB) | exact GP | apply (gminus_sorted row_cmp), SB | exact SP].
Qed.

(** Strictly sorted lists of rows with the same rows are equal. *)
Lemma rows_eq_of_args : forall a b vs, all_some (map row_args a) = Some vs -> all_some (map row_args b) = Some vs -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] vs Ha Hb; cbn in Ha, Hb.
  - reflexivity.
  - injection Ha as <-. destruct (row_args y); [| discriminate]. destruct (all_some (map row_args b)); discriminate.
  - injection Hb as <-. destruct (row_args x); [| discriminate]. destruct (all_some (map row_args a)); discriminate.
  - destruct (row_args x) as [vx|] eqn:Ex; [| discriminate].
    destruct (all_some (map row_args a)) as [va|] eqn:Ea; [| discriminate].
    destruct (row_args y) as [vy|] eqn:Ey; [| discriminate].
    destruct (all_some (map row_args b)) as [vb|] eqn:Eb; [| discriminate].
    rewrite <- Hb in Ha. injection Ha as E1 E2. subst vy vb.
    rewrite (row_args_inj x y vx Ex Ey). f_equal. exact (IH b va eq_refl Eb).
Qed.

Lemma nlt_unique : forall a b, Forall good_row a -> Forall good_row b -> StronglySorted nlt a -> StronglySorted nlt b ->
  (forall x, In x a <-> In x b) -> a = b.
Proof.
  intros a b Ga Gb Sa Sb H.
  destruct (decoded_exists a Ga) as [va Ha]. destruct (decoded_exists b Gb) as [vb Hb].
  assert (E : va = vb).
  { apply rlt_unique; [exact (rows_decoded_sorted a va Ha Sa) | exact (rows_decoded_sorted b vb Hb Sb) |].
    intros vs. rewrite (decoded_in a va vs Ha), (decoded_in b vb vs Hb).
    split; intros [g [Hg Rg]]; exists g; (split; [apply H; exact Hg | exact Rg]). }
  subst vb. exact (rows_eq_of_args a b va Ha Hb).
Qed.

(** ** Windows of a table *)

(** The rows at indices [l, h) are those [bl] fails on and [bh] holds on. *)
Definition win (X : list gv) (bl bh : gv -> bool) (l h : nat) : Prop :=
  forall i x, nth_error X i = Some x -> (i < l <-> bl x = true) /\ (i < h <-> bh x = true).

Definition slc (L : list gv) (lo hi : nat) : list gv := firstn (hi - lo) (skipn lo L).

Definition inw (bl bh : gv -> bool) (x : gv) : bool := negb (bl x) && bh x.

Lemma slc_filter : forall X bl bh l h, win X bl bh l h -> slc X l h = filter (inw bl bh) X.
Proof.
  induction X as [|x X IH]; intros bl bh l h W; unfold slc.
  - rewrite skipn_nil, firstn_nil. reflexivity.
  - assert (W' : win X bl bh (pred l) (pred h)).
    { intros i y Hi. destruct (W (S i) y Hi) as [W1 W2]. split; [rewrite <- W1 | rewrite <- W2]; lia. }
    specialize (IH bl bh (pred l) (pred h) W'). unfold slc in IH.
    destruct (W 0 x eq_refl) as [W1 W2]. cbn [filter]. unfold inw at 1.
    destruct l as [|l]; destruct h as [|h]; cbn [pred] in IH.
    + assert (E1 : bh x = false) by (apply not_true_iff_false; intros E; apply W2 in E; lia).
      rewrite E1, andb_false_r. rewrite <- IH. reflexivity.
    + assert (E1 : bl x = false) by (apply not_true_iff_false; intros E; apply W1 in E; lia).
      assert (E2 : bh x = true) by (apply W2; lia).
      rewrite E1, E2. cbn. rewrite <- IH. rewrite PeanoNat.Nat.sub_0_r. reflexivity.
    + assert (E1 : bl x = true) by (apply W1; lia). rewrite E1. cbn. rewrite <- IH. reflexivity.
    + assert (E1 : bl x = true) by (apply W1; lia). rewrite E1. cbn. rewrite <- IH. reflexivity.
Qed.

Lemma in_slc : forall L lo hi y, In y (slc L lo hi) <-> exists i, lo <= i < hi /\ nth_error L i = Some y.
Proof.
  intros L lo hi y. unfold slc. split.
  - intros H. apply In_nth_error in H as [j Hj]. rewrite nth_error_firstn in Hj.
    destruct (Nat.ltb j (hi - lo)) eqn:E; [| discriminate]. apply PeanoNat.Nat.ltb_lt in E.
    rewrite nth_error_skipn in Hj. exists (lo + j). split; [lia | exact Hj].
  - intros [i [Hi Hy]]. apply (nth_error_In _ (i - lo)). rewrite nth_error_firstn.
    rewrite (proj2 (PeanoNat.Nat.ltb_lt (i - lo) (hi - lo))) by lia.
    rewrite nth_error_skipn. replace (lo + (i - lo)) with i by lia. exact Hy.
Qed.


Lemma ss_sub : forall {A} (R : A -> A -> Prop) l, StronglySorted R l ->
  forall n, StronglySorted R (firstn n l) /\ StronglySorted R (skipn n l).
Proof.
  intros A R l S. induction S as [| x l S IH F]; intros [|n].
  - split; constructor.
  - split; constructor.
  - split; [constructor | constructor; assumption].
  - cbn [firstn skipn]. destruct (IH n) as [H1 H2]. split; [| exact H2]. constructor; [exact H1 |].
    rewrite Forall_forall in *. intros y Hy. apply F. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact Hy.
Qed.

Lemma slc_sorted : forall L lo hi, StronglySorted nlt L -> StronglySorted nlt (slc L lo hi).
Proof. intros L lo hi S. unfold slc. apply ss_sub, (proj2 (ss_sub nlt L S lo)). Qed.

(** ** The scan over the base between the overlays' rows *)

Fixpoint segs (B : list gv) (pos : gv -> nat) (isd : gv -> bool) (lo hi : nat) (E : list gv) : list gv :=
  match E with
  | [] => slc B lo hi
  | x :: E' => slc B lo (pos x) ++ (if isd x then [] else [x]) ++ segs B pos isd (if isd x then S (pos x) else pos x) hi E'
  end.

(** An event's place in [B]: the number of rows below it; and whether it
    is one of [B]'s rows. *)
Definition pos_ok (B : list gv) (pos : gv -> nat) (x : gv) : Prop :=
  pos x <= length B /\ forall i y, nth_error B i = Some y -> (i < pos x <-> nlt y x).

Section Segs.
  Variables (B : list gv) (pos : gv -> nat) (isd : gv -> bool).
  Hypotheses (GB : Forall good_row B) (SB : StronglySorted nlt B).


  Lemma snth : forall l, StronglySorted nlt l -> forall i j a b, i < j -> nth_error l i = Some a -> nth_error l j = Some b -> nlt a b.
  Proof.
    intros l S. induction S as [| x l S IH F]; intros i j a b Hij Hi Hj; [destruct i; discriminate |].
    destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
    - injection Hi as <-. exact (forall_in _ _ _ F (nth_error_In _ _ Hj)).
    - apply (IH i j); auto; lia.
  Qed.

  (** An event in [B] is [B]'s row at its place. *)
  Lemma pos_at : forall x, good_row x -> pos_ok B pos x -> In x B -> nth_error B (pos x) = Some x.
  Proof.
    intros x Gx [Lp Hp] Hx. destruct (In_nth_error _ _ Hx) as [j Hj].
    assert (Hnj : ~ j < pos x) by (intros H; apply (nlt_irrefl x Gx), (proj1 (Hp j x Hj)), H).
    destruct (PeanoNat.Nat.eq_dec j (pos x)) as [<- | Hne]; [exact Hj |].
    assert (Hlt : pos x < j) by lia.
    destruct (nth_error B (pos x)) as [y|] eqn:Ey; [| apply nth_error_None in Ey; apply nth_error_Some_length' in Hj; lia].
    pose proof (snth B SB (pos x) j y x Hlt Ey Hj) as N. apply (proj2 (Hp (pos x) y Ey)) in N. lia.
  Qed.

  Definition ev_ok (x : gv) : Prop := good_row x /\ pos_ok B pos x /\ (isd x = true <-> In x B).

  Lemma segs_facts : forall E lo hi, Forall ev_ok E -> StronglySorted nlt E ->
    (forall x, In x E -> lo <= pos x <= hi) ->
    StronglySorted nlt (segs B pos isd lo hi E) /\
    forall y, In y (segs B pos isd lo hi E) <->
      ((exists i, lo <= i < hi /\ nth_error B i = Some y) /\ ~ In y E) \/ (In y E /\ ~ In y B).
  Proof.
    induction E as [|x E IH]; intros lo hi FE SE Hb.
    - cbn [segs]. split; [apply slc_sorted, SB |]. intros y. rewrite in_slc. cbn. tauto.
    - inversion FE as [| ? ? [Gx [Px Dx]] FE']; subst. inversion SE as [| ? ? SE' FxE]; subst.
      assert (GE : forall z, In z E -> good_row z) by (intros z Hz; exact (proj1 (forall_in _ _ _ FE' Hz))).
      pose proof Px as [Lp Hp].
      set (nx := if isd x then S (pos x) else pos x).
      (* rows of B at or past the event's next index are above it *)
      assert (Above : forall i y, nx <= i -> nth_error B i = Some y -> nlt x y).
      { intros i y Hi Hy. unfold nx in Hi. destruct (isd x) eqn:Ed.
        - pose proof (pos_at x Gx Px (proj1 Dx eq_refl)) as Ex. exact (snth B SB (pos x) i x y ltac:(lia) Ex Hy).
        - assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Hy)).
          destruct (good_cmp_cases x y Gx Gy) as [H | [<- | H]]; [exact H | |].
          + exfalso. assert (In x B) by exact (nth_error_In _ _ Hy). apply Dx in H. congruence.
          + exfalso. apply (proj2 (Hp i y Hy)) in H. lia. }
      assert (Below : forall i y, i < pos x -> nth_error B i = Some y -> nlt y x).
      { intros i y Hi Hy. exact (proj1 (Hp i y Hy) Hi). }
      assert (Hb' : forall z, In z E -> nx <= pos z <= hi).
      { intros z Hz. split; [| exact (proj2 (Hb z (or_intror Hz)))].
        pose proof (forall_in _ _ _ FxE Hz) as Lxz. destruct (proj1 (proj2 (forall_in _ _ _ FE' Hz))) as [Lpz Hpz].
        unfold nx. destruct (isd x) eqn:Ed.
        - pose proof (pos_at x Gx Px (proj1 Dx eq_refl)) as Ex. apply (proj2 (Hpz (pos x) x Ex)) in Lxz. lia.
        - destruct (pos x) as [|q] eqn:Eq; [lia |].
          assert (Hq : q < length B) by lia.
          destruct (nth_error B q) as [y|] eqn:Ey; [| apply nth_error_None in Ey; lia].
          assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Ey)).
          pose proof (Below q y ltac:(lia) Ey) as Lyx.
          pose proof (nlt_trans y x z Gy Gx (GE z Hz) Lyx Lxz) as Lyz. apply (proj2 (Hpz q y Ey)) in Lyz. lia. }
      destruct (IH nx hi FE' SE' Hb') as [S' I'].
      assert (Hxp : lo <= pos x <= hi) by exact (Hb x (or_introl eq_refl)).
      cbn [segs]. fold nx. split.
      + apply ss_app; [apply slc_sorted, SB | apply ss_app |].
        * destruct (isd x); [constructor | repeat constructor].
        * exact S'.
        * intros a b Ha Hb0. destruct (isd x); [destruct Ha |]. destruct Ha as [<- | []].
          apply I' in Hb0 as [[[i [Hi Hy]] _] | [Hz _]]; [exact (Above i b ltac:(lia) Hy) | exact (forall_in _ _ _ FxE Hz)].
        * intros a b Ha Hb0. apply in_slc in Ha as [i [Hi Ha]].
          assert (Ga : good_row a) by exact (forall_in _ _ _ GB (nth_error_In _ _ Ha)).
          assert (Lax : nlt a x) by exact (Below i a ltac:(lia) Ha).
          apply in_app_iff in Hb0 as [Hb0 | Hb0].
          -- destruct (isd x); [destruct Hb0 |]. destruct Hb0 as [<- | []]. exact Lax.
          -- apply I' in Hb0 as [[[j [Hj Hy]] _] | [Hz _]].
             ++ exact (nlt_trans a x b Ga Gx (forall_in _ _ _ GB (nth_error_In _ _ Hy)) Lax (Above j b ltac:(lia) Hy)).
             ++ exact (nlt_trans a x b Ga Gx (GE b Hz) Lax (forall_in _ _ _ FxE Hz)).
      + intros y. rewrite !in_app_iff, in_slc, I'. cbn [In]. split.
        * intros [[i [Hi Hy]] | [Hm | [[[i [Hi Hy]] Hn] | [Hz Hn]]]].
          -- left. split; [exists i; split; [lia | exact Hy] |].
             assert (Lyx : nlt y x) by exact (Below i y ltac:(lia) Hy).
             assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Hy)).
             intros [Exy | Hz]; [subst y; exact (nlt_irrefl x Gx Lyx) | exact (nlt_asym y x Gy Gx Lyx (forall_in _ _ _ FxE Hz))].
          -- destruct (isd x) eqn:Ed; [destruct Hm |]. destruct Hm as [<- | []].
             right. split; [left; reflexivity |]. intros Hy. apply Dx in Hy. congruence.
          -- left. split; [exists i; split; [unfold nx in Hi; destruct (isd x); lia | exact Hy] |].
             intros [Exy | Hz]; [subst y | exact (Hn Hz)].
             exact (nlt_irrefl x Gx (Above i x ltac:(lia) Hy)).
          -- right. split; [right; exact Hz | exact Hn].
        * intros [[[i [Hi Hy]] Hn] | [[Exy | Hz] Hn]].
          -- destruct (Compare_dec.lt_dec i (pos x)) as [L | L]; [left; exists i; split; [lia | exact Hy] |].
             right; right; left. split; [| intros Hz; apply Hn; right; exact Hz].
             exists i. split; [| exact Hy]. split; [| lia]. unfold nx. destruct (isd x) eqn:Ed; [| lia].
             destruct (PeanoNat.Nat.eq_dec i (pos x)) as [-> | Ne]; [| lia].
             exfalso. apply Hn. left. rewrite (pos_at x Gx Px (proj1 Dx eq_refl)) in Hy. injection Hy as ->. reflexivity.
          -- subst y. right; left. destruct (isd x) eqn:Ed; [exfalso; exact (Hn (proj1 Dx eq_refl)) |]. left; reflexivity.
          -- right; right; right. split; [exact Hz | exact Hn].
  Qed.
End Segs.

(** The scan's rows: the window of the table the overlays stand for. *)
Lemma segs_window : forall B P M bl bh lB hB lP hP lM hM lF hF pos isd,
  oinv B P M ->
  (forall a b, good_row a -> good_row b -> nlt a b -> bl b = true -> bl a = true) ->
  (forall a b, good_row a -> good_row b -> nlt a b -> bh b = true -> bh a = true) ->
  lB <= length B -> hB <= length B ->
  win B bl bh lB hB -> win P bl bh lP hP -> win M bl bh lM hM -> win (oview B P M) bl bh lF hF ->
  (forall x, In x P \/ In x M -> pos_ok B pos x /\ (isd x = true <-> In x B)) ->
  segs B pos isd lB hB (gmerge row_cmp (slc P lP hP) (slc M lM hM)) = slc (oview B P M) lF hF.
Proof.
  intros B P M bl bh lB hB lP hP lM hM lF hF pos isd H Ml Mh LlB LhB WB WP WM WF Hev.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB _]]]]]]]].
  rewrite (slc_filter P bl bh lP hP WP), (slc_filter M bl bh lM hM WM), (slc_filter (oview B P M) bl bh lF hF WF).
  set (q := inw bl bh) in *.
  assert (GPq : Forall good_row (filter q P)) by (apply Forall_forall; intros z Hz; apply filter_In in Hz as [Hz _]; exact (forall_in _ _ _ GP Hz)).
  assert (GMq : Forall good_row (filter q M)) by (apply Forall_forall; intros z Hz; apply filter_In in Hz as [Hz _]; exact (forall_in _ _ _ GM Hz)).
  set (E := gmerge row_cmp (filter q P) (filter q M)).
  assert (IE : forall z, In z E <-> (In z P \/ In z M) /\ q z = true).
  { intros z. unfold E. rewrite (gmerge_in row_cmp good_row row_cmp_heq _ _ GPq GMq z), !filter_In. tauto. }
  assert (GE : Forall good_row E).
  { apply Forall_forall. intros z Hz. apply IE in Hz as [[Hz | Hz] _]; [exact (forall_in _ _ _ GP Hz) | exact (forall_in _ _ _ GM Hz)]. }
  assert (SE : StronglySorted nlt E).
  { unfold E. apply (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans); auto; apply ss_filter; assumption. }
  assert (FE : Forall (ev_ok B pos isd) E).
  { apply Forall_forall. intros z Hz. split; [exact (forall_in _ _ _ GE Hz) |]. apply Hev. apply IE in Hz. tauto. }
  (* the events' places lie in the window *)
  assert (Hb : forall x, In x E -> lB <= pos x <= hB).
  { intros x Hx. pose proof (forall_in _ _ _ GE Hx) as Gx. pose proof (forall_in _ _ _ FE Hx) as [_ [[Lp Hp] _]].
    apply IE in Hx as [_ Qx]. unfold q, inw in Qx. apply andb_true_iff in Qx as [Qx1 Qx2]. apply negb_true_iff in Qx1.
    split.
    - destruct lB as [|l]; [lia |].
      destruct (nth_error B l) as [y|] eqn:Ey; [| apply nth_error_None in Ey; lia].
      assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Ey)).
      assert (By : bl y = true) by (apply (proj1 (WB l y Ey)); lia).
      assert (Lyx : nlt y x).
      { destruct (good_cmp_cases y x Gy Gx) as [L | [<- | L]]; [exact L | congruence |].
        rewrite (Ml x y Gx Gy L By) in Qx1. discriminate. }
      apply (proj2 (Hp l y Ey)) in Lyx. lia.
    - destruct (Compare_dec.le_lt_dec (pos x) hB) as [L | L]; [exact L | exfalso].
      destruct (nth_error B hB) as [y|] eqn:Ey; [| apply nth_error_None in Ey; lia].
      assert (Gy : good_row y) by exact (forall_in _ _ _ GB (nth_error_In _ _ Ey)).
      assert (Lyx : nlt y x) by exact (proj1 (Hp hB y Ey) L).
      pose proof (Mh y x Gy Gx Lyx Qx2) as Hy. apply (proj2 (WB hB y Ey)) in Hy. lia. }
  destruct (segs_facts B pos isd GB SB E lB hB FE SE Hb) as [SS IS].
  destruct (oview_good B P M H) as [GF SF].
  apply nlt_unique.
  - apply Forall_forall. intros y Hy. apply IS in Hy as [[[i [_ Hy]] _] | [Hy _]];
      [exact (forall_in _ _ _ GB (nth_error_In _ _ Hy)) | exact (forall_in _ _ _ GE Hy)].
  - apply Forall_forall. intros y Hy. apply filter_In in Hy as [Hy _]. exact (forall_in _ _ _ GF Hy).
  - exact SS.
  - apply ss_filter, SF.
  - intros y.
    assert (WBi : (exists i, lB <= i < hB /\ nth_error B i = Some y) <-> In y B /\ q y = true).
    { split.
      - intros [i [Hi Hy]]. split; [exact (nth_error_In _ _ Hy) |]. unfold q, inw.
        destruct (WB i y Hy) as [W1 W2]. assert (E1 : bl y = false) by (apply not_true_iff_false; intros Ebl; apply W1 in Ebl; lia). rewrite E1.
        assert (Hh : bh y = true) by (apply W2; lia). rewrite Hh. reflexivity.
      - intros [Hy Qy]. destruct (In_nth_error _ _ Hy) as [i Hi]. exists i. split; [| exact Hi].
        unfold q, inw in Qy. apply andb_true_iff in Qy as [Q1 Q2]. apply negb_true_iff in Q1.
        destruct (WB i y Hi) as [W1 W2]. split.
        + destruct (Compare_dec.le_lt_dec lB i) as [L | L]; [exact L |]. apply W1 in L. congruence.
        + apply W2. exact Q2. }
    rewrite IS, filter_In, (oview_in B P M H), IE, WBi.
    split.
    + intros [[[HyB Qy] Hn] | [[HPM Qy] HnB]].
      * split; [| exact Qy]. left. split; [exact HyB |]. intros HyM. apply Hn. split; [right; exact HyM | exact Qy].
      * split; [| exact Qy]. destruct HPM as [HP | HM]; [right; exact HP | exfalso; exact (HnB (MB y HM))].
    + intros [[[HyB HnM] | HP] Qy].
      * left. split; [split; assumption |]. intros [[HP | HM] _]; [exact (PB y HP HyB) | exact (HnM HM)].
      * right. split; [split; [left; exact HP | exact Qy] |]. exact (PB y HP).
Qed.

(** ** Folds over rows *)

Fixpoint foldo (f : gv -> gv -> option gv) (a : gv) (l : list gv) : option gv :=
  match l with [] => Some a | x :: r => match foldo f a r with Some a' => f x a' | None => None end end.

Lemma foldo_app : forall f a l1 l2,
  foldo f a (l1 ++ l2) = match foldo f a l2 with Some a' => foldo f a' l1 | None => None end.
Proof.
  intros f a l1 l2. induction l1 as [|x l1 IH]; cbn [app foldo]; [destruct (foldo f a l2); reflexivity |].
  rewrite IH. destruct (foldo f a l2); reflexivity.
Qed.

Lemma foldo_mono : forall (f g : gv -> gv -> option gv) a l v, (forall x acc w, f x acc = Some w -> g x acc = Some w) ->
  foldo f a l = Some v -> foldo g a l = Some v.
Proof.
  intros f g a l. induction l as [|x l IH]; intros v Hfg H; cbn in *; [exact H |].
  destruct (foldo f a l) as [a'|] eqn:E; [| discriminate]. rewrite (IH a' Hfg eq_refl). apply Hfg, H.
Qed.

Lemma foldo_ext : forall (f g : gv -> gv -> option gv) a l, (forall x acc, f x acc = g x acc) -> foldo f a l = foldo g a l.
Proof. intros f g a l H. induction l as [|x l IH]; cbn; [reflexivity |]. rewrite IH. destruct (foldo g a l); [apply H | reflexivity]. Qed.

(** A loop body over a row and the accumulator ([GirGen.cg_plan]'s scan
    bodies: row local 0, its index local 1 (not read), accumulator local 2). *)
Definition bfun (G rho : list gv) (bd : ge) (row acc : gv) : option gv := geval G (row :: GI 0 :: acc :: rho) bd.

Lemma pget_ok : forall G T L i acc rest, nth_error G T = Some (GA L) ->
  geval G (GI i :: acc :: rest) (XPrim PGet [XGlob T; XVar 0]) = if Z.leb 0 i then nth_error L (Z.to_nat i) else None.
Proof. intros G T L i acc rest HT. rewrite geval_prim. cbn [gevals geval nth_error]. rewrite HT. reflexivity. Qed.

Lemma skipn_nth_cons : forall (L : list gv) n x, nth_error L n = Some x -> skipn n L = x :: skipn (S n) L.
Proof.
  intros L n. revert L. induction n as [|n IHn]; intros [|y L] x E; cbn in *; try discriminate.
  - injection E as ->. reflexivity.
  - apply IHn, E.
Qed.

Lemma seg_go : forall G rho T L bd a l k,
  nth_error G T = Some (GA L) -> GirFuse.uses 1 bd = false -> (0 <= l)%Z -> Z.to_nat l + k <= length L ->
  range_go G rho (XLet (XPrim PGet [XGlob T; XVar 0]) bd) (l + Z.of_nat k) a k =
  foldo (bfun G rho bd) a (firstn k (skipn (Z.to_nat l) L)).
Proof.
  intros G rho T L bd a l k HT Hu. revert l. induction k as [|k IH]; intros l Hl Hk; [reflexivity |].
  cbn [range_go]. replace (l + Z.of_nat (S k))%Z with ((l + 1) + Z.of_nat k)%Z by lia.
  rewrite (IH (l + 1)%Z ltac:(lia) ltac:(lia)).
  replace (l + 1 + Z.of_nat k - Z.of_nat (S k))%Z with l by lia.
  destruct (nth_error L (Z.to_nat l)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
  rewrite (skipn_nth_cons L _ x Ex). replace (S (Z.to_nat l)) with (Z.to_nat (l + 1)) by lia. cbn [firstn foldo].
  destruct (foldo (bfun G rho bd) a (firstn k (skipn (Z.to_nat (l + 1)) L))) as [acc|]; [| reflexivity].
  rewrite geval_let, (pget_ok G T L l acc rho HT), (proj2 (Z.leb_le 0 l) Hl), Ex. unfold bfun.
  apply GirFuse.uses_any, Hu.
Qed.

Definition slcz (L : list gv) (l h : Z) : list gv := slc L (Z.to_nat l) (Z.to_nat h).

Lemma seg_eq : forall G rho T L lo hi acc bd l h a,
  nth_error G T = Some (GA L) -> GirFuse.uses 1 bd = false ->
  geval G rho lo = Some (GI l) -> geval G rho hi = Some (GI h) -> geval G rho acc = Some a ->
  (0 <= l)%Z -> (h <= Z.of_nat (length L))%Z ->
  geval G rho (seg T lo hi acc bd) = foldo (bfun G rho bd) a (slcz L l h).
Proof.
  intros G rho T L lo hi acc bd l h a HT Hu Hlo Hhi Hacc Hl Hh. unfold seg, slcz, slc. rewrite geval_range, Hlo, Hhi, Hacc.
  destruct (Z_lt_le_dec h l) as [Hlt | Hle].
  - replace (Z.to_nat (h - l)) with 0 by lia. replace (Z.to_nat h - Z.to_nat l) with 0 by lia. reflexivity.
  - set (k := Z.to_nat (h - l)). replace h with (l + Z.of_nat k)%Z at 1 by lia.
    rewrite (seg_go G rho T L bd a l k HT Hu Hl ltac:(lia)). f_equal. f_equal. lia.
Qed.

Lemma rlist_go : forall G rho T L l k, nth_error G T = Some (GA L) -> (0 <= l)%Z -> Z.to_nat l + k <= length L ->
  range_go G rho (XCons (XPrim PGet [XGlob T; XVar 0]) (XVar 1)) (l + Z.of_nat k) (GL []) k =
  Some (GL (firstn k (skipn (Z.to_nat l) L))).
Proof.
  intros G rho T L l k HT. revert l. induction k as [|k IH]; intros l Hl Hk; [reflexivity |].
  cbn [range_go]. replace (l + Z.of_nat (S k))%Z with ((l + 1) + Z.of_nat k)%Z by lia.
  rewrite (IH (l + 1)%Z ltac:(lia) ltac:(lia)).
  replace (l + 1 + Z.of_nat k - Z.of_nat (S k))%Z with l by lia.
  destruct (nth_error L (Z.to_nat l)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
  rewrite (skipn_nth_cons L _ x Ex). replace (S (Z.to_nat l)) with (Z.to_nat (l + 1)) by lia. cbn [firstn].
  rewrite geval_cons, (pget_ok G T L l (GL (firstn k (skipn (Z.to_nat (l + 1)) L))) rho HT).
  rewrite (proj2 (Z.leb_le 0 l) Hl), Ex. cbn [geval nth_error]. reflexivity.
Qed.

Lemma rlist_eq : forall G rho T L lo hi l h,
  nth_error G T = Some (GA L) -> geval G rho lo = Some (GI l) -> geval G rho hi = Some (GI h) ->
  (0 <= l)%Z -> (h <= Z.of_nat (length L))%Z ->
  geval G rho (rlist T lo hi) = Some (GL (slcz L l h)).
Proof.
  intros G rho T L lo hi l h HT Hlo Hhi Hl Hh. unfold rlist, slcz, slc. rewrite geval_range, Hlo, Hhi. cbn [geval].
  destruct (Z_lt_le_dec h l) as [Hlt | Hle].
  - replace (Z.to_nat (h - l)) with 0 by lia. replace (Z.to_nat h - Z.to_nat l) with 0 by lia. reflexivity.
  - set (k := Z.to_nat (h - l)). replace h with (l + Z.of_nat k)%Z at 1 by lia.
    rewrite (rlist_go G rho T L l k HT Hl ltac:(lia)). do 3 f_equal. lia.
Qed.

(** ** The globals of the two programs *)

Definition orel (D : list ovl) (Gd Gm : list gv) : Prop :=
  length Gd = length Gm /\
  (forall i, ovl_of D i = None -> nth_error Gd i = nth_error Gm i) /\
  (forall i o, ovl_of D i = Some o -> exists B P M, nth_error Gd i = Some (GA B) /\ nth_error Gd (ov_p o) = Some (GA P) /\
     nth_error Gd (ov_m o) = Some (GA M) /\ nth_error Gm i = Some (GA (oview B P M)) /\ oinv B P M).

Lemma ovl_of_b : forall D i o, ovl_of D i = Some o -> ov_b o = i.
Proof. intros D i o H. unfold ovl_of in H. apply find_some in H as [_ E]. apply PeanoNat.Nat.eqb_eq, E. Qed.

Lemma orel_app : forall D Gd Gm v, orel D Gd Gm -> orel D (Gd ++ [v]) (Gm ++ [v]).
Proof.
  intros D Gd Gm v [L [N S]]. split; [rewrite !length_app, L; reflexivity |]. split.
  - intros i Hi. destruct (Compare_dec.lt_dec i (length Gd)) as [Lt | Ge].
    + rewrite !nth_error_app1 by lia. apply N, Hi.
    + rewrite !nth_error_app2 by lia. rewrite L. reflexivity.
  - intros i o Hi. destruct (S i o Hi) as [B [P [M [H1 [H2 [H3 [H4 H5]]]]]]].
    exists B, P, M. exact (conj (nth_error_app_l _ _ _ _ H1) (conj (nth_error_app_l _ _ _ _ H2) (conj (nth_error_app_l _ _ _ _ H3) (conj (nth_error_app_l _ _ _ _ H4) H5)))).
Qed.

(** ** Searches *)

Lemma div2_bounds' : forall n, 2 * Nat.div2 n <= n <= 2 * Nat.div2 n + 1.
Proof. intros n. pose proof (Nat.div2_odd n) as E. destruct (Nat.odd n); cbn [Nat.b2n] in E; lia. Qed.

Lemma gbs_some' : forall below t f lo hi, lo <= hi <= length t -> (Z.of_nat (hi - lo) < 2 ^ Z.of_nat f)%Z ->
  exists r, gbs (S f) below t lo hi = Some r.
Proof.
  intros below t. induction f as [|f IH]; intros lo hi Hlh Hf.
  - cbn [Z.of_nat Z.pow] in Hf. change (2 ^ 0)%Z with 1%Z in Hf.
    cbn [gbs]. destruct (Nat.ltb_spec lo hi); [lia |]. exists lo. reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hf by lia.
    cbn [gbs]. fold (gbs (S f) below t).
    destruct (Nat.ltb_spec lo hi) as [L|L]; [| exists lo; reflexivity].
    pose proof (div2_bounds' (lo + hi)) as D.
    destruct (nth_error t (Nat.div2 (lo + hi))) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    destruct (below x); [apply IH; lia | apply IH; lia].
Qed.

Lemma gbs_fuel_ok : forall below t, in_range (Z.of_nat (length t)) = true -> exists r, gbs bs_fuel below t 0 (length t) = Some r.
Proof.
  intros below t H. unfold in_range, int_min, int_max in H. apply andb_true_iff in H as [_ H]. apply Z.leb_le in H.
  rewrite bs_fuel_eq. apply (gbs_some' below t 63 0 (length t)); [lia |].
  assert (P : (2 ^ 62 <= 2 ^ Z.of_nat 63)%Z) by (apply Z.pow_le_mono_r; lia). rewrite PeanoNat.Nat.sub_0_r. lia.
Qed.

Lemma first_below_mono : forall u k a b, good_row a -> good_row b -> nlt a b -> first_below u k b = true -> first_below u k a = true.
Proof.
  intros u k a b [la [va [-> Ha]]] [lb [vb [-> Hb]]] Hab Hfb.
  unfold nlt in Hab. rewrite (row_cmp_dec _ _ _ _ Ha Hb) in Hab.
  destruct la as [|a0 la]; [reflexivity |].
  destruct lb as [|b0 lb].
  - apply decs_nil in Hb. subst vb. apply decs_cons in Ha as [w [ws [-> _]]]. discriminate.
  - apply decs_cons in Ha as [w [ws [-> [Dw _]]]]. apply decs_cons in Hb as [y [ys [-> [Dy _]]]].
    cbn [first_below] in *. rewrite Dw. rewrite Dy in Hfb.
    destruct (dec k) as [kv|]; [| discriminate].
    cbn [vals_cmp] in Hab. assert (Le : value_cmp w y <> Gt) by (destruct (value_cmp w y); congruence).
    destruct (value_cmp y kv) eqn:Eyk.
    + apply value_cmp_eq in Eyk. subst kv. destruct (value_cmp w y) eqn:E; [exact Hfb | reflexivity | congruence].
    + rewrite (value_cmp_le_lt w y kv Le Eyk). reflexivity.
    + discriminate.
Qed.

Definition blk (kd : option nat) (vl : gv) : gv -> bool := match kd with Some _ => first_below false vl | None => fun _ => false end.
Definition bhk (kd : option nat) (vh : gv) : gv -> bool := match kd with Some _ => first_below true vh | None => fun _ => true end.

Lemma blk_mono : forall kd vl a b, good_row a -> good_row b -> nlt a b -> blk kd vl b = true -> blk kd vl a = true.
Proof. intros [n|] vl a b Ga Gb L H; cbn in *; [exact (first_below_mono false vl a b Ga Gb L H) | discriminate]. Qed.

Lemma bhk_mono : forall kd vh a b, good_row a -> good_row b -> nlt a b -> bhk kd vh b = true -> bhk kd vh a = true.
Proof. intros [n|] vh a b Ga Gb L H; cbn in *; [exact (first_below_mono true vh a b Ga Gb L H) | reflexivity]. Qed.

Lemma snth' : forall l, StronglySorted nlt l -> forall i j a b, i < j -> nth_error l i = Some a -> nth_error l j = Some b -> nlt a b.
Proof.
  intros l S. induction S as [| x l S IH F]; intros i j a b Hij Hi Hj; [destruct i; discriminate |].
  destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
  - injection Hi as <-. exact (forall_in _ _ _ F (nth_error_In _ _ Hj)).
  - apply (IH i j); auto; lia.
Qed.

(** A bound of a window, evaluated: its index, and which rows lie below it. *)
Lemma obnd_ok : forall G env kd T upper sh X z vh vl,
  nth_error G T = Some (GA X) -> Forall good_row X -> StronglySorted nlt X ->
  nth_error env (S sh) = Some vh -> nth_error env (S (S sh)) = Some vl ->
  geval G env (obnd kd T upper sh) = Some (GI z) ->
  (0 <= z)%Z /\ Z.to_nat z <= length X /\
  forall i x, nth_error X i = Some x -> (i < Z.to_nat z <-> (if upper then bhk kd vh else blk kd vl) x = true).
Proof.
  intros G env kd T upper sh X z vh vl HT GX SX Eh El Hg. destruct kd as [n|].
  - cbn [obnd] in Hg. rewrite geval_prim in Hg. cbn [gevals geval] in Hg. rewrite HT in Hg.
    set (key := if upper then vh else vl).
    assert (Ek : nth_error env (if upper then S sh else S (S sh)) = Some key) by (unfold key; destruct upper; assumption).
    rewrite Ek, prim_bsearch_GA in Hg. destruct (bs_prim _ _ Hg) as [r [Gr ->]].
    destruct (gbs_spec bs_fuel (first_below upper key) X 0 (length X) r) as [Lr Hr]; try lia; auto.
    + intros i j xi xj Hij Hi Hj B. exact (first_below_mono upper key xi xj (forall_in _ _ _ GX (nth_error_In _ _ Hi))
                                             (forall_in _ _ _ GX (nth_error_In _ _ Hj)) (snth' X SX i j xi xj Hij Hi Hj) B).
    + intros i x Hi Hge. apply nth_error_Some_length' in Hi. lia.
    + split; [lia |]. split; [lia |]. intros i x Hi. rewrite Nat2Z.id, (Hr i x Hi). unfold key. destruct upper; reflexivity.
  - destruct upper; cbn [obnd] in Hg.
    + rewrite geval_prim in Hg. cbn [gevals geval] in Hg. rewrite HT in Hg. cbn [prim_sem] in Hg.
      destruct (in_range (Z.of_nat (length X))); [| discriminate]. injection Hg as <-.
      split; [lia |]. split; [lia |]. intros i x Hi. cbn. apply nth_error_Some_length' in Hi. split; [reflexivity | lia].
    + cbn in Hg. injection Hg as <-. split; [lia |]. split; [lia |]. intros i x Hi. cbn. split; [lia | discriminate].
Qed.

(** ** An event's place in the base *)

Definition posf (B : list gv) (x : gv) : nat := match gbs bs_fuel (row_below x) B 0 (length B) with Some n => n | None => 0 end.

Definition isdf (B : list gv) (x : gv) : bool :=
  match nth_error B (posf B x) with Some y => match row_cmp y x with Eq => true | _ => false end | None => false end.

Lemma posf_ok : forall B x r, Forall good_row B -> StronglySorted nlt B -> good_row x ->
  gbs bs_fuel (row_below x) B 0 (length B) = Some r -> posf B x = r /\ pos_ok B (posf B) x.
Proof.
  intros B x r GB SB Gx Hr. unfold pos_ok. unfold posf at 1 2 3. rewrite Hr. split; [reflexivity |].
  destruct (gbs_spec bs_fuel (row_below x) B 0 (length B) r) as [Lr Hi]; try lia; auto.
  - intros i j xi xj Hij Ei Ej Bj. unfold row_below in *. destruct (row_cmp xj x) eqn:E; try discriminate.
    rewrite (row_cmp_htrans xi xj x (forall_in _ _ _ GB (nth_error_In _ _ Ei)) (forall_in _ _ _ GB (nth_error_In _ _ Ej)) Gx
               (snth' B SB i j xi xj Hij Ei Ej) E). reflexivity.
  - intros i y Hi Hge. apply nth_error_Some_length' in Hi. lia.
  - split; [exact Lr |]. intros i y Hy. rewrite (Hi i y Hy). unfold row_below, nlt. destruct (row_cmp y x); split; congruence.
Qed.

Lemma in_range_le : forall n m, in_range (Z.of_nat n) = true -> m <= n -> in_range (Z.of_nat m) = true.
Proof.
  intros n m H L. unfold in_range, int_min, int_max in *. apply andb_true_iff in H as [_ H]. apply Z.leb_le in H.
  apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma posf_all : forall B x, Forall good_row B -> StronglySorted nlt B -> in_range (Z.of_nat (length B)) = true -> good_row x ->
  pos_ok B (posf B) x.
Proof.
  intros B x GB SB R Gx. destruct (gbs_fuel_ok (row_below x) B R) as [r Hr]. exact (proj2 (posf_ok B x r GB SB Gx Hr)).
Qed.

Lemma isdf_in : forall B x, Forall good_row B -> StronglySorted nlt B -> good_row x -> pos_ok B (posf B) x ->
  (isdf B x = true <-> In x B).
Proof.
  intros B x GB SB Gx Hp. unfold isdf. split.
  - destruct (nth_error B (posf B x)) as [y|] eqn:Ey; [| discriminate].
    destruct (row_cmp y x) eqn:E; try discriminate. intros _.
    rewrite <- (row_cmp_heq y x (forall_in _ _ _ GB (nth_error_In _ _ Ey)) Gx E). exact (nth_error_In _ _ Ey).
  - intros Hx. rewrite (pos_at B (posf B) SB x Gx Hp Hx). rewrite row_cmp_hrefl by exact Gx. reflexivity.
Qed.

Lemma at_b_ok : forall G rest b ts B x n w, nth_error G b = Some (GA B) -> good_row x -> Forall good_row B ->
  geval G (GI (Z.of_nat n) :: x :: rest) (at_b b ts) = Some w ->
  w = GB (match nth_error B n with Some y => match row_cmp y x with Eq => true | _ => false end | None => false end).
Proof.
  intros G rest b ts B x n w HB [lx [vx [-> Hx]]] GB Hg. unfold at_b in Hg. rewrite geval_if in Hg.
  cbn [geval nth_error] in Hg. rewrite HB in Hg. cbn [prim_sem] in Hg.
  destruct (in_range (Z.of_nat (length B))); [| discriminate]. cbn in Hg.
  destruct (Z.ltb (Z.of_nat n) (Z.of_nat (length B))) eqn:Llt; cbn in Hg.
  - apply Z.ltb_lt in Llt. rewrite (proj2 (Z.leb_le 0 (Z.of_nat n))) in Hg by lia. rewrite Nat2Z.id in Hg.
    destruct (nth_error B n) as [y|] eqn:Ey; [| discriminate].
    destruct (forall_in _ _ _ GB (nth_error_In _ _ Ey)) as [ly [vy [-> Hy]]].
    cbn in Hg. rewrite Hy, Hx in Hg. cbn in Hg.
    rewrite (row_cmp_dec _ _ _ _ Hy Hx). destruct (vals_cmp vy vx); cbn in Hg; injection Hg as <-; reflexivity.
  - injection Hg as <-. apply Z.ltb_ge in Llt. replace (nth_error B n) with (@None gv) by (symmetry; apply nth_error_None; lia).
    reflexivity.
Qed.

Lemma slcz_nat : forall L a b, slcz L (Z.of_nat a) (Z.of_nat b) = slc L a b.
Proof. intros L a b. unfold slcz. rewrite !Nat2Z.id. reflexivity. Qed.

Lemma slc_nil : forall L n, slc L n n = [].
Proof. intros L n. unfold slc. rewrite PeanoNat.Nat.sub_diag. reflexivity. Qed.

Definition hdpos (pos : gv -> nat) (hi : nat) (E : list gv) : nat := match E with [] => hi | x :: _ => pos x end.

Lemma segs_shift : forall B pos isd lo hi E,
  segs B pos isd lo hi E = slc B lo (hdpos pos hi E) ++ segs B pos isd (hdpos pos hi E) hi E.
Proof.
  intros B pos isd lo hi [|x E]; cbn [segs hdpos]; rewrite slc_nil; [rewrite app_nil_r; reflexivity | reflexivity].
Qed.

Lemma range_inv : forall G rho lo hi i b w, geval G rho (XRange lo hi i b) = Some w ->
  exists l h vi, geval G rho lo = Some (GI l) /\ geval G rho hi = Some (GI h) /\ geval G rho i = Some vi.
Proof.
  intros G rho lo hi i b w H. rewrite geval_range in H.
  destruct (geval G rho lo) as [[| | l | | | | | | | |]|]; try discriminate.
  destruct (geval G rho hi) as [[| | h | | | | | | | |]|]; try discriminate.
  destruct (geval G rho i) as [vi|]; [| discriminate]. exists l, h, vi. auto.
Qed.

(** The body renamed into a segment's environment computes what it computes over the row. *)
Lemma bfun_seg : forall G rho body s extra, length extra = s ->
  forall row acc, bfun G (extra ++ rho) (GirFuse.ren (shf 3 s) body) row acc = bfun G rho body row acc.
Proof.
  intros G rho body s extra Ls row acc. unfold bfun. apply GirFuse.geval_ren. intros i _. unfold shf.
  destruct (Nat.ltb_spec i 3) as [L | L].
  - destruct i as [|[|[|i]]]; [reflexivity | reflexivity | reflexivity | lia].
  - destruct i as [|[|[|i]]]; try lia. replace (S (S (S i)) + s) with (S (S (S (s + i)))) by lia.
    cbn [nth_error]. rewrite nth_error_app2 by lia. f_equal. lia.
Qed.

Lemma uses_shf : forall body s, GirFuse.uses 1 body = false -> GirFuse.uses 1 (GirFuse.ren (shf 3 s) body) = false.
Proof.
  intros body s Hu. apply GirFuseResp.ren_uses. intros j Hj. unfold shf in Hj.
  destruct (Nat.ltb_spec j 3); [subst j; exact Hu | lia].
Qed.

Lemma oev_fold : forall Gd rho o body B vi vh vl hB E st,
  nth_error Gd (ov_b o) = Some (GA B) -> Forall good_row B -> StronglySorted nlt B ->
  GirFuse.uses 1 body = false -> hB <= length B -> Forall good_row E ->
  foldr_go Gd (vi :: vh :: vl :: rho) (oev o body) (GT [vi; GI (Z.of_nat hB)]) E = Some st ->
  exists a p, st = GT [a; GI (Z.of_nat p)] /\ p <= length B /\ p = hdpos (posf B) hB E /\
    foldo (bfun Gd rho body) vi (segs B (posf B) (isdf B) p hB E) = Some a.
Proof.
  intros Gd rho o body B vi vh vl hB E st HB GB SB Hu LhB GE. revert st.
  induction E as [|x E IH]; intros st Hf; cbn [foldr_go] in Hf.
  - injection Hf as <-. exists vi, hB. split; [reflexivity |]. split; [exact LhB |]. split; [reflexivity |].
    cbn [segs]. rewrite slc_nil. reflexivity.
  - inversion GE as [| ? ? Gx GE']; subst.
    destruct (foldr_go Gd (vi :: vh :: vl :: rho) (oev o body) (GT [vi; GI (Z.of_nat hB)]) E) as [acc|] eqn:Ea; [| discriminate].
    destruct (IH GE' acc eq_refl) as [a' [p' [-> [Lp' [Ep' Fa']]]]].
    unfold oev in Hf. rewrite geval_let in Hf.
    match type of Hf with context [geval Gd ?env (XPrim (PRBsearch ?ts) [XGlob (ov_b o); XVar 0])] =>
      replace (geval Gd env (XPrim (PRBsearch ts) [XGlob (ov_b o); XVar 0])) with (bs_result (gbs bs_fuel (row_below x) B 0 (length B))) in Hf
        by (rewrite geval_prim; cbn [gevals geval nth_error]; rewrite HB; reflexivity) end.
    destruct (gbs bs_fuel (row_below x) B 0 (length B)) as [r|] eqn:Gr; [| discriminate].
    unfold bs_result in Hf. destruct (in_range (Z.of_nat r)); [| discriminate].
    destruct (posf_ok B x r GB SB Gx Gr) as [Epos Hpos].
    assert (Lr : r <= length B) by (rewrite <- Epos; exact (proj1 Hpos)).
    set (accst := GT [a'; GI (Z.of_nat p')]) in *.
    set (ex := [GI (Z.of_nat r); x; accst; vi; vh; vl]).
    set (env2 := ex ++ rho).
    change (GI (Z.of_nat r) :: x :: accst :: vi :: vh :: vl :: rho) with env2 in Hf.
    rewrite geval_if in Hf.
    destruct (geval Gd env2 (at_b (ov_b o) (ov_ts o))) as [w|] eqn:Hw; [| discriminate].
    rewrite (at_b_ok Gd (accst :: vi :: vh :: vl :: rho) (ov_b o) (ov_ts o) B x r w HB Gx GB Hw) in Hf.
    assert (Eisd : (match nth_error B r with Some y => match row_cmp y x with Eq => true | _ => false end | None => false end) = isdf B x)
      by (unfold isdf; rewrite Epos; reflexivity).
    rewrite Eisd in Hf.
    assert (Ehi : geval Gd env2 (XProj 2 1 (XVar 2)) = Some (GI (Z.of_nat p'))) by reflexivity.
    assert (Eacc : geval Gd env2 (XProj 2 0 (XVar 2)) = Some a') by reflexivity.
    assert (Hsegs : forall lo, segs B (posf B) (isdf B) lo hB E = slc B lo p' ++ segs B (posf B) (isdf B) p' hB E).
    { intros lo. rewrite (segs_shift B (posf B) (isdf B) lo hB E). rewrite <- Ep'. reflexivity. }
    assert (Bseg : forall row acc0, bfun Gd env2 (GirFuse.ren (shf 3 6) body) row acc0 = bfun Gd rho body row acc0)
      by (apply bfun_seg; reflexivity).
    assert (Hu6 : GirFuse.uses 1 (GirFuse.ren (shf 3 6) body) = false) by exact (uses_shf body 6 Hu).
    exists (match st with GT (a :: _) => a | _ => GU end), r.
    destruct (isdf B x) eqn:Ed.
    + set (sg := seg (ov_b o) (XPrim (PBin OAdd) [XVar 0; XConst (GI 1)]) (XProj 2 1 (XVar 2)) (XProj 2 0 (XVar 2))
                     (GirFuse.ren (shf 3 6) body)) in Hf.
      rewrite geval_tup in Hf. cbn [gevals] in Hf.
      destruct (geval Gd env2 sg) as [a|] eqn:Hs; [| discriminate].
      cbn [geval nth_error] in Hf. injection Hf as <-.
      destruct (range_inv _ _ _ _ _ _ _ Hs) as [l0 [h0 [vi0 [Hl0 [Hh0 Hv0]]]]].
      rewrite Ehi in Hh0. injection Hh0 as <-. rewrite Eacc in Hv0. injection Hv0 as <-.
      assert (El0 : l0 = (Z.of_nat r + 1)%Z).
      { rewrite geval_prim in Hl0. cbn in Hl0. match type of Hl0 with context [if ?c then _ else _] => destruct c end; try discriminate.
        injection Hl0 as E0. lia. }
      subst l0.
      unfold sg in Hs. rewrite (seg_eq Gd env2 (ov_b o) B _ _ _ _ (Z.of_nat r + 1) (Z.of_nat p') a' HB Hu6 Hl0 Ehi Eacc) in Hs by lia.
      rewrite (foldo_ext _ _ a' _ Bseg) in Hs.
      split; [reflexivity |]. split; [exact Lr |]. split; [cbn [hdpos]; symmetry; exact Epos |].
      cbn [segs]. rewrite Epos, Ed, slc_nil, Hsegs. cbn [app]. rewrite foldo_app, Fa'.
      unfold slcz in Hs. replace (Z.to_nat (Z.of_nat r + 1)) with (S r) in Hs by lia. rewrite Nat2Z.id in Hs. exact Hs.
    + set (sg := seg (ov_b o) (XVar 0) (XProj 2 1 (XVar 2)) (XProj 2 0 (XVar 2)) (GirFuse.ren (shf 3 6) body)) in Hf.
      set (fX := fun i => match i with 0 => 2 | 1 => 1 | 2 => 0 | S (S (S j)) => j + 7 end) in Hf.
      rewrite geval_tup in Hf. cbn [gevals] in Hf. rewrite geval_let in Hf.
      destruct (geval Gd env2 sg) as [a1|] eqn:Hs; [| discriminate].
      destruct (geval Gd (a1 :: env2) (GirFuse.ren fX body)) as [a|] eqn:Hx; [| discriminate].
      cbn [geval nth_error] in Hf. injection Hf as <-.
      unfold sg in Hs. rewrite (seg_eq Gd env2 (ov_b o) B _ _ _ _ (Z.of_nat r) (Z.of_nat p') a' HB Hu6) in Hs
        by first [reflexivity | lia].
      rewrite (foldo_ext _ _ a' _ Bseg) in Hs. rewrite slcz_nat in Hs.
      assert (Hx' : bfun Gd rho body x a1 = Some a).
      { unfold bfun. rewrite <- Hx. symmetry. apply GirFuse.geval_ren. intros i Hi.
        destruct i as [|[|[|i]]]; [reflexivity | rewrite Hu in Hi; discriminate | reflexivity |].
        unfold fX. cbn [nth_error]. replace (i + 7) with (S (S (S (S (S (S (S i))))))) by lia. reflexivity. }
      split; [reflexivity |]. split; [exact Lr |]. split; [cbn [hdpos]; symmetry; exact Epos |].
      cbn [segs]. rewrite Epos, Ed, slc_nil, Hsegs. cbn [app foldo]. rewrite foldo_app, Fa', Hs. exact Hx'.
Qed.

Lemma obnd_gi : forall G env kd T upper sh X w, nth_error G T = Some (GA X) ->
  geval G env (obnd kd T upper sh) = Some w -> exists z, w = GI z.
Proof.
  intros G env kd T upper sh X w HT Hg. destruct kd as [n|]; [| destruct upper]; cbn [obnd] in Hg.
  - rewrite geval_prim in Hg. cbn [gevals geval] in Hg. rewrite HT in Hg.
    destruct (nth_error env _) as [k|]; [| discriminate]. rewrite prim_bsearch_GA in Hg. unfold bs_result in Hg.
    destruct (gbs _ _ _ _ _); [| discriminate]. destruct (in_range _); [| discriminate]. injection Hg as <-. eauto.
  - rewrite geval_prim in Hg. cbn [gevals geval] in Hg. rewrite HT in Hg. cbn [prim_sem] in Hg.
    destruct (in_range _); [| discriminate]. injection Hg as <-. eauto.
  - cbn in Hg. injection Hg as <-. eauto.
Qed.

Lemma slc_good : forall L a b, Forall good_row L -> Forall good_row (slc L a b).
Proof. intros L a b G. apply Forall_forall. intros x Hx. apply in_slc in Hx as [i [_ Hx]]. exact (forall_in _ _ _ G (nth_error_In _ _ Hx)). Qed.

Lemma len_gminus : forall cmp a b, length (gminus cmp a b) <= length a.
Proof.
  intros cmp a. induction a as [|x a IHa]; intros b; [cbn; lia |]. induction b as [|y b IHb]; [rewrite gminus_nil_r; lia |].
  rewrite gminus_cons_cons. destruct (cmp x y); cbn [length].
  - specialize (IHa b). lia.
  - specialize (IHa (y :: b)). lia.
  - exact IHb.
Qed.

Lemma len_gmerge : forall cmp a b, length (gmerge cmp a b) <= length a + length b.
Proof.
  intros cmp a. induction a as [|x a IHa]; intros b; [cbn; lia |]. induction b as [|y b IHb]; [rewrite gmerge_nil_r; cbn; lia |].
  rewrite gmerge_cons_cons. destruct (cmp x y); cbn [length].
  - specialize (IHa b). lia.
  - specialize (IHa (y :: b)). cbn [length] in IHa. lia.
  - cbn [length] in IHb. lia.
Qed.

Lemma oview_range : forall B P M, oinv B P M -> in_range (Z.of_nat (length (oview B P M))) = true /\ in_range (Z.of_nat (length B)) = true.
Proof.
  intros B P M H. pose proof H as [_ [_ [_ [_ [_ [_ [_ [_ R]]]]]]]]. split.
  - apply (in_range_le _ _ R). unfold oview. pose proof (len_gmerge row_cmp (gminus row_cmp B M) P).
    pose proof (len_gminus row_cmp B M). lia.
  - apply (in_range_le _ _ R). lia.
Qed.

(** The scan between the events computes the body over the window's rows of the table. *)
Lemma ocore_ev_ok : forall Gd rho o kd body vi vh vl v B P M,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  oinv B P M -> GirFuse.uses 1 body = false ->
  geval Gd (vi :: vh :: vl :: rho) (ocore_ev o kd body) = Some v ->
  exists lB hB lP hP lM hM,
    lB <= length B /\ hB <= length B /\
    win B (blk kd vl) (bhk kd vh) lB hB /\ win P (blk kd vl) (bhk kd vh) lP hP /\ win M (blk kd vl) (bhk kd vh) lM hM /\
    foldo (bfun Gd rho body) vi (segs B (posf B) (isdf B) lB hB (gmerge row_cmp (slc P lP hP) (slc M lM hM))) = Some v.
Proof.
  intros Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB R]]]]]]]].
  set (E0 := vi :: vh :: vl :: rho) in *.
  assert (E1 : nth_error E0 1 = Some vh) by reflexivity. assert (E2 : nth_error E0 2 = Some vl) by reflexivity.
  (* each table's window, from its two bounds *)
  assert (Win : forall T X lo hi l h, nth_error Gd T = Some (GA X) -> Forall good_row X -> StronglySorted nlt X ->
             forall env sh sh', nth_error env (S sh) = Some vh -> nth_error env (S (S sh)) = Some vl ->
             nth_error env (S sh') = Some vh -> nth_error env (S (S sh')) = Some vl ->
             lo = obnd kd T false sh -> hi = obnd kd T true sh' ->
             geval Gd env lo = Some (GI l) -> geval Gd env hi = Some (GI h) ->
             (0 <= l)%Z /\ Z.to_nat l <= length X /\ (0 <= h)%Z /\ Z.to_nat h <= length X /\
             win X (blk kd vl) (bhk kd vh) (Z.to_nat l) (Z.to_nat h)).
  { intros T X lo hi l h HT GX SX env sh sh' A1 A2 A3 A4 -> -> Hl Hh.
    destruct (obnd_ok Gd env kd T false sh X l vh vl HT GX SX A1 A2 Hl) as [L1 [L2 L3]].
    destruct (obnd_ok Gd env kd T true sh' X h vh vl HT GX SX A3 A4 Hh) as [H1 [H2 H3]].
    split; [exact L1 |]. split; [exact L2 |]. split; [exact H1 |]. split; [exact H2 |].
    intros i x Hi. split; [exact (L3 i x Hi) | exact (H3 i x Hi)]. }
  unfold ocore_ev in Hg. rewrite geval_let in Hg.
  destruct (geval Gd E0 (XFoldR (oevents o kd) (XTup [XVar 0; obnd kd (ov_b o) true 0]) (oev o body))) as [st|] eqn:Hst;
    [| discriminate].
  rewrite geval_foldr in Hst.
  (* the events *)
  destruct (geval Gd E0 (oevents o kd)) as [[| | | | | | | ev | | |]|] eqn:Hev; try discriminate.
  unfold oevents in Hev. rewrite geval_prim in Hev. cbn [gevals] in Hev.
  destruct (geval Gd E0 (rlist (ov_p o) (obnd kd (ov_p o) false 0) (obnd kd (ov_p o) true 0))) as [wp|] eqn:Hwp; [| discriminate].
  destruct (geval Gd E0 (rlist (ov_m o) (obnd kd (ov_m o) false 0) (obnd kd (ov_m o) true 0))) as [wm|] eqn:Hwm; [| discriminate].
  destruct (range_inv _ _ _ _ _ _ _ Hwp) as [lp [hp [_ [Hlp [Hhp _]]]]].
  destruct (range_inv _ _ _ _ _ _ _ Hwm) as [lm [hm [_ [Hlm [Hhm _]]]]].
  destruct (Win _ P _ _ lp hp HP GP SP E0 0 0 E1 E2 E1 E2 eq_refl eq_refl Hlp Hhp) as [Pl0 [Pl1 [Ph0 [Ph1 WP]]]].
  destruct (Win _ M _ _ lm hm HM GM SM E0 0 0 E1 E2 E1 E2 eq_refl eq_refl Hlm Hhm) as [Ml0 [Ml1 [Mh0 [Mh1 WM]]]].
  rewrite (rlist_eq Gd E0 (ov_p o) P _ _ lp hp HP Hlp Hhp Pl0 ltac:(lia)) in Hwp. injection Hwp as <-.
  rewrite (rlist_eq Gd E0 (ov_m o) M _ _ lm hm HM Hlm Hhm Ml0 ltac:(lia)) in Hwm. injection Hwm as <-.
  cbn [prim_sem] in Hev. injection Hev as <-.
  (* the initial state *)
  destruct (geval Gd E0 (XTup [XVar 0; obnd kd (ov_b o) true 0])) as [init|] eqn:Hin; [| discriminate].
  rewrite geval_tup in Hin. cbn [gevals] in Hin.
  destruct (geval Gd E0 (obnd kd (ov_b o) true 0)) as [wh|] eqn:Hzh; [| cbn in Hin; discriminate].
  destruct (obnd_gi _ _ _ _ _ _ _ _ HB Hzh) as [zh ->].
  destruct (obnd_ok Gd E0 kd (ov_b o) true 0 B zh vh vl HB GB SB E1 E2 Hzh) as [Zh0 [Zh1 Zh2]].
  cbn [geval nth_error] in Hin. injection Hin as <-.
  replace zh with (Z.of_nat (Z.to_nat zh)) in Hst by lia.
  set (hB := Z.to_nat zh) in *.
  assert (GE : Forall good_row (gmerge row_cmp (slcz P lp hp) (slcz M lm hm))).
  { apply Forall_forall. intros z Hz.
    apply (gmerge_in row_cmp good_row row_cmp_heq _ _ (slc_good P _ _ GP) (slc_good M _ _ GM) z) in Hz as [Hz | Hz];
      [exact (forall_in _ _ _ (slc_good P _ _ GP) Hz) | exact (forall_in _ _ _ (slc_good M _ _ GM) Hz)]. }
  destruct (oev_fold Gd rho o body B vi vh vl hB _ st HB GB SB Hu Zh1 GE Hst) as [a [p [-> [Lp [Ep Fa]]]]].
  (* the last segment *)
  set (fin := seg (ov_b o) (obnd kd (ov_b o) false 1) (XProj 2 1 (XVar 0)) (XProj 2 0 (XVar 0)) (GirFuse.ren (shf 3 4) body)) in Hg.
  destruct (range_inv _ _ _ _ _ _ _ Hg) as [zl [h0 [a0 [Hzl [Hh0 Ha0]]]]].
  cbn [geval nth_error] in Hh0, Ha0. injection Hh0 as <-. injection Ha0 as <-.
  set (env3 := GT [a; GI (Z.of_nat p)] :: E0) in *.
  destruct (obnd_ok Gd env3 kd (ov_b o) false 1 B zl vh vl HB GB SB eq_refl eq_refl Hzl) as [Zl0 [Zl1 Zl2]].
  unfold fin in Hg. rewrite (seg_eq Gd env3 (ov_b o) B (obnd kd (ov_b o) false 1) (XProj 2 1 (XVar 0)) (XProj 2 0 (XVar 0)) (GirFuse.ren (shf 3 4) body) zl (Z.of_nat p) a HB (uses_shf body 4 Hu) Hzl
                               eq_refl eq_refl Zl0 ltac:(lia)) in Hg.
  change env3 with ([GT [a; GI (Z.of_nat p)]; vi; vh; vl] ++ rho) in Hg.
  rewrite (foldo_ext _ _ a _ (bfun_seg Gd rho body 4 [GT [a; GI (Z.of_nat p)]; vi; vh; vl] eq_refl)) in Hg.
  exists (Z.to_nat zl), hB, (Z.to_nat lp), (Z.to_nat hp), (Z.to_nat lm), (Z.to_nat hm).
  split; [exact Zl1 |]. split; [exact Zh1 |].
  split; [intros i x Hi; split; [exact (Zl2 i x Hi) | exact (Zh2 i x Hi)] |].
  split; [exact WP |]. split; [exact WM |].
  change (gmerge row_cmp (slc P (Z.to_nat lp) (Z.to_nat hp)) (slc M (Z.to_nat lm) (Z.to_nat hm))) with (gmerge row_cmp (slcz P lp hp) (slcz M lm hm)).
  rewrite segs_shift, <- Ep, foldo_app, Fa. unfold slcz in Hg. rewrite Nat2Z.id in Hg. exact Hg.
Qed.

Lemma oeq_gi : forall G rho a b x y w, geval G rho a = Some (GI x) -> geval G rho b = Some (GI y) ->
  geval G rho (XPrim (PBin OEq) [a; b]) = Some w -> w = GB (Z.eqb x y).
Proof.
  intros G rho a b x y w Ha Hb H. rewrite (eq_test G rho a b (GI x) (GI y) (VInt x) (VInt y) Ha Hb eq_refl eq_refl) in H.
  injection H as <-. f_equal. unfold value_eqb. destruct (value_eq_dec (VInt x) (VInt y)) as [E | E].
  - injection E as ->. symmetry. apply Z.eqb_refl.
  - destruct (Z.eqb_spec x y) as [-> | _]; [contradiction | reflexivity].
Qed.

(** Both bounds of a window, evaluated. *)
Lemma obnd_pair : forall G env kd T X w,
  nth_error G T = Some (GA X) -> geval G env (XPrim (PBin OEq) [obnd kd T false 0; obnd kd T true 0]) = Some w ->
  exists l h, geval G env (obnd kd T false 0) = Some (GI l) /\ geval G env (obnd kd T true 0) = Some (GI h) /\ w = GB (Z.eqb l h).
Proof.
  intros G env kd T X w HT Hw. pose proof Hw as Hw'. rewrite geval_prim in Hw'. cbn [gevals] in Hw'.
  destruct (geval G env (obnd kd T false 0)) as [a|] eqn:Ha; [| discriminate].
  destruct (geval G env (obnd kd T true 0)) as [b|] eqn:Hb; [| discriminate].
  destruct (obnd_gi _ _ _ _ _ _ _ _ HT Ha) as [l ->]. destruct (obnd_gi _ _ _ _ _ _ _ _ HT Hb) as [h ->].
  exists l, h. split; [reflexivity |]. split; [reflexivity |]. exact (oeq_gi G env _ _ l h w Ha Hb Hw).
Qed.

(** The overlay scan computes the body over the window's rows of the table. *)
Lemma ocore_ok : forall Gd rho o kd body vi vh vl v B P M,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  oinv B P M -> GirFuse.uses 1 body = false ->
  geval Gd (vi :: vh :: vl :: rho) (ocore o kd body) = Some v ->
  exists lB hB lP hP lM hM,
    lB <= length B /\ hB <= length B /\
    win B (blk kd vl) (bhk kd vh) lB hB /\ win P (blk kd vl) (bhk kd vh) lP hP /\ win M (blk kd vl) (bhk kd vh) lM hM /\
    foldo (bfun Gd rho body) vi (segs B (posf B) (isdf B) lB hB (gmerge row_cmp (slc P lP hP) (slc M lM hM))) = Some v.
Proof.
  intros Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB R]]]]]]]].
  set (E0 := vi :: vh :: vl :: rho) in *.
  assert (E1 : nth_error E0 1 = Some vh) by reflexivity. assert (E2 : nth_error E0 2 = Some vl) by reflexivity.
  unfold ocore in Hg. rewrite geval_if in Hg.
  destruct (geval Gd E0 (owin_empty o kd)) as [w|] eqn:Hw; [| discriminate].
  destruct w as [| [|] | | | | | | | | |]; try discriminate;
    [| exact (ocore_ev_ok Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg)].
  (* no overlay row in the window: the base's window alone *)
  unfold owin_empty in Hw. rewrite geval_if in Hw.
  destruct (geval Gd E0 (XPrim (PBin OEq) [obnd kd (ov_p o) false 0; obnd kd (ov_p o) true 0])) as [wp|] eqn:Hwp; [| discriminate].
  destruct (obnd_pair Gd E0 kd (ov_p o) P wp HP Hwp) as [lp [hp [Hlp [Hhp ->]]]].
  destruct (Z.eqb lp hp) eqn:Elp; [| discriminate]. apply Z.eqb_eq in Elp. subst hp.
  destruct (obnd_pair Gd E0 kd (ov_m o) M _ HM Hw) as [lm [hm [Hlm [Hhm Em]]]].
  rewrite Em in Hw. destruct (Z.eqb lm hm) eqn:Elm; [| discriminate]. apply Z.eqb_eq in Elm. subst hm.
  destruct (obnd_ok Gd E0 kd (ov_p o) false 0 P lp vh vl HP GP SP E1 E2 Hlp) as [Pl0 [Pl1 Pl2]].
  destruct (obnd_ok Gd E0 kd (ov_p o) true 0 P lp vh vl HP GP SP E1 E2 Hhp) as [_ [_ Ph2]].
  destruct (obnd_ok Gd E0 kd (ov_m o) false 0 M lm vh vl HM GM SM E1 E2 Hlm) as [Ml0 [Ml1 Ml2]].
  destruct (obnd_ok Gd E0 kd (ov_m o) true 0 M lm vh vl HM GM SM E1 E2 Hhm) as [_ [_ Mh2]].
  destruct (range_inv _ _ _ _ _ _ _ Hg) as [zl [zh [a0 [Hzl [Hzh Ha0]]]]].
  cbn [geval nth_error] in Ha0. injection Ha0 as <-.
  destruct (obnd_ok Gd E0 kd (ov_b o) false 0 B zl vh vl HB GB SB E1 E2 Hzl) as [Zl0 [Zl1 Zl2]].
  destruct (obnd_ok Gd E0 kd (ov_b o) true 0 B zh vh vl HB GB SB E1 E2 Hzh) as [Zh0 [Zh1 Zh2]].
  rewrite (seg_eq Gd E0 (ov_b o) B (obnd kd (ov_b o) false 0) (obnd kd (ov_b o) true 0) (XVar 0) (GirFuse.ren (shf 3 3) body)
             zl zh vi HB (uses_shf body 3 Hu) Hzl Hzh eq_refl Zl0 ltac:(lia)) in Hg.
  change E0 with ([vi; vh; vl] ++ rho) in Hg.
  rewrite (foldo_ext _ _ vi _ (bfun_seg Gd rho body 3 [vi; vh; vl] eq_refl)) in Hg.
  exists (Z.to_nat zl), (Z.to_nat zh), (Z.to_nat lp), (Z.to_nat lp), (Z.to_nat lm), (Z.to_nat lm).
  split; [exact Zl1 |]. split; [exact Zh1 |].
  split; [intros i x Hi; split; [exact (Zl2 i x Hi) | exact (Zh2 i x Hi)] |].
  split; [intros i x Hi; split; [exact (Pl2 i x Hi) | exact (Ph2 i x Hi)] |].
  split; [intros i x Hi; split; [exact (Ml2 i x Hi) | exact (Mh2 i x Hi)] |].
  rewrite !slc_nil. cbn [gmerge segs]. unfold slcz in Hg. exact Hg.
Qed.

(** ** The scan with its body once computes the same *)

Lemma oeq_int : forall G rho a b x y, geval G rho a = Some (GI x) -> geval G rho b = Some (GI y) ->
  geval G rho (XPrim (PBin OEq) [a; b]) = Some (GB (Z.eqb x y)).
Proof.
  intros G rho a b x y Ha Hb. rewrite (eq_test G rho a b (GI x) (GI y) (VInt x) (VInt y) Ha Hb eq_refl eq_refl).
  f_equal. f_equal. unfold value_eqb. destruct (value_eq_dec (VInt x) (VInt y)) as [E | E].
  - injection E as ->. symmetry. apply Z.eqb_refl.
  - destruct (Z.eqb_spec x y) as [-> | _]; [contradiction | reflexivity].
Qed.

Lemma oadd_int : forall G rho a x k w, geval G rho a = Some (GI x) ->
  geval G rho (XPrim (PBin OAdd) [a; XConst (GI k)]) = Some w -> w = GI (x + k).
Proof.
  intros G rho a x k w Ha H. rewrite geval_prim in H. cbn [gevals] in H. rewrite Ha in H. cbn in H.
  match type of H with context [if ?c then _ else _] => destruct c end; [| discriminate]. injection H as <-. reflexivity.
Qed.

Lemma osub_int : forall G rho a x k w, geval G rho a = Some (GI x) ->
  geval G rho (XPrim (PBin OSub) [a; XConst (GI k)]) = Some w -> w = GI (x - k).
Proof.
  intros G rho a x k w Ha H. rewrite geval_prim in H. cbn [gevals] in H. rewrite Ha in H. cbn in H.
  match type of H with context [if ?c then _ else _] => destruct c end; [| discriminate]. injection H as <-. reflexivity.
Qed.

Lemma omax_int : forall G rho a b x y w, geval G rho a = Some (GI x) -> geval G rho b = Some (GI y) ->
  geval G rho (omax a b) = Some w -> w = GI (Z.max x y).
Proof.
  intros G rho a b x y w Ha Hb H. unfold omax in H. rewrite geval_if in H.
  replace (geval G rho (XPrim (PBin OLt) [a; b])) with (Some (GB (Z.ltb x y))) in H
    by (rewrite geval_prim; cbn [gevals]; rewrite Ha, Hb; reflexivity).
  destruct (Z.ltb_spec x y) as [L | L]; [rewrite Hb in H | rewrite Ha in H]; injection H as <-; f_equal; lia.
Qed.

Lemma hdpos_cons : forall pos hi x E, hdpos pos hi (x :: E) = pos x.
Proof. reflexivity. Qed.

Lemma segs_cons : forall B pos isd lo hi x E, segs B pos isd lo hi (x :: E) =
  slc B lo (pos x) ++ (if isd x then [] else [x]) ++ segs B pos isd (if isd x then S (pos x) else pos x) hi E.
Proof. reflexivity. Qed.

Lemma foldo_app_some : forall f a l1 l2 a', foldo f a l2 = Some a' -> foldo f a (l1 ++ l2) = foldo f a' l1.
Proof. intros f a l1 l2 a' H. rewrite foldo_app, H. reflexivity. Qed.

Lemma oif_true : forall G rho c a b, geval G rho c = Some (GB true) -> geval G rho (XIf c a b) = geval G rho a.
Proof. intros G rho c a b H. rewrite geval_if, H. reflexivity. Qed.

Lemma oif_false : forall G rho c a b, geval G rho c = Some (GB false) -> geval G rho (XIf c a b) = geval G rho b.
Proof. intros G rho c a b H. rewrite geval_if, H. reflexivity. Qed.

Lemma osub1_ok : forall G rho a x, geval G rho a = Some (GI x) -> in_range (x - 1) = true ->
  geval G rho (osub1 a) = Some (GI (x - 1)).
Proof. intros G rho a x Ha R. rewrite geval_prim. cbn [gevals]. rewrite Ha. cbn. rewrite R. reflexivity. Qed.

Lemma oget_ok : forall G env k e E j x, nth_error env k = Some (GA E) -> geval G env e = Some (GI (Z.of_nat j)) ->
  nth_error E j = Some x -> geval G env (XPrim PGet [XVar k; e]) = Some x.
Proof.
  intros G env k e E j x Hk He Hx. rewrite geval_prim. cbn [gevals geval]. rewrite Hk, He. cbn [prim_sem].
  rewrite (proj2 (Z.leb_le 0 (Z.of_nat j)) ltac:(lia)), Nat2Z.id. exact Hx.
Qed.

Lemma olen_ok : forall G env k E, nth_error env k = Some (GA E) -> in_range (Z.of_nat (length E)) = true ->
  geval G env (XPrim PLen [XVar k]) = Some (GI (Z.of_nat (length E))).
Proof. intros G env k E Hk R. rewrite geval_prim. cbn [gevals geval]. rewrite Hk. cbn [prim_sem]. rewrite R. reflexivity. Qed.

Lemma orb_inv : forall G env b B X x ts w, nth_error G b = Some (GA B) -> geval G env X = Some x ->
  geval G env (XPrim (PRBsearch ts) [XGlob b; X]) = Some w ->
  exists r, gbs bs_fuel (row_below x) B 0 (length B) = Some r /\ w = GI (Z.of_nat r).
Proof.
  intros G env b B X x ts w HB HX H. rewrite geval_prim in H. cbn [gevals] in H. rewrite HX in H.
  cbn [geval] in H. rewrite HB in H. rewrite prim_rbsearch_GA in H. unfold bs_result in H.
  destruct (gbs bs_fuel (row_below x) B 0 (length B)) as [r|]; [| discriminate].
  destruct (in_range (Z.of_nat r)); [| discriminate]. injection H as <-. eauto.
Qed.

Lemma orow_eval : forall G b B i acc xi rest, nth_error G b = Some (GA B) ->
  geval G (GI i :: acc :: GI xi :: rest) (orow b) =
  if Z.eqb i xi then geval G (GI i :: acc :: GI xi :: rest) oxe
  else if Z.leb 0 i then nth_error B (Z.to_nat i) else None.
Proof.
  intros G b B i acc xi rest HB. unfold orow. rewrite geval_if.
  rewrite (oeq_int G (GI i :: acc :: GI xi :: rest) (XVar 0) (XVar 2) i xi eq_refl eq_refl).
  destruct (Z.eqb i xi); [reflexivity |].
  rewrite geval_prim. cbn [gevals geval nth_error]. rewrite HB. reflexivity.
Qed.

Lemma orow_go : forall G b B bd xi rest a l k,
  nth_error G b = Some (GA B) -> GirFuse.uses 1 bd = false -> (xi < l)%Z -> (0 <= l)%Z -> Z.to_nat l + k <= length B ->
  range_go G (GI xi :: rest) (XLet (orow b) bd) (l + Z.of_nat k) a k =
  foldo (bfun G (GI xi :: rest) bd) a (firstn k (skipn (Z.to_nat l) B)).
Proof.
  intros G b B bd xi rest a l k HB Hu. revert l. induction k as [|k IH]; intros l Hx Hl Hk; [reflexivity |].
  cbn [range_go]. replace (l + Z.of_nat (S k))%Z with ((l + 1) + Z.of_nat k)%Z by lia.
  rewrite (IH (l + 1)%Z ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (l + 1 + Z.of_nat k - Z.of_nat (S k))%Z with l by lia.
  destruct (nth_error B (Z.to_nat l)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
  rewrite (skipn_nth_cons B _ x Ex). replace (S (Z.to_nat l)) with (Z.to_nat (l + 1)) by lia. cbn [firstn foldo].
  destruct (foldo (bfun G (GI xi :: rest) bd) a (firstn k (skipn (Z.to_nat (l + 1)) B))) as [acc|]; [| reflexivity].
  rewrite geval_let, (orow_eval G b B l acc xi rest HB).
  rewrite (proj2 (Z.eqb_neq l xi) ltac:(lia)), (proj2 (Z.leb_le 0 l) Hl), Ex. unfold bfun.
  apply GirFuse.uses_any, Hu.
Qed.

Lemma orange_b : forall G b B bd xi rest a l h,
  nth_error G b = Some (GA B) -> GirFuse.uses 1 bd = false -> (xi < l)%Z -> (0 <= l)%Z -> (h <= Z.of_nat (length B))%Z ->
  range_go G (GI xi :: rest) (XLet (orow b) bd) h a (Z.to_nat (h - l)) =
  foldo (bfun G (GI xi :: rest) bd) a (slcz B l h).
Proof.
  intros G b B bd xi rest a l h HB Hu Hx Hl Hh. unfold slcz, slc.
  destruct (Z_lt_le_dec h l) as [Hlt | Hle].
  - replace (Z.to_nat (h - l)) with 0 by lia. replace (Z.to_nat h - Z.to_nat l) with 0 by lia. reflexivity.
  - set (k := Z.to_nat (h - l)). replace h with (l + Z.of_nat k)%Z at 1 by lia.
    rewrite (orow_go G b B bd xi rest a l k HB Hu Hx Hl ltac:(lia)). f_equal. f_equal. lia.
Qed.

Lemma orange_x : forall G b B bd x rest a l h,
  nth_error G b = Some (GA B) -> GirFuse.uses 1 bd = false -> (0 <= l + 1)%Z -> (l + 1 <= h)%Z -> (h <= Z.of_nat (length B))%Z ->
  (forall acc, geval G (GI l :: acc :: GI l :: rest) oxe = Some x) ->
  range_go G (GI l :: rest) (XLet (orow b) bd) h a (Z.to_nat (h - l)) =
  foldo (bfun G (GI l :: rest) bd) a (x :: slcz B (l + 1) h).
Proof.
  intros G b B bd x rest a l h HB Hu Hl Hlh Hh Hx.
  replace (Z.to_nat (h - l)) with (S (Z.to_nat (h - (l + 1)))) by lia. cbn [range_go foldo].
  rewrite (orange_b G b B bd l rest a (l + 1) h HB Hu ltac:(lia) Hl Hh).
  destruct (foldo _ a (slcz B (l + 1) h)) as [acc|]; [| reflexivity].
  replace (h - Z.of_nat (S (Z.to_nat (h - (l + 1)))))%Z with l by lia.
  rewrite geval_let, (orow_eval G b B l acc l rest HB), Z.eqb_refl, Hx. unfold bfun.
  apply GirFuse.uses_any, Hu.
Qed.

(** The environment of an item's range. *)
Definition oenv (xi p : Z) (d : bool) (r j : Z) (acc : gv) (hB lB : nat) (E : list gv) (vi vh vl : gv) (rho : list gv) : list gv :=
  GI xi :: GI p :: GB d :: GI r :: GI j :: acc :: GI (Z.of_nat hB) :: GI (Z.of_nat lB) :: GA E :: vi :: vh :: vl :: rho.

Lemma oenv_seg : forall G rho body xi p d r j acc hB lB E vi vh vl row a,
  bfun G (oenv xi p d r j acc hB lB E vi vh vl rho) (GirFuse.ren (shf 3 12) body) row a = bfun G rho body row a.
Proof.
  intros. unfold oenv.
  change (GI xi :: GI p :: GB d :: GI r :: GI j :: acc :: GI (Z.of_nat hB) :: GI (Z.of_nat lB) :: GA E :: vi :: vh :: vl :: rho)
    with ([GI xi; GI p; GB d; GI r; GI j; acc; GI (Z.of_nat hB); GI (Z.of_nat lB); GA E; vi; vh; vl] ++ rho).
  apply bfun_seg. reflexivity.
Qed.

Local Ltac olet H v Hv := rewrite geval_let in H;
  lazymatch type of H with context [geval ?G ?E ?A] => destruct (geval G E A) as [v|] eqn:Hv; [| discriminate] end.

Lemma oeq_nat : forall G env a b x y, geval G env a = Some (GI (Z.of_nat x)) -> geval G env b = Some (GI (Z.of_nat y)) ->
  geval G env (oeqx a b) = Some (GB (Nat.eqb x y)).
Proof.
  intros G env a b x y Ha Hb. rewrite (oeq_int G env a b _ _ Ha Hb). f_equal. f_equal.
  destruct (Nat.eqb_spec x y) as [-> | Ne]; [apply Z.eqb_refl | apply Z.eqb_neq; lia].
Qed.

(** The next event's place, or the window's high end past the last event. *)
Lemma onext_ok : forall Gd o B E hB j env pv,
  nth_error Gd (ov_b o) = Some (GA B) -> Forall good_row B -> StronglySorted nlt B -> Forall good_row E ->
  in_range (Z.of_nat (length E)) = true -> j <= length E -> hB <= length B ->
  nth_error env 2 = Some (GI (Z.of_nat j)) -> nth_error env 4 = Some (GI (Z.of_nat hB)) -> nth_error env 6 = Some (GA E) ->
  geval Gd env (XIf (oeqx (XVar 2) (XPrim PLen [XVar 6])) (XVar 4)
                    (XPrim (PRBsearch (ov_ts o)) [XGlob (ov_b o); XPrim PGet [XVar 6; XVar 2]])) = Some pv ->
  pv = GI (Z.of_nat (hdpos (posf B) hB (skipn j E))) /\ hdpos (posf B) hB (skipn j E) <= length B.
Proof.
  intros Gd o B E hB j env pv HB GB SB GE RE Lj LhB E2 E4 E6 Hp.
  rewrite geval_if in Hp.
  rewrite (oeq_nat Gd env (XVar 2) (XPrim PLen [XVar 6]) j (length E) E2 (olen_ok Gd env 6 E E6 RE)) in Hp.
  destruct (Nat.eqb_spec j (length E)) as [-> | Ne].
  - cbn [geval] in Hp. rewrite E4 in Hp. injection Hp as <-. rewrite skipn_all. split; [reflexivity | exact LhB].
  - destruct (nth_error E j) as [y|] eqn:Ey; [| apply nth_error_None in Ey; lia].
    assert (Gy : good_row y) by exact (forall_in _ _ _ GE (nth_error_In _ _ Ey)).
    assert (Hy : geval Gd env (XPrim PGet [XVar 6; XVar 2]) = Some y) by exact (oget_ok Gd env 6 (XVar 2) E j y E6 E2 Ey).
    destruct (orb_inv Gd env (ov_b o) B _ y _ pv HB Hy Hp) as [r [Gr ->]].
    destruct (posf_ok B y r GB SB Gy Gr) as [Epos Hpos].
    rewrite (skipn_nth_cons E j y Ey). cbn [hdpos]. rewrite Epos. split; [reflexivity |]. rewrite <- Epos. exact (proj1 Hpos).
Qed.

(** An event's item: the base's rows from the event's place (past it, if
    it is a removed row) to the next event's place, below them the event's
    own row if it is an added row. *)
Lemma oitem_ev : forall Gd rho o body B E vi vh vl lB hB j x acc a',
  nth_error Gd (ov_b o) = Some (GA B) -> Forall good_row B -> StronglySorted nlt B ->
  GirFuse.uses 1 body = false -> Forall good_row E -> in_range (Z.of_nat (length E)) = true ->
  nth_error E j = Some x -> hB <= length B ->
  geval Gd (GI (Z.of_nat (S j)) :: acc :: GI (Z.of_nat hB) :: GI (Z.of_nat lB) :: GA E :: vi :: vh :: vl :: rho) (oitem o body) = Some a' ->
  posf B x <= length B /\
  foldo (bfun Gd rho body) acc ((if isdf B x then [] else [x]) ++
    slc B (if isdf B x then S (posf B x) else posf B x) (hdpos (posf B) hB (skipn (S j) E))) = Some a'.
Proof.
  intros Gd rho o body B E vi vh vl lB hB j x acc a' HB GoB SB Hu GE RE Ex LhB Hg.
  assert (Gx : good_row x) by exact (forall_in _ _ _ GE (nth_error_In _ _ Ex)).
  assert (Lj : j < length E) by (apply nth_error_Some; congruence).
  assert (Rj : in_range (Z.of_nat (S j) - 1) = true) by (replace (Z.of_nat (S j) - 1)%Z with (Z.of_nat j) by lia; exact (in_range_le (length E) j RE ltac:(lia))).
  set (env := GI (Z.of_nat (S j)) :: acc :: GI (Z.of_nat hB) :: GI (Z.of_nat lB) :: GA E :: vi :: vh :: vl :: rho) in Hg.
  unfold oitem in Hg.
  (* r: the event's place *)
  olet Hg rv Hr.
  assert (C0 : geval Gd env (oeqx (XVar 0) (XConst (GI 0))) = Some (GB false)).
  { rewrite (oeq_nat Gd env (XVar 0) (XConst (GI 0)) (S j) 0 eq_refl eq_refl). reflexivity. }
  rewrite (oif_false _ _ _ _ _ C0) in Hr.
  assert (Hj : geval Gd env (osub1 (XVar 0)) = Some (GI (Z.of_nat j))).
  { replace (Z.of_nat j) with (Z.of_nat (S j) - 1)%Z by lia. exact (osub1_ok Gd env (XVar 0) _ eq_refl Rj). }
  destruct (orb_inv Gd env (ov_b o) B _ x _ rv HB (oget_ok Gd env 4 _ E j x eq_refl Hj Ex) Hr) as [r [Gr ->]].
  destruct (posf_ok B x r GoB SB Gx Gr) as [Epos Hpos].
  assert (Lr : r <= length B) by (rewrite <- Epos; exact (proj1 Hpos)).
  rewrite Epos. split; [exact Lr |].
  (* d: whether it is a removed row *)
  olet Hg dv Hd.
  assert (C1 : geval Gd (GI (Z.of_nat r) :: env) (oeqx (XVar 1) (XConst (GI 0))) = Some (GB false)).
  { rewrite (oeq_nat Gd (GI (Z.of_nat r) :: env) (XVar 1) (XConst (GI 0)) (S j) 0 eq_refl eq_refl). reflexivity. }
  rewrite (oif_false _ _ _ _ _ C1) in Hd.
  assert (Hj1 : geval Gd (GI (Z.of_nat r) :: env) (osub1 (XVar 1)) = Some (GI (Z.of_nat j))).
  { replace (Z.of_nat j) with (Z.of_nat (S j) - 1)%Z by lia. apply osub1_ok; [reflexivity | exact Rj]. }
  rewrite geval_let, (oget_ok Gd (GI (Z.of_nat r) :: env) 5 _ E j x eq_refl Hj1 Ex) in Hd.
  cbv beta iota in Hd. rewrite geval_let in Hd.
  change (geval Gd (x :: GI (Z.of_nat r) :: env) (XVar 1)) with (Some (GI (Z.of_nat r))) in Hd. cbv beta iota in Hd.
  rewrite (at_b_ok Gd (x :: GI (Z.of_nat r) :: env) (ov_b o) (ov_ts o) B x r dv HB Gx GoB Hd) in Hg.
  assert (Eisd : (match nth_error B r with Some y => match row_cmp y x with Eq => true | _ => false end | None => false end) = isdf B x)
    by (unfold isdf; rewrite Epos; reflexivity).
  rewrite Eisd in Hg. rewrite <- Epos.
  set (isd := isdf B x) in *. rewrite Epos.
  (* p: the next event's place *)
  olet Hg pv Hp.
  destruct (onext_ok Gd o B E hB (S j) (GB isd :: GI (Z.of_nat r) :: env) pv HB GoB SB GE RE Lj LhB eq_refl eq_refl eq_refl Hp) as [-> Lp].
  set (pp := hdpos (posf B) hB (skipn (S j) E)) in *.
  (* xi: the index standing for the event's own row *)
  olet Hg xv Hxi.
  rewrite geval_if in Hxi. change (geval Gd (GI (Z.of_nat pp) :: GB isd :: GI (Z.of_nat r) :: env) (XVar 1)) with (Some (GB isd)) in Hxi.
  set (env3 := GI (Z.of_nat pp) :: GB isd :: GI (Z.of_nat r) :: env) in *.
  rewrite geval_range in Hg.
  destruct isd eqn:Ed.
  - (* a removed row: the base's rows past it *)
    cbv beta iota in Hxi. injection Hxi as <-.
    rewrite (oif_true _ _ _ _ _ (eq_refl : geval Gd (GI (-1) :: env3) (XVar 2) = Some (GB true))) in Hg.
    rewrite (oif_true _ _ _ _ _ (eq_refl : geval Gd (GI (-1) :: env3) (XVar 2) = Some (GB true))) in Hg.
    destruct (geval Gd (GI (-1) :: env3) (oadd1 (XVar 3))) as [lv|] eqn:Hlo; [| discriminate].
    rewrite (oadd_int _ _ _ _ _ _ (eq_refl : geval Gd (GI (-1) :: env3) (XVar 3) = Some (GI (Z.of_nat r))) Hlo) in Hg.
    change (geval Gd (GI (-1) :: env3) (XVar 1)) with (Some (GI (Z.of_nat pp))) in Hg.
    change (geval Gd (GI (-1) :: env3) (XVar 5)) with (Some acc) in Hg. cbv beta iota in Hg.
    rewrite (orange_b Gd (ov_b o) B _ (-1) _ acc (Z.of_nat r + 1) (Z.of_nat pp) HB (uses_shf body 12 Hu) ltac:(lia) ltac:(lia) ltac:(lia)) in Hg.
    change (GI (-1) :: env3) with (oenv (-1) (Z.of_nat pp) true (Z.of_nat r) (Z.of_nat (S j)) acc hB lB E vi vh vl rho) in Hg.
    rewrite (foldo_ext _ _ acc _ (oenv_seg Gd rho body _ _ _ _ _ _ _ _ _ _ _ _)) in Hg.
    cbn [app]. unfold slcz in Hg. rewrite Nat2Z.id in Hg. replace (Z.to_nat (Z.of_nat r + 1)) with (S r) in Hg by lia. exact Hg.
  - (* an added row: the base's rows from its place, then the row *)
    cbv beta iota in Hxi. rewrite (osub_int _ _ _ _ _ _ (eq_refl : geval Gd env3 (XVar 2) = Some (GI (Z.of_nat r))) Hxi) in Hg.
    clear Hxi.
    rewrite (oif_false _ _ _ _ _ (eq_refl : geval Gd (GI (Z.of_nat r - 1) :: env3) (XVar 2) = Some (GB false))) in Hg.
    rewrite (oif_false _ _ _ _ _ (eq_refl : geval Gd (GI (Z.of_nat r - 1) :: env3) (XVar 2) = Some (GB false))) in Hg.
    destruct (geval Gd (GI (Z.of_nat r - 1) :: env3) (osub1 (XVar 3))) as [lv|] eqn:Hlo; [| discriminate].
    rewrite (osub_int _ _ _ _ _ _ (eq_refl : geval Gd (GI (Z.of_nat r - 1) :: env3) (XVar 3) = Some (GI (Z.of_nat r))) Hlo) in Hg.
    destruct (geval Gd (GI (Z.of_nat r - 1) :: env3) (omax (XVar 1) (XVar 3))) as [hv|] eqn:Hhi; [| discriminate].
    rewrite (omax_int _ _ _ _ _ _ _ (eq_refl : geval Gd (GI (Z.of_nat r - 1) :: env3) (XVar 1) = Some (GI (Z.of_nat pp)))
               (eq_refl : geval Gd (GI (Z.of_nat r - 1) :: env3) (XVar 3) = Some (GI (Z.of_nat r))) Hhi) in Hg.
    change (geval Gd (GI (Z.of_nat r - 1) :: env3) (XVar 5)) with (Some acc) in Hg. cbv beta iota in Hg.
    set (q := Z.max (Z.of_nat pp) (Z.of_nat r)) in *.
    rewrite (orange_x Gd (ov_b o) B _ x _ acc (Z.of_nat r - 1) q HB (uses_shf body 12 Hu) ltac:(lia) ltac:(lia) ltac:(lia)) in Hg.
    + change (GI (Z.of_nat r - 1) :: env3) with (oenv (Z.of_nat r - 1) (Z.of_nat pp) false (Z.of_nat r) (Z.of_nat (S j)) acc hB lB E vi vh vl rho) in Hg.
      rewrite (foldo_ext _ _ acc _ (oenv_seg Gd rho body _ _ _ _ _ _ _ _ _ _ _ _)) in Hg.
      cbn [app]. replace (slc B r pp) with (slcz B (Z.of_nat r - 1 + 1) q); [exact Hg |].
      unfold slcz, slc, q. replace (Z.to_nat (Z.of_nat r - 1 + 1)) with r by lia.
      destruct (Z.max_spec (Z.of_nat pp) (Z.of_nat r)) as [[L Em] | [L Em]]; rewrite Em, Nat2Z.id; [| reflexivity].
      replace (r - r) with 0 by lia. replace (pp - r) with 0 by lia. reflexivity.
    + intros acc'. unfold oxe. apply (oget_ok _ _ 10 _ E j x); [reflexivity | | exact Ex].
      replace (Z.of_nat j) with (Z.of_nat (S j) - 1)%Z by lia. apply osub1_ok; [reflexivity | exact Rj].
Qed.

(** The last item (index 0): the base's rows from the window's low end to
    the lowest event's place. *)
Lemma oitem_last : forall Gd rho o body B E vi vh vl lB hB acc a',
  nth_error Gd (ov_b o) = Some (GA B) -> Forall good_row B -> StronglySorted nlt B ->
  GirFuse.uses 1 body = false -> Forall good_row E -> in_range (Z.of_nat (length E)) = true ->
  hB <= length B -> lB <= length B ->
  geval Gd (GI 0 :: acc :: GI (Z.of_nat hB) :: GI (Z.of_nat lB) :: GA E :: vi :: vh :: vl :: rho) (oitem o body) = Some a' ->
  foldo (bfun Gd rho body) acc (slc B lB (hdpos (posf B) hB E)) = Some a'.
Proof.
  intros Gd rho o body B E vi vh vl lB hB acc a' HB GoB SB Hu GE RE LhB LlB Hg.
  set (env := GI 0 :: acc :: GI (Z.of_nat hB) :: GI (Z.of_nat lB) :: GA E :: vi :: vh :: vl :: rho) in Hg.
  unfold oitem in Hg.
  olet Hg rv Hr.
  assert (C0 : geval Gd env (oeqx (XVar 0) (XConst (GI 0))) = Some (GB true)).
  { rewrite (oeq_nat Gd env (XVar 0) (XConst (GI 0)) 0 0 eq_refl eq_refl). reflexivity. }
  rewrite (oif_true _ _ _ _ _ C0) in Hr.
  rewrite (osub_int _ _ _ _ _ _ (eq_refl : geval Gd env (XVar 3) = Some (GI (Z.of_nat lB))) Hr) in Hg. clear Hr.
  olet Hg dv Hd.
  assert (C1 : geval Gd (GI (Z.of_nat lB - 1) :: env) (oeqx (XVar 1) (XConst (GI 0))) = Some (GB true)).
  { rewrite (oeq_nat Gd (GI (Z.of_nat lB - 1) :: env) (XVar 1) (XConst (GI 0)) 0 0 eq_refl eq_refl). reflexivity. }
  rewrite (oif_true _ _ _ _ _ C1) in Hd. change (geval Gd (GI (Z.of_nat lB - 1) :: env) (XConst (GB true))) with (Some (GB true)) in Hd.
  injection Hd as <-.
  olet Hg pv Hp.
  destruct (onext_ok Gd o B E hB 0 (GB true :: GI (Z.of_nat lB - 1) :: env) pv HB GoB SB GE RE ltac:(lia) LhB eq_refl eq_refl eq_refl Hp)
    as [-> Lp].
  set (pp := hdpos (posf B) hB (skipn 0 E)) in *.
  olet Hg xv Hxi.
  rewrite (oif_true _ _ _ _ _ (eq_refl : geval Gd (GI (Z.of_nat pp) :: GB true :: GI (Z.of_nat lB - 1) :: env) (XVar 1) = Some (GB true))) in Hxi.
  change (geval Gd (GI (Z.of_nat pp) :: GB true :: GI (Z.of_nat lB - 1) :: env) (XConst (GI (-1)))) with (Some (GI (-1))) in Hxi.
  injection Hxi as <-.
  set (env3 := GI (Z.of_nat pp) :: GB true :: GI (Z.of_nat lB - 1) :: env) in *.
  rewrite geval_range in Hg.
  rewrite (oif_true _ _ _ _ _ (eq_refl : geval Gd (GI (-1) :: env3) (XVar 2) = Some (GB true))) in Hg.
  rewrite (oif_true _ _ _ _ _ (eq_refl : geval Gd (GI (-1) :: env3) (XVar 2) = Some (GB true))) in Hg.
  destruct (geval Gd (GI (-1) :: env3) (oadd1 (XVar 3))) as [lv|] eqn:Hlo; [| discriminate].
  rewrite (oadd_int _ _ _ _ _ _ (eq_refl : geval Gd (GI (-1) :: env3) (XVar 3) = Some (GI (Z.of_nat lB - 1))) Hlo) in Hg.
  change (geval Gd (GI (-1) :: env3) (XVar 1)) with (Some (GI (Z.of_nat pp))) in Hg.
  change (geval Gd (GI (-1) :: env3) (XVar 5)) with (Some acc) in Hg. cbv beta iota in Hg.
  replace (Z.of_nat lB - 1 + 1)%Z with (Z.of_nat lB) in Hg by lia.
  rewrite (orange_b Gd (ov_b o) B _ (-1) _ acc (Z.of_nat lB) (Z.of_nat pp) HB (uses_shf body 12 Hu) ltac:(lia) ltac:(lia) ltac:(lia)) in Hg.
  change (GI (-1) :: env3) with (oenv (-1) (Z.of_nat pp) true (Z.of_nat lB - 1) 0 acc hB lB E vi vh vl rho) in Hg.
  rewrite (foldo_ext _ _ acc _ (oenv_seg Gd rho body _ _ _ _ _ _ _ _ _ _ _ _)) in Hg.
  unfold slcz in Hg. rewrite !Nat2Z.id in Hg. exact Hg.
Qed.

(** The items from the highest: after [n] of them, the body has run over
    the rows from the [n]-th highest event's place up. *)
Lemma oitems_fold : forall Gd rho o body B E vi vh vl lB hB n a,
  nth_error Gd (ov_b o) = Some (GA B) -> Forall good_row B -> StronglySorted nlt B ->
  GirFuse.uses 1 body = false -> Forall good_row E -> in_range (Z.of_nat (length E)) = true -> hB <= length B ->
  n <= length E ->
  range_go Gd (GI (Z.of_nat hB) :: GI (Z.of_nat lB) :: GA E :: vi :: vh :: vl :: rho) (oitem o body) (Z.of_nat (S (length E))) vi n = Some a ->
  hdpos (posf B) hB (skipn (length E - n) E) <= length B /\
  foldo (bfun Gd rho body) vi (segs B (posf B) (isdf B) (hdpos (posf B) hB (skipn (length E - n) E)) hB (skipn (length E - n) E)) = Some a.
Proof.
  intros Gd rho o body B E vi vh vl lB hB n a HB GoB SB Hu GE RE LhB. revert a.
  induction n as [|n IH]; intros a Ln Hg; cbn [range_go] in Hg.
  - injection Hg as <-. rewrite PeanoNat.Nat.sub_0_r, skipn_all. cbn [hdpos segs]. rewrite slc_nil. split; [exact LhB | reflexivity].
  - destruct (range_go Gd (GI (Z.of_nat hB) :: GI (Z.of_nat lB) :: GA E :: vi :: vh :: vl :: rho) (oitem o body) (Z.of_nat (S (length E))) vi n)
      as [acc|] eqn:Ea; [| discriminate].
    destruct (IH acc ltac:(lia) ltac:(first [exact Ea | reflexivity])) as [Lp' Fa'].
    assert (Ej : length E - n = S (length E - S n)) by lia.
    set (j := length E - S n) in *.
    destruct (nth_error E j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    replace (Z.of_nat (S (length E)) - Z.of_nat (S n))%Z with (Z.of_nat (S j)) in Hg by lia.
    destruct (oitem_ev Gd rho o body B E vi vh vl lB hB j x acc a HB GoB SB Hu GE RE Ex LhB Hg) as [Lr Fa].
    rewrite Ej in Lp', Fa'.
    rewrite (skipn_nth_cons E j x Ex), hdpos_cons. split; [exact Lr |].
    rewrite segs_cons, slc_nil, app_nil_l.
    rewrite (segs_shift B (posf B) (isdf B) _ hB (skipn (S j) E)).
    rewrite app_assoc, (foldo_app_some _ _ _ _ _ Fa'). exact Fa.
Qed.

Lemma olen1_inv : forall G env k E w, nth_error env k = Some (GA E) ->
  geval G env (oadd1 (XPrim PLen [XVar k])) = Some w ->
  in_range (Z.of_nat (length E)) = true /\ w = GI (Z.of_nat (length E) + 1).
Proof.
  intros G env k E w Hk H.
  destruct (in_range (Z.of_nat (length E))) eqn:RE.
  - split; [reflexivity |]. exact (oadd_int G env _ _ 1 w (olen_ok G env k E Hk RE) H).
  - exfalso. rewrite geval_prim in H. cbn [gevals] in H.
    replace (geval G env (XPrim PLen [XVar k])) with (@None gv) in H; [discriminate |].
    rewrite geval_prim. cbn [gevals geval]. rewrite Hk. cbn [prim_sem]. rewrite RE. reflexivity.
Qed.

(** The scan with its body once computes the body over the window's rows
    of the table, as [ocore] does. *)
Lemma ocore1_ok : forall Gd rho o kd body vi vh vl v B P M,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  oinv B P M -> GirFuse.uses 1 body = false ->
  geval Gd (vi :: vh :: vl :: rho) (ocore1 o kd body) = Some v ->
  exists lB hB lP hP lM hM,
    lB <= length B /\ hB <= length B /\
    win B (blk kd vl) (bhk kd vh) lB hB /\ win P (blk kd vl) (bhk kd vh) lP hP /\ win M (blk kd vl) (bhk kd vh) lM hM /\
    foldo (bfun Gd rho body) vi (segs B (posf B) (isdf B) lB hB (gmerge row_cmp (slc P lP hP) (slc M lM hM))) = Some v.
Proof.
  intros Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg.
  pose proof H as [GoB [GP [GM [SB [SP [SM [MB [PB R]]]]]]]].
  set (E0 := vi :: vh :: vl :: rho) in *.
  assert (E1 : nth_error E0 1 = Some vh) by reflexivity. assert (E2 : nth_error E0 2 = Some vl) by reflexivity.
  assert (Win : forall T X lo hi l h, nth_error Gd T = Some (GA X) -> Forall good_row X -> StronglySorted nlt X ->
             forall env sh sh', nth_error env (S sh) = Some vh -> nth_error env (S (S sh)) = Some vl ->
             nth_error env (S sh') = Some vh -> nth_error env (S (S sh')) = Some vl ->
             lo = obnd kd T false sh -> hi = obnd kd T true sh' ->
             geval Gd env lo = Some (GI l) -> geval Gd env hi = Some (GI h) ->
             (0 <= l)%Z /\ Z.to_nat l <= length X /\ (0 <= h)%Z /\ Z.to_nat h <= length X /\
             win X (blk kd vl) (bhk kd vh) (Z.to_nat l) (Z.to_nat h)).
  { intros T X lo hi l h HT GX SX env sh sh' A1 A2 A3 A4 -> -> Hl Hh.
    destruct (obnd_ok Gd env kd T false sh X l vh vl HT GX SX A1 A2 Hl) as [L1 [L2 L3]].
    destruct (obnd_ok Gd env kd T true sh' X h vh vl HT GX SX A3 A4 Hh) as [H1 [H2 H3]].
    split; [exact L1 |]. split; [exact L2 |]. split; [exact H1 |]. split; [exact H2 |].
    intros i x Hi. split; [exact (L3 i x Hi) | exact (H3 i x Hi)]. }
  (* the events in the window *)
  assert (Its : forall w, geval Gd E0 (oevarr o kd) = Some w ->
            exists lp hp lm hm, win P (blk kd vl) (bhk kd vh) (Z.to_nat lp) (Z.to_nat hp) /\
              win M (blk kd vl) (bhk kd vh) (Z.to_nat lm) (Z.to_nat hm) /\
              w = GA (gmerge row_cmp (slcz P lp hp) (slcz M lm hm))).
  { intros w Hw0. unfold oevarr in Hw0. rewrite geval_if in Hw0.
    destruct (geval Gd E0 (owin_empty o kd)) as [w'|] eqn:Hw; [| discriminate].
    destruct w' as [| [|] | | | | | | | | |]; try discriminate.
    - (* no overlay row in the window: no events *)
      change (geval Gd E0 (XPrim PArr [XNil])) with (Some (GA [])) in Hw0. injection Hw0 as <-.
      unfold owin_empty in Hw. rewrite geval_if in Hw.
      destruct (geval Gd E0 (XPrim (PBin OEq) [obnd kd (ov_p o) false 0; obnd kd (ov_p o) true 0])) as [wp|] eqn:Hwp; [| discriminate].
      destruct (obnd_pair Gd E0 kd (ov_p o) P wp HP Hwp) as [lp [hp [Hlp [Hhp ->]]]].
      destruct (Z.eqb lp hp) eqn:Elp; [| discriminate]. apply Z.eqb_eq in Elp. subst hp.
      destruct (obnd_pair Gd E0 kd (ov_m o) M _ HM Hw) as [lm [hm [Hlm [Hhm Em]]]].
      rewrite Em in Hw. destruct (Z.eqb lm hm) eqn:Elm; [| discriminate]. apply Z.eqb_eq in Elm. subst hm.
      destruct (Win _ P _ _ lp lp HP GP SP E0 0 0 E1 E2 E1 E2 eq_refl eq_refl Hlp Hhp) as [_ [_ [_ [_ WP]]]].
      destruct (Win _ M _ _ lm lm HM GM SM E0 0 0 E1 E2 E1 E2 eq_refl eq_refl Hlm Hhm) as [_ [_ [_ [_ WM]]]].
      exists lp, lp, lm, lm. split; [exact WP |]. split; [exact WM |].
      unfold slcz. rewrite !slc_nil. reflexivity.
    - (* the events *)
      rewrite geval_prim in Hw0. cbn [gevals] in Hw0.
      destruct (geval Gd E0 (oevents o kd)) as [ev|] eqn:Hev; [| discriminate].
      unfold oevents in Hev. rewrite geval_prim in Hev. cbn [gevals] in Hev.
      destruct (geval Gd E0 (rlist (ov_p o) (obnd kd (ov_p o) false 0) (obnd kd (ov_p o) true 0))) as [wp|] eqn:Hwp; [| discriminate].
      destruct (geval Gd E0 (rlist (ov_m o) (obnd kd (ov_m o) false 0) (obnd kd (ov_m o) true 0))) as [wm|] eqn:Hwm; [| discriminate].
      destruct (range_inv _ _ _ _ _ _ _ Hwp) as [lp [hp [_ [Hlp [Hhp _]]]]].
      destruct (range_inv _ _ _ _ _ _ _ Hwm) as [lm [hm [_ [Hlm [Hhm _]]]]].
      destruct (Win _ P _ _ lp hp HP GP SP E0 0 0 E1 E2 E1 E2 eq_refl eq_refl Hlp Hhp) as [Pl0 [Pl1 [Ph0 [Ph1 WP]]]].
      destruct (Win _ M _ _ lm hm HM GM SM E0 0 0 E1 E2 E1 E2 eq_refl eq_refl Hlm Hhm) as [Ml0 [Ml1 [Mh0 [Mh1 WM]]]].
      rewrite (rlist_eq Gd E0 (ov_p o) P _ _ lp hp HP Hlp Hhp Pl0 ltac:(lia)) in Hwp. injection Hwp as <-.
      rewrite (rlist_eq Gd E0 (ov_m o) M _ _ lm hm HM Hlm Hhm Ml0 ltac:(lia)) in Hwm. injection Hwm as <-.
      cbn [prim_sem] in Hev. injection Hev as <-.
      cbn [prim_sem] in Hw0. injection Hw0 as <-.
      exists lp, hp, lm, hm. split; [exact WP |]. split; [exact WM |]. reflexivity. }
  unfold ocore1 in Hg.
  olet Hg evv Hev.
  destruct (Its evv ltac:(first [exact Hev | reflexivity])) as [lp [hp [lm [hm [WP [WM ->]]]]]].
  set (E := gmerge row_cmp (slcz P lp hp) (slcz M lm hm)) in *.
  assert (GE : Forall good_row E).
  { apply Forall_forall. intros z Hz.
    apply (gmerge_in row_cmp good_row row_cmp_heq _ _ (slc_good P _ _ GP) (slc_good M _ _ GM) z) in Hz as [Hz | Hz];
      [exact (forall_in _ _ _ (slc_good P _ _ GP) Hz) | exact (forall_in _ _ _ (slc_good M _ _ GM) Hz)]. }
  (* the window's ends in the base *)
  olet Hg lv Hl.
  destruct (obnd_gi _ _ _ _ _ _ _ _ HB Hl) as [zl ->].
  destruct (obnd_ok Gd (GA E :: E0) kd (ov_b o) false 1 B zl vh vl HB GoB SB eq_refl eq_refl Hl) as [Zl0 [Zl1 Zl2]].
  olet Hg hv Hh.
  destruct (obnd_gi _ _ _ _ _ _ _ _ HB Hh) as [zh ->].
  destruct (obnd_ok Gd (GI zl :: GA E :: E0) kd (ov_b o) true 2 B zh vh vl HB GoB SB eq_refl eq_refl Hh) as [Zh0 [Zh1 Zh2]].
  (* the items *)
  rewrite geval_range in Hg.
  destruct (geval Gd (GI zh :: GI zl :: GA E :: E0) (oadd1 (XPrim PLen [XVar 2]))) as [kv|] eqn:Hk; [| discriminate].
  destruct (olen1_inv Gd (GI zh :: GI zl :: GA E :: E0) 2 E kv eq_refl Hk) as [RE ->].
  change (geval Gd (GI zh :: GI zl :: GA E :: E0) (XConst (GI 0))) with (Some (GI 0)) in Hg.
  change (geval Gd (GI zh :: GI zl :: GA E :: E0) (XVar 3)) with (Some vi) in Hg. cbv beta iota in Hg.
  replace (Z.of_nat (length E) + 1)%Z with (Z.of_nat (S (length E))) in Hg by lia.
  replace (Z.to_nat (Z.of_nat (S (length E)) - 0)) with (S (length E)) in Hg by lia.
  replace zh with (Z.of_nat (Z.to_nat zh)) in Hg by lia. replace zl with (Z.of_nat (Z.to_nat zl)) in Hg by lia.
  set (hB := Z.to_nat zh) in *. set (lB := Z.to_nat zl) in *.
  cbn [range_go] in Hg.
  destruct (range_go Gd (GI (Z.of_nat hB) :: GI (Z.of_nat lB) :: GA E :: E0) (oitem o body) (Z.of_nat (S (length E))) vi (length E))
    as [acc|] eqn:Ea; [| discriminate].
  destruct (oitems_fold Gd rho o body B E vi vh vl lB hB (length E) acc HB GoB SB Hu GE RE Zh1 ltac:(lia) Ea) as [Lp Fa].
  rewrite PeanoNat.Nat.sub_diag in Lp, Fa. cbn [skipn] in Lp, Fa.
  replace (Z.of_nat (S (length E)) - Z.of_nat (S (length E)))%Z with 0%Z in Hg by lia.
  pose proof (oitem_last Gd rho o body B E vi vh vl lB hB acc v HB GoB SB Hu GE RE Zh1 Zl1 Hg) as Fl.
  exists lB, hB, (Z.to_nat lp), (Z.to_nat hp), (Z.to_nat lm), (Z.to_nat hm).
  split; [exact Zl1 |]. split; [exact Zh1 |].
  split; [intros i x Hi; split; [exact (Zl2 i x Hi) | exact (Zh2 i x Hi)] |].
  split; [exact WP |]. split; [exact WM |].
  change (gmerge row_cmp (slc P (Z.to_nat lp) (Z.to_nat hp)) (slc M (Z.to_nat lm) (Z.to_nat hm))) with E.
  rewrite (segs_shift B (posf B) (isdf B) lB hB E), (foldo_app_some _ _ _ _ _ Fa). exact Fl.
Qed.

(** ** The fold over the window's rows computes the same *)

(** The merged window is the window of the table the overlays stand for. *)
Lemma lwindow : forall B P M bl bh lB hB lP hP lM hM lF hF,
  oinv B P M -> win B bl bh lB hB -> win P bl bh lP hP -> win M bl bh lM hM -> win (oview B P M) bl bh lF hF ->
  gmerge row_cmp (gminus row_cmp (slc B lB hB) (slc M lM hM)) (slc P lP hP) = slc (oview B P M) lF hF.
Proof.
  intros B P M bl bh lB hB lP hP lM hM lF hF H WB WP WM WF.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB _]]]]]]]].
  destruct (oview_good B P M H) as [GF SF].
  rewrite (slc_filter B bl bh lB hB WB), (slc_filter M bl bh lM hM WM), (slc_filter P bl bh lP hP WP),
    (slc_filter (oview B P M) bl bh lF hF WF).
  set (q := inw bl bh).
  assert (Gq : forall X, Forall good_row X -> Forall good_row (filter q X)).
  { intros X GX. apply Forall_forall. intros z Hz. apply filter_In in Hz as [Hz _]. exact (forall_in _ _ _ GX Hz). }
  assert (GBM : Forall good_row (gminus row_cmp (filter q B) (filter q M))) by exact (minus_good _ _ (Gq B GB)).
  apply nlt_unique.
  - apply Forall_forall. intros z Hz.
    apply (gmerge_in row_cmp good_row row_cmp_heq _ _ GBM (Gq P GP) z) in Hz as [Hz | Hz];
      [exact (forall_in _ _ _ GBM Hz) | exact (forall_in _ _ _ (Gq P GP) Hz)].
  - exact (Gq _ GF).
  - apply (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans);
      [exact GBM | exact (Gq P GP) | apply (gminus_sorted row_cmp), ss_filter, SB | apply ss_filter, SP].
  - apply ss_filter, SF.
  - intros y. rewrite (gmerge_in row_cmp good_row row_cmp_heq _ _ GBM (Gq P GP) y).
    rewrite (gminus_in row_cmp good_row row_cmp_heq row_cmp_hrefl row_cmp_htrans _ _ (Gq B GB) (Gq M GM)
               (ss_filter _ _ _ SB) (ss_filter _ _ _ SM) y).
    rewrite !filter_In, (oview_in B P M H). split.
    + intros [[[HyB Qy] Hn] | [HyP Qy]]; split; try exact Qy.
      * left. split; [exact HyB |]. intros HyM. apply Hn. split; [exact HyM | exact Qy].
      * right. exact HyP.
    + intros [[[HyB HnM] | HyP] Qy].
      * left. split; [split; [exact HyB | exact Qy] |]. intros [HyM _]. exact (HnM HyM).
      * right. split; [exact HyP | exact Qy].
Qed.

(** A table's window as a list. *)
Lemma owl_ok : forall G E0 kd T X vh vl w, nth_error G T = Some (GA X) -> Forall good_row X -> StronglySorted nlt X ->
  nth_error E0 1 = Some vh -> nth_error E0 2 = Some vl ->
  geval G E0 (owl kd T) = Some w ->
  exists l h, win X (blk kd vl) (bhk kd vh) l h /\ w = GL (slc X l h).
Proof.
  intros G E0 kd T X vh vl w HT GX SX E1 E2 Hw. destruct kd as [n|].
  - cbn [owl] in Hw.
    destruct (range_inv _ _ _ _ _ _ _ Hw) as [l [h [_ [Hl [Hh _]]]]].
    destruct (obnd_ok G E0 (Some n) T false 0 X l vh vl HT GX SX E1 E2 Hl) as [L0 [L1 L2]].
    destruct (obnd_ok G E0 (Some n) T true 0 X h vh vl HT GX SX E1 E2 Hh) as [H0 [H1 H2]].
    rewrite (rlist_eq G E0 T X _ _ l h HT Hl Hh L0 ltac:(lia)) in Hw. injection Hw as <-.
    exists (Z.to_nat l), (Z.to_nat h).
    split; [intros i x Hi; split; [exact (L2 i x Hi) | exact (H2 i x Hi)] | reflexivity].
  - cbn [owl] in Hw. rewrite geval_prim in Hw. cbn [gevals geval] in Hw. rewrite HT in Hw. cbn [prim_sem] in Hw.
    injection Hw as <-.
    exists 0, (length X). split.
    + intros i x Hi. cbn [blk bhk]. apply nth_error_Some_length' in Hi. split; [split; [lia | discriminate] | split; [reflexivity | lia]].
    + unfold slc. rewrite PeanoNat.Nat.sub_0_r. cbn [skipn]. rewrite firstn_all. reflexivity.
Qed.

(** The fold with the body renamed is the body's fold over the rows. *)
Lemma foldr_lsh : forall G rho body vi vh vl acc0 L, GirFuse.uses 1 body = false ->
  foldr_go G (vi :: vh :: vl :: rho) (GirFuse.ren lsh body) acc0 L = foldo (bfun G rho body) acc0 L.
Proof.
  intros G rho body vi vh vl acc0 L Hu. induction L as [|x L IH]; [reflexivity |].
  cbn [foldr_go foldo]. rewrite IH. destruct (foldo (bfun G rho body) acc0 L) as [a|]; [| reflexivity].
  unfold bfun. apply GirFuse.geval_ren. intros i Hi. unfold lsh.
  destruct i as [|[|[|j]]]; [reflexivity | rewrite Hu in Hi; discriminate | reflexivity |].
  replace (j + 5) with (S (S (S (S (S j))))) by lia. reflexivity.
Qed.

(** The fold over the window's rows computes the body over them. *)
Lemma olist_ok : forall Gd rho o kd body vi vh vl v B P M,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  oinv B P M -> GirFuse.uses 1 body = false ->
  geval Gd (vi :: vh :: vl :: rho) (olist o kd body) = Some v ->
  exists lB hB lP hP lM hM,
    win B (blk kd vl) (bhk kd vh) lB hB /\ win P (blk kd vl) (bhk kd vh) lP hP /\ win M (blk kd vl) (bhk kd vh) lM hM /\
    foldo (bfun Gd rho body) vi (gmerge row_cmp (gminus row_cmp (slc B lB hB) (slc M lM hM)) (slc P lP hP)) = Some v.
Proof.
  intros Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg.
  pose proof H as [GB [GP [GM [SB [SP [SM _]]]]]].
  unfold olist in Hg. rewrite geval_foldr in Hg.
  destruct (geval Gd (vi :: vh :: vl :: rho) (olrows o kd)) as [[| | | | | | | L | | |]|] eqn:HL; try discriminate.
  change (geval Gd (vi :: vh :: vl :: rho) (XVar 0)) with (Some vi) in Hg. cbv beta iota in Hg.
  rewrite (foldr_lsh Gd rho body vi vh vl vi L Hu) in Hg.
  unfold olrows in HL. rewrite geval_prim in HL. cbn [gevals] in HL.
  destruct (geval Gd (vi :: vh :: vl :: rho) (XPrim (PMinusRows (ov_ts o)) [owl kd (ov_b o); owl kd (ov_m o)])) as [wbm|] eqn:Hbm;
    [| discriminate].
  destruct (geval Gd (vi :: vh :: vl :: rho) (owl kd (ov_p o))) as [wp|] eqn:Hp; [| discriminate].
  rewrite geval_prim in Hbm. cbn [gevals] in Hbm.
  destruct (geval Gd (vi :: vh :: vl :: rho) (owl kd (ov_b o))) as [wb|] eqn:Hb; [| discriminate].
  destruct (geval Gd (vi :: vh :: vl :: rho) (owl kd (ov_m o))) as [wm|] eqn:Hm; [| discriminate].
  destruct (owl_ok Gd (vi :: vh :: vl :: rho) kd (ov_b o) B vh vl wb HB GB SB eq_refl eq_refl Hb) as [lB [hB [WB ->]]].
  destruct (owl_ok Gd (vi :: vh :: vl :: rho) kd (ov_m o) M vh vl wm HM GM SM eq_refl eq_refl Hm) as [lM [hM [WM ->]]].
  destruct (owl_ok Gd (vi :: vh :: vl :: rho) kd (ov_p o) P vh vl wp HP GP SP eq_refl eq_refl Hp) as [lP [hP [WP ->]]].
  cbn [prim_sem] in Hbm. injection Hbm as <-. cbn [prim_sem] in HL. injection HL as <-.
  exists lB, hB, lP, hP, lM, hM. split; [exact WB |]. split; [exact WP |]. split; [exact WM |]. exact Hg.
Qed.

(** ** The keyed scan with the overlays whole computes the same *)

(** The rows of the base's window less [M], merged with [P], whose first
    column is the key, are the window of the table the overlays stand for. *)
Lemma kwindow : forall B P M bl bh lB hB lF hF,
  oinv B P M -> win B bl bh lB hB -> win (oview B P M) bl bh lF hF ->
  filter (inw bl bh) (gmerge row_cmp (gminus row_cmp (slc B lB hB) M) P) = slc (oview B P M) lF hF.
Proof.
  intros B P M bl bh lB hB lF hF H WB WF.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB _]]]]]]]].
  destruct (oview_good B P M H) as [GF SF].
  rewrite (slc_filter B bl bh lB hB WB), (slc_filter (oview B P M) bl bh lF hF WF).
  set (q := inw bl bh).
  assert (GqB : Forall good_row (filter q B)).
  { apply Forall_forall. intros z Hz. apply filter_In in Hz as [Hz _]. exact (forall_in _ _ _ GB Hz). }
  assert (GBM : Forall good_row (gminus row_cmp (filter q B) M)) by exact (minus_good _ _ GqB).
  assert (GL : Forall good_row (gmerge row_cmp (gminus row_cmp (filter q B) M) P)).
  { apply Forall_forall. intros z Hz.
    apply (gmerge_in row_cmp good_row row_cmp_heq _ _ GBM GP z) in Hz as [Hz | Hz];
      [exact (forall_in _ _ _ GBM Hz) | exact (forall_in _ _ _ GP Hz)]. }
  apply nlt_unique.
  - apply Forall_forall. intros z Hz. apply filter_In in Hz as [Hz _]. exact (forall_in _ _ _ GL Hz).
  - apply Forall_forall. intros z Hz. apply filter_In in Hz as [Hz _]. exact (forall_in _ _ _ GF Hz).
  - apply ss_filter. apply (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans);
      [exact GBM | exact GP | apply (gminus_sorted row_cmp), ss_filter, SB | exact SP].
  - apply ss_filter, SF.
  - intros y. rewrite !filter_In, (gmerge_in row_cmp good_row row_cmp_heq _ _ GBM GP y).
    rewrite (gminus_in row_cmp good_row row_cmp_heq row_cmp_hrefl row_cmp_htrans _ _ GqB GM (ss_filter _ _ _ SB) SM y).
    rewrite filter_In, (oview_in B P M H). tauto.
Qed.

Lemma tolist_ok : forall G env T X, nth_error G T = Some (GA X) -> geval G env (XPrim PToList [XGlob T]) = Some (GL X).
Proof. intros G env T X HT. rewrite geval_prim. cbn [gevals geval]. rewrite HT. reflexivity. Qed.

(** The body renamed into the fold's environment. *)
Lemma lsh_step : forall G rho body vi vh vl x a, GirFuse.uses 1 body = false ->
  geval G (x :: a :: vi :: vh :: vl :: rho) (GirFuse.ren lsh body) = bfun G rho body x a.
Proof.
  intros G rho body vi vh vl x a Hu. unfold bfun. apply GirFuse.geval_ren. intros i Hi. unfold lsh.
  destruct i as [|[|[|j]]]; [reflexivity | rewrite Hu in Hi; discriminate | reflexivity |].
  replace (j + 5) with (S (S (S (S (S j))))) by lia. reflexivity.
Qed.

(** The key test is whether the row is in the key's window. *)
Lemma okey_test : forall G env len x vk w n, nth_error env 0 = Some x -> nth_error env 3 = Some vk ->
  geval G env (XPrim (PBin OEq) [XProj len 0 (XVar 0); XVar 3]) = Some w ->
  w = GB (inw (blk (Some n) vk) (bhk (Some n) vk) x).
Proof.
  intros G env len x vk w n E0 E3 H.
  destruct (geval G env (XProj len 0 (XVar 0))) as [y|] eqn:Ey;
    [| rewrite geval_prim in H; cbn [gevals] in H; rewrite Ey in H; discriminate].
  assert (Ek : geval G env (XVar 3) = Some vk) by exact E3.
  pose proof Ey as Ey'. cbn [geval] in Ey'. rewrite E0 in Ey'.
  destruct x as [| | | | l | | | | | |]; try discriminate.
  destruct (Nat.eqb (length l) len); [| discriminate].
  destruct l as [|y0 l]; cbn [nth_error] in Ey'; [discriminate |]. injection Ey' as <-.
  destruct (dec y0) as [a|] eqn:Da.
  2: { rewrite geval_prim in H. cbn [gevals] in H. rewrite Ey, Ek in H. cbn [prim_sem] in H. rewrite Da in H. discriminate. }
  destruct (dec vk) as [b|] eqn:Db.
  2: { rewrite geval_prim in H. cbn [gevals] in H. rewrite Ey, Ek in H. cbn [prim_sem] in H. rewrite Da, Db in H. discriminate. }
  rewrite (eq_test G env _ _ y0 vk a b Ey Ek Da Db) in H. injection H as <-. f_equal.
  unfold inw, blk, bhk, first_below. cbv beta iota. rewrite Da, Db. cbv beta iota. unfold value_eqb.
  destruct (value_eq_dec a b) as [<- | Ne]; [rewrite value_cmp_refl; reflexivity |].
  destruct (value_cmp a b) eqn:C; [apply value_cmp_eq in C; contradiction | reflexivity | reflexivity].
Qed.

(** The fold with the key test runs the body over the rows in the key's
    window. *)
Lemma okey_fold : forall G rho body vi vk len n L acc0 v, GirFuse.uses 1 body = false ->
  foldr_go G (vi :: vk :: vk :: rho)
    (XIf (XPrim (PBin OEq) [XProj len 0 (XVar 0); XVar 3]) (GirFuse.ren lsh body) (XVar 1)) acc0 L = Some v ->
  foldo (bfun G rho body) acc0 (filter (inw (blk (Some n) vk) (bhk (Some n) vk)) L) = Some v.
Proof.
  intros G rho body vi vk len n L acc0 v Hu. revert v.
  induction L as [|x L IH]; intros v Hg; cbn [foldr_go] in Hg; [exact Hg |].
  destruct (foldr_go G (vi :: vk :: vk :: rho)
              (XIf (XPrim (PBin OEq) [XProj len 0 (XVar 0); XVar 3]) (GirFuse.ren lsh body) (XVar 1)) acc0 L)
    as [a|] eqn:Ea; [| discriminate].
  specialize (IH a eq_refl). rewrite geval_if in Hg.
  destruct (geval G (x :: a :: vi :: vk :: vk :: rho) (XPrim (PBin OEq) [XProj len 0 (XVar 0); XVar 3])) as [w|] eqn:Ew;
    [| discriminate].
  rewrite (okey_test G (x :: a :: vi :: vk :: vk :: rho) len x vk w n eq_refl eq_refl Ew) in Hg. cbn [filter].
  destruct (inw (blk (Some n) vk) (bhk (Some n) vk) x).
  - cbn [foldo]. rewrite IH. rewrite <- (lsh_step G rho body vi vk vk x a Hu). exact Hg.
  - cbn [geval nth_error] in Hg. injection Hg as <-. exact IH.
Qed.

(** The keyed scan with the overlays whole computes the body over the rows
    of the base's window less [M], merged with [P], in the key's window. *)
Lemma okey_ok : forall Gd rho o n body vi vk v B P M,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  oinv B P M -> GirFuse.uses 1 body = false ->
  geval Gd (vi :: vk :: vk :: rho) (okey o n body) = Some v ->
  exists lB hB, win B (blk (Some n) vk) (bhk (Some n) vk) lB hB /\
    foldo (bfun Gd rho body) vi (filter (inw (blk (Some n) vk) (bhk (Some n) vk))
      (gmerge row_cmp (gminus row_cmp (slc B lB hB) M) P)) = Some v.
Proof.
  intros Gd rho o n body vi vk v B P M HB HP HM H Hu Hg.
  pose proof H as [GB [GP [GM [SB [SP [SM _]]]]]].
  unfold okey in Hg. rewrite geval_foldr in Hg.
  destruct (geval Gd (vi :: vk :: vk :: rho) (okrows o n)) as [[| | | | | | | L | | |]|] eqn:HL; try discriminate.
  change (geval Gd (vi :: vk :: vk :: rho) (XVar 0)) with (Some vi) in Hg. cbv beta iota in Hg.
  unfold okrows in HL. rewrite geval_prim in HL. cbn [gevals] in HL.
  destruct (geval Gd (vi :: vk :: vk :: rho)
              (XPrim (PMinusRows (ov_ts o)) [owl (Some n) (ov_b o); XPrim PToList [XGlob (ov_m o)]])) as [wbm|] eqn:Hbm;
    [| discriminate].
  rewrite geval_prim in Hbm. cbn [gevals] in Hbm.
  destruct (geval Gd (vi :: vk :: vk :: rho) (owl (Some n) (ov_b o))) as [wb|] eqn:Hb; [| discriminate].
  destruct (owl_ok Gd (vi :: vk :: vk :: rho) (Some n) (ov_b o) B vk vk wb HB GB SB eq_refl eq_refl Hb) as [lB [hB [WB ->]]].
  rewrite (tolist_ok Gd _ (ov_m o) M HM) in Hbm. cbn [prim_sem] in Hbm. injection Hbm as <-.
  rewrite (tolist_ok Gd _ (ov_p o) P HP) in HL. cbn [prim_sem] in HL. injection HL as <-.
  exists lB, hB. split; [exact WB |].
  exact (okey_fold Gd rho body vi vk (length (ov_ts o)) n _ vi v Hu Hg).
Qed.

(** Each form computes the body over rows that are the window of the
    table the overlays stand for ([okey]: when the keys are the same). *)
Lemma oscan_core_ok : forall (f : oform) Gd rho o kd body vi vh vl v B P M,
  nth_error Gd (ov_b o) = Some (GA B) -> nth_error Gd (ov_p o) = Some (GA P) -> nth_error Gd (ov_m o) = Some (GA M) ->
  oinv B P M -> GirFuse.uses 1 body = false -> (f = OKey -> vh = vl) ->
  geval Gd (vi :: vh :: vl :: rho) (ocoref f o kd body) = Some v ->
  exists rows, foldo (bfun Gd rho body) vi rows = Some v /\
    forall lF hF, win (oview B P M) (blk kd vl) (bhk kd vh) lF hF -> rows = slc (oview B P M) lF hF.
Proof.
  intros f Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hk Hg.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB R]]]]]]]].
  destruct (oview_range B P M H) as [_ RB].
  assert (Hev : forall x, In x P \/ In x M -> pos_ok B (posf B) x /\ (isdf B x = true <-> In x B)).
  { intros x Hx. assert (Gx : good_row x) by (destruct Hx as [Hx | Hx]; [exact (forall_in _ _ _ GP Hx) | exact (forall_in _ _ _ GM Hx)]).
    pose proof (posf_all B x GB SB RB Gx) as Px. split; [exact Px | exact (isdf_in B x GB SB Gx Px)]. }
  assert (Segs : (exists lB hB lP hP lM hM,
                   lB <= length B /\ hB <= length B /\
                   win B (blk kd vl) (bhk kd vh) lB hB /\ win P (blk kd vl) (bhk kd vh) lP hP /\ win M (blk kd vl) (bhk kd vh) lM hM /\
                   foldo (bfun Gd rho body) vi (segs B (posf B) (isdf B) lB hB (gmerge row_cmp (slc P lP hP) (slc M lM hM))) = Some v) ->
                 exists rows, foldo (bfun Gd rho body) vi rows = Some v /\
                   forall lF hF, win (oview B P M) (blk kd vl) (bhk kd vh) lF hF -> rows = slc (oview B P M) lF hF).
  { intros [lB [hB [lP [hP [lM [hM [LlB [LhB [WB [WP [WM Hf]]]]]]]]]]].
    eexists. split; [exact Hf |]. intros lF hF WF.
    exact (segs_window B P M (blk kd vl) (bhk kd vh) lB hB lP hP lM hM lF hF (posf B) (isdf B) H
             (blk_mono kd vl) (bhk_mono kd vh) LlB LhB WB WP WM WF Hev). }
  destruct f; cbn [ocoref] in Hg.
  - exact (Segs (ocore_ok Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg)).
  - exact (Segs (ocore1_ok Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg)).
  - destruct (olist_ok Gd rho o kd body vi vh vl v B P M HB HP HM H Hu Hg) as [lB [hB [lP [hP [lM [hM [WB [WP [WM Hf]]]]]]]]].
    eexists. split; [exact Hf |].
    intros lF hF WF. exact (lwindow B P M _ _ lB hB lP hP lM hM lF hF H WB WP WM WF).
  - destruct kd as [n|].
    + pose proof (Hk eq_refl) as Ek. subst vh.
      destruct (okey_ok Gd rho o n body vi vl v B P M HB HP HM H Hu Hg) as [lB [hB [WB Hf]]].
      eexists. split; [exact Hf |].
      intros lF hF WF. exact (kwindow B P M _ _ lB hB lF hF H WB WF).
    + destruct (olist_ok Gd rho o None body vi vh vl v B P M HB HP HM H Hu Hg) as [lB [hB [lP [hP [lM [hM [WB [WP [WM Hf]]]]]]]]].
      eexists. split; [exact Hf |].
      intros lF hF WF. exact (lwindow B P M _ _ lB hB lP hP lM hM lF hF H WB WP WM WF).
Qed.

(** A first-column search over the plain table, as the plain code does it. *)
Lemma plain_bsearch : forall G env t F n upper k, nth_error G t = Some (GA F) -> Forall good_row F -> StronglySorted nlt F ->
  in_range (Z.of_nat (length F)) = true ->
  exists r, geval G (k :: env) (XPrim (PBsearch n upper) [XGlob t; XVar 0]) = Some (GI (Z.of_nat r)) /\ r <= length F /\
    forall i x, nth_error F i = Some x -> (i < r <-> first_below upper k x = true).
Proof.
  intros G env t F n upper k HT GF SF R. destruct (gbs_fuel_ok (first_below upper k) F R) as [r Hr].
  destruct (gbs_spec bs_fuel (first_below upper k) F 0 (length F) r) as [Lr Hi]; try lia; auto.
  - intros i j xi xj Hij Ei Ej Bj. exact (first_below_mono upper k xi xj (forall_in _ _ _ GF (nth_error_In _ _ Ei))
                                            (forall_in _ _ _ GF (nth_error_In _ _ Ej)) (snth' F SF i j xi xj Hij Ei Ej) Bj).
  - intros i x Hi Hge. apply nth_error_Some_length' in Hi. lia.
  - exists r. split; [| split; [exact Lr | exact Hi]].
    rewrite geval_prim. cbn [gevals geval nth_error]. rewrite HT, prim_bsearch_GA, Hr. cbn [bs_result].
    rewrite (in_range_le _ _ R Lr). reflexivity.
Qed.

Lemma gsize_in : forall es e, In e es -> gsize e <= list_sum (map gsize es).
Proof.
  induction es as [|x es IH]; intros e H; [destruct H |].
  change (list_sum (map gsize (x :: es))) with (gsize x + list_sum (map gsize es)). destruct H as [-> | H]; [lia |].
  specialize (IH e H). lia.
Qed.

Lemma var_of_eq : forall e a, var_of e = Some a -> e = XVar a.
Proof. intros e k H. destruct e; cbn [var_of] in H; try discriminate. injection H as ->. reflexivity. Qed.

(** [okey] only for the same key. *)
Lemma okform_key : forall D kl kh db, okform D kl kh db = OKey -> dsub D kl = dsub D kh.
Proof.
  intros D kl kh db E. unfold okform in E.
  destruct (oform_of D db) eqn:Ef; try discriminate.
  - unfold same_key in E. destruct (var_of kl) as [a|] eqn:Ea; [| discriminate].
    destruct (var_of kh) as [b|] eqn:Eb; [| discriminate].
    destruct (Nat.eqb_spec a b) as [<- | _]; [| discriminate].
    rewrite (var_of_eq kl a Ea), (var_of_eq kh a Eb). reflexivity.
  - exfalso. unfold oform_of in Ef.
    destruct (Nat.ltb olean (length D)); [discriminate |]. destruct (Nat.ltb ocap (gsize db)); discriminate.
Qed.

(** The scan pattern of [dsub]. *)
Lemma dsub_range : forall D lo hi i b,
  dsub D (XRange lo hi i b) = XRange (dsub D lo) (dsub D hi) (dsub D i) (dsub D b) \/
  exists t o body, b = XLet (XPrim PGet [XGlob t; XVar 0]) body /\ ovl_of D t = Some o /\
    GirFuse.uses 1 body = false /\ GirFuse.uses 1 (dsub D body) = false /\
    ((lo = XConst (GI 0) /\ hi = XPrim PLen [XGlob t] /\
      dsub D (XRange lo hi i b) = oscan (oform_of D (dsub D body)) o None (XConst GU) (XConst GU) (dsub D i) (dsub D body)) \/
     (exists n n' kl kh, lo = XLet kl (XPrim (PBsearch n false) [XGlob t; XVar 0]) /\
        hi = XLet kh (XPrim (PBsearch n' true) [XGlob t; XVar 0]) /\
        dsub D (XRange lo hi i b) = oscan (okform D kl kh (dsub D body)) o (Some n) (dsub D kl) (dsub D kh) (dsub D i) (dsub D body))).
Proof.
  intros D lo hi i b.
  destruct b as [ | | | b0 body | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
  destruct b0 as [ | | | | | | | | | | | | | | | | | | p es | ]; try (left; reflexivity).
  destruct p; try (left; reflexivity).
  destruct es as [|e1 es]; [left; reflexivity |].
  destruct e1 as [ | t | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
  destruct es as [|e2 es]; [left; reflexivity |].
  destruct e2 as [z | | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
  destruct z; [| left; reflexivity].
  destruct es; [| left; reflexivity].
  cbn [dsub]. cbn [map dsub].
  destruct (ovl_of D t) as [o|] eqn:Eo; [| left; reflexivity].
  destruct (GirFuse.uses 1 body) eqn:Eu1; [left; reflexivity |].
  destruct (GirFuse.uses 1 (dsub D body)) eqn:Eu2; [left; reflexivity |]. cbn [orb].
  destruct lo as [ | | c | kl lo2 | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
  - (* the whole table *)
    destruct c as [ | | z | | | | | | | | ]; try (left; reflexivity). destruct z as [|zp|zn]; try (left; reflexivity).
    destruct hi as [ | | | | | | | | | | | | | | | | | | p2 es2 | ]; try (left; reflexivity).
    destruct p2; try (left; reflexivity).
    destruct es2 as [|e3 es2]; [left; reflexivity |].
    destruct e3 as [ | t' | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
    destruct es2; [| left; reflexivity].
    destruct (Nat.eqb t t') eqn:Et; [| left; reflexivity]. apply PeanoNat.Nat.eqb_eq in Et. subst t'.
    right. exists t, o, body. split; [reflexivity |]. split; [exact Eo |]. split; [exact Eu1 |]. split; [exact Eu2 |].
    left. split; [reflexivity |]. split; reflexivity.
  - (* a first-column search *)
    destruct lo2 as [ | | | | | | | | | | | | | | | | | | p2 es2 | ]; try (left; reflexivity).
    destruct p2; try (left; reflexivity). destruct upper; [left; reflexivity |].
    destruct es2 as [|e3 es2]; [left; reflexivity |].
    destruct e3 as [ | t1 | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
    destruct es2 as [|e4 es2]; [left; reflexivity |].
    destruct e4 as [z | | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity). destruct z; [| left; reflexivity].
    destruct es2; [| left; reflexivity].
    destruct hi as [ | | | kh hi2 | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
    destruct hi2 as [ | | | | | | | | | | | | | | | | | | p3 es3 | ]; try (left; reflexivity).
    destruct p3; try (left; reflexivity). destruct upper; [| left; reflexivity].
    destruct es3 as [|e5 es3]; [left; reflexivity |].
    destruct e5 as [ | t2 | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity).
    destruct es3 as [|e6 es3]; [left; reflexivity |].
    destruct e6 as [z | | | | | | | | | | | | | | | | | | | ]; try (left; reflexivity). destruct z; [| left; reflexivity].
    destruct es3; [| left; reflexivity].
    destruct (Nat.eqb t t1) eqn:E1; [| left; reflexivity]. destruct (Nat.eqb t t2) eqn:E2; [| left; reflexivity].
    apply PeanoNat.Nat.eqb_eq in E1. apply PeanoNat.Nat.eqb_eq in E2. subst t1 t2. cbn [andb].
    right. exists t, o, body. split; [reflexivity |]. split; [exact Eo |]. split; [exact Eu1 |]. split; [exact Eu2 |].
    right. eexists _, _, kl, kh. split; [reflexivity |]. split; reflexivity.
Qed.

(** ** The rewrite computes what the plain code computes *)

Definition dsub_P (n : nat) : Prop :=
  forall e, gsize e < n -> forall D Gd Gm rho v, orel D Gd Gm -> geval Gd rho (dsub D e) = Some v -> geval Gm rho e = Some v.

Lemma gevals_dsub : forall n D Gd Gm rho es vs, dsub_P n -> orel D Gd Gm -> (forall e, In e es -> gsize e < n) ->
  gevals Gd rho (map (dsub D) es) = Some vs -> gevals Gm rho es = Some vs.
Proof.
  intros n D Gd Gm rho es. induction es as [|e es IH]; intros vs IHn Hr Hs Hg; cbn in Hg |- *; [exact Hg |].
  destruct (geval Gd rho (dsub D e)) as [x|] eqn:Ex; [| discriminate].
  destruct (gevals Gd rho (map (dsub D) es)) as [xs|] eqn:Exs; [| discriminate].
  rewrite (IHn e (Hs e (or_introl eq_refl)) D Gd Gm rho x Hr Ex).
  rewrite (IH xs IHn Hr (fun e' H => Hs e' (or_intror H)) eq_refl). exact Hg.
Qed.

Lemma mat_ok : forall D Gd Gm rho i o, orel D Gd Gm -> ovl_of D i = Some o -> forall v,
  geval Gd rho (mat o) = Some v -> nth_error Gm i = Some v.
Proof.
  intros D Gd Gm rho i o [_ [_ Hs]] Ho v Hg. destruct (Hs i o Ho) as [B [P [M [HB [HP [HM [HF _]]]]]]].
  rewrite <- (ovl_of_b D i o Ho) in HB.
  unfold mat, flist in Hg. repeat (rewrite geval_prim in Hg; cbn [gevals] in Hg). cbn [geval] in Hg.
  rewrite HB, HP, HM in Hg. cbn [prim_sem] in Hg. injection Hg as <-. exact HF.
Qed.

(** The scan pattern: [oscan] over the overlays computes the plain scan. *)
Lemma oscan_ok : forall D Gd Gm rho t o body lo hi i kd kl kh v f,
  orel D Gd Gm -> ovl_of D t = Some o -> GirFuse.uses 1 body = false -> GirFuse.uses 1 (dsub D body) = false ->
  (forall rho' w, geval Gd rho' (dsub D i) = Some w -> geval Gm rho' i = Some w) ->
  (forall rho' w, geval Gd rho' (dsub D body) = Some w -> geval Gm rho' body = Some w) ->
  ((kd = None /\ kl = XConst GU /\ kh = XConst GU /\ lo = XConst (GI 0) /\ hi = XPrim PLen [XGlob t]) \/
   (exists n n' kl0 kh0, kd = Some n /\ lo = XLet kl0 (XPrim (PBsearch n false) [XGlob t; XVar 0]) /\
      hi = XLet kh0 (XPrim (PBsearch n' true) [XGlob t; XVar 0]) /\
      (forall rho' w, geval Gd rho' kl = Some w -> geval Gm rho' kl0 = Some w) /\
      (forall rho' w, geval Gd rho' kh = Some w -> geval Gm rho' kh0 = Some w))) ->
  (f = OKey -> kl = kh) ->
  geval Gd rho (oscan f o kd kl kh (dsub D i) (dsub D body)) = Some v ->
  geval Gm rho (XRange lo hi i (XLet (XPrim PGet [XGlob t; XVar 0]) body)) = Some v.
Proof.
  intros D Gd Gm rho t o body lo hi i kd kl kh v f Hr Ho Hu1 Hu2 IHi IHb Hpat Hkk Hg.
  pose proof Hr as [_ [_ Hs]]. destruct (Hs t o Ho) as [B [P [M [HB [HP [HM [HF H]]]]]]].
  pose proof (ovl_of_b D t o Ho) as Ebt. rewrite <- Ebt in HB.
  pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB R]]]]]]]].
  destruct (oview_good B P M H) as [GF SF]. destruct (oview_range B P M H) as [RF RB].
  set (F := oview B P M) in *.
  unfold oscan in Hg. rewrite geval_let in Hg.
  destruct (geval Gd rho kl) as [vl|] eqn:Hkl; [| discriminate]. rewrite geval_let in Hg.
  destruct (geval Gd (vl :: rho) (GirFuse.ren S kh)) as [vh|] eqn:Hkh; [| discriminate]. rewrite geval_let in Hg.
  destruct (geval Gd (vh :: vl :: rho) (GirFuse.ren (shf 0 2) (dsub D i))) as [vi|] eqn:Hvi; [| discriminate].
  rewrite (GirFuse.geval_ren kh S Gd rho (vl :: rho)) in Hkh by (intros j _; reflexivity).
  rewrite (GirFuse.geval_ren (dsub D i) (shf 0 2) Gd rho (vh :: vl :: rho)) in Hvi
    by (intros j _; unfold shf; destruct (Nat.ltb_spec j 0); [lia |]; replace (j + 2) with (S (S j)) by lia; reflexivity).
  pose proof (IHi rho vi Hvi) as Hvi'.
  assert (Hk : f = OKey -> vh = vl) by (intros E; rewrite (Hkk E) in Hkl; congruence).
  destruct (oscan_core_ok f Gd rho o kd (dsub D body) vi vh vl v B P M HB HP HM H Hu2 Hk Hg) as [rows [Hf Hrows]].
  apply (foldo_mono _ (bfun Gm rho body)) in Hf; [| intros x acc w Hx; exact (IHb _ w Hx)].
  (* the plain scan's window, and the plain scan *)
  assert (Plain : forall lF hF, lF <= length F -> hF <= length F -> win F (blk kd vl) (bhk kd vh) lF hF ->
            geval Gm rho lo = Some (GI (Z.of_nat lF)) -> geval Gm rho hi = Some (GI (Z.of_nat hF)) ->
            geval Gm rho (XRange lo hi i (XLet (XPrim PGet [XGlob t; XVar 0]) body)) = Some v).
  { intros lF hF LlF LhF WF Hlo Hhi.
    change (XRange lo hi i (XLet (XPrim PGet [XGlob t; XVar 0]) body)) with (seg t lo hi i body).
    rewrite (seg_eq Gm rho t F lo hi i body (Z.of_nat lF) (Z.of_nat hF) vi HF Hu1 Hlo Hhi Hvi') by lia.
    rewrite slcz_nat. unfold F. rewrite <- (Hrows lF hF WF). exact Hf. }
  destruct Hpat as [[-> [-> [-> [-> ->]]]] | [n [n' [kl0 [kh0 [-> [-> [-> [IHkl IHkh]]]]]]]]].
  - (* the whole table *)
    apply (Plain 0 (length F)); [lia | lia | | reflexivity |].
    + intros j x Hj. cbn [blk bhk]. apply nth_error_Some_length' in Hj. split; [split; [lia | discriminate] | split; [reflexivity | lia]].
    + rewrite geval_prim. cbn [gevals geval]. rewrite HF. cbn [prim_sem]. rewrite RF. reflexivity.
  - (* a first-column search *)
    pose proof (IHkl rho vl Hkl) as Hkl'. pose proof (IHkh rho vh Hkh) as Hkh'.
    destruct (plain_bsearch Gm rho t F n false vl HF GF SF RF) as [lF [El [LlF Wl]]].
    destruct (plain_bsearch Gm rho t F n' true vh HF GF SF RF) as [hF [Eh [LhF Wh]]].
    apply (Plain lF hF LlF LhF).
    + intros j x Hj. split; [exact (Wl j x Hj) | exact (Wh j x Hj)].
    + rewrite geval_let, Hkl'. exact El.
    + rewrite geval_let, Hkh'. exact Eh.
Qed.

Theorem dsub_sim : forall n, dsub_P n.
Proof.
  induction n as [|n IH]; intros e Hn; [lia |].
  assert (Sub : forall e', gsize e' < gsize e -> forall D Gd Gm rho v, orel D Gd Gm ->
                  geval Gd rho (dsub D e') = Some v -> geval Gm rho e' = Some v) by (intros e' L; apply IH; lia).
  clear IH. intros D Gd Gm rho v Hr Hg.
  destruct e as [ j | j | c | a b | es b | c a b | es | k j a | a | a | a l r | | a b | l z b | lo hi z b | k s c b | a b | l k c | p es | ];
    cbn [gsize] in Sub.
  - exact Hg.
  - cbn [dsub] in Hg. destruct (ovl_of D j) as [o|] eqn:Eo.
    + exact (mat_ok D Gd Gm rho j o Hr Eo v Hg).
    + cbn [geval] in Hg |- *. destruct Hr as [_ [N _]]. rewrite <- (N j Eo). exact Hg.
  - exact Hg.
  - cbn [dsub] in Hg. rewrite geval_let in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea). exact (Sub b ltac:(lia) D Gd Gm _ v Hr Hg).
  - cbn [dsub] in Hg. rewrite geval_with in Hg |- *.
    destruct (gevals Gd rho (map (dsub D) es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_dsub (gsize (XWith es b)) D Gd Gm rho es vs (fun e' L => Sub e' L) Hr
               (fun e' H => ltac:(pose proof (gsize_in es e' H); cbn [gsize]; lia)) Es).
    exact (Sub b ltac:(lia) D Gd Gm vs v Hr Hg).
  - cbn [dsub] in Hg. rewrite geval_if in Hg |- *.
    destruct (geval Gd rho (dsub D c)) as [vc|] eqn:Ec; [| discriminate].
    rewrite (Sub c ltac:(lia) D Gd Gm rho vc Hr Ec).
    destruct vc as [| [|] | | | | | | | | |]; try discriminate.
    + exact (Sub a ltac:(lia) D Gd Gm rho v Hr Hg).
    + exact (Sub b ltac:(lia) D Gd Gm rho v Hr Hg).
  - cbn [dsub] in Hg. rewrite geval_tup in Hg |- *.
    destruct (gevals Gd rho (map (dsub D) es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_dsub (gsize (XTup es)) D Gd Gm rho es vs (fun e' L => Sub e' L) Hr
               (fun e' H => ltac:(pose proof (gsize_in es e' H); cbn [gsize]; lia)) Es). exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea). exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea). exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea). exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea).
    destruct va; try discriminate; [exact (Sub l ltac:(lia) D Gd Gm _ v Hr Hg) | exact (Sub r ltac:(lia) D Gd Gm _ v Hr Hg)].
  - exact Hg.
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    destruct (geval Gd rho (dsub D b)) as [vb|] eqn:Eb; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea), (Sub b ltac:(lia) D Gd Gm rho vb Hr Eb). exact Hg.
  - cbn [dsub] in Hg. rewrite geval_foldr in Hg |- *.
    destruct (geval Gd rho (dsub D l)) as [[| | | | | | | xs | | |]|] eqn:El; try discriminate.
    destruct (geval Gd rho (dsub D z)) as [vz|] eqn:Ez; [| discriminate].
    rewrite (Sub l ltac:(lia) D Gd Gm rho _ Hr El), (Sub z ltac:(lia) D Gd Gm rho vz Hr Ez).
    clear El. revert v Hg.
    induction xs as [|x xs IHx]; intros v Hg; cbn [foldr_go] in Hg |- *; [exact Hg |].
    destruct (foldr_go Gd rho (dsub D b) vz xs) as [acc|] eqn:Eacc; [| discriminate].
    rewrite (IHx acc eq_refl). exact (Sub b ltac:(lia) D Gd Gm _ v Hr Hg).
  - destruct (dsub_range D lo hi z b) as [E | [t [o [body [-> [Eo [Hu1 [Hu2 Hcase]]]]]]]].
    + rewrite E in Hg. rewrite geval_range in Hg |- *.
      destruct (geval Gd rho (dsub D lo)) as [[| | ll | | | | | | | |]|] eqn:Elo; try discriminate.
      destruct (geval Gd rho (dsub D hi)) as [[| | hh | | | | | | | |]|] eqn:Ehi; try discriminate.
      destruct (geval Gd rho (dsub D z)) as [vz|] eqn:Ez; [| discriminate].
      rewrite (Sub lo ltac:(lia) D Gd Gm rho _ Hr Elo), (Sub hi ltac:(lia) D Gd Gm rho _ Hr Ehi), (Sub z ltac:(lia) D Gd Gm rho _ Hr Ez).
      revert v Hg. induction (Z.to_nat (hh - ll)) as [|k IHk]; intros v Hg; cbn [range_go] in Hg |- *; [exact Hg |].
      destruct (range_go Gd rho (dsub D b) hh vz k) as [acc|] eqn:Eacc; [| discriminate].
      rewrite (IHk acc eq_refl). exact (Sub b ltac:(lia) D Gd Gm _ v Hr Hg).
    + cbn [gsize] in Sub.
      assert (IHz : forall rho' w, geval Gd rho' (dsub D z) = Some w -> geval Gm rho' z = Some w)
        by (intros rho' w Hw; exact (Sub z ltac:(lia) D Gd Gm rho' w Hr Hw)).
      assert (IHb : forall rho' w, geval Gd rho' (dsub D body) = Some w -> geval Gm rho' body = Some w)
        by (intros rho' w Hw; exact (Sub body ltac:(lia) D Gd Gm rho' w Hr Hw)).
      destruct Hcase as [[-> [-> E]] | [n0 [n' [kl [kh [-> [-> E]]]]]]]; rewrite E in Hg.
      * exact (oscan_ok D Gd Gm rho t o body _ _ z None (XConst GU) (XConst GU) v _ Hr Eo Hu1 Hu2 IHz IHb
                 (or_introl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))) (fun _ => eq_refl) Hg).
      * cbn [gsize] in Sub.
        refine (oscan_ok D Gd Gm rho t o body _ _ z (Some n0) (dsub D kl) (dsub D kh) v _ Hr Eo Hu1 Hu2 IHz IHb
                  (or_intror (ex_intro _ n0 (ex_intro _ n' (ex_intro _ kl (ex_intro _ kh
                    (conj eq_refl (conj eq_refl (conj eq_refl (conj _ _))))))))) (okform_key D kl kh _) Hg).
        -- intros rho' w Hw. exact (Sub kl ltac:(lia) D Gd Gm rho' w Hr Hw).
        -- intros rho' w Hw. exact (Sub kh ltac:(lia) D Gd Gm rho' w Hr Hw).
  - cbn [dsub] in Hg. rewrite geval_while in Hg |- *.
    destruct (geval Gd rho (dsub D k)) as [[| | kk | | | | | | | |]|] eqn:Ek; try discriminate.
    destruct (geval Gd rho (dsub D s)) as [vs|] eqn:Es; [| discriminate].
    rewrite (Sub k ltac:(lia) D Gd Gm rho _ Hr Ek), (Sub s ltac:(lia) D Gd Gm rho _ Hr Es).
    clear Es. revert vs v Hg. induction (Z.to_nat kk) as [|q IHq]; intros st v Hg; cbn [while_go] in Hg |- *; [discriminate |].
    destruct (geval Gd (st :: rho) (dsub D c)) as [vc|] eqn:Ec; [| discriminate].
    rewrite (Sub c ltac:(lia) D Gd Gm _ vc Hr Ec).
    destruct vc as [| [|] | | | | | | | | |]; try discriminate; [| exact Hg].
    destruct (geval Gd (st :: rho) (dsub D b)) as [st'|] eqn:Eb; [| discriminate].
    rewrite (Sub b ltac:(lia) D Gd Gm _ st' Hr Eb). exact (IHq st' v Hg).
  - cbn [dsub geval] in Hg |- *.
    destruct (geval Gd rho (dsub D a)) as [va|] eqn:Ea; [| discriminate].
    rewrite (Sub a ltac:(lia) D Gd Gm rho va Hr Ea).
    exact (Sub b ltac:(lia) D (Gd ++ [va]) (Gm ++ [va]) rho v (orel_app D Gd Gm va Hr) Hg).
  - cbn [dsub] in Hg. rewrite geval_matchl in Hg |- *.
    destruct (geval Gd rho (dsub D l)) as [vl|] eqn:El; [| discriminate].
    rewrite (Sub l ltac:(lia) D Gd Gm rho vl Hr El).
    destruct vl as [| | | | | | | [|h tl] | | |]; try discriminate.
    + exact (Sub k ltac:(lia) D Gd Gm rho v Hr Hg).
    + exact (Sub c ltac:(lia) D Gd Gm _ v Hr Hg).
  - cbn [dsub] in Hg. rewrite geval_prim in Hg |- *.
    destruct (gevals Gd rho (map (dsub D) es)) as [vs|] eqn:Es; [| discriminate].
    rewrite (gevals_dsub (gsize (XPrim p es)) D Gd Gm rho es vs (fun e' L => Sub e' L) Hr
               (fun e' H => ltac:(pose proof (gsize_in es e' H); cbn [gsize]; lia)) Es). exact Hg.
  - discriminate.
Qed.

Theorem dsub_ok : forall D Gd Gm rho e v, orel D Gd Gm -> geval Gd rho (dsub D e) = Some v -> geval Gm rho e = Some v.
Proof. intros D Gd Gm rho e v Hr Hg. exact (dsub_sim (S (gsize e)) e ltac:(lia) D Gd Gm rho v Hr Hg). Qed.

(** Definitions: run in order, each through [dsub]. *)
Theorem dsub_defs : forall D ds Gd Gm Gd', orel D Gd Gm -> run_defs Gd (map (dsub D) ds) = Some Gd' ->
  exists Gm', run_defs Gm ds = Some Gm' /\ orel D Gd' Gm' /\
    exists vs, Gd' = Gd ++ vs /\ Gm' = Gm ++ vs.
Proof.
  intros D ds. induction ds as [|d ds IH]; intros Gd Gm Gd' Hr Hg; cbn [map run_defs] in Hg |- *.
  - injection Hg as <-. exists Gm. split; [reflexivity |]. split; [exact Hr |]. exists []. rewrite !app_nil_r. auto.
  - destruct (geval Gd [] (dsub D d)) as [v|] eqn:Ev; [| discriminate].
    rewrite (dsub_ok D Gd Gm [] d v Hr Ev).
    destruct (IH (Gd ++ [v]) (Gm ++ [v]) Gd' (orel_app D Gd Gm v Hr) Hg) as [Gm' [Hm [Hr' [vs [E1 E2]]]]].
    exists Gm'. split; [exact Hm |]. split; [exact Hr' |]. exists (v :: vs). rewrite E1, E2, <- !app_assoc. auto.
Qed.

Print Assumptions dsub_ok.
