(** * Kept ordered lists for pages (gend, step 5 of the compiled incremental
    maintenance design, docs/archive/research/wasm_backend.md)

    A page of a collected list ([bench/apps/feed.ol], [blog.ol]):

      newest(r, collect((0 - t, (p, s)))) :- page(r, _), post(p, t, s).
      entry(r, k, p, s) :- page(r, g), newest(r, xs), %el in enumerate(xs),
        k = %el.0, o = %el.1.0, p = %el.1.1.0, s = %el.1.1.1, 20 * g <= k, k < 20 * g + 20.

    [gend] runs the collect's stratum as written: every page collects every
    post, sorts the pairs and groups them, then enumerates the whole list
    (about 23 ms per page at 100k posts). [gendk] keeps, for each such page
    ([pspec]), the collected values as a sorted table of their leaves (the
    kept list, rows [(0 - t, p, s)]), carried as a base and two overlays
    like a delta state ([GirDeltaSub.oview]), and:
    - the collect's head is never built ([kcoll]): its relation leaves the
      context, and the stratum only checks that the tick's inputs have none
      of its facts;
    - the window's stratum ([kwin]) reads, for each request row, the
      positions inside the bounds of the kept list by rank: the base's rows
      up to the window's end (plus the removed rows), merged with the
      overlays, then indexed; O(window + overlays) per request;
    - the kept list follows its source's delta at the end of the step
      ([knext]): the rows the source gained and lost this tick (the step's
      own delta, already computed), mapped and sorted, update the overlays
      as [GirDelta.cgd_upd] does, compacting at the same threshold.

    Everything else is gend's code, frame and next state. The kept lists
    are carried after gend's tables, three per page. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Incr IncrProof Gir GirFacts GirGen GirProof GirCarried GirInPlace GirSkip GirSkipW GirIndex GirDeltaSub GirDelta GirDeltaOrder.
From OC Require TopK.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** The collected tuple's leaves *)

(** A leaf of the collected tuple, over the source's columns: a column, or
    a constant minus an integer column. Every column is some leaf's, so a
    tuple determines its row. *)
Inductive leaf : Type := LCol (i : nat) | LSub (c : Z) (i : nat).

Definition leaf_col (l : leaf) : nat := match l with LCol i | LSub _ i => i end.

Definition leaf_of (xs : list string) (e : expr) : option leaf :=
  match e with
  | EVar x => option_map LCol (slot_of xs x)
  | EBin OSub (EConst (VInt c) TInt) (EVar x) => option_map (LSub c) (slot_of xs x)
  | _ => None
  end.

(** A right-nested tuple of leaves. *)
Fixpoint leaves_of (xs : list string) (e : expr) : option (list leaf) :=
  match e with
  | EPair a b => do l <- leaf_of xs a; do ls <- leaves_of xs b; Some (l :: ls)
  | _ => do l <- leaf_of xs e; Some [l]
  end.

Definition covers (n : nat) (ls : list leaf) : bool :=
  forallb (fun i => existsb (fun l => Nat.eqb (leaf_col l) i) ls) (seq 0 n).

(** The kept rows' column types; [None] when a subtracted column is not an integer. *)
Definition leaf_ty (ts : list ty) (l : leaf) : option ty :=
  match l with
  | LCol i => nth_error ts i
  | LSub _ i => match nth_error ts i with Some TInt => Some TInt | _ => None end
  end.

(** A leaf of the row at [row] (a tuple of [n] fields), natively. *)
Definition leaf_ge (n : nat) (row : ge) (l : leaf) : ge :=
  match l with
  | LCol i => XProj n i row
  | LSub c i => XPrim (PBin OSub) [XConst (GI c); XProj n i row]
  end.

(** The kept row of the row at local 0. *)
Definition fmap (n : nat) (ls : list leaf) : ge := XTup (map (leaf_ge n (XVar 0)) ls).

(** The kept rows of a list of rows, sorted. *)
Definition smap (n : nat) (ls : list leaf) (kts : list ty) (e : ge) : ge :=
  XPrim (PSortRows kts) [XFoldR e XNil (XCons (XLet (XVar 0) (fmap n ls)) (XVar 1))].

(** The same of a list of a fact's boxed arguments (a step's delta). *)
Definition smap_raw (n : nat) (ls : list leaf) (ts kts : list ty) (e : ge) : ge :=
  XPrim (PSortRows kts) [XFoldR e XNil (XCons (XLet (XPrim (PRowEnc ts) [XVar 0]) (fmap n ls)) (XVar 1))].

(** ** The rules of a page *)

(** The key's position in the collect's input atom: the one variable,
    every other pattern a wildcard. *)
Fixpoint key_at (rv : string) (i : nat) (ps : list pat) : option nat :=
  match ps with
  | [] => None
  | PVar x :: ps' => if String.eqb x rv && forallb (fun p => match p with PWild => true | _ => false end) ps'
                     then Some i else None
  | PWild :: ps' => key_at rv (S i) ps'
  | PConst _ :: _ => None
  end.

(** The collect: [hc(rv, collect(T)) :- I(.., rv, ..), S(xs)], [T] a tuple
    of leaves over [xs] that covers them. Its parts: [hc], [I], the key's
    column, the request pattern's length, [S], [S]'s arity, the leaves. *)
Definition coll_parts (r : rule) : option (rel * rel * nat * nat * rel * nat * list leaf) :=
  match ragg r, head_args r, body r with
  | Some T, [EVar rv], [LPos Ir psI; LPos Sr psS] =>
      do xs <- pvars psS;
      do ka <- key_at rv 0 psI;
      do ls <- leaves_of xs T;
      if distinct xs && negb (existsb (String.eqb rv) xs) && covers (length xs) ls && negb (String.eqb Ir Sr)
         && negb (String.eqb (head r) Ir) && negb (String.eqb (head r) Sr)
      then Some (head r, Ir, ka, length psI, Sr, length xs, ls) else None
  | _, _, _ => None
  end.

(** What a head argument of the window is: a column of the request row, the
    position, or a leaf of the element. *)
Inductive hsrc : Type := HIn (j : nat) | HRank | HLeaf (i : nat).

(** An element's leaf [i] (of [n]), as [Elab] reads it: [%el.1.1...0], or
    [%el.1.1...1] for the last. *)
Fixpoint count_snds (e : expr) : nat * expr :=
  match e with ESnd a => let (k, b) := count_snds a in (S k, b) | _ => (0, e) end.

(** [Some None]: the position; [Some (Some i)]: leaf [i]. *)
Definition bind_of (n : nat) (el : string) (e : expr) : option (option nat) :=
  match e with
  | EFst a =>
      let (k, b) := count_snds a in
      match b with
      | EVar y => if String.eqb y el then
                    match k with O => Some None | S i => if Nat.ltb k n then Some (Some i) else None end
                  else None
      | _ => None
      end
  | ESnd _ =>
      let (k, b) := count_snds e in
      match b with
      | EVar y => if String.eqb y el && Nat.eqb k n && Nat.ltb 0 n then Some (Some (n - 1)) else None
      | _ => None
      end
  | _ => None
  end.

(** The binds after [%el in enumerate(xs)]: each variable with what it is. *)
Fixpoint binds_of (n : nat) (el : string) (ls : list literal) : option (list (string * option nat) * list literal) :=
  match ls with
  | LBind x e :: ls' =>
      do b <- bind_of n el e;
      do r <- binds_of n el ls';
      Some ((x, b) :: fst r, snd r)
  | _ => Some ([], ls)
  end.

(** Bounds: integer arithmetic over the request row's variables. *)
Fixpoint simple_expr (ws : list string) (e : expr) : bool :=
  match e with
  | EVar x => existsb (String.eqb x) ws
  | EConst (VInt _) TInt => true
  | EBin (OAdd | OSub | OMul) a b => simple_expr ws a && simple_expr ws b
  | _ => false
  end.

Definition head_src (ws : list string) (bs : list (string * option nat)) (e : expr) : option hsrc :=
  match e with
  | EVar x => match slot_of ws x with
              | Some j => Some (HIn j)
              | None => match lookup bs x with
                        | Some None => Some HRank
                        | Some (Some i) => Some (HLeaf i)
                        | None => None
                        end
              end
  | _ => None
  end.

(** The window: [hw(..) :- I(ws), hc(rv, xs), %el in enumerate(xs), binds,
    lo <= k, k < hi], every variable of [ws] distinct, [rv] the key's
    column of [ws], [k] the position. Its parts: [hw], the request row's
    arity, [lo] and [hi] over [ws], each head argument's source. *)
Definition win_parts (hc Ir : rel) (ka n : nat) (r : rule) : option (rel * nat * ctree * ctree * list hsrc) :=
  match ragg r, body r with
  | None, LPos Ir' psW :: LPos hc' [PVar rv'; PVar xl] :: LIn el en :: rest =>
      if negb (String.eqb Ir' Ir && String.eqb hc' hc) then None else
      do ws <- pvars psW;
      do br <- binds_of n el rest;
      let (bs, gs) := br in
      match gs with
      | [LGuard (EBin OLe lo (EVar kv)); LGuard (EBin OLt (EVar kv') hi)] =>
          do hs <- all_some (map (head_src ws bs) (head_args r));
          let vs := ws ++ [xl; el] ++ map fst bs in
          if distinct vs && String.eqb kv kv' && (match lookup bs kv with Some None => true | _ => false end)
             && (match nth_error ws ka with Some y => String.eqb y rv' | None => false end)
             && simple_expr ws lo && simple_expr ws hi
             && TopK.ctree_eqb (texp [xl] en) TopK.enum_tree
             && negb (String.eqb (head r) Ir) && negb (String.eqb (head r) hc)
          then Some (head r, length ws, texp ws lo, texp ws hi, hs) else None
      | _ => None
      end
  | _, _ => None
  end.

Record pspec : Type := mk_pspec {
  ps_hc : rel;          (* the collect's head: never built *)
  ps_hw : rel;          (* the window's head *)
  ps_in : rel;          (* the request relation *)
  ps_ka : nat;          (* the key's column in a request row *)
  ps_np : nat;          (* the request relation's arity *)
  ps_src : rel;         (* the collected relation, a delta state *)
  ps_ns : nat;          (* its arity *)
  ps_ts : list ty;      (* its columns *)
  ps_lv : list leaf;    (* the collected tuple's leaves *)
  ps_kts : list ty;     (* the kept rows' columns *)
  ps_lo : ctree;        (* the window's bounds, over a request row *)
  ps_hi : ctree;
  ps_hs : list hsrc;    (* the window's head arguments *)
  ps_hts : list ty      (* the window head's columns *)
}.

(** The relations a rule reads. *)
Definition reads (r : rule) (x : rel) : bool := existsb (String.eqb x) (body_rels (body r)).

(** A page of the program: a stratum that is a collect and a later one that
    is its window, the collect's head read by nothing else and defined by
    nothing else (each the only rule of its head, the window the only rule
    reading the collect's head), the collected relation a state with flat
    columns, the request relation not a state. *)
Definition pspec_of (p : prog) (rc rw : rule) : option pspec :=
  let D := decls p in
  let all := concat (strata p) ++ next_rules p in
  do cp <- coll_parts rc;
  let '(hc, Ir, ka, npc, Sr, ns, ls) := cp in
  do wp <- win_parts hc Ir ka (length ls) rw;
  let '(hw, np, lo, hi, hs) := wp in
  do ts <- cols D Sr;
  do kts <- all_some (map (leaf_ty ts) ls);
  do hts <- cols D hw;
  do tsI <- cols D Ir;
  do thc <- cols D hc;
  if (match grole_of D Sr with Some State => true | _ => false end) && forallb flat_ty ts && Nat.eqb ns (length ts) && Nat.eqb np (length tsI) && Nat.eqb npc np && Nat.ltb ka np && Nat.eqb (length thc) 2
     && negb (String.eqb hc hw) && negb (String.eqb hw Sr)
     && Nat.eqb (length (head_args rw)) (length hts)
     && (match grole_of D hc with Some Derived => true | _ => false end)
     && (match grole_of D Ir with Some Input => true | _ => false end)
     && (match grole_of D hw with Some Output | Some Derived => true | _ => false end)
     && Nat.eqb (length (filter (fun r => String.eqb (head r) hc) all)) 1
     && Nat.eqb (length (filter (fun r => String.eqb (head r) hw) all)) 1
     && Nat.eqb (length (filter (fun r => reads r hc) all)) 1
  then Some (mk_pspec hc hw Ir ka np Sr ns ts ls kts lo hi hs hts) else None.

(** Every page: each singleton stratum that is a collect, with the first
    singleton stratum that is its window. *)
Definition pspecs (p : prog) : list pspec :=
  let singles := flat_map (fun rs => match rs with [r] => [r] | _ => [] end) (strata p) in
  flat_map (fun rc => match coll_parts rc with
                      | Some _ =>
                          match find (fun rw => match pspec_of p rc rw with Some _ => true | None => false end) singles with
                          | Some rw => match pspec_of p rc rw with Some ps => [ps] | None => [] end
                          | None => []
                          end
                      | None => []
                      end) singles.

(** Pages with distinct heads. *)
Definition pspecs_ok (PS : list pspec) : bool :=
  distinct (map ps_hc PS ++ map ps_hw PS).

(** What the strata must say of each page, checked as the code is made:
    no stratum defines its request or source relation; a rule of its
    collect's head is the collect, alone in its stratum; a rule of its
    window's head is the window, alone in its stratum; the columns it reads. *)
Definition leaf_eqb (a b : leaf) : bool :=
  match a, b with
  | LCol i, LCol j => Nat.eqb i j
  | LSub c i, LSub d j => Z.eqb c d && Nat.eqb i j
  | _, _ => false
  end.

Fixpoint leaves_eqb (a b : list leaf) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => leaf_eqb x y && leaves_eqb a' b'
  | _, _ => false
  end.

Definition coll_is (ps : pspec) (r : rule) : bool :=
  match coll_parts r with
  | Some (hc, Ir, ka, np, Sr, ns, ls) =>
      String.eqb hc (ps_hc ps) && String.eqb Ir (ps_in ps) && Nat.eqb ka (ps_ka ps) && Nat.eqb np (ps_np ps)
      && String.eqb Sr (ps_src ps) && Nat.eqb ns (ps_ns ps) && leaves_eqb ls (ps_lv ps)
  | None => false
  end.

Definition hsrc_eqb (a b : hsrc) : bool :=
  match a, b with
  | HIn i, HIn j => Nat.eqb i j
  | HRank, HRank => true
  | HLeaf i, HLeaf j => Nat.eqb i j
  | _, _ => false
  end.

Fixpoint hsrcs_eqb (a b : list hsrc) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => hsrc_eqb x y && hsrcs_eqb a' b'
  | _, _ => false
  end.

Definition win_is (ps : pspec) (r : rule) : bool :=
  match win_parts (ps_hc ps) (ps_in ps) (ps_ka ps) (length (ps_lv ps)) r with
  | Some (hw, np, lo, hi, hs) =>
      String.eqb hw (ps_hw ps) && Nat.eqb np (ps_np ps) && TopK.ctree_eqb lo (ps_lo ps) && TopK.ctree_eqb hi (ps_hi ps)
      && hsrcs_eqb hs (ps_hs ps)
  | None => false
  end.

Definition hs_okb (np nl : nat) (hs : list hsrc) : bool :=
  forallb (fun h => match h with HIn j => Nat.ltb j np | HLeaf i => Nat.ltb i nl | HRank => true end) hs.

Definition single (rs : list rule) : bool := match rs with [_] => true | _ => false end.

Definition list_eq_dec_b (a b : list ty) : bool := if list_eq_dec ty_eq_dec a b then true else false.

Definition pk_okb (D : list reldecl) (PS : list pspec) (ss : list (list rule)) : bool :=
  forallb (fun ps =>
    forallb (fun rs => forallb (fun r =>
      negb (String.eqb (head r) (ps_src ps)) && negb (String.eqb (head r) (ps_in ps)) &&
      (negb (String.eqb (head r) (ps_hc ps)) || (single rs && check_rule D r && coll_is ps r)) &&
      (negb (String.eqb (head r) (ps_hw ps)) || (single rs && check_rule D r && win_is ps r))) rs) ss
    && (match cols D (ps_hc ps) with Some th => Nat.eqb (length th) 2 | None => false end)
    && (match cols D (ps_hw ps) with Some hts => list_eq_dec_b hts (ps_hts ps) | None => false end)
    && (match cols D (ps_src ps) with Some ts => list_eq_dec_b ts (ps_ts ps) | None => false end)
    && (match cols D (ps_in ps) with Some tsI => Nat.eqb (length tsI) (ps_np ps) | None => false end)
    && hs_okb (ps_np ps) (length (ps_lv ps)) (ps_hs ps) && Nat.eqb (length (ps_hs ps)) (length (ps_hts ps))
    && Nat.eqb (ps_ns ps) (length (ps_ts ps)) && covers (ps_ns ps) (ps_lv ps)
    && (match ps_lv ps with [] => false | _ => true end)
    && existsb (fun rs => existsb (fun r => String.eqb (head r) (ps_hc ps)) rs) ss) PS.

(** ** The two strata *)

(** A context without relation [x]. *)
Definition cc_drop (x : rel) (C : cctx) : cctx :=
  mk_cctx (filter (fun rt => negb (String.eqb (fst rt) x)) (cc_tab C)) (cc_ty C).

(** The collect: its flag, and a check that its head has no facts yet (the
    tick's inputs have none); its head leaves the context. *)
Definition kcoll (ms : mstate) (rs : list rule) (hc : rel) (T : nat) : mstate :=
  let s := ms_g ms in let gd := gs_ng s in
  let flag := XIf (XGlob (ms_valid ms)) (any_flag (ms_flags ms) (stratum_rels rs)) gtrue in
  let chk := XIf (XPrim (PBin OEq) [XPrim PLen [XGlob T]; XConst (GI 0)]) gtrue XBail in
  mk_mstate (mk_gstate (gs_defs s ++ [flag; chk]) (S (S gd)) (cc_drop hc (gs_ctx s)))
            ((hc, gd) :: ms_flags ms) (ms_cache ms) (ms_valid ms).

(** Where a page's kept list is at the tick: its base and overlays (views
    of the carried tables), and the collected relation's input rows. *)
Record kglob : Type := mk_kglob { kg_b : nat; kg_p : nat; kg_m : nat; kg_in : nat }.

Definition gmax0 (a : ge) : ge := XIf (XPrim (PBin OLt) [a; XConst (GI 0)]) (XConst (GI 0)) a.
Definition gmin (a b : ge) : ge := XIf (XPrim (PBin OLt) [b; a]) b a.

(** The kept list's rows up to position [h] (a local): the base's rows below
    [min(|B|, h + |M|)], less [M], merged with [P]. Its first [h] rows are
    the kept list's. *)
Definition kprefix (kg : kglob) (kts : list ty) (h : ge) : ge :=
  XPrim PArr [XPrim (PMergeRows kts)
    [XPrim (PMinusRows kts)
       [rlist (kg_b kg) (XConst (GI 0))
          (gmin (XPrim PLen [XGlob (kg_b kg)]) (XPrim (PBin OAdd) [h; XPrim PLen [XGlob (kg_m kg)]]));
        XPrim PToList [XGlob (kg_m kg)]];
     XPrim PToList [XGlob (kg_p kg)]]].

(** Without pending changes the base already supports direct reads by rank.
    Only the rows inside the requested window need to be visited. *)
Definition ktable_empty (slot : nat) : ge :=
  XPrim (PBin OEq) [XPrim PLen [XGlob slot]; XConst (GI 0)].

Definition kwindow_table (kg : kglob) (kts : list ty) (h : ge) : ge :=
  XIf (XIf (ktable_empty (kg_p kg)) (ktable_empty (kg_m kg)) gfalse)
      (XGlob (kg_b kg)) (kprefix kg kts h).

(** One head argument, in the window's environment: the element's kept row
    (local 0), its position (1), then 7 more locals, the request row's
    columns from local 9. *)
Definition hsrc_ge (nl : nat) (h : hsrc) : ge :=
  match h with
  | HIn j => XVar (9 + j)
  | HRank => XVar 1
  | HLeaf i => XProj nl i (XVar 0)
  end.

(** One request row (local 0) onto the accumulator (local 1): its bounds
    over its columns, clamped to the kept list ([nF]: its length, a
    global), then the rows at the positions between them. *)
Definition kwin_row (ps : pspec) (kg : kglob) (nF : nat) (elo ehi : ge) : ge :=
  let np := ps_np ps in let nl := length (ps_lv ps) in
  XWith (XVar 1 :: map (fun j => XProj np j (XVar 0)) (seq 0 np))
    (XLet elo                                                   (* lo; acc; cols *)
      (XLet ehi                                                 (* hi; lo; acc; cols *)
        (XLet (gmax0 (XVar 1))                                  (* lo'; hi; lo; acc; cols *)
          (XLet (gmin (XVar 1) (XGlob nF))                      (* hi'; lo'; hi; lo; acc; cols *)
            (XIf (XPrim (PBin OLt) [XVar 1; XVar 0])
               (XLet (kwindow_table kg (ps_kts ps) (XVar 0))    (* W; hi'; lo'; hi; lo; acc; cols *)
                  (XRange (XVar 2) (XVar 1) (XVar 5)
                     (XLet (XPrim PGet [XVar 2; XVar 0])        (* row; k; acc'; W; hi'; lo'; hi; lo; acc; cols *)
                        (XCons (XTup (map (hsrc_ge nl) (ps_hs ps))) (XVar 2)))))
               (XVar 4)))))).

(** The window: its flag; a check that its head has no facts yet and that
    the inputs have none of the collected relation's; the kept list's
    length; the rows; the head's table. *)
Definition kwin (ms : mstate) (rs : list rule) (ps : pspec) (kg : kglob) (Tin Thw : nat) : option mstate :=
  let s := ms_g ms in let gd := gs_ng s in
  let np := ps_np ps in
  do elo <- cg_expr np S (ps_lo ps);
  do ehi <- cg_expr np (fun i => S (S i)) (ps_hi ps);
  let flag := XIf (XGlob (ms_valid ms)) (any_flag (ms_flags ms) (stratum_rels rs)) gtrue in
  let chk := XIf (XPrim (PBin OEq) [XPrim PLen [XGlob Thw]; XConst (GI 0)])
                 (XMatchL (XGlob (kg_in kg)) gtrue XBail) XBail in
  let nF := XPrim (PBin OAdd) [XPrim (PBin OSub) [XPrim PLen [XGlob (kg_b kg)]; XPrim PLen [XGlob (kg_m kg)]];
                               XPrim PLen [XGlob (kg_p kg)]] in
  let rows := XFoldR (XPrim PToList [XGlob Tin]) XNil (kwin_row ps kg (S (S gd)) elo ehi) in
  let tab := XPrim PArr [XPrim (PSortRows (ps_hts ps)) [XGlob (S (S (S gd)))]] in
  Some (mk_mstate (mk_gstate (gs_defs s ++ [flag; chk; nF; rows; tab]) (gd + 5)
                             (set_tab (gs_ctx s) (ps_hw ps) (S (S (S (S gd))))))
                  ((ps_hw ps, gd) :: ms_flags ms) (ms_cache ms) (ms_valid ms)).

(** One stratum: a page's collect or window, else [wstratum]. A window
    whose collect was not kept out of the context runs as written. *)
Definition kstratum (fuel : nat) (D : list reldecl) (PK : list (pspec * kglob)) (ms : mstate) (rs : list rule) : option mstate :=
  let C := gs_ctx (ms_g ms) in
  match rs with
  | [r] =>
      match find (fun pk => String.eqb (head r) (ps_hc (fst pk))) PK with
      | Some (ps, _) =>
          match tabof C (ps_hc ps) with
          | Some T => Some (kcoll ms rs (ps_hc ps) T)
          | None => None
          end
      | None =>
          match find (fun pk => String.eqb (head r) (ps_hw (fst pk))) PK with
          | Some (ps, kg) =>
              match tabof C (ps_hc ps), tabof C (ps_in ps), tabof C (ps_hw ps) with
              | None, Some Tin, Some Thw => kwin ms rs ps kg Tin Thw
              | _, _, _ => wstratum fuel D ms rs
              end
          | None => wstratum fuel D ms rs
          end
      end
  | _ => wstratum fuel D ms rs
  end.

Fixpoint kstrata (fuel : nat) (D : list reldecl) (PK : list (pspec * kglob)) (ms : mstate) (ss : list (list rule)) : option mstate :=
  match ss with
  | [] => Some ms
  | rs :: ss' => do ms' <- kstratum fuel D PK ms rs; kstrata fuel D PK ms' ss'
  end.

(** ** The kept list's next tables

    From the rows the collected relation gained ([ga]) and lost ([gl]) this
    tick (the step's delta, boxed), mapped and sorted ([fA], [fR]): the
    overlays updated as [GirDelta.cgd_upd] updates a delta state's, and
    compacted at the same threshold. Definitions [g .. g + 10]. *)
Definition ordered_patch (kts : list ty) (kb kp km g : nat) (added removed : ge) : list ge :=
  let gA := g in let gR := g + 1 in let gPl := g + 2 in let gMl := g + 3 in
  let gPa := g + 4 in let gMa := g + 5 in let gcp := g + 6 in let gB' := g + 7 in let gP' := g + 8 in
  [added; removed;
   XPrim (PMergeRows kts) [XPrim (PMinusRows kts) [XPrim PToList [XGlob kp]; XGlob gR];
                           XPrim (PMinusRows kts) [XGlob gA; XPrim PToList [XGlob km]]];
   XPrim (PMinusRows kts) [XPrim (PMergeRows kts) [XPrim PToList [XGlob km];
                                                   XPrim (PMinusRows kts) [XGlob gR; XPrim PToList [XGlob kp]]];
                           XGlob gA];
   XMatchL (XGlob gR) (XMatchL (XGlob gA) (XGlob kp) (XPrim PArr [XGlob gPl])) (XPrim PArr [XGlob gPl]);
   XMatchL (XGlob gR) (XMatchL (XGlob gA) (XGlob km) (XPrim PArr [XGlob gMl])) (XPrim PArr [XGlob gMl]);
   compact_test kb gPa gMa;
   XIf (XGlob gcp) (XPrim PArr [XPrim (PMergeRows kts) [XPrim (PMinusRows kts) [XPrim PToList [XGlob kb]; XGlob gMl];
                                                        XGlob gPl]])
       (XGlob kb);
   XIf (XGlob gcp) (empty_tab kts) (XGlob gPa);
   XIf (XGlob gcp) (empty_tab kts) (XGlob gMa);
   XPrim (PBin OAdd) [XPrim PLen [XGlob gB']; XPrim PLen [XGlob gP']]].

Definition ordered_next (n : nat) (lv : list leaf) (ts kts : list ty) (kb kp km ga gl g : nat) : list ge :=
  ordered_patch kts kb kp km g (smap_raw n lv ts kts (XGlob ga)) (smap_raw n lv ts kts (XGlob gl)).

Definition knext (ps : pspec) :=
  ordered_next (ps_ns ps) (ps_lv ps) (ps_ts ps) (ps_kts ps).

(** Each page's next definitions in turn, from global [g]; [dl]: each
    page's source delta globals; [kv0]: the first kept view. Each page's
    next base and overlays are its definitions [7, 8, 9]. *)
Fixpoint knexts (PD : list (pspec * (nat * nat))) (kv0 g : nat) : list ge :=
  match PD with
  | [] => []
  | (ps, (ga, gl)) :: PD' => knext ps kv0 (S kv0) (S (S kv0)) ga gl g ++ knexts PD' (kv0 + 3) (g + 11)
  end.

(** ** The generator: gend's, with the kept lists *)

(** An additional ordering of a state relation. Its projection is a
    permutation, so the existing ordered-store update preserves row identity. *)
Record access_store := mk_access_store {
  access_src : rel; access_types : list ty; access_order : list nat
}.
Definition access_key_types a := map (fun i => nth i (access_types a) TUnit) (access_order a).

Definition gendk_with (extra : list access_store)
    (scans : cctx -> nat -> list ge -> list ge) (fuel : nat) (p : prog) : option gcodec :=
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
  let PS := pspecs p in
  if negb (pspecs_ok PS && pk_okb D PS (strata p) && forallb (fun ps => mem (ps_src ps) (states_of p)) PS) then None else
  let kk := match extra with [] => length PS | _ => length PS + length extra end in
  let K := states ++ wnames (S m + 2 * kd + 3 * kk) in
  if negb (rstrict K) then None else
  let nc := k + m + 1 + 2 * kd + 3 * kk in
  do stys <- all_some (map (lookup tys) states);
  do htys <- all_some (map (lookup tys) H);
  let cidx := combine states (seq n k) in
  let ridx := combine R (seq 0 n) in
  do sins <- all_some (map (lookup ridx) states);
  let i_of := lk0 ridx in
  let j_of := lk0 (combine states (seq 0 k)) in
  let ts_of := tsof tys in
  let jd_of := dindex DS in
  let cp0 := n + (k + m + 1) in
  let ck0 := cp0 + 2 * kd in
  let gv0 := n + nc + n in
  let gvp0 := gv0 + (k + m) in
  let gvk0 := gvp0 + 2 * kd in
  let grow := gvk0 + 3 * kk in
  let gvalid := S grow in
  let gf0 := S gvalid in
  let go0 := gf0 + n in
  let encs := map (fun ir => if mem (fst ir) DS then
                               let r := fst ir in
                               XMatchL (XGlob (snd ir)) (XGlob (n + j_of r))
                                 (XPrim PArr [XPrim (PMergeRows (ts_of r))
                                                [flist (mk_ovl (n + j_of r) (cp0 + 2 * jd_of r) (S (cp0 + 2 * jd_of r)) (ts_of r));
                                                 enc_rows (snd ir) (ts_of r)]])
                             else enc_c tys cidx ir) ridx in
  let views := map (fun j => view (n + j)) (seq 0 (k + m)) ++ map (fun j => view (cp0 + j)) (seq 0 (2 * kd))
               ++ map (fun j => view (ck0 + j)) (seq 0 (3 * kk)) in
  let aux := [XPrim PGet [XGlob (n + (k + m)); XConst (GI 0)]; XProj (S n) n (XGlob grow)] in
  let bflags := map (fun q => XIf (XGlob gvalid) (gor (XProj (S n) q (XGlob grow)) (nonempty_in q)) gtrue) (seq 0 n) in
  let ovls := flat_map (fun r => [XMatchL (XGlob (i_of r)) (XGlob (cp0 + 2 * jd_of r))
                                    (XLet (XPrim PLen [XGlob (n + nc + i_of r)]) (empty_tab (ts_of r)));
                                  XMatchL (XGlob (i_of r)) (XGlob (S (cp0 + 2 * jd_of r))) (empty_tab (ts_of r))]) DS in
  let Dov := flat_map (fun r => [mk_ovl (n + nc + i_of r) (go0 + 2 * jd_of r) (S (go0 + 2 * jd_of r)) (ts_of r);
                                 mk_ovl (gv0 + j_of r) (gvp0 + 2 * jd_of r) (S (gvp0 + 2 * jd_of r)) (ts_of r)]) DS in
  let od := map (fun r => (r, (mk_ovl (n + nc + i_of r) (go0 + 2 * jd_of r) (S (go0 + 2 * jd_of r)) (ts_of r),
                               (gvp0 + 2 * jd_of r, S (gvp0 + 2 * jd_of r))))) DS in
  let pre := encs ++ views ++ aux ++ bflags ++ ovls in
  let PK := map (fun jp => (snd jp, mk_kglob (gvk0 + 3 * fst jp) (S (gvk0 + 3 * fst jp)) (S (S (gvk0 + 3 * fst jp)))
                                             (i_of (ps_src (snd jp)))))
                (combine (seq 0 kk) PS) in
  let C0 := mk_cctx (combine R (seq (n + nc) n)) tys in
  let s0 := mk_gstate pre (go0 + 2 * kd) C0 in
  let ms0 := mk_mstate s0 (combine R (seq gf0 n)) (combine H (seq (gv0 + k) m)) gvalid in
  do ms1 <- kstrata fuel D PK ms0 (strata p);
  let s1 := ms_g ms1 in
  let extra_view := gvk0 + 3 * length PS in
  let ds1 := scans (gs_ctx s1) extra_view (skipn (length pre) (gs_defs s1)) in
  let s1' := mk_gstate (pre ++ map (dsub Dov) ds1) (gs_ng s1) (gs_ctx s1) in
  do s2n <- dnext (gs_ctx s1) gvalid (ms_flags ms1) (next_rules p) Dov (combine states (combine (seq gv0 k) sins)) od s1' [];
  let (s2, nexts) := s2n in
  do outt <- all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                     | Some T, Some ts => Some (T, ts) | _, _ => None end) outs);
  do hT <- all_some (map (tabof (gs_ctx s2)) H);
  let sidx := combine states nexts in
  (* each page's source delta: the globals of its rows gained and lost *)
  do PD <- all_some (map (fun ps => match lookup sidx (ps_src ps) with
                                    | Some (_, ga, gl, _) => Some (ps, (ga, gl))
                                    | None => None
                                    end) PS);
  let gk := gs_ng s2 in
  let page_defs := knexts PD gvk0 gk in
  do kds <- (match extra with [] => Some page_defs | _ =>
    do ext <- all_some (map (fun ia =>
      let a := snd ia in let i := fst ia in
      do delta <- lookup sidx (access_src a);
      let '(_, ga, gl, _) := delta in let b := extra_view + 3 * i in
      Some (ordered_next (length (access_types a)) (map LCol (access_order a))
        (access_types a) (access_key_types a) b (S b) (S (S b)) ga gl
        (gk + 11 * (length PS + i)))) (combine (seq 0 (length extra)) extra));
    Some (page_defs ++ concat ext) end);
  let gfl := gk + 11 * kk in
  let oflags := map (fun ir => match lookup sidx (fst ir) with
                               | Some (_, ga, gl, _) => gor (nonempty_in (snd ir))
                                                          (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                               | None => nonempty_in (snd ir)
                               end) ridx in
  let novs := flat_map (fun x => match snd x with Some (gp, gm) => [XGlob gp; XGlob gm] | None => [] end) nexts in
  let knv := flat_map (fun j => [XGlob (gk + 11 * j + 7); XGlob (gk + 11 * j + 8); XGlob (gk + 11 * j + 9)]) (seq 0 kk) in
  let pad := nils (S m + 2 * kd + 3 * kk) in
  let step := mk_gprog (gs_defs s2 ++ kds ++ [one_row (oflags ++ [gtrue])])
                (XTup (map (fun tt => dec_table (fst tt) (snd tt)) outt
                       ++ (map (fun x => let '(_, ga, _, _) := x in XGlob ga) nexts ++ pad)
                       ++ (map (fun x => let '(_, _, gl, _) := x in XGlob gl) nexts ++ pad)
                       ++ (map (fun x => let '(gN, _, _, _) := x in XGlob gN) nexts
                           ++ map XGlob hT ++ [XGlob gfl] ++ novs ++ knv))) in
  (* the load: gend's tables, then each page's kept list from its source's
     rows (the base sorted, the overlays empty), then each base's length *)
  let load := mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys)
                        ++ map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys
                        ++ [one_row (map (fun _ => gtrue) R ++ [gfalse])]
                        ++ flat_map (fun r => [empty_tab (ts_of r); empty_tab (ts_of r)]) DS
                        ++ flat_map (fun ps => [XPrim PArr [smap (ps_ns ps) (ps_lv ps) (ps_kts ps)
                                                              (enc_rows (j_of (ps_src ps)) (ps_ts ps))];
                                                empty_tab (ps_kts ps); empty_tab (ps_kts ps)]) PS
                        ++ flat_map (fun a => let ts := access_key_types a in
                              [XPrim PArr [smap (length (access_types a)) (map LCol (access_order a)) ts
                                 (enc_rows (j_of (access_src a)) (access_types a))];
                               empty_tab ts; empty_tab ts]) extra
                        ++ map (fun r => XPrim PLen [XGlob (nc + j_of r)]) DS
                        ++ map (fun j => XPrim PLen [XGlob (nc + (k + m + 1 + 2 * kd + 3 * j))]) (seq 0 kk))
                       (XTup (map XGlob (seq nc nc))) in
  let dump := mk_gprog []
                (XTup (map (fun jt => if mem (fst (snd jt)) DS then
                                        let r := fst (snd jt) in
                                        dec_rows (flist (mk_ovl (fst jt) (k + m + 1 + 2 * jd_of r) (S (k + m + 1 + 2 * jd_of r)) (ts_of r)))
                                                 (snd (snd jt))
                                      else dec_table (fst jt) (snd (snd jt))) (combine (seq 0 k) (combine states stys))
                       ++ nils (S m + 2 * kd + 3 * kk))) in
  Some (mk_gcodec step load dump R outs K).

Definition gendk := gendk_with [] (fun _ _ ds => ds).

(** The column types of the carried tables, for the host: gend's, then each
    page's kept base and overlays. *)
Definition gendk_sts (p : prog) : option (list (list ty)) :=
  match gend_sts p with
  | Some l => Some (l ++ flat_map (fun ps => [ps_kts ps; ps_kts ps; ps_kts ps]) (pspecs p))
  | None => None
  end.

(** On the program with equality indexes, and on the reordered program, as
    [gendx] and [gendo]. *)
Definition gendkx (fuel : nat) (p : prog) : option gcodec := if ix_hyg p then gendk fuel (ix_prog p) else None.
Definition gendkx_sts (p : prog) : option (list (list ty)) := gendk_sts (ix_prog p).
Definition gendko (fuel : nat) (p : prog) : option gcodec := gendkx fuel (iord_prog p).
Definition gendko_sts (p : prog) : option (list (list ty)) := gendkx_sts (iord_prog p).
(** How many pages [gendko] keeps lists for (a diagnostic). *)
Definition gendko_pages (p : prog) : nat := length (pspecs (gendo_prog p)).
