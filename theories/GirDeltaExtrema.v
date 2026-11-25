(** Ordered contributor rows for a grouped integer minimum or maximum.
    The first two columns of the index are the group and the amount. Keeping
    every other source column distinguishes equal amounts from different rows.
    [ordered_next] maintains the base and its two overlays just as for a page. *)
From Stdlib Require Import ZArith String List Bool.
From OC Require Import Types Expr Rules Plan Incr AggMaint Gir GirGen GirSkipW
  GirDeltaSub GirDelta GirDeltaOrder GirDeltaPage GirDeltaAggSem GirDeltaAggCode GirDeltaAgg.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

Record extreme := mk_extreme {
  ex_max : bool;
  ex_columns : list leaf;
  ex_types : list ty
}.

(** The projected amount is enough only when evaluating the rest of the
    collected value succeeds on every matching row. The elaborator uses
    a tuple of bound variables to give each source row its own identity. *)
Fixpoint contributor_tuple (vars : list string) (e : expr) : bool :=
  match e with EVar x => mem x vars | EPair x y => contributor_tuple vars x && contributor_tuple vars y
             | _ => false end.

Definition extreme_kind (fk : fkind) : option (bool * bool) :=
  match fk with FMin p => Some (false,p) | FMax p => Some (true,p) | _ => None end.

Definition extreme_columns (n k v : nat) :=
  map LCol (k :: v :: filter (fun i => negb (Nat.eqb i k || Nat.eqb i v)) (seq 0 n)).

Definition extreme_of (D : list reldecl) (a : sagg) : option extreme :=
  let sh := sa_sh a in
  do kind <- extreme_kind (sa_fk a);
  match head_args (sa_rA a), sh_rest sh, sa_zero a with
  | [EVar key], [], None =>
    do amount <- (match snd kind, sh_val sh with
                  | true, EPair (EVar v) _ | false, EVar v => Some v | _, _ => None end);
    do vars <- pvars (sh_pats sh);
    do k <- slot_of vars key; do v <- slot_of vars amount;
    do ts <- cols D (sh_rel sh);
    let order := extreme_columns (length ts) k v in
    do types <- all_some (map (leaf_ty ts) order);
    if sa_ok a && distinct vars && contributor_tuple vars (sh_val sh) && negb (Nat.eqb k v) && Nat.eqb (length ts) (length vars)
       && is_state D (sh_rel sh) && forallb flat_ty ts &&
       (match types, cols D (sa_h a) with TInt :: TInt :: _, Some [TInt; TInt] => true | _, _ => false end)
    then Some (mk_extreme (fst kind) order types) else None
  | _, _, _ => None end.

Definition extreme_stores (p : prog) : list sagg :=
  let D := decls p in
  let l := filter (fun a => store_ok D a || match extreme_of D a with Some _ => true | None => false end)
                  (sagg_cands (strata p)) in
  if existsb (fun a => match extreme_of D a with Some _ => true | None => false end) l && saggs_ok p l
  then l else [].

Local Definition int (n : Z) := XConst (GI n).
Local Definition one_less (x : ge) := XPrim (PBin OSub) [x; int 1].
Local Definition one_more (x : ge) := XPrim (PBin OAdd) [x; int 1].
Local Definition size (t : ge) := XPrim PLen [t].
Local Definition item (t i : ge) := XPrim PGet [t;i].
Local Definition eq (x y : ge) := XPrim (PBin OEq) [x;y].
Local Definition head_row (n : nat) (row : ge) := XTup [XProj n 0 row; XProj n 1 row].

(** At load, emit the first or last row of each nonempty group. *)
Definition extreme_heads (mx : bool) (n t : nat) :=
  let tab := XGlob t in
  let i := XVar 1 in
  let neighbor := if mx then one_more i else one_less i in
  let edge := if mx then eq (one_more i) (size tab) else eq i (int 0) in
  let keep := XCons (head_row n (XVar 0)) (XVar 2) in
  XPrim PArr [XRange (int 0) (size tab) XNil
    (XLet (item tab (XVar 0))
      (XIf edge keep (XIf (eq (XProj n 0 (XVar 0)) (XProj n 0 (item tab neighbor))) (XVar 2) keep)))].

(** Only the first-column range for [key] in each table is read. *)
Definition extreme_range (n t : nat) (key acc : ge) :=
  let bound := fun upper => XPrim (PBsearch n upper) [XGlob t; key] in
  XRange (bound false) (bound true) acc (XCons (item (XGlob t) (XVar 0)) (XVar 1)).

(** If d contributors were removed from a group, its first surviving
    base contributor lies among the first d+1 rows, and its last among
    the last d+1. Only the overlay rows of this group can affect it. *)
Definition extreme_base_window (mx : bool) (n base removed : nat) :=
  let bound := fun t upper key => XPrim (PBsearch n upper) [XGlob t; key] in
  let count := XPrim (PBin OSub) [bound removed true (XVar 0); bound removed false (XVar 0)] in
  (* Locals after the lets: high bound, low bound, window size, group key. *)
  let start := XPrim (PBin OSub) [XVar 0; XVar 2] in
  let stop := XPrim (PBin OAdd) [XVar 1; XVar 2] in
  let lo := if mx then XIf (XPrim (PBin OLt) [XVar 1;start]) start (XVar 1) else XVar 1 in
  let hi := if mx then XVar 0 else XIf (XPrim (PBin OLt) [stop;XVar 0]) stop (XVar 0) in
  XLet (one_more count) (XLet (bound base false (XVar 1)) (XLet (bound base true (XVar 2))
    (XRange lo hi XNil (XCons (item (XGlob base) (XVar 0)) (XVar 1))))).

(** Gather just the rows of each dirty key from a base and its overlays.
    All three tables have the group in their first column. *)
Definition affected_groups (ts : list ty) (base plus minus keys : nat) :=
  let window := fun t => extreme_range (length ts) t (XVar 0) XNil in
  let rows := XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [window base; window minus]; window plus] in
  XFoldR (XGlob keys) XNil (XLet (XProj 1 0 (XVar 0))
    (XFoldR rows (XVar 2) (XCons (XVar 0) (XVar 1)))).

(** [before] and [after] contain only the dirty groups. Cancelling rows
    here lets a replacement retain an unchanged count, sum or extremum. *)
Definition patch_groups (ts : list ty) (base plus minus g before after : nat) :=
  ordered_patch ts base plus minus g
    (XPrim (PMinusRows ts) [XGlob after; XGlob before])
    (XPrim (PMinusRows ts) [XGlob before; XGlob after]).

Definition extreme_step_heads (e : extreme) (ag : aglob) (b : nat) :=
  let ts := ex_types e in let n := length ts in let hts := [TInt;TInt] in
  let keys := fun rows acc => XFoldR rows acc (XCons (XTup [XProj n 0 (XVar 0)]) (XVar 1)) in
  let dirty := XPrim (PSortRows [TInt]) [keys (XGlob b) (keys (XGlob (b+1)) XNil)] in
  let h := ag_H ag in let hp := ag_S ag + 4 in let hm := ag_S ag + 5 in
  let old := affected_groups hts h hp hm (b+11) in
  let range := fun t => extreme_range n t (XVar 0) XNil in
  let group_rows := XPrim (PMergeRows ts) [XPrim (PMinusRows ts)
    [extreme_base_window (ex_max e) n (b+7) (b+9); range (b+9)]; range (b+8)] in
  let last := if ex_max e then one_less (size (XVar 0)) else int 0 in
  let fresh := XFoldR (XGlob (b+11)) XNil (XLet (XProj 1 0 (XVar 0))
    (XLet (XPrim PArr [group_rows]) (XIf (eq (size (XVar 0)) (int 0)) (XVar 3)
      (XCons (head_row n (item (XVar 0) last)) (XVar 3))))) in
  [dirty; old; fresh] ++ patch_groups hts h hp hm (b+14) (b+12) (b+13) ++
    [XGlob (b+7); XGlob (b+21); XGlob (b+8); XGlob (b+9); XGlob (b+22); XGlob (b+23)].

(** Count and sum already compute the old and new contributor pairs. Apply
    the usual signed folds to the affected summaries. Keep separate deltas
    for the exposed heads: a changed sum need not change its count. *)
Definition grouped_sum_step (a : sagg) (ag : aglob) (b : nat) (prefix : list ge) :=
  let fk := sa_fk a in let ts := [TInt;TInt;TInt] in let hts := [TInt;TInt] in
  let s := ag_S ag in let deleted := XGlob (b+6) in let added := XGlob (b+7) in
  let keys := fun pairs acc => XFoldR pairs acc (XCons (XProj 2 0 (XVar 0)) (XVar 1)) in
  let dirty := XPrim (PSortRows [TInt]) [keys deleted (keys added XNil)] in
  let old := affected_groups ts s (s+2) (s+3) (b+8) in
  let local_rows := XPrim PToList [XPrim PArr [XGlob (b+9)]] in
  let fresh := XFoldR added (XFoldR deleted local_rows (supd 1 ts fk (-1))) (supd 1 ts fk 1) in
  let heads := fun t => XFoldR (XGlob t) XNil
    (XCons (XTup [XProj 3 0 (XVar 0); hres fk 1 (XVar 0)]) (XVar 1)) in
  firstn 8 prefix ++ [dirty; old; fresh; heads (b+9); heads (b+10)] ++
    patch_groups ts s (s+2) (s+3) (b+13) (b+9) (b+10) ++
    patch_groups hts (ag_H ag) (s+4) (s+5) (b+24) (b+11) (b+12) ++
    [XGlob (b+20); XGlob (b+31); XGlob (b+21); XGlob (b+22); XGlob (b+32); XGlob (b+33)].

Definition grouped_sum (D : list reldecl) (a : sagg) :=
  match cols D (sa_h a), sa_zero a with
  | Some [TInt;TInt], None => sum_kind (sa_fk a) | _, _ => false end.

(** Each step suffix ends with its six carried tables: summary base, head
    base, summary additions and deletions, head additions and deletions. *)
Definition extreme_step D a tsP kts hts vt zrow ag b :=
  match extreme_of D a with
  | None => do code <- sgen a tsP kts hts vt zrow ag b;
            if grouped_sum D a then Some (grouped_sum_step a ag b code)
            else Some (code ++ [XGlob (b+8); XGlob (b+9); XGlob (ag_S ag + 2); XGlob (ag_S ag + 3);
                                XGlob (ag_S ag + 4); XGlob (ag_S ag + 5)])
  | Some e =>
    Some (ordered_next (length tsP) (ex_columns e) tsP (ex_types e)
            (ag_S ag) (ag_S ag + 2) (ag_S ag + 3) (ag_aP ag) (ag_dP ag) b ++ extreme_step_heads e ag b)
  end.

Definition extreme_load D a tsP kts hts vt zrow qP qNs b :=
  match extreme_of D a with
  | None => do code <- lgen a tsP kts hts vt zrow qP qNs b;
            let ts := kts ++ [TInt;TInt] in
            Some (code ++ [empty_tab ts; empty_tab ts; empty_tab hts; empty_tab hts])
  | Some e => let ts := ex_types e in
    Some [XPrim PArr [smap_raw (length tsP) (ex_columns e) tsP ts (XGlob qP)]; XConst GU;
          XGlob b; extreme_heads (ex_max e) (length ts) b; size (XGlob (b+3));
          empty_tab ts; empty_tab ts; empty_tab hts; empty_tab hts]
  end.

Definition gen_extreme (pages : bool) (fuel : nat) (p : prog) : option gcodec :=
  let l := extreme_stores p in let D := decls p in
  match l with [] => None | _ => genda_with true (extreme_step D) (extreme_load D) l
    (if pages then gendkb else gendo) fuel p end.

Definition extreme_prog (p : prog) := gendo_prog (strip (extreme_stores p) p).

Definition extreme_sts (pages : bool) (fuel : nat) (p : prog) :=
  let l := extreme_stores p in let D := decls p in
  do base <- (if pages then gendkb_sts fuel (strip l p) else gendo_sts (strip l p));
  do extra <- all_some (map (fun a =>
    do hts <- cols D (sa_h a);
    match extreme_of D a with
    | Some e => let ts := ex_types e in Some [ts;hts;ts;ts;hts;hts]
    | None => do kv <- a_types D a; let ts := fst kv ++ [TInt;TInt] in Some [ts;hts;ts;ts;hts;hts]
    end) l);
  Some (base ++ concat extra).
