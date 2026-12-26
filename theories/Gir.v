(** * GIR: the target language of the code generator

    A small, first-order, functional language whose values mirror the OCaml
    values a printer emits for it ([runtime/gen/girprint.ml]): machine
    integers, booleans, strings, tuples (fixed-layout rows), [Either],
    immutable OCaml lists and arrays, and boxed ol values at the edges.
    Its semantics [geval] is a total, structurally recursive function: there
    is no general recursion, every loop runs over a list, an index range, or
    a bounded number of rounds. [None] is a bail: the generated code gives up
    and the caller falls back to the proved interpreter.

    What the printer must respect (the trusted part, listed in
    [docs/archive/research/codegen.md]): each construct prints to the OCaml
    construct with the same meaning, and each primitive to an OCaml function
    computing [prim_sem] (raising [Bail] where it is [None]).

    Integers: [GI n] prints as an OCaml [int]. The semantics never builds a
    [GI] outside OCaml's range: integer results are checked ([enc]), and
    constants are built by [enc] too ([GirGen]). *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan.
Import ListNotations.

Definition int_min : Z := - 2 ^ 62.
Definition int_max : Z := 2 ^ 62 - 1.
Definition in_range (z : Z) : bool := Z.leb int_min z && Z.leb z int_max.

(** ** Values *)

Inductive gv : Type :=
| GU
| GB (b : bool)
| GI (n : Z)
| GS (s : string)
| GT (l : list gv)        (* a tuple of that many fields; one field prints as the field itself, none as () *)
| GInl (a : gv)
| GInr (a : gv)
| GL (l : list gv)        (* an OCaml list *)
| GA (l : list gv)        (* an OCaml array, never mutated *)
| GRaw (v : value)        (* an ol value as the evaluator represents it *)
| GRef (loc : nat) (l : list gv).
                          (* carried table [loc], holding [l]: a table that lives between ticks
                             and that [PInsRows] updates in place. Read like [GA]; the location
                             is the table's identity, so where it flows can be seen *)

(** The ol value a native value stands for. Pairs are two-field tuples,
    lists are OCaml lists. *)
Fixpoint dec (g : gv) : option value :=
  match g with
  | GU => Some VUnit
  | GB b => Some (VBool b)
  | GI n => Some (VInt n)
  | GS s => Some (VStr s)
  | GT (a :: b :: nil) =>
      match dec a, dec b with Some x, Some y => Some (VPair x y) | _, _ => None end
  | GInl a => match dec a with Some x => Some (VInl x) | None => None end
  | GInr a => match dec a with Some x => Some (VInr x) | None => None end
  | GL l =>
      (fix go (l : list gv) : option value :=
         match l with
         | [] => Some VNil
         | h :: t => match dec h, go t with Some x, Some y => Some (VCons x y) | _, _ => None end
         end) l
  | _ => None
  end.

(** The native value of an ol value, if its integers fit. *)
Fixpoint enc (v : value) : option gv :=
  match v with
  | VUnit => Some GU
  | VBool b => Some (GB b)
  | VInt z => if in_range z then Some (GI z) else None
  | VStr s => Some (GS s)
  | VPair a b => match enc a, enc b with Some x, Some y => Some (GT [x; y]) | _, _ => None end
  | VInl a => match enc a with Some x => Some (GInl x) | None => None end
  | VInr a => match enc a with Some x => Some (GInr x) | None => None end
  | VNil => Some (GL [])
  | VCons h t => match enc h, enc t with Some x, Some (GL l) => Some (GL (x :: l)) | _, _ => None end
  end.

(** Typed conversions, as the printer's converters do them: an ol value of
    type [t] to its native form (failing on a value of another shape, or an
    integer that does not fit), and back. *)
Fixpoint enc_ty (t : ty) (v : value) : option gv :=
  match t, v with
  | TUnit, VUnit => Some GU
  | TBool, VBool b => Some (GB b)
  | TInt, VInt z => if in_range z then Some (GI z) else None
  | TStr, VStr s => Some (GS s)
  | TProd ta tb, VPair a b =>
      match enc_ty ta a, enc_ty tb b with Some x, Some y => Some (GT [x; y]) | _, _ => None end
  | TSum ta _, VInl a => match enc_ty ta a with Some x => Some (GInl x) | None => None end
  | TSum _ tb, VInr b => match enc_ty tb b with Some x => Some (GInr x) | None => None end
  | TList _, VNil => Some (GL [])
  | TList te, VCons h tl =>
      match enc_ty te h, enc_ty t tl with Some x, Some (GL l) => Some (GL (x :: l)) | _, _ => None end
  | _, _ => None
  end.

Fixpoint dec_ty (t : ty) (g : gv) : option value :=
  match t, g with
  | TUnit, GU => Some VUnit
  | TBool, GB b => Some (VBool b)
  | TInt, GI n => Some (VInt n)
  | TStr, GS s => Some (VStr s)
  | TProd ta tb, GT (a :: b :: nil) =>
      match dec_ty ta a, dec_ty tb b with Some x, Some y => Some (VPair x y) | _, _ => None end
  | TSum ta _, GInl a => match dec_ty ta a with Some x => Some (VInl x) | None => None end
  | TSum _ tb, GInr b => match dec_ty tb b with Some x => Some (VInr x) | None => None end
  | TList te, GL l =>
      (fix go (l : list gv) : option value :=
         match l with
         | [] => Some VNil
         | h :: r => match dec_ty te h, go r with Some x, Some y => Some (VCons x y) | _, _ => None end
         end) l
  | _, _ => None
  end.

(** A list of options, all present. *)
Fixpoint all_some {A} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | Some x :: r => match all_some r with Some xs => Some (x :: xs) | None => None end
  | None :: _ => None
  end.

Definition decs (l : list gv) : option (list value) := all_some (map dec l).

(** A row (one fact's arguments) of column types [ts], both ways. *)
Fixpoint row_enc (ts : list ty) (vs : list value) : option (list gv) :=
  match ts, vs with
  | [], [] => Some []
  | t :: ts', v :: vs' =>
      match enc_ty t v, row_enc ts' vs' with Some g, Some gs => Some (g :: gs) | _, _ => None end
  | _, _ => None
  end.

Fixpoint row_dec (ts : list ty) (gs : list gv) : option (list value) :=
  match ts, gs with
  | [], [] => Some []
  | t :: ts', g :: gs' =>
      match dec_ty t g, row_dec ts' gs' with Some v, Some vs => Some (v :: vs) | _, _ => None end
  | _, _ => None
  end.

(** Comparisons are the evaluator's, on the values native ones stand for:
    [value_cmp] on single values, [vals_cmp] on rows. *)
Definition gcmp (a b : gv) : comparison :=
  match dec a, dec b with Some x, Some y => value_cmp x y | _, _ => Eq end.

Definition row_cmp (a b : gv) : comparison :=
  match a, b with
  | GT x, GT y => match decs x, decs y with Some u, Some w => vals_cmp u w | _, _ => Eq end
  | _, _ => Eq
  end.

Definition pair_cmp (a b : gv) : comparison :=
  match a, b with
  | GT [ka; va], GT [kb; vb] =>
      match row_cmp ka kb with Eq => gcmp va vb | c => c end
  | _, _ => Eq
  end.

Definition cmp_int (c : comparison) : Z := match c with Lt => -1 | Eq => 0 | Gt => 1 end.

(** ** Sorting (the model of the printer's [sort_dedup]): the strictly
    sorted, duplicate-free list of the elements, by insertion; as is when
    already strictly sorted. *)
Fixpoint gins (cmp : gv -> gv -> comparison) (x : gv) (l : list gv) : list gv :=
  match l with
  | [] => [x]
  | y :: r => match cmp x y with Lt => x :: l | Eq => l | Gt => y :: gins cmp x r end
  end.

Fixpoint gsorted (cmp : gv -> gv -> comparison) (l : list gv) : bool :=
  match l with
  | x :: ((y :: _) as r) => match cmp x y with Lt => gsorted cmp r | _ => false end
  | _ => true
  end.

Definition sort_dedup (cmp : gv -> gv -> comparison) (l : list gv) : list gv :=
  if gsorted cmp l then l else fold_right (gins cmp) [] l.

(** Merging two lists in order (an element of both once), and the elements
    of one not in another: the printer's [Rt.merge] and [Rt.minus] are
    these functions written in OCaml. Linear on sorted lists, like
    [Rules.merge] and [Rules.fresh]. *)
Fixpoint gmerge (cmp : gv -> gv -> comparison) (a : list gv) : list gv -> list gv :=
  match a with
  | [] => fun b => b
  | x :: a' =>
      fix mb (b : list gv) : list gv :=
        match b with
        | [] => a
        | y :: b' =>
            match cmp x y with
            | Lt => x :: gmerge cmp a' b
            | Eq => x :: gmerge cmp a' b'
            | Gt => y :: mb b'
            end
        end
  end.

Fixpoint gminus (cmp : gv -> gv -> comparison) (a : list gv) : list gv -> list gv :=
  match a with
  | [] => fun _ => []
  | x :: a' =>
      fix mb (b : list gv) : list gv :=
        match b with
        | [] => a
        | y :: b' =>
            match cmp x y with
            | Lt => x :: gminus cmp a' b
            | Eq => gminus cmp a' b'
            | Gt => mb b'
            end
        end
  end.

(** Binary search over [t] between [lo] and [hi]: the first index where
    [below] fails, when it holds on a prefix; at most [fuel] halvings. The
    printed code's [Rt.bsearch] is this function. *)
Fixpoint gbs (fuel : nat) (below : gv -> bool) (t : list gv) (lo hi : nat) : option nat :=
  match fuel with
  | O => None
  | S f =>
      if Nat.ltb lo hi then
        let m := Nat.div2 (lo + hi) in
        match nth_error t m with
        | Some x => if below x then gbs f below t (S m) hi else gbs f below t lo m
        | None => None
        end
      else Some lo
  end.

(** The halvings a search may take: 64, more than any table's length has
    bits. Opaque, so that no proof ever unfolds a search over a table it
    does not know (both branches of every halving recur, and fully unfolded
    the search is exponential in this number); extraction still sees 64. *)
Definition bs_fuel : nat := 64.
Global Opaque bs_fuel.

(** The value, for proofs that need it (a search over fewer than 2^64 rows
    never runs out): rewrite with it instead of unfolding. *)
Lemma bs_fuel_eq : bs_fuel = 64.
Proof. reflexivity. Qed.

(** A row below a key by its first column (or not above it, for the upper
    bound); a row with no columns counts as below. *)
Definition first_below (upper : bool) (k x : gv) : bool :=
  match x with
  | GT [] => true
  | GT (x0 :: _) =>
      match dec x0, dec k with
      | Some a, Some b => match value_cmp a b with Lt => true | Eq => upper | Gt => false end
      | _, _ => false
      end
  | _ => false
  end.

(** Whether a row's first column is the key. *)
Definition key_is (k x : gv) : bool := first_below true k x && negb (first_below false k x).

(** ** The rows with a key, in one search ([PLookup])

    What the search computes on any table, as a function of the tests' answers
    row by row: on a table sorted by its first column, the rows with the key
    ([Lookup.lookup_rows_filter]). *)
Definition row_sat (p : gv -> bool) (t : list gv) (i : nat) : bool :=
  match nth_error t i with Some x => p x | None => false end.

(** Halving without branches: from [lo], [n] rows on, to one row or none. *)
Fixpoint lk_halve (fuel : nat) (sat : nat -> bool) (lo n : nat) : nat * nat :=
  match fuel with
  | O => (lo, n)
  | S f =>
      let h := Nat.div2 n in
      if Nat.eqb h 0 then (lo, n) else lk_halve f sat (if sat (lo + h) then lo + h else lo) (n - h)
  end.

Fixpoint lk_search (fuel : nat) (sat : nat -> bool) (lo hi : nat) : nat :=
  match fuel with
  | O => lo
  | S f =>
      if Nat.ltb lo hi then
        let m := Nat.div2 (lo + hi) in if sat m then lk_search f sat (S m) hi else lk_search f sat lo m
      else lo
  end.

Definition lk_first (sat : nat -> bool) (len : nat) : nat :=
  let r := lk_halve len sat 0 len in
  if Nat.eqb (snd r) 0 then fst r else if sat (fst r) then S (fst r) else fst r.

(** The rows from [a] on that pass, [S c] of them known to: one by one
    [d] more times, then by halving. *)
Fixpoint lk_run (d : nat) (sat : nat -> bool) (len a c : nat) : nat :=
  if sat (a + S c) then
    match d with
    | O => S (fst (lk_halve (len - (a + S c)) sat (a + S c) (len - (a + S c))) - a)
    | S d' => lk_run d' sat len a (S c)
    end
  else S c.

(** The first row not below the key (a string's search keeps its last
    comparison, a number's has no branches); how many have it from there. *)
Definition lookup_first (k : gv) (t : list gv) : nat :=
  let lt := row_sat (first_below false k) t in
  match k with GS _ => lk_search (length t) lt 0 (length t) | _ => lk_first lt (length t) end.

Definition lookup_count (k : gv) (t : list gv) : nat :=
  let eq := row_sat (key_is k) t in
  if eq (lookup_first k t) then lk_run 7 eq (length t) (lookup_first k t) 0 else O.

Definition lookup_rows (k : gv) (t : list gv) : list gv := firstn (lookup_count k t) (skipn (lookup_first k t) t).

(** A row below a key row. *)
Definition row_below (k x : gv) : bool := match row_cmp x k with Lt => true | _ => false end.

(** The rows of a table, carried or not. *)
Definition tab_rows (g : gv) : option (list gv) := match g with GA t | GRef _ t => Some t | _ => None end.

(** Two tables hold the same rows (by [row_cmp]). *)
Fixpoint tabs_eqb (x y : list gv) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => match row_cmp a b with Eq => tabs_eqb x' y' | _ => false end
  | _, _ => false
  end.

Definition bs_result (r : option nat) : option gv :=
  match r with Some lo => if in_range (Z.of_nat lo) then Some (GI (Z.of_nat lo)) else None | None => None end.

(** Membership, by the comparison. *)
Definition gmem (cmp : gv -> gv -> comparison) (x : gv) (l : list gv) : bool :=
  existsb (fun y => match cmp x y with Eq => true | _ => false end) l.

(** ** Grouping with a fold per group ([PGroupFold], the fusion pass's
    rewrite 7)

    What GirGen's group code makes of sorted pairs [(K, v)] (as
    [GirProof.gfold] and [GirFuseGroup.rowg]: one row [K ++ [GL vs]] per
    key), each row's values then folded from the right by a step [c] over
    decoded values (the element at slot 0, the accumulator at 1), from the
    constant [z]: the row's last field becomes [GInl acc], or [GInr GU]
    where a step fails (the reader bails there, where the original fold
    did). *)
Definition grow_eqb (a b : gv) : bool :=
  match a, b with
  | GT x, GT y => match decs x, decs y with Some u, Some w => vals_eqb u w | _, _ => false end
  | _, _ => false
  end.

Definition ggstep (p : gv) (acc : list gv) : list gv :=
  match p with
  | GT [k; v] =>
      match acc with
      | [] => [GT [k; GL [v]]]
      | GT [k'; GL vs'] :: rest => if grow_eqb k' k then GT [k'; GL (v :: vs')] :: rest else GT [k; GL [v]] :: acc
      | _ => []
      end
  | _ => []
  end.

Definition ggroup (L : list gv) : list gv := fold_right ggstep [] L.

Definition growg (g : gv) : gv := match g with GT [GT K; vs] => GT (K ++ [vs]) | _ => GU end.

(** A pair whose key is one field that decodes. *)
Definition kdec1 (p : gv) : bool :=
  match p with GT [GT [k]; _] => match dec k with Some _ => true | None => false end | _ => false end.

Definition pgf_step (c : ctree) (acc v : gv) : option gv :=
  match decs [v; acc] with Some vs => match teval vs c with Some r => enc r | None => None end | None => None end.

Fixpoint cfold (c : ctree) (z : value) (vs : list gv) : option gv :=
  match vs with
  | [] => enc z
  | v :: r => match cfold c z r with Some a => pgf_step c a v | None => None end
  end.

Definition grefold (c : ctree) (z : value) (r : gv) : gv :=
  match r with
  | GT [k; GL vs] => GT [k; match cfold c z vs with Some a => GInl a | None => GInr GU end]
  | _ => GU
  end.

(** What [PGroupFold] makes of pairs [l] ([PGroupFoldT] shares it). *)
Definition gfold_sem (c : ctree) (z : value) (l : list gv) : option gv :=
  let s := sort_dedup pair_cmp l in
  if forallb kdec1 s then Some (GL (map (grefold c z) (sort_dedup row_cmp (map growg (ggroup s))))) else None.

(** The pair [((k), (x, y))] of a table row of [n] fields: field [kc] the
    key, fields [v1] and [v2] the value ([PGroupFoldT], the fusion pass's
    rewrite 7 over the table itself). *)
Definition tpair (n kc v1 v2 : nat) (r : gv) : option gv :=
  match r with
  | GT xs =>
      if Nat.eqb (length xs) n then
        match nth_error xs kc, nth_error xs v1, nth_error xs v2 with
        | Some k, Some x, Some y => Some (GT [GT [k]; GT [x; y]])
        | _, _, _ => None
        end
      else None
  | _ => None
  end.

Definition tpairs (n kc v1 v2 : nat) (t : list gv) : option (list gv) := all_some (map (tpair n kc v1 v2) t).

(** ** The closure of a linear rule ([PClosure], the reach pass's primitive)

    What GirGen's semi-naive loop computes for a recursive stratum whose
    only recursive rule is [H(k, z) :- H(k, y), E(y, z)]
    ([GirFuseReach]), by definition: from the table [tab] and the rows
    [del] the previous round added, a round joins [del] with the edges
    [E] ([cl_join]: a row [(k, z)] for each row [(k, y)] of [del], in
    order, and each row [(y', z)] of [E] whose first column equals [y], in
    order), keeps the sorted rows [tab] lacks ([gminus] of [sort_dedup])
    and adds them ([gmerge]); the rounds stop when one adds nothing, after
    at most [n] tests of the condition (the loop's fuel, as [XWhile]
    counts it); [None] past that, or where the loop's code would fail (a
    [del] row not a pair, more rows than [PLen] counts). The edges must be
    pairs that decode, strictly sorted ([PClosure]'s condition): then each
    [y]'s edges are the rows the loop's binary searches find. *)
Definition cl_adj (E : list gv) (y : gv) : list gv :=
  flat_map (fun e => match e with
                     | GT [a; b] =>
                         match dec a, dec y with Some u, Some w => if value_eqb u w then [b] else [] | _, _ => [] end
                     | _ => []
                     end) E.

Definition cl_join (E del : list gv) : list gv :=
  flat_map (fun d => match d with GT [k; y] => map (fun z => GT [k; z]) (cl_adj E y) | _ => [] end) del.

Definition cl_pair (d : gv) : bool := match d with GT [_; _] => true | _ => false end.

(** An edge: a pair whose fields decode. *)
Definition cl_dpair (e : gv) : bool :=
  match e with GT [a; b] => match dec a, dec b with Some _, Some _ => true | _, _ => false end | _ => false end.

Definition cl_edges_ok (E : list gv) : bool :=
  in_range (Z.of_nat (length E)) && forallb cl_dpair E && gsorted row_cmp E.

Fixpoint cl_go (E : list gv) (n : nat) (tab del : list gv) : option (list gv) :=
  match n with
  | O => None
  | S n' =>
      if in_range (Z.of_nat (length del)) && forallb cl_pair del then
        match gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab with
        | [] => match n' with O => None | S _ => Some tab end
        | news => cl_go E n' (gmerge row_cmp tab news) news
        end
      else None
  end.

(** ** Primitives *)

(** A piece of text [PAppend] writes, over its arguments (after the
    accumulator): a constant, a string argument, the decimal of an integer
    argument, the HTML escape of a string argument, or one of two constants
    by a boolean argument. *)
Inductive rpiece : Type :=
| RLit (s : string)
| RStr (a : nat)
| RShow (a : nat)
| REsc (a : nat)
| RIf (a : nat) (t e : string).

Definition piece (args : list gv) (p : rpiece) : option string :=
  match p with
  | RLit s => Some s
  | RStr a => match nth_error args a with Some (GS s) => Some s | _ => None end
  | RShow a => match nth_error args a with Some (GI n) => Some (show_int n) | _ => None end
  | REsc a => match nth_error args a with Some (GS s) => Some (escape s) | _ => None end
  | RIf a t e => match nth_error args a with Some (GB b) => Some (if b then t else e) | _ => None end
  end.

(** The pieces' text, in order. *)
Fixpoint render (args : list gv) (ps : list rpiece) : option string :=
  match ps with
  | [] => Some EmptyString
  | p :: r =>
      match piece args p, render args r with
      | Some x, Some y => Some (String.append x y)
      | _, _ => None
      end
  end.

Inductive prim : Type :=
| PUn (o : unop)            (* the evaluator's operator, on native values *)
| PBin (o : binop)
| PCmp                      (* [value_cmp] as -1, 0, 1 *)
| PSortRows (ts : list ty)  (* rows of these column types, sorted by [vals_cmp], duplicates dropped *)
| PSortPairs (ts : list ty) (t : ty)
                            (* (key row, value) pairs, sorted by key ([vals_cmp]) then value ([value_cmp]) *)
| PMergeRows (ts : list ty) (* [gmerge] of two row lists *)
| PMinusRows (ts : list ty) (* [gminus] of two row lists *)
| PRowEq                    (* equality of two rows *)
| PArr                    (* list -> array *)
| PToList                   (* array -> list *)
| PLen                      (* array length *)
| PGet                      (* array element *)
| PRowEnc (ts : list ty)    (* a fact's arguments (a list of boxed values) -> a native row *)
| PRowDec (ts : list ty)    (* a native row -> a fact's arguments *)
| PInsRows (ts : list ty)   (* a table with rows it does not have, strictly sorted: their [gmerge];
                               the printed code inserts them in place (carried tables only) *)
| PRowCmp (ts : list ty)    (* [row_cmp] of two rows as -1, 0, 1 *)
| PBsearch (n : nat) (upper : bool)
                            (* in a table of [n]-column rows sorted by first column, the number of rows
                               below a key ([gbs], [first_below]) *)
| PRBsearch (ts : list ty)  (* in a sorted table of rows, the number below a row ([gbs], [row_below]) *)
| PTabEq (ts : list ty)     (* whether two tables hold the same rows ([tabs_eqb]) *)
| PLookup (n : nat)         (* a sorted table of [n]-column rows and a key: the rows whose first
                               column is the key ([lookup_rows]) *)
| PArith (t : ctree)        (* an expression of the evaluator over the decoded arguments
                               ([CVar i]: argument [i]), only its result encoded: integer
                               arithmetic whose intermediate values may leave the native range *)
| PAppend (ps : list rpiece)
                            (* a string, then the pieces over the other arguments ([render]):
                               the string builder of the fusion pass (GirFuse) *)
| PGroupFold (ts : list ty) (t : ty) (c : ctree) (z : value)
                            (* pairs [(K, v)] (key of type [ts], value of type [t]) to the
                               group code's rows by key, each row's values folded by [c]
                               from [z] ([grefold]): the fusion pass's rewrite 7 *)
| PGroupFoldT (c : ctree) (z : value) (n kc v1 v2 : nat)
                            (* [PGroupFold] over the pairs [tpair n kc v1 v2] of a table's
                               rows, in table order: rewrite 7 over the table itself
                               (GirFuseTab) *)
| PClosure (ts : list ty).  (* a table, the rows its last round added, edges, the fuel: the
                               table where the semi-naive rounds of H(k, z) :- H(k, y), E(y, z)
                               stop ([cl_go]): the reach pass ([GirFuseReach]) *)

Definition raws (l : list gv) : option (list value) :=
  all_some (map (fun g => match g with GRaw v => Some v | _ => None end) l).

Definition prim_sem (p : prim) (vs : list gv) : option gv :=
  match p, vs with
  | PUn o, [a] =>
      match dec a with
      | Some x => match eval_unop o x with Some r => enc r | None => None end
      | None => None
      end
  | PBin o, [a; b] =>
      match dec a, dec b with
      | Some x, Some y => match eval_binop o x y with Some r => enc r | None => None end
      | _, _ => None
      end
  | PArith t, args =>
      match decs args with
      | Some vs => match teval vs t with Some r => enc r | None => None end
      | None => None
      end
  | PCmp, [a; b] =>
      match dec a, dec b with Some x, Some y => Some (GI (cmp_int (value_cmp x y))) | _, _ => None end
  | PSortRows _, [GL l] => Some (GL (sort_dedup row_cmp l))
  | PSortPairs _ _, [GL l] => Some (GL (sort_dedup pair_cmp l))
  | PMergeRows _, [GL a; GL b] => Some (GL (gmerge row_cmp a b))
  | PMinusRows _, [GL a; GL b] => Some (GL (gminus row_cmp a b))
  | PRowEq, [GT x; GT y] =>
      match decs x, decs y with Some u, Some w => Some (GB (vals_eqb u w)) | _, _ => None end
  | PArr, [GL l] => Some (GA l)
  | PToList, [GA l] => Some (GL l)
  | PToList, [GRef _ l] => Some (GL l)
  | PLen, [GA l] => if in_range (Z.of_nat (length l)) then Some (GI (Z.of_nat (length l))) else None
  | PLen, [GRef _ l] => if in_range (Z.of_nat (length l)) then Some (GI (Z.of_nat (length l))) else None
  | PGet, [GA l; GI i] => if Z.leb 0 i then nth_error l (Z.to_nat i) else None
  | PGet, [GRef _ l; GI i] => if Z.leb 0 i then nth_error l (Z.to_nat i) else None
  | PRowEnc ts, [GL l] =>
      match raws l with
      | Some vs => match row_enc ts vs with Some gs => Some (GT gs) | None => None end
      | None => None
      end
  | PInsRows _, [GA t; GL ins] =>
      if gsorted row_cmp ins && forallb (fun x => negb (gmem row_cmp x t)) ins then Some (GA (gmerge row_cmp t ins))
      else None
  | PInsRows _, [GRef c t; GL ins] =>
      if gsorted row_cmp ins && forallb (fun x => negb (gmem row_cmp x t)) ins then Some (GRef c (gmerge row_cmp t ins))
      else None
  | PRowCmp _, [GT x; GT y] =>
      match decs x, decs y with Some u, Some w => Some (GI (cmp_int (vals_cmp u w))) | _, _ => None end
  | PBsearch _ upper, [tg; k] =>
      match tab_rows tg with Some t => bs_result (gbs bs_fuel (first_below upper k) t 0 (length t)) | None => None end
  | PTabEq _, [a; b] =>
      match tab_rows a, tab_rows b with Some x, Some y => Some (GB (tabs_eqb x y)) | _, _ => None end
  | PLookup _, [tg; k] =>
      match tab_rows tg with
      | Some t => if in_range (Z.of_nat (length t)) then Some (GA (lookup_rows k t)) else None
      | None => None
      end
  | PRBsearch _, [tg; k] =>
      match tab_rows tg with Some t => bs_result (gbs bs_fuel (row_below k) t 0 (length t)) | None => None end
  | PRowDec ts, [GT gs] =>
      match row_dec ts gs with Some vs => Some (GL (map GRaw vs)) | None => None end
  | PAppend ps, GS acc :: args =>
      match render args ps with Some s => Some (GS (String.append acc s)) | None => None end
  | PGroupFold _ _ c z, [GL l] =>
      let s := sort_dedup pair_cmp l in
      if forallb kdec1 s then Some (GL (map (grefold c z) (sort_dedup row_cmp (map growg (ggroup s))))) else None
  | PGroupFoldT c z n kc v1 v2, [tg] =>
      match tab_rows tg with
      | Some t =>
          if in_range (Z.of_nat (length t)) then
            match tpairs n kc v1 v2 t with Some l => gfold_sem c z l | None => None end
          else None
      | None => None
      end
  | PClosure _, [ta; da; ea; GI f] =>
      match tab_rows ta, tab_rows da, tab_rows ea with
      | Some tab, Some del, Some E => if cl_edges_ok E then option_map GA (cl_go E (Z.to_nat f) tab del) else None
      | _, _, _ => None
      end
  | _, _ => None
  end.

(** ** Expressions *)

Inductive ge : Type :=
| XVar (i : nat)                 (* a local, de Bruijn *)
| XGlob (i : nat)                (* a global (a program's earlier definition) *)
| XConst (c : gv)
| XLet (a b : ge)                (* [b] sees [a] as local 0 *)
| XWith (es : list ge) (b : ge)  (* [b] sees exactly the values of [es] as its locals *)
| XIf (c a b : ge)
| XTup (es : list ge)
| XProj (n i : nat) (a : ge)     (* field [i] of a tuple of [n] fields *)
| XInl (a : ge)
| XInr (a : ge)
| XCase (a l r : ge)             (* [l], [r] see the payload as local 0 *)
| XNil
| XCons (h t : ge)
| XFoldR (l i b : ge)            (* List.fold_right; [b] sees the element as 0, the accumulator as 1 *)
| XRange (lo hi i b : ge)        (* b lo (b (lo+1) ... (b (hi-1) i)); [b] sees the index as 0, the accumulator as 1 *)
| XWhile (n s c b : ge)         (* from state [s]: while [c], [s] := [b] (both see the state as 0); at most [n] rounds, then bail *)
| XGLet (a b : ge)               (* [b] sees [a] as one more global *)
| XMatchL (l n c : ge)           (* on a list: [n] if empty, else [c] with the head as 0, the tail as 1 *)
| XPrim (p : prim) (es : list ge)
| XBail.

Fixpoint geval (G rho : list gv) (e : ge) {struct e} : option gv :=
  let evals := fix evals (es : list ge) : option (list gv) :=
    match es with
    | [] => Some []
    | e :: es' => match geval G rho e, evals es' with Some v, Some vs => Some (v :: vs) | _, _ => None end
    end in
  match e with
  | XVar i => nth_error rho i
  | XGlob i => nth_error G i
  | XConst c => Some c
  | XLet a b => match geval G rho a with Some v => geval G (v :: rho) b | None => None end
  | XWith es b => match evals es with Some vs => geval G vs b | None => None end
  | XIf c a b =>
      match geval G rho c with
      | Some (GB true) => geval G rho a
      | Some (GB false) => geval G rho b
      | _ => None
      end
  | XTup es => match evals es with Some vs => Some (GT vs) | None => None end
  | XProj n i a =>
      match geval G rho a with
      | Some (GT l) => if Nat.eqb (length l) n then nth_error l i else None
      | _ => None
      end
  | XInl a => match geval G rho a with Some v => Some (GInl v) | None => None end
  | XInr a => match geval G rho a with Some v => Some (GInr v) | None => None end
  | XCase a l r =>
      match geval G rho a with
      | Some (GInl v) => geval G (v :: rho) l
      | Some (GInr v) => geval G (v :: rho) r
      | _ => None
      end
  | XNil => Some (GL [])
  | XCons h t =>
      match geval G rho h, geval G rho t with
      | Some x, Some (GL l) => Some (GL (x :: l))
      | _, _ => None
      end
  | XFoldR l i b =>
      match geval G rho l, geval G rho i with
      | Some (GL xs), Some vi =>
          (fix go (xs : list gv) : option gv :=
             match xs with
             | [] => Some vi
             | x :: r => match go r with Some acc => geval G (x :: acc :: rho) b | None => None end
             end) xs
      | _, _ => None
      end
  | XRange lo hi i b =>
      match geval G rho lo, geval G rho hi, geval G rho i with
      | Some (GI l), Some (GI h), Some vi =>
          (fix go (k : nat) : option gv :=
             match k with
             | O => Some vi
             | S k' => match go k' with
                       | Some acc => geval G (GI (h - Z.of_nat (S k')) :: acc :: rho) b
                       | None => None
                       end
             end) (Z.to_nat (h - l))
      | _, _, _ => None
      end
  | XWhile n s c b =>
      match geval G rho n, geval G rho s with
      | Some (GI k), Some s0 =>
          (fix go (k : nat) (st : gv) : option gv :=
             match k with
             | O => None
             | S k' =>
                 match geval G (st :: rho) c with
                 | Some (GB true) => match geval G (st :: rho) b with Some st' => go k' st' | None => None end
                 | Some (GB false) => Some st
                 | _ => None
                 end
             end) (Z.to_nat k) s0
      | _, _ => None
      end
  | XGLet a b => match geval G rho a with Some v => geval (G ++ [v]) rho b | None => None end
  | XMatchL l n c =>
      match geval G rho l with
      | Some (GL []) => geval G rho n
      | Some (GL (h :: t)) => geval G (h :: GL t :: rho) c
      | _ => None
      end
  | XPrim p es => match evals es with Some vs => prim_sem p vs | None => None end
  | XBail => None
  end.

(** A program: its inputs are its first globals; each definition sees the
    globals before it; the result sees them all. *)
Record gprog : Type := mk_gprog {
  gp_defs : list ge;
  gp_main : ge
}.

Fixpoint run_defs (G : list gv) (ds : list ge) : option (list gv) :=
  match ds with
  | [] => Some G
  | d :: ds' => match geval G [] d with Some v => run_defs (G ++ [v]) ds' | None => None end
  end.

Definition run_prog (p : gprog) (inputs : list gv) : option gv :=
  match run_defs inputs (gp_defs p) with Some G => geval G [] (gp_main p) | None => None end.

(** ** The evaluation of lists of expressions *)

Fixpoint gevals (G rho : list gv) (es : list ge) : option (list gv) :=
  match es with
  | [] => Some []
  | e :: es' => match geval G rho e, gevals G rho es' with Some v, Some vs => Some (v :: vs) | _, _ => None end
  end.

Ltac evals_gevals :=
  match goal with
  | |- context [?F ?es] =>
      match type of es with
      | list ge =>
          let E := fresh in
          assert (E : forall l, F l = gevals _ _ l)
            by (intros l; induction l as [|a l IHl]; [reflexivity | cbn; rewrite IHl; reflexivity]);
          rewrite E; clear E
      end
  end.

Lemma geval_with : forall G rho es b,
  geval G rho (XWith es b) = match gevals G rho es with Some vs => geval G vs b | None => None end.
Proof. intros. cbn [geval]. evals_gevals. reflexivity. Qed.

Lemma geval_tup : forall G rho es,
  geval G rho (XTup es) = match gevals G rho es with Some vs => Some (GT vs) | None => None end.
Proof. intros. cbn [geval]. evals_gevals. reflexivity. Qed.

Lemma geval_prim : forall G rho p es,
  geval G rho (XPrim p es) = match gevals G rho es with Some vs => prim_sem p vs | None => None end.
Proof. intros. cbn [geval]. evals_gevals. reflexivity. Qed.

(** The searches on a table and a key (stated, so proofs need not reduce
    [prim_sem]). *)
Lemma prim_bsearch : forall n u tg k, prim_sem (PBsearch n u) [tg; k] =
  match tab_rows tg with Some t => bs_result (gbs bs_fuel (first_below u k) t 0 (length t)) | None => None end.
Proof. reflexivity. Qed.

Lemma prim_rbsearch : forall ts tg k, prim_sem (PRBsearch ts) [tg; k] =
  match tab_rows tg with Some t => bs_result (gbs bs_fuel (row_below k) t 0 (length t)) | None => None end.
Proof. reflexivity. Qed.

Lemma prim_lookup : forall n tg k, prim_sem (PLookup n) [tg; k] =
  match tab_rows tg with
  | Some t => if in_range (Z.of_nat (length t)) then Some (GA (lookup_rows k t)) else None
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma prim_bsearch_GA : forall n u t k, prim_sem (PBsearch n u) [GA t; k] = bs_result (gbs bs_fuel (first_below u k) t 0 (length t)).
Proof. reflexivity. Qed.

Lemma prim_rbsearch_GA : forall ts t k, prim_sem (PRBsearch ts) [GA t; k] = bs_result (gbs bs_fuel (row_below k) t 0 (length t)).
Proof. reflexivity. Qed.

(** [XRange] as a right fold over a list of indices. *)
Definition range_go (G rho : list gv) (b : ge) (h : Z) (vi : gv) : nat -> option gv :=
  fix go (k : nat) : option gv :=
    match k with
    | O => Some vi
    | S k' => match go k' with
              | Some acc => geval G (GI (h - Z.of_nat (S k')) :: acc :: rho) b
              | None => None
              end
    end.

Lemma geval_range : forall G rho lo hi i b,
  geval G rho (XRange lo hi i b) =
  match geval G rho lo, geval G rho hi, geval G rho i with
  | Some (GI l), Some (GI h), Some vi => range_go G rho b h vi (Z.to_nat (h - l))
  | _, _, _ => None
  end.
Proof. reflexivity. Qed.

Definition foldr_go (G rho : list gv) (b : ge) (vi : gv) : list gv -> option gv :=
  fix go (xs : list gv) : option gv :=
    match xs with
    | [] => Some vi
    | x :: r => match go r with Some acc => geval G (x :: acc :: rho) b | None => None end
    end.

Lemma geval_foldr : forall G rho l i b,
  geval G rho (XFoldR l i b) =
  match geval G rho l, geval G rho i with
  | Some (GL xs), Some vi => foldr_go G rho b vi xs
  | _, _ => None
  end.
Proof. reflexivity. Qed.

(** ** Decoding *)

Lemma dec_gl : forall l, dec (GL l) =
  match decs l with Some vs => Some (list_to_value vs) | None => None end.
Proof.
  induction l as [|h t IH]; [reflexivity |].
  transitivity (match dec h, dec (GL t) with Some x, Some y => Some (VCons x y) | _, _ => None end); [reflexivity |].
  rewrite IH. unfold decs. cbn [map all_some]. destruct (dec h); [| reflexivity].
  destruct (all_some (map dec t)); reflexivity.
Qed.

Lemma enc_dec : forall v g, enc v = Some g -> dec g = Some v.
Proof.
  induction v as [| b | z | s | a IHa b IHb | a IHa | a IHa | | h IHh t IHt]; intros g H; cbn [enc] in H.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - destruct (in_range z); [injection H as <-; reflexivity | discriminate].
  - injection H as <-. reflexivity.
  - destruct (enc a) as [x|] eqn:Ea; [| discriminate]. destruct (enc b) as [y|] eqn:Eb; [| discriminate].
    injection H as <-. cbn. rewrite (IHa x eq_refl), (IHb y eq_refl). reflexivity.
  - destruct (enc a) as [x|] eqn:Ea; [| discriminate]. injection H as <-. cbn. rewrite (IHa x eq_refl). reflexivity.
  - destruct (enc a) as [x|] eqn:Ea; [| discriminate]. injection H as <-. cbn. rewrite (IHa x eq_refl). reflexivity.
  - injection H as <-. reflexivity.
  - destruct (enc h) as [x|] eqn:Eh; [| discriminate]. destruct (enc t) as [[]|] eqn:Et; try discriminate.
    injection H as <-. specialize (IHt _ eq_refl). specialize (IHh _ eq_refl).
    rewrite dec_gl in *. cbn [decs map all_some]. rewrite IHh. fold (decs l).
    destruct (decs l) as [vs|]; [| discriminate]. injection IHt as <-. reflexivity.
Qed.

Lemma enc_ty_dec : forall v t g, enc_ty t v = Some g -> dec g = Some v.
Proof.
  induction v as [| b | z | s | a IHa b IHb | a IHa | a IHa | | h IHh tl IHt]; intros t g H;
    destruct t as [| | | | ta tb | ta tb | te]; cbn [enc_ty] in H; try discriminate.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - destruct (in_range z); [injection H as <-; reflexivity | discriminate].
  - injection H as <-. reflexivity.
  - destruct (enc_ty ta a) as [x|] eqn:Ea; [| discriminate]. destruct (enc_ty tb b) as [y|] eqn:Eb; [| discriminate].
    injection H as <-. cbn. rewrite (IHa _ _ Ea), (IHb _ _ Eb). reflexivity.
  - destruct (enc_ty ta a) as [x|] eqn:Ea; [| discriminate]. injection H as <-. cbn. rewrite (IHa _ _ Ea). reflexivity.
  - destruct (enc_ty tb a) as [x|] eqn:Ea; [| discriminate]. injection H as <-. cbn. rewrite (IHa _ _ Ea). reflexivity.
  - injection H as <-. reflexivity.
  - destruct (enc_ty te h) as [x|] eqn:Eh; [| discriminate].
    destruct (enc_ty (TList te) tl) as [[]|] eqn:Et; try discriminate.
    injection H as <-. specialize (IHt _ _ Et). specialize (IHh _ _ Eh).
    rewrite dec_gl in *. cbn [decs map all_some]. rewrite IHh. fold (decs l).
    destruct (decs l) as [vs|]; [| discriminate]. injection IHt as <-. reflexivity.
Qed.
