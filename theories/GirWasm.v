(** * GIR to WasmSub: types, memory layout, primitives' interface, compiler

    ** Types

    GIR is untyped; the layout of a value depends on its type, so the
    compiler first gives every expression a type [gty] and refuses the
    program when it cannot. Types are synthesized bottom-up; what has no
    type of its own ([XNil], [XInl a], [XBail], an empty list constant) gets
    the least type, with [YBot] where it does not say ([YL YBot],
    [YSum ta YBot], [YBot]). [YBot] holds no value, so [YL YBot] holds only
    the empty list, [YSum ta YBot] only [GInl]s: a value of a type also has
    every type above it ([join]), with the same representation. Branches
    and loop accumulators take the join of their types (a loop's
    accumulator type is iterated to a fixpoint a few times). There is no
    separate trusted checker: the types are part of the compiler, and the
    simulation theorem ([GirWasmProof]) states the representation at the
    synthesized type, which implies the typing ([rflat_ty]).

    - [YI]: integers, in [Gir.in_range]. [YB], [YU], [YS]: booleans, unit,
      strings. [YT ts]: tuples (rows) of these field types. [YSum a b].
      [YL t]: GIR lists. [YA t]: arrays. [YRef t]: carried tables.
    - [YRaw tys]: a fact's boxed arguments as GIR has them at the boundary
      ([GL (map GRaw vs)]) whose [row_enc tys] succeeds; laid out as the
      native row ([YT (map ty_gty tys)]) it encodes to, so [PRowEnc] and
      [PRowDec] cost nothing.

    ** Layout

    A value of type [t] is held in Wasm locals and on the operand stack as
    [flat t] values, and inline in memory in [msize t] bytes:

    | type        | flat (stack, locals, params) | inline in memory (msize)       |
    |-------------|------------------------------|--------------------------------|
    | YU          | (nothing)                    | 0 bytes                        |
    | YB          | i32 0/1                      | i32, 4 bytes                   |
    | YI          | i64                          | i64, 8 bytes                   |
    | YS          | i32 ptr, i32 len             | ptr, len: 8 bytes              |
    | YT ts       | i32 ptr to the inline record | the fields inline, in order    |
    | YRaw tys    | i32 ptr to the inline record | as YT (map ty_gty tys)         |
    | YSum a b    | i32 ptr to a sum block       | the pointer, 4 bytes           |
    | YL t        | i32 ptr to a cell, 0 for nil | the pointer, 4 bytes           |
    | YA t        | i32 ptr, i32 count           | ptr, count: 8 bytes            |
    | YRef t      | i32 ptr to the table header  | the pointer, 4 bytes           |
    | YBot        | (nothing)                    | 0 bytes                        |

    - Integers are little-endian two's complement (GIR's are in
      [-2^62, 2^62-1]); a string's bytes are [len] bytes at [ptr], never
      written after they are made.
    - A record (tuple) has its fields one after the other with no padding;
      field [i] is at the sum of the [msize] of the fields before it.
    - A sum block: an i32 tag (0 for [GInl], 1 for [GInr]) then the payload
      inline at offset 4.
    - A list cell: the i32 pointer to the next cell (0 at the end) at offset
      0, then the element inline at offset 4. Cells are never written after
      they are made.
    - An array: its [count] elements inline, one after the other, from
      [ptr] ([msize] bytes apart).
    - A table header ([YRef]), at [tab_hdr loc] for carried table [loc]: i32
      ptr, i32 count, i32 capacity; rows as an array at ptr. A fourth i32
      (offset 12) is scratch of the carried step: the lowest row index an
      in-place insertion wrote during the step ([keep_tab]).

    Memory: bytes [0, 8) are never used (so 0 is no cell); constants and
    everything a tick makes are allocated from a bump arena whose top is
    global 0 ([hp], i32); nothing below the top is written after it is
    made (only the carried tables' rows and headers, by the in-place
    insertion). Allocation is function 0, [alloc (n : i32) -> i32]: the old
    top, after raising it by [n] and growing the memory as needed (a trap
    when the memory cannot grow).

    ** Primitives

    A [prim] the compiler does not compile inline is a call to a module
    function given by a [prim_lib] ([pl_inst p ats]: for primitive [p] on
    arguments of types [ats], the result type and the function, whose
    parameters are the arguments' flat values in order and whose results are
    the result's flat values). The module's functions are: [alloc] (index
    0), the library's own functions [pl_funcs] (indices 1 ..), the instances
    the program uses, then the compiled entry points. A library function or
    instance may call [alloc] and [pl_funcs] by those indices. What each
    instance must satisfy is [inst_ok]: a normal return gives
    [prim_sem p args] in the layout, writes nothing below the arena top it
    was called with, and lowers no top; and it terminates when [prim_sem]
    has a value.

    This file depends on Stdlib, the language's own theories, and
    [WasmSub]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require String Ascii.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Types *)

Inductive gty : Type :=
| YBot
| YU
| YB
| YI
| YS
| YT (ts : list gty)
| YSum (a b : gty)
| YL (t : gty)
| YA (t : gty)
| YV (t : gty)
| YRef (t : gty)
| YRaw (tys : list ty).

Fixpoint ty_gty (t : ty) : gty :=
  match t with
  | TUnit => YU
  | TBool => YB
  | TInt => YI
  | TStr => YS
  | TProd a b => YT [ty_gty a; ty_gty b]
  | TSum a b => YSum (ty_gty a) (ty_gty b)
  | TList a => YL (ty_gty a)
  end.

Fixpoint tys_eqb (a b : list ty) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => ty_eqb x y && tys_eqb a' b'
  | _, _ => false
  end.

(** Pointwise, by [j]. *)
Fixpoint join_list (j : gty -> gty -> option gty) (xs ys : list gty) : option (list gty) :=
  match xs, ys with
  | [], [] => Some []
  | x :: xs', y :: ys' =>
      match j x y, join_list j xs' ys' with Some z, Some zs => Some (z :: zs) | _, _ => None end
  | _, _ => None
  end.

Fixpoint eqb_list (e : gty -> gty -> bool) (xs ys : list gty) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => e x y && eqb_list e xs' ys'
  | _, _ => false
  end.

Fixpoint gty_eqb (a b : gty) {struct a} : bool :=
  match a, b with
  | YBot, YBot | YU, YU | YB, YB | YI, YI | YS, YS => true
  | YT xs, YT ys => eqb_list gty_eqb xs ys
  | YSum a1 b1, YSum a2 b2 => gty_eqb a1 a2 && gty_eqb b1 b2
  | YL x, YL y | YA x, YA y | YV x, YV y | YRef x, YRef y => gty_eqb x y
  | YRaw x, YRaw y => tys_eqb x y
  | _, _ => false
  end.

(** The least type above both, if any. *)
Fixpoint join (a b : gty) {struct a} : option gty :=
  match a, b with
  | YBot, _ => Some b
  | _, YBot => Some a
  | YU, YU => Some YU
  | YB, YB => Some YB
  | YI, YI => Some YI
  | YS, YS => Some YS
  | YT xs, YT ys => option_map YT (join_list join xs ys)
  | YSum a1 b1, YSum a2 b2 =>
      match join a1 a2, join b1 b2 with Some x, Some y => Some (YSum x y) | _, _ => None end
  | YL x, YL y => option_map YL (join x y)
  | YA x, YA y => option_map YA (join x y)
  | YV x, YV y => option_map YV (join x y)
  | YRef x, YRef y => if gty_eqb x y then Some a else None
  | YRaw x, YRaw y => if tys_eqb x y then Some a else None
  | _, _ => None
  end.

(** The type of a value of either branch: [join], or an array where one
    branch is a carried table and the other an array ([coerce] makes the
    table an array view: its rows' ptr and count from its header). *)
Definition jc (a b : gty) : option gty :=
  match a, b with
  | YRef x, YA y | YA y, YRef x => option_map YA (join x y)
  | _, _ => join a b
  end.

(** [a] is below [b]. *)
Definition sub (a b : gty) : bool :=
  match join a b with Some c => gty_eqb c b | None => false end.

(** ** Layout *)

(** [off] rounded up to a multiple of [k] ([WasmCodec.wc_up]). *)
Definition up (k off : N) : N := ((off + (k - 1)) / k * k)%N.

(** The alignment of an ol type's native value inline ([WasmCodec.t_align]
    on the flat ones). *)
Definition talign (t : ty) : N :=
  match t with TInt => 8 | TBool | TStr => 4 | TUnit => 1 | TProd _ _ => 8 | TSum _ _ | TList _ => 4 end%N.

(** The inline size of an ol type's native value ([msize (ty_gty t)]). *)
Fixpoint msize_ty (t : ty) : N :=
  match t with
  | TUnit => 0
  | TBool => 4
  | TInt | TStr => 8
  | TProd a b => up 8 (up (talign b) (msize_ty a) + msize_ty b)
  | TSum _ _ | TList _ => 4
  end%N.

(** Where a row of ol types ends, from offset [off] ([WasmCodec.cols_end]). *)
Definition ty_end (tys : list ty) (off : N) : N :=
  fold_left (fun o t => up (talign t) o + msize_ty t)%N tys off.

Definition galign (t : gty) : N :=
  match t with
  | YBot | YU => 1
  | YI | YT _ | YRaw _ => 8
  | _ => 4
  end%N.

Fixpoint msize (t : gty) : N :=
  match t with
  | YBot | YU => 0
  | YB => 4
  | YI => 8
  | YS => 8
  | YT ts => up 8 (fold_left (fun o x => up (galign x) o + msize x)%N ts 0%N)
  | YSum _ _ => 4
  | YL _ => 4
  | YA _ | YV _ => 8
  | YRef _ => 4
  | YRaw tys => up 8 (ty_end tys 0)
  end.

Definition flat (t : gty) : list vt :=
  match t with
  | YBot | YU => []
  | YB => [I32]
  | YI => [I64]
  | YS | YA _ | YV _ => [I32; I32]
  | YT _ | YRaw _ | YSum _ _ | YL _ | YRef _ => [I32]
  end.

(** Field offsets of a record from [off]: each field aligned. *)
Fixpoint offsets (off : N) (ts : list gty) : list N :=
  match ts with
  | [] => []
  | t :: ts' => up (galign t) off :: offsets (up (galign t) off + msize t)%N ts'
  end.

(** Where a sum block's payload and a list cell's element start. *)
Definition payload : N := 8%N.

(** The header of carried table [loc]. *)
Definition tab_base : N := 8%N.
Definition tab_hdr (loc : nat) : N := (tab_base + 16 * N.of_nat loc)%N.

(** ** Memory reads *)

(** The unsigned little-endian number of [k] bytes at [a]. *)
Definition ld (m : N -> byte) (a : N) (k : nat) : Z := le_Z (read_bytes m a k).

Definition ldN (m : N -> byte) (a : N) : N := Z.to_N (ld m a 4).

(** [k] bytes from [a] are below [lim]. *)
Definition inb (lim a k : N) : Prop := (a + k <= lim)%N.

Definition str_bytes (s : String.string) : list byte := map Ascii.byte_of_ascii (String.list_ascii_of_string s).

(** The bytes of [s] at [p]. *)
Definition str_at (m : N -> byte) (lim p : N) (s : String.string) : Prop :=
  inb lim p (N.of_nat (String.length s)) /\ read_bytes m p (String.length s) = str_bytes s.

(** ** Representation

    [rmem m lim t a v]: [v] is stored inline at [a] as a [t]; every byte it
    reads is below [lim]. The helpers take the element predicate as an
    argument, so that the one fixpoint on the type covers them. *)

(** List cells from [p]. *)
Fixpoint cells (R : N -> gv -> Prop) (m : N -> byte) (lim p : N) (l : list gv) : Prop :=
  match l with
  | [] => p = 0%N
  | x :: r => p <> 0%N /\ inb lim p payload /\ R (p + payload)%N x /\ cells R m lim (ldN m p) r
  end.

(** Elements one after another from [p], [sz] bytes apart. *)
Fixpoint elems (R : N -> gv -> Prop) (sz p : N) (l : list gv) : Prop :=
  match l with
  | [] => True
  | x :: r => R p x /\ elems R sz (p + sz)%N r
  end.

(** Record fields of the record at [b], from offset [off], each by its type,
    aligned. *)
Fixpoint flds (R : gty -> N -> gv -> Prop) (ts : list gty) (b off : N) (l : list gv) : Prop :=
  match ts, l with
  | [], [] => True
  | t :: ts', x :: l' => R t (b + up (galign t) off)%N x /\ flds R ts' b (up (galign t) off + msize t)%N l'
  | _, _ => False
  end.

(** A sum block at [p]. *)
Definition sumb (Ra Rb : N -> gv -> Prop) (m : N -> byte) (lim p : N) (v : gv) : Prop :=
  inb lim p payload /\
  match v with
  | GInl x => ld m p 4 = 0 /\ Ra (p + payload)%N x
  | GInr x => ld m p 4 = 1 /\ Rb (p + payload)%N x
  | _ => False
  end.

(** An array of [l] at [p]; its count [c] is a u32 even when elements
    take no space. *)
Definition arr (R : N -> gv -> Prop) (sz : N) (lim p : N) (c : Z) (l : list gv) : Prop :=
  (c = Z.of_nat (length l) /\ c < 2 ^ 32) /\ inb lim p (sz * N.of_nat (length l))%N /\ elems R sz p l.

(** A table header at [h]: rows' ptr, count, capacity. *)
Definition hdr (R : N -> gv -> Prop) (sz : N) (m : N -> byte) (lim h : N) (v : gv) : Prop :=
  match v with
  | GRef loc l =>
      h = tab_hdr loc /\ inb lim h 12 /\ (Z.of_nat (length l) <= ld m (h + 8)%N 4) /\
      inb lim (ldN m h) (sz * Z.to_N (ld m (h + 8)%N 4))%N /\
      arr R sz lim (ldN m h) (ld m (h + 4)%N 4) l
  | _ => False
  end.

(** A value of an ol type, as [enc_ty] makes it, inline. *)
Fixpoint rmem_ty (m : N -> byte) (lim : N) (t : ty) (a : N) (v : gv) {struct t} : Prop :=
  match t, v with
  | TUnit, GU => True
  | TBool, GB b => inb lim a 4 /\ ld m a 4 = (if b then 1 else 0)
  | TInt, GI n => in_range n = true /\ inb lim a 8 /\ ld m a 8 = wrap I64 n
  | TStr, GS s => inb lim a 8 /\ str_at m lim (ldN m a) s /\ ld m (a + 4)%N 4 = Z.of_nat (String.length s)
  | TProd ta tb, GT [x; y] =>
      rmem_ty m lim ta a x /\ rmem_ty m lim tb (a + up (talign tb) (msize_ty ta))%N y
  | TSum ta tb, (GInl _ | GInr _) =>
      inb lim a 4 /\ sumb (rmem_ty m lim ta) (rmem_ty m lim tb) m lim (ldN m a) v
  | TList te, GL l => inb lim a 4 /\ cells (rmem_ty m lim te) m lim (ldN m a) l
  | _, _ => False
  end.

(** A row of ol types at [b] from offset [off] ([WasmCodec]'s row layout on
    flat columns). *)
Fixpoint flds_ty (m : N -> byte) (lim : N) (tys : list ty) (b off : N) (l : list gv) : Prop :=
  match tys, l with
  | [], [] => True
  | t :: ts', x :: l' =>
      rmem_ty m lim t (b + up (talign t) off)%N x /\ flds_ty m lim ts' b (up (talign t) off + msize_ty t)%N l'
  | _, _ => False
  end.

(** The boxed arguments [l] encode, by [tys], to the native row [gs]. *)
Definition raw_row (tys : list ty) (l gs : list gv) : Prop :=
  exists vs, raws l = Some vs /\ row_enc tys vs = Some gs.

Fixpoint rmem (m : N -> byte) (lim : N) (t : gty) (a : N) (v : gv) {struct t} : Prop :=
  match t, v with
  | YU, GU => True
  | YB, GB b => inb lim a 4 /\ ld m a 4 = (if b then 1 else 0)
  | YI, GI n => in_range n = true /\ inb lim a 8 /\ ld m a 8 = wrap I64 n
  | YS, GS s => inb lim a 8 /\ str_at m lim (ldN m a) s /\ ld m (a + 4)%N 4 = Z.of_nat (String.length s)
  | YT ts, GT l => flds (rmem m lim) ts a 0 l
  | YRaw tys, GL l => exists gs, raw_row tys l gs /\ flds_ty m lim tys a 0 gs
  | YSum ta tb, (GInl _ | GInr _) => inb lim a 4 /\ sumb (rmem m lim ta) (rmem m lim tb) m lim (ldN m a) v
  | YL te, GL l => inb lim a 4 /\ cells (rmem m lim te) m lim (ldN m a) l
  | YA te, (GA l | GRef _ l) => inb lim a 8 /\ arr (rmem m lim te) (msize te) lim (ldN m a) (ld m (a + 4)%N 4) l
  | YV te, GL l => inb lim a 8 /\ arr (rmem m lim te) (msize te) lim (ldN m a) (ld m (a + 4)%N 4) l
  | YRef te, GRef _ _ => inb lim a 4 /\ hdr (rmem m lim te) (msize te) m lim (ldN m a) v
  | _, _ => False
  end.

(** [v] as the flat values [ws] of type [t]. *)
Definition rflat (m : N -> byte) (lim : N) (t : gty) (ws : list val) (v : gv) : Prop :=
  match t, ws, v with
  | YU, [], GU => True
  | YB, [V32 z], GB b => z = (if b then 1 else 0)
  | YI, [V64 z], GI n => in_range n = true /\ z = wrap I64 n
  | YS, [V32 p; V32 n], GS s =>
      0 <= p < 2 ^ 32 /\ n = Z.of_nat (String.length s) /\ str_at m lim (Z.to_N p) s
  | YT ts, [V32 p], GT l => 0 <= p < 2 ^ 32 /\ flds (rmem m lim) ts (Z.to_N p) 0 l
  | YRaw tys, [V32 p], GL l => 0 <= p < 2 ^ 32 /\ exists gs, raw_row tys l gs /\ flds_ty m lim tys (Z.to_N p) 0 gs
  | YSum ta tb, [V32 p], (GInl _ | GInr _) =>
      0 <= p < 2 ^ 32 /\ sumb (rmem m lim ta) (rmem m lim tb) m lim (Z.to_N p) v
  | YL te, [V32 p], GL l => 0 <= p < 2 ^ 32 /\ cells (rmem m lim te) m lim (Z.to_N p) l
  | YA te, [V32 p; V32 c], (GA l | GRef _ l) => 0 <= p < 2 ^ 32 /\ 0 <= c < 2 ^ 32 /\ arr (rmem m lim te) (msize te) lim (Z.to_N p) c l
  | YV te, [V32 p; V32 c], GL l => 0 <= p < 2 ^ 32 /\ 0 <= c < 2 ^ 32 /\ arr (rmem m lim te) (msize te) lim (Z.to_N p) c l
  | YRef te, [V32 p], GRef _ _ => 0 <= p < 2 ^ 32 /\ hdr (rmem m lim te) (msize te) m lim (Z.to_N p) v
  | _, _, _ => False
  end.

(** A list of values, by their types. *)
Fixpoint rflats (m : N -> byte) (lim : N) (ts : list gty) (ws : list val) (vs : list gv) : Prop :=
  match ts, vs with
  | [], [] => ws = []
  | t :: ts', v :: vs' =>
      rflat m lim t (firstn (length (flat t)) ws) v /\ rflats m lim ts' (skipn (length (flat t)) ws) vs'
  | _, _ => False
  end.

(** ** The arena *)

(** Where the arena starts: past the carried tables' headers ([nt] of them). *)
Definition heap_base (nt : nat) : N := (tab_hdr nt + 8)%N.

(** The arena's top is global 0, inside the memory, below 2^32; the memory
    has at most [max_pages] pages. *)
Definition arena (g : list val) (m : mem) (hp : N) : Prop :=
  exists g', g = V32 (Z.of_N hp) :: g' /\ (hp <= mem_size m)%N /\ (8 <= hp)%N /\ (hp < 2 ^ 32)%N /\
             (mem_pages m <= max_pages)%N.

(** [m'] has the bytes of [m] below [lim]. *)
Definition same_below (lim : N) (m m' : N -> byte) : Prop := forall x, (x < lim)%N -> m' x = m x.

(** ** Primitives *)

Record prim_lib : Type := mk_prim_lib {
  pl_funcs : list func;
  pl_inst : prim -> list gty -> option (gty * func)
}.

(** The functions every module starts with. *)
Definition lib_prefix (alloc : func) (L : prim_lib) (M : wmodule) : Prop :=
  exists rest, wm_funcs M = alloc :: pl_funcs L ++ rest.

(** What the outcome [o] of a call made from state [s] with [st] below its
    arguments must be: a normal return leaves the results [res] (first
    result deepest) on [st], keeps the caller's locals and every global but
    the arena top, keeps every byte below the old top [hp], raises the top
    to some [hp' >= hp], and lays out [r]'s value at type [rt] below [hp'];
    a trap or running out of fuel is allowed. *)
Definition call_spec (o : outcome) (s : state) (st : list val) (hp : N) (rt : gty) (r : option gv) : Prop :=
  match o with
  | ONormal s' st' =>
      exists v hp' res, r = Some v /\ st' = rev res ++ st /\ s_locals s' = s_locals s /\
        tl (s_globals s') = tl (s_globals s) /\
        arena (s_globals s') (s_mem s') hp' /\ (hp <= hp')%N /\
        same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) /\
        rflat (mem_bytes (s_mem s')) hp' rt res v
  | OTrap | OOutOfFuel => True
  | _ => False
  end.

(** The obligation on an instance [f] of primitive [p] on argument types
    [ats], stated as WasmPrims states its theorems: in any module whose
    functions start with [alloc] and the library, where [f] is function
    [k], a call from any state [s] whose arena top is [hp], with the
    arguments [ws] (first argument deepest) on the stack laid out below
    [hp] for the values [vs], gives [prim_sem p vs] at the result type (or
    traps, or runs out of fuel); and with enough fuel it does not run out
    when [prim_sem p vs] has a value. *)
Definition inst_ok (alloc : func) (L : prim_lib) (p : prim) (ats : list gty) (rt : gty) (f : func) : Prop :=
  fn_params f = flat_map flat ats /\ fn_results f = flat rt /\
  forall M k s st hp ws vs,
    lib_prefix alloc L M -> nth_error (wm_funcs M) k = Some f ->
    arena (s_globals s) (s_mem s) hp -> rflats (mem_bytes (s_mem s)) hp ats ws vs ->
    (forall F, call_spec (step M (exec F M) (ICall k) s (rev ws ++ st)) s st hp rt (prim_sem p vs)) /\
    (forall v, prim_sem p vs = Some v -> exists F, step M (exec F M) (ICall k) s (rev ws ++ st) <> OOutOfFuel).

Definition lib_ok (alloc : func) (L : prim_lib) : Prop :=
  forall p ats rt f, pl_inst L p ats = Some (rt, f) -> inst_ok alloc L p ats rt f.

(** ** The primitives' result types

    The type of [prim_sem p args] for arguments of types [ats], when it has
    one: what a library instance for [p] on [ats] returns (an instance
    whose result type is another cannot meet [inst_ok] but on arguments that
    never occur). The compiler does not rely on this function: the library
    gives each instance's result type. *)
Definition is_tab (t : gty) : option gty :=
  match t with YA x | YRef x => Some x | _ => None end.

Definition prim_rt (p : prim) (ats : list gty) : option gty :=
  match p, ats with
  | PUn o, [t] =>
      match o, t with
      | ONot, YB => Some YB
      | ONeg, YI => Some YI
      | (OStrLen | OCharLen | OParseInt), YS => Some YI
      | (OShow | OFromByte), YI => Some YS
      | (OEscape | OLower | OUpper), YS => Some YS
      | OJoin, (YL YS | YL YBot) => Some YS
      | OChars, YS => Some (YL YS)
      | ORev, YL x => Some (YL x)
      | _, _ => None
      end
  | PBin o, [a; b] =>
      match o, a, b with
      | (OAdd | OSub | OMul | ODiv | OMod), YI, YI => Some YI
      | (OLt | OLe), YI, YI => Some YB
      | OEq, _, _ => if gty_eqb a b then Some YB else None
      | (OAnd | OOr), YB, YB => Some YB
      | OConcat, YS, YS => Some YS
      | OPrefix, YS, YS => Some YB
      | (OSlice | OSliceChars), YS, YT [YI; YI] => Some YS
      | OByte, YS, YI => Some YI
      | OFind, YS, YT [YS; YI] => Some YI
      | OSplit, YS, YS => Some (YL YS)
      | ORepeat, YS, YI => Some YS
      | _, _, _ => None
      end
  | PCmp, [a; b] => if gty_eqb a b then Some YI else None
  | (PSortRows _ | PSortPairs _ _), [YL r] => Some (YL r)
  | (PMergeRows _ | PMinusRows _), [YL a; YL b] => option_map YL (join a b)
  | PRowEq, [a; b] => Some YB
  | PArr, [YL x] => Some (YA x)
  | PArr, [YV x] => Some (YA x)
  | PToList, [t] => option_map YL (is_tab t)
  | PLen, [t] => option_map (fun _ => YI) (is_tab t)
  | PGet, [t; YI] => is_tab t
  | PInsRows _, [t; YL _] => option_map (fun _ => t) (is_tab t)
  | PRowCmp _, [_; _] => Some YI
  | (PBsearch _ _ | PRBsearch _), [t; _] => option_map (fun _ => YI) (is_tab t)
  | PTabEq _, [a; b] => match is_tab a, is_tab b with Some _, Some _ => Some YB | _, _ => None end
  | PLookup _, [t; _] => option_map YA (is_tab t)
  | PArith _, _ => if forallb (gty_eqb YI) ats then Some YI else None
  | PAppend _, YS :: _ => Some YS
  (* the fusion pass's rewrite 7, for the integer sum it makes ([GirFuseFold]) *)
  | PGroupFold _ _ (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt _), [YL (YT [YT kts; _])] =>
      Some (YL (YT (kts ++ [YSum YI YU])))
  (* the same over a table's rows ([GirFuseTab]) *)
  | PGroupFoldT (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt _) _ kc _ _, [t] =>
      match is_tab t with
      | Some (YT cols) => option_map (fun kt => YL (YT [kt; YSum YI YU])) (nth_error cols kc)
      | _ => None
      end
  (* the reach pass's closure ([GirFuseReach]): the table's type *)
  | PClosure _, [YA r; _; _; YI] => Some (YA r)
  | _, _ => None
  end.

(** ** The allocator (function 0)

    [alloc (n : i32) -> i32]: the arena top [hp] (global 0) before; the top
    becomes [hp + n], growing the memory when it passes the end; a trap
    when that is [2^32] or more or the memory cannot grow. Sizes are
    computed in i64 so nothing wraps. Locals: 0 = n, 1 = new top, 2 = the
    memory's size in bytes (both i64). *)
Definition alloc_body : list instr :=
  [IGlobalGet 0; IExtendU; ILocalGet 0; IExtendU; IBin I64 BAdd; ILocalSet 1;
   ILocalGet 1; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
   IMemSize; IExtendU; IConst I64 65536; IBin I64 BMul; ILocalSet 2;
   ILocalGet 1; ILocalGet 2; IRel I64 RGtU;
   IIf None
     [ILocalGet 1; ILocalGet 2; IBin I64 BSub; IConst I64 65535; IBin I64 BAdd;
      IConst I64 65536; IBin I64 BDivU; IWrap; IMemGrow;
      IConst I32 (-1); IRel I32 REq; IIf None [IUnreachable] []]
     [];
   IGlobalGet 0;
   ILocalGet 1; IWrap; IGlobalSet 0].

Definition alloc : func := mk_func [I32] [I32] [I64; I64] alloc_body.

(** ** Code fragments *)

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

Definition get_vars (k n : nat) : list instr := map ILocalGet (List.seq k n).

(** Pops [n] values into locals [k .. k+n-1] (the last one is on top). *)
Definition set_vars (k n : nat) : list instr := map ILocalSet (rev (List.seq k n)).

Definition nflat (t : gty) : nat := length (flat t).

(** A table's header on the stack as an array view (ptr, count) when [t]
    is the array type its branch joins to; local [k] is scratch. *)
Definition coerce (a t : gty) (k : nat) : list instr :=
  match a, t with
  | YRef _, YA _ => [ILocalSet k; ILocalGet k; ILoad I32 None 0; ILocalGet k; ILoad I32 None 4]
  | _, _ => []
  end.

(** Pushes the value of type [t] stored inline at (local [kp]) + [off]. *)
Definition load_at (kp : nat) (off : N) (t : gty) : list instr :=
  match t with
  | YBot | YU => []
  | YB => [ILocalGet kp; ILoad I32 None off]
  | YI => [ILocalGet kp; ILoad I64 None off]
  | YS | YA _ | YV _ => [ILocalGet kp; ILoad I32 None off; ILocalGet kp; ILoad I32 None (off + 4)]
  | YT _ | YRaw _ => [ILocalGet kp; IConst I32 (Z.of_N off); IBin I32 BAdd]
  | YSum _ _ | YL _ | YRef _ => [ILocalGet kp; ILoad I32 None off]
  end.

(** Stores the value of type [t] held in locals [k ..] inline at (local
    [kp]) + [off]. *)
Definition store_at (kp : nat) (off : N) (t : gty) (k : nat) : list instr :=
  match t with
  | YBot | YU => []
  | YB => [ILocalGet kp; ILocalGet k; IStore I32 None off]
  | YI => [ILocalGet kp; ILocalGet k; IStore I64 None off]
  | YS | YA _ | YV _ =>
      [ILocalGet kp; ILocalGet k; IStore I32 None off; ILocalGet kp; ILocalGet (S k); IStore I32 None (off + 4)]
  | YT _ | YRaw _ =>
      [ILocalGet kp; IConst I32 (Z.of_N off); IBin I32 BAdd; ILocalGet k; IConst I32 (Z.of_N (msize t)); IMemCopy]
  | YSum _ _ | YL _ | YRef _ => [ILocalGet kp; ILocalGet k; IStore I32 None off]
  end.

(** [n] bytes from the arena, their address into local [kp]: inline when
    the new top stays below the memory's end (a bump of global 0), else
    through [alloc] (function 0), which grows the memory. A size of 2^32
    or more cannot fit the memory: a trap (its i32 constant would wrap). *)
Definition alloc_into (n : N) (kp : nat) : list instr :=
  if (n <? 2 ^ 32)%N then
  [IGlobalGet 0; ILocalSet kp;
   ILocalGet kp; IExtendU; IConst I64 (Z.of_N n); IBin I64 BAdd;
   IMemSize; IExtendU; IConst I64 16; IBin I64 BShl; IRel I64 RGeU;
   IIf None [IConst I32 (Z.of_N n); ICall 0; ILocalSet kp]
            [ILocalGet kp; IConst I32 (Z.of_N n); IBin I32 BAdd; IGlobalSet 0]]
  else [IUnreachable].

(** The number of bytes in local [kn] (i32) from the arena, their address
    into local [kp], as [alloc_into]. *)
Definition alloc_dyn (kn kp : nat) : list instr :=
  [IGlobalGet 0; ILocalSet kp;
   ILocalGet kp; IExtendU; ILocalGet kn; IExtendU; IBin I64 BAdd;
   IMemSize; IExtendU; IConst I64 16; IBin I64 BShl; IRel I64 RGeU;
   IIf None [ILocalGet kn; ICall 0; ILocalSet kp]
            [ILocalGet kp; ILocalGet kn; IBin I32 BAdd; IGlobalSet 0]].

(** Leaves the i64 on top if it is a GIR integer, else traps; [kr] is a
    scratch i64 local. *)
Definition range_check (kr : nat) : list instr :=
  [ILocalTee kr; IConst I64 int_min; IRel I64 RLtS; ILocalGet kr; IConst I64 int_max; IRel I64 RGtS;
   IBin I32 BOr; IIf None [IUnreachable] []; ILocalGet kr].

(** ** Compilation state *)

Record cst : Type := mk_cst {
  c_locals : list vt;        (* the types of the function's locals so far, parameters first *)
  c_data : list byte;        (* static data so far, from the data base *)
  c_insts : list func        (* primitive instances so far, in call order *)
}.

(** Fresh locals for a value of type [t]: the first index, and the state. *)
Definition fresh (t : gty) (c : cst) : nat * cst :=
  (length (c_locals c), mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c)).

Definition fresh_vt (t : vt) (c : cst) : nat * cst :=
  (length (c_locals c), mk_cst (c_locals c ++ [t]) (c_data c) (c_insts c)).

(** Fresh locals for values of types [ts]. *)
Fixpoint fresh_many (ts : list gty) (c : cst) : list nat * cst :=
  match ts with
  | [] => ([], c)
  | t :: ts' => let (k, c1) := fresh t c in let (ks, c2) := fresh_many ts' c1 in (k :: ks, c2)
  end.

(** Pops values of types [ts] (the last on top) into locals [ks]. *)
Fixpoint set_all (ts : list gty) (ks : list nat) : list instr :=
  match ts, ks with
  | t :: ts', k :: ks' => set_all ts' ks' ++ set_vars k (nflat t)
  | _, _ => []
  end.

Fixpoint store_fields (kp : nat) (off : N) (ts : list gty) (ks : list nat) : list instr :=
  match ts, ks with
  | t :: ts', k :: ks' => store_at kp (up (galign t) off) t k ++ store_fields kp (up (galign t) off + msize t) ts' ks'
  | _, _ => []
  end.

(** The record of the values of types [ts] on the stack. *)
Definition mk_record (ts : list gty) (c : cst) : list instr * cst :=
  let (ks, c1) := fresh_many ts c in
  let (kp, c2) := fresh_vt I32 c1 in
  (set_all ts ks ++ alloc_into (msize (YT ts)) kp ++ store_fields kp 0 ts ks ++ [ILocalGet kp], c2).

(** A sum block with tag [tag] of the payload of type [t] on the stack. *)
Definition mk_sum (tag : Z) (t : gty) (c : cst) : list instr * cst :=
  let (k, c1) := fresh t c in
  let (kp, c2) := fresh_vt I32 c1 in
  (set_vars k (nflat t) ++ alloc_into (payload + msize t) kp ++
   [ILocalGet kp; IConst I32 tag; IStore I32 None 0] ++ store_at kp payload t k ++ [ILocalGet kp], c2).

(** A list cell of the element of type [te] and the tail on the stack (the
    tail on top). *)
Definition mk_cell (te : gty) (c : cst) : list instr * cst :=
  let (kt, c1) := fresh_vt I32 c in
  let (kh, c2) := fresh te c1 in
  let (kp, c3) := fresh_vt I32 c2 in
  ([ILocalSet kt] ++ set_vars kh (nflat te) ++ alloc_into (payload + msize te) kp ++
   [ILocalGet kp; ILocalGet kt; IStore I32 None 0] ++ store_at kp payload te kh ++ [ILocalGet kp], c3).

(** ** Constants *)

Definition add_data (bs : list byte) (c : cst) : cst := mk_cst (c_locals c) (c_data c ++ bs) (c_insts c).

(** The element type of a list type of cells ([YBot] for [YBot]). *)
Definition elem (t : gty) : option gty :=
  match t with YL x => Some x | YBot => Some YBot | _ => None end.

Section Compile.

(** The primitives' library, and the address of the static data. *)
Variable L : prim_lib.
Variable db : N.

Definition data_at (c : cst) : N := (db + N.of_nat (length (c_data c)))%N.

(** A constant, built at run time (strings in the static data). *)
Fixpoint cconst (g : gv) (c : cst) {struct g} : option (gty * list instr * cst) :=
  match g with
  | GU => Some (YU, [], c)
  | GB b => Some (YB, [IConst I32 (if b then 1 else 0)], c)
  | GI n => if in_range n then Some (YI, [IConst I64 n], c) else None
  | GS s =>
      if (N.of_nat (String.length s) <? 2 ^ 31)%N
      then Some (YS, [IConst I32 (Z.of_N (data_at c)); IConst I32 (Z.of_nat (String.length s))],
                 add_data (str_bytes s) c)
      else None
  | GT l =>
      match (fix go (l : list gv) (c : cst) : option (list gty * list instr * cst) :=
               match l with
               | [] => Some ([], [], c)
               | x :: r =>
                   do '(t, code, c1) <- cconst x c;
                   do '(ts, codes, c2) <- go r c1;
                   Some (t :: ts, code ++ codes, c2)
               end) l c with
      | Some (ts, codes, c1) => let (mk, c2) := mk_record ts c1 in Some (YT ts, codes ++ mk, c2)
      | None => None
      end
  | GInl x =>
      do '(t, code, c1) <- cconst x c;
      let (mk, c2) := mk_sum 0 t c1 in Some (YSum t YBot, code ++ mk, c2)
  | GInr x =>
      do '(t, code, c1) <- cconst x c;
      let (mk, c2) := mk_sum 1 t c1 in Some (YSum YBot t, code ++ mk, c2)
  | GL l =>
      (fix go (l : list gv) (c : cst) : option (gty * list instr * cst) :=
         match l with
         | [] => Some (YL YBot, [IConst I32 0], c)
         | x :: r =>
             do '(tx, cx, c1) <- cconst x c;
             do '(tr, cr, c2) <- go r c1;
             do 'te <- elem tr;
             do 'te' <- join tx te;
             let (mk, c3) := mk_cell te' c2 in Some (YL te', cx ++ cr ++ mk, c3)
         end) l c
  | GA _ | GRef _ _ | GRaw _ => None
  end.

(** ** Primitives *)

Definition inst_base : nat := S (length (pl_funcs L)).

Definition add_inst (f : func) (c : cst) : cst := mk_cst (c_locals c) (c_data c) (c_insts c ++ [f]).

(** An integer operator on the two i64 on the stack, range-checked. *)
Definition int_op (o : Expr.binop) (c : cst) : option (list instr * cst) :=
  let (kx, c1) := fresh_vt I64 c in
  let (ky, c2) := fresh_vt I64 c1 in
  let (kr, c3) := fresh_vt I64 c2 in
  let (km, c4) := fresh_vt I64 c3 in
  let pre := [ILocalSet ky; ILocalSet kx] in
  match o with
  | OAdd => Some (pre ++ [ILocalGet kx; ILocalGet ky; IBin I64 BAdd] ++ range_check kr, c4)
  | OSub => Some (pre ++ [ILocalGet kx; ILocalGet ky; IBin I64 BSub] ++ range_check kr, c4)
  | OMul =>
      (* the wrapped product, checked against overflow by dividing back *)
      Some (pre ++ [ILocalGet kx; ILocalGet ky; IBin I64 BMul; ILocalSet km;
                    ILocalGet ky; IEqz I64;
                    IIf None [] [ILocalGet km; ILocalGet ky; IBin I64 BDivS; ILocalGet kx; IRel I64 RNe;
                                 IIf None [IUnreachable] []];
                    ILocalGet km] ++ range_check kr, c4)
  | ODiv =>
      (* Z.div: rounds down; x / 0 = 0 *)
      Some (pre ++ [ILocalGet ky; IEqz I64;
                    IIf None [IConst I64 0; ILocalSet km]
                      [ILocalGet kx; ILocalGet ky; IBin I64 BDivS; ILocalSet km;
                       ILocalGet kx; ILocalGet ky; IBin I64 BRemS; ILocalSet kr;
                       ILocalGet kr; IConst I64 0; IRel I64 RNe;
                       ILocalGet kr; ILocalGet ky; IBin I64 BXor; IConst I64 0; IRel I64 RLtS; IBin I32 BAnd;
                       IIf None [ILocalGet km; IConst I64 1; IBin I64 BSub; ILocalSet km] []];
                    ILocalGet km] ++ range_check kr, c4)
  | OMod =>
      (* Z.modulo: the sign of the divisor; x mod 0 = x *)
      Some (pre ++ [ILocalGet ky; IEqz I64;
                    IIf None [ILocalGet kx; ILocalSet km]
                      [ILocalGet kx; ILocalGet ky; IBin I64 BRemS; ILocalSet km;
                       ILocalGet km; IConst I64 0; IRel I64 RNe;
                       ILocalGet km; ILocalGet ky; IBin I64 BXor; IConst I64 0; IRel I64 RLtS; IBin I32 BAnd;
                       IIf None [ILocalGet km; ILocalGet ky; IBin I64 BAdd; ILocalSet km] []];
                    ILocalGet km] ++ range_check kr, c4)
  | _ => None
  end.

(** *** [PArith] modulo a positive divisor

    [CBin OMod e (CVar j)] where [e] is [+], [-], [*] over arguments and has
    a product (std/text.ol's [mix]: [(a * 2862933555777941757 + ...) %
    4611686018427387847]): [e] is computed modulo the divisor [m] (argument
    [j]; a trap unless [m > 0]). [Z.modulo] by a positive [m] is a ring
    morphism onto [[0, m)], so every intermediate value is reduced, below
    [m < 2^62], and no product needs more than 64 bits: a product of two
    reduced values is formed bit by bit (double, then add the multiplicand
    when the bit is set, each step reduced), or directly when both are below
    [2^31]. Scratch i64 locals: [kt], [kx], [ky], [kr]; the divisor in [km].
    The proof is [GirWasmArith.mod_tmpl_ok]. *)

Fixpoint ring_tmpl (t : ctree) : bool :=
  match t with
  | CVar _ => true
  | CBin (OAdd | OSub | OMul) a b => ring_tmpl a && ring_tmpl b
  | _ => false
  end.

Fixpoint has_mul (t : ctree) : bool :=
  match t with
  | CBin OMul _ _ => true
  | CBin _ a b => has_mul a || has_mul b
  | _ => false
  end.

(** The divisor's argument, when [CBin o a b] is compiled modulo it. *)
Definition mod_form (o : Expr.binop) (a b : ctree) : option nat :=
  match o, b with
  | OMod, CVar j => if ring_tmpl a && has_mul a then Some j else None
  | _, _ => None
  end.

(** On the stack an i64 [t] in [[0, 2m)]: [t mod m]. *)
Definition add_fix (kt km : nat) : list instr :=
  [ILocalTee kt; ILocalGet km; IBin I64 BSub; ILocalGet kt; ILocalGet kt; ILocalGet km; IRel I64 RGeU; ISelect].

(** On the stack an i64 [t] in [(-m, m)]: [t mod m]. *)
Definition neg_fix (kt km : nat) : list instr :=
  [ILocalTee kt; ILocalGet km; IBin I64 BAdd; ILocalGet kt; ILocalGet kt; IConst I64 0; IRel I64 RLtS; ISelect].

(** [kr := (2 kr + x * bit j of y) mod m]. *)
Definition mul_round (kx ky kr kt km : nat) (j : Z) : list instr :=
  [ILocalGet kr; ILocalGet kr; IBin I64 BAdd] ++ add_fix kt km ++
  [ILocalGet kx; ILocalGet ky; IConst I64 j; IBin I64 BShrU; IConst I64 1; IBin I64 BAnd; IBin I64 BMul;
   IBin I64 BAdd] ++ add_fix kt km ++ [ILocalSet kr].

(** Bits [n - 1] down to [0]. *)
Fixpoint mul_rounds (kx ky kr kt km : nat) (n : nat) : list instr :=
  match n with
  | O => []
  | S n' => mul_round kx ky kr kt km (Z.of_nat n') ++ mul_rounds kx ky kr kt km n'
  end.

(** On the stack [x], [y] in [[0, m)]: [x * y mod m]. *)
Definition mul_mod (kx ky kr kt km : nat) : list instr :=
  [ILocalSet ky; ILocalSet kx;
   ILocalGet kx; IConst I64 (2 ^ 31); IRel I64 RLtU; ILocalGet ky; IConst I64 (2 ^ 31); IRel I64 RLtU; IBin I32 BAnd;
   IIf None [ILocalGet kx; ILocalGet ky; IBin I64 BMul; ILocalGet km; IBin I64 BRemU; ILocalSet kr]
            ([IConst I64 0; ILocalSet kr] ++ mul_rounds kx ky kr kt km 62);
   ILocalGet kr].

(** [t]'s value modulo [m] (in [km]), [t] a [ring_tmpl]. *)
Fixpoint mod_code (ks : list nat) (km kt kx ky kr : nat) (t : ctree) : option (list instr) :=
  match t with
  | CVar i => do 'k <- nth_error ks i; Some ([ILocalGet k; ILocalGet km; IBin I64 BRemS] ++ neg_fix kt km)
  | CBin o a b =>
      do 'ca <- mod_code ks km kt kx ky kr a;
      do 'cb <- mod_code ks km kt kx ky kr b;
      match o with
      | OAdd => Some (ca ++ cb ++ [IBin I64 BAdd] ++ add_fix kt km)
      | OSub => Some (ca ++ cb ++ [IBin I64 BSub] ++ neg_fix kt km)
      | OMul => Some (ca ++ cb ++ mul_mod kx ky kr kt km)
      | _ => None
      end
  | _ => None
  end.

(** [CBin OMod a (CVar j)] modulo argument [j]. *)
Definition mod_tmpl (ks : list nat) (a : ctree) (j : nat) (c : cst) : option (list instr * cst) :=
  do 'km <- nth_error ks j;
  let (kt, c1) := fresh_vt I64 c in
  let (kx, c2) := fresh_vt I64 c1 in
  let (ky, c3) := fresh_vt I64 c2 in
  let (kr, c4) := fresh_vt I64 c3 in
  do 'code <- mod_code ks km kt kx ky kr a;
  Some ([ILocalGet km; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++ code, c4).

(** [PArith]'s template over the arguments in locals [ks]: native i64
    arithmetic, every intermediate value range-checked, except below a
    [mod_form] (computed modulo the divisor). *)
Fixpoint tmpl_code (ks : list nat) (t : ctree) (c : cst) : option (list instr * cst) :=
  match t with
  | CVar i => do 'k <- nth_error ks i; Some ([ILocalGet k], c)
  | CBin o a b =>
      match mod_form o a b with
      | Some j => mod_tmpl ks a j c
      | None =>
          do '(ca, c1) <- tmpl_code ks a c;
          do '(cb, c2) <- tmpl_code ks b c1;
          do '(co, c3) <- int_op o c2;
          Some (ca ++ cb ++ co, c3)
      end
  | _ => None
  end.

Definition all_int (ts : list gty) : bool := forallb (gty_eqb YI) ts.

Definition lib_call (p : prim) (ats : list gty) (c : cst) : option (gty * list instr * cst) :=
  do '(rt, f) <- pl_inst L p ats;
  Some (rt, [ICall (inst_base + length (c_insts c))], add_inst f c).

(** A primitive on arguments of types [ats] on the stack. *)
Definition cprim0 (p : prim) (ats : list gty) (c : cst) : option (gty * list instr * cst) :=
  if existsb (gty_eqb YBot) ats then Some (YBot, [IUnreachable], c) else
  match p, ats with
  | PUn ONot, [YB] => Some (YB, [IEqz I32], c)
  | PUn ONeg, [YI] =>
      let (kx, c1) := fresh_vt I64 c in
      let (kr, c2) := fresh_vt I64 c1 in
      Some (YI, [ILocalSet kx; IConst I64 0; ILocalGet kx; IBin I64 BSub] ++ range_check kr, c2)
  | PBin OLt, [YI; YI] => Some (YB, [IRel I64 RLtS], c)
  | PBin OLe, [YI; YI] => Some (YB, [IRel I64 RLeS], c)
  | PBin OEq, [YI; YI] => Some (YB, [IRel I64 REq], c)
  | PBin OEq, [YB; YB] => Some (YB, [IRel I32 REq], c)
  | PBin OAnd, [YB; YB] => Some (YB, [IBin I32 BAnd], c)
  | PBin OOr, [YB; YB] => Some (YB, [IBin I32 BOr], c)
  | PBin ((OAdd | OSub | OMul | ODiv | OMod) as o), [YI; YI] =>
      do '(code, c1) <- int_op o c; Some (YI, code, c1)
  | PArith t, _ =>
      if all_int ats then
        let (ks, c1) := fresh_many ats c in
        do '(code, c2) <- tmpl_code ks t c1;
        Some (YI, set_all ats ks ++ code, c2)
      else lib_call p ats c
  | PLen, [YA _] =>
      let (kn, c1) := fresh_vt I32 c in
      Some (YI, [ILocalSet kn; IDrop; ILocalGet kn; IExtendU], c1)
  | PGet, [YA te; YI] =>
      let (ki, c1) := fresh_vt I64 c in
      let (kn, c2) := fresh_vt I32 c1 in
      let (kp, c3) := fresh_vt I32 c2 in
      Some (te, [ILocalSet ki; ILocalSet kn; ILocalSet kp;
                 ILocalGet ki; IConst I64 0; IRel I64 RLtS; ILocalGet ki; ILocalGet kn; IExtendU; IRel I64 RGeS;
                 IBin I32 BOr; IIf None [IUnreachable] [];
                 ILocalGet kp; ILocalGet ki; IWrap; IConst I32 (Z.of_N (msize te)); IBin I32 BMul; IBin I32 BAdd;
                 ILocalSet kp] ++ load_at kp 0 te, c3)
  | PRowEnc tys, [YRaw tys'] => if tys_eqb tys tys' then Some (YT (map ty_gty tys), [], c) else None
  | PRowDec tys, [YT ts] => if gty_eqb (YT ts) (YT (map ty_gty tys)) then Some (YRaw tys, [], c) else None
  | _, _ => lib_call p ats c
  end.

(** A chain of concatenations whose operands' (ptr, len) are in locals
    [ks] (each two): the total length (trap from 2^31 on), one
    allocation, one copy per operand. Locals: [kt] (i64 total), [kn], [kp],
    [kd] (i32). *)
Definition concat_code (ks : list nat) (kt kn kp kd : nat) : list instr :=
  [IConst I64 0; ILocalSet kt] ++
  flat_map (fun k => [ILocalGet kt; ILocalGet (S k); IExtendU; IBin I64 BAdd; ILocalSet kt]) ks ++
  [ILocalGet kt; IConst I64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
   ILocalGet kt; IWrap; ILocalSet kn] ++ alloc_dyn kn kp ++
  [ILocalGet kp; ILocalSet kd] ++
  flat_map (fun k => [ILocalGet kd; ILocalGet k; ILocalGet (S k); IMemCopy;
                      ILocalGet kd; ILocalGet (S k); IBin I32 BAdd; ILocalSet kd]) ks ++
  [ILocalGet kp; ILocalGet kn].

Definition is_ref (t : gty) : bool := match t with YRef _ => true | _ => false end.

Definition as_arr (t : gty) : gty := match t with YRef x => YA x | _ => t end.

(** The arguments (on the stack, of types [ats]) with carried tables read
    as arrays. *)
Definition view_args (ats : list gty) (c : cst) : list instr * cst :=
  let (ks, c1) := fresh_many ats c in
  let (ks', c2) := fresh_many (map as_arr ats) c1 in
  (set_all ats ks ++
   flat_map (fun x => let '(t, (k, k')) := x in get_vars k (nflat t) ++ coerce t (as_arr t) k')
     (combine ats (combine ks ks')), c2).

Definition reads_tables (p : prim) : bool :=
  match p with PToList | PLen | PGet | PBsearch _ _ | PRBsearch _ | PTabEq _ | PLookup _ => true | _ => false end.

(** A primitive on arguments of types [ats] on the stack. *)
Definition cprim (p : prim) (ats : list gty) (c : cst) : option (gty * list instr * cst) :=
  if reads_tables p && existsb is_ref ats then
    let (vc, c1) := view_args ats c in
    do '(rt, cp, c2) <- cprim0 p (map as_arr ats) c1;
    Some (rt, vc ++ cp, c2)
  else cprim0 p ats c.

(** Whether [e] reads local [k]. *)
Fixpoint uses (k : nat) (e : ge) {struct e} : bool :=
  let fix any (es : list ge) : bool := match es with [] => false | x :: r => uses k x || any r end in
  match e with
  | XVar i => Nat.eqb i k
  | XGlob _ | XConst _ | XNil | XBail => false
  | XLet a b => uses k a || uses (S k) b
  | XWith es _ => any es
  | XIf a b c => uses k a || uses k b || uses k c
  | XTup es | XPrim _ es => any es
  | XProj _ _ a | XInl a | XInr a => uses k a
  | XCase a l r => uses k a || uses (S k) l || uses (S k) r
  | XCons a b | XGLet a b => uses k a || uses k b
  | XFoldR l i b => uses k l || uses k i || uses (S (S k)) b
  | XRange lo hi i b => uses k lo || uses k hi || uses k i || uses (S (S k)) b
  | XWhile n s c b => uses k n || uses k s || uses (S k) c || uses (S k) b
  | XMatchL l n c => uses k l || uses k n || uses (S (S k)) c
  end.

(** The element types [map_code] is used for: values that read no memory,
    so storing an element into the array allocated before the loop cannot
    disturb a later element's computation. A map of any other element type
    compiles as the general fold (to cells). *)
Definition is_scalar (t : gty) : bool := match t with YU | YB | YI => true | _ => false end.

(** A map into a fresh array: [n] elements (count in local [kn], i32) of
    type [th], element [i] (in local [ki]) computed by [ch] after [pre],
    stored at its place; the result (ptr, count) as a [YV]. Locals: [kd]
    (ptr), [kq] (element address), [kv] (the element's flat value), [kb]
    (i64 size). *)
Definition map_code (th : gty) (kn ki kd kq kv kb : nat) (pre ch : list instr) : list instr :=
  [ILocalGet kn; IExtendU; IConst I64 (Z.of_N (msize th)); IBin I64 BMul; ILocalTee kb;
   IConst I64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
   ILocalGet kb; IWrap; ILocalSet kq] ++ alloc_dyn kq kd ++
  [IConst I32 0; ILocalSet ki;
   IBlock None [ILoop None (
     [ILocalGet ki; ILocalGet kn; IRel I32 REq; IBrIf 1] ++ pre ++ ch ++ set_vars kv (nflat th) ++
     [ILocalGet kd; ILocalGet ki; IConst I32 (Z.of_N (msize th)); IBin I32 BMul; IBin I32 BAdd; ILocalSet kq] ++
     store_at kq 0 th kv ++
     [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki; IBr 0])];
   ILocalGet kd; ILocalGet kn].

(** ** Expressions *)

(** Tries for an accumulator's type to be a fixpoint. *)
(** Pure sharing at extraction: inference and emission ask for the same loop
    body at the same accumulator type. In Rocq this is definitionally the
    identity; its OCaml realization caches within this one lexical closure. *)
Definition memo_body {A B : Type} (f : A -> B) : A -> B := f.

Definition max_iter : nat := 4.

Fixpoint acc_fix (n : nat) (body : gty -> option gty) (t : gty) : option gty :=
  match n with
  | O => None
  | S n' =>
      do 'tb <- body t;
      if sub tb t then Some t else do 't' <- join t tb; acc_fix n' body t'
  end.

Definition fst4 {A B C D} (x : A * B * C * D) : A := let '(a, _, _, _) := x in a.

(** [e] with globals [Gs] and locals [Rs] (each a type and its first Wasm
    local): its type, the code pushing its flat value, and the state. *)
Fixpoint cexp (Gs Rs : list (gty * nat)) (e : ge) (c : cst) {struct e} : option (gty * list instr * cst) :=
  let cexps := fix cexps (es : list ge) (c : cst) : option (list gty * list instr * cst) :=
    match es with
    | [] => Some ([], [], c)
    | e :: es' =>
        do '(t, code, c1) <- cexp Gs Rs e c;
        do '(ts, codes, c2) <- cexps es' c1;
        Some (t :: ts, code ++ codes, c2)
    end in
  match e with
  | XVar i => do '(t, k) <- nth_error Rs i; Some (t, get_vars k (nflat t), c)
  | XGlob i => do '(t, k) <- nth_error Gs i; Some (t, get_vars k (nflat t), c)
  | XConst g => cconst g c
  | XLet a b =>
      do '(ta, ca, c1) <- cexp Gs Rs a c;
      let (k, c2) := fresh ta c1 in
      do '(tb, cb, c3) <- cexp Gs ((ta, k) :: Rs) b c2;
      Some (tb, ca ++ set_vars k (nflat ta) ++ cb, c3)
  | XWith es b =>
      do '(ts, codes, c1) <- cexps es c;
      let (ks, c2) := fresh_many ts c1 in
      do '(tb, cb, c3) <- cexp Gs (combine ts ks) b c2;
      Some (tb, codes ++ set_all ts ks ++ cb, c3)
  | XIf e0 a b =>
      do '(tc, cc, c1) <- cexp Gs Rs e0 c;
      if gty_eqb tc YBot then Some (YBot, cc ++ [IUnreachable], c1) else
      do '(ta, ca, c2) <- cexp Gs Rs a c1;
      do '(tb, cb, c3) <- cexp Gs Rs b c2;
      do 't <- jc ta tb;
      let (k, c4) := fresh t c3 in
      if sub tc YB then
        Some (t, cc ++ [IIf None (ca ++ coerce ta t k ++ set_vars k (nflat t))
                                 (cb ++ coerce tb t k ++ set_vars k (nflat t))] ++ get_vars k (nflat t), c4)
      else None
  | XTup es =>
      do '(ts, codes, c1) <- cexps es c;
      let (mk, c2) := mk_record ts c1 in
      Some (YT ts, codes ++ mk, c2)
  | XProj n i a =>
      do '(ta, ca, c1) <- cexp Gs Rs a c;
      match ta with
      | YT ts =>
          if Nat.eqb (length ts) n then
            do 'ti <- nth_error ts i;
            do 'off <- nth_error (offsets 0 ts) i;
            let (kp, c2) := fresh_vt I32 c1 in
            Some (ti, ca ++ [ILocalSet kp] ++ load_at kp off ti, c2)
          else None
      | YBot => Some (YBot, ca ++ [IUnreachable], c1)
      | _ => None
      end
  | XInl a =>
      do '(ta, ca, c1) <- cexp Gs Rs a c;
      let (mk, c2) := mk_sum 0 ta c1 in Some (YSum ta YBot, ca ++ mk, c2)
  | XInr a =>
      do '(ta, ca, c1) <- cexp Gs Rs a c;
      let (mk, c2) := mk_sum 1 ta c1 in Some (YSum YBot ta, ca ++ mk, c2)
  | XCase a l r =>
      do '(ta, ca, c1) <- cexp Gs Rs a c;
      match ta with
      | YSum tl tr =>
          let (kp, c2) := fresh_vt I32 c1 in
          let (kl, c3) := fresh tl c2 in
          let (kr, c4) := fresh tr c3 in
          do '(t1, cl, c5) <- cexp Gs ((tl, kl) :: Rs) l c4;
          do '(t2, cr, c6) <- cexp Gs ((tr, kr) :: Rs) r c5;
          do 't <- jc t1 t2;
          let (k, c7) := fresh t c6 in
          Some (t, ca ++ [ILocalSet kp; ILocalGet kp; ILoad I32 None 0;
                          IIf None (load_at kp payload tr ++ set_vars kr (nflat tr) ++ cr ++ coerce t2 t k ++ set_vars k (nflat t))
                                   (load_at kp payload tl ++ set_vars kl (nflat tl) ++ cl ++ coerce t1 t k ++ set_vars k (nflat t))] ++
                   get_vars k (nflat t), c7)
      | YBot => Some (YBot, ca ++ [IUnreachable], c1)
      | _ => None
      end
  | XNil => Some (YL YBot, [IConst I32 0], c)
  | XCons h t =>
      do '(th, ch, c1) <- cexp Gs Rs h c;
      do '(ttl, ct, c2) <- cexp Gs Rs t c1;
      do 'te <- elem ttl;
      do 'te' <- join th te;
      let (mk, c3) := mk_cell te' c2 in
      Some (YL te', ch ++ ct ++ mk, c3)
  | XFoldR l i b =>
      do '(tl, cl, c1) <- cexp Gs Rs l c;
      match tl with
      | YL te =>
          do '(ti, ci, c2) <- cexp Gs Rs i c1;
          let (kq, c3) := fresh_vt I32 c2 in
          let (kb, c4) := fresh_vt I32 c3 in
          let (kn, c5) := fresh_vt I32 c4 in
          let (kc, c6) := fresh_vt I32 c5 in
          let (ke, c7) := fresh te c6 in
          let body := memo_body (fun ta =>
            let (ka, c8) := fresh ta c7 in
            do '(tb, cb, c9) <- cexp Gs ((te, ke) :: (ta, ka) :: Rs) b c8;
            Some (tb, cb, c9, ka)) in
          do 'ta <- acc_fix max_iter (fun t => option_map fst4 (body t)) ti;
          do '(tb, cb, c9, ka) <- body ta;
          if sub ti ta && sub tb ta then
            Some (ta,
                  cl ++ [ILocalSet kq] ++ ci ++ set_vars ka (nflat ta) ++
                  [IGlobalGet 0; ILocalSet kb; IConst I32 0; ILocalSet kn;
                   IBlock None [ILoop None (
                     [ILocalGet kq; IEqz I32; IBrIf 1] ++
                     alloc_into 4 kc ++ [ILocalGet kc; ILocalGet kq; IStore I32 None 0;
                     ILocalGet kn; IConst I32 1; IBin I32 BAdd; ILocalSet kn;
                     ILocalGet kq; ILoad I32 None 0; ILocalSet kq;
                     IBr 0])];
                   IBlock None [ILoop None (
                     [ILocalGet kn; IEqz I32; IBrIf 1;
                      ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn;
                      ILocalGet kb; ILocalGet kn; IConst I32 4; IBin I32 BMul; IBin I32 BAdd;
                      ILoad I32 None 0; ILocalSet kc] ++
                     load_at kc payload te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
                  get_vars ka (nflat ta), c9)
          else None
      | YV te =>
          let general := fun (_ : unit) =>
          do '(ti, ci, c2) <- cexp Gs Rs i c1;
          let (kp, c3) := fresh_vt I32 c2 in
          let (kn, c4) := fresh_vt I32 c3 in
          let (kc, c5) := fresh_vt I32 c4 in
          let (ke, c6) := fresh te c5 in
          let body := memo_body (fun ta =>
            let (ka, c7) := fresh ta c6 in
            do '(tb, cb, c8) <- cexp Gs ((te, ke) :: (ta, ka) :: Rs) b c7;
            Some (tb, cb, c8, ka)) in
          do 'ta <- acc_fix max_iter (fun t => option_map fst4 (body t)) ti;
          do '(tb, cb, c8, ka) <- body ta;
          if sub ti ta && sub tb ta then
            Some (ta,
                  cl ++ [ILocalSet kn; ILocalSet kp] ++ ci ++ set_vars ka (nflat ta) ++
                  [IBlock None [ILoop None (
                     [ILocalGet kn; IEqz I32; IBrIf 1;
                      ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn;
                      ILocalGet kp; ILocalGet kn; IConst I32 (Z.of_N (msize te)); IBin I32 BMul; IBin I32 BAdd;
                      ILocalSet kc] ++
                     load_at kc 0 te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
                  get_vars ka (nflat ta), c8)
          else None in
          match i, b with
          | XNil, XCons h (XVar 1) =>
              (* a map: each element's image, in order, into a fresh array *)
              if uses 1 h then general tt else
              let (kp, c2) := fresh_vt I32 c1 in
              let (kn, c3) := fresh_vt I32 c2 in
              let (ki, c4) := fresh_vt I32 c3 in
              let (kd, c5) := fresh_vt I32 c4 in
              let (kq, c6) := fresh_vt I32 c5 in
              let (kb, c7) := fresh_vt I64 c6 in
              let (ke, c8) := fresh te c7 in
              let (ka, c9) := fresh YU c8 in
              do '(th, ch, c10) <- cexp Gs ((te, ke) :: (YU, ka) :: Rs) h c9;
              let (kv, c11) := fresh th c10 in
              let pre := [ILocalGet kp; ILocalGet ki; IConst I32 (Z.of_N (msize te)); IBin I32 BMul; IBin I32 BAdd;
                          ILocalSet kq] ++ load_at kq 0 te ++ set_vars ke (nflat te) in
              if negb (is_scalar th) then general tt else
              Some (YV th, cl ++ [ILocalSet kn; ILocalSet kp] ++ map_code th kn ki kd kq kv kb pre ch, c11)
          | _, _ => general tt
          end
      | YBot => Some (YBot, cl ++ [IUnreachable], c1)
      | _ => None
      end
  | XRange lo hi i b =>
      do '(tlo, clo, c1) <- cexp Gs Rs lo c;
      do '(thi, chi, c2) <- cexp Gs Rs hi c1;
      let general := fun (_ : unit) =>
      do '(ti, ci, c3) <- cexp Gs Rs i c2;
      let (klo, c4) := fresh_vt I64 c3 in
      let (kk, c5) := fresh_vt I64 c4 in
      let body := memo_body (fun ta =>
        let (ka, c6) := fresh ta c5 in
        do '(tb, cb, c7) <- cexp Gs ((YI, kk) :: (ta, ka) :: Rs) b c6;
        Some (tb, cb, c7, ka)) in
      do 'ta <- acc_fix max_iter (fun t => option_map fst4 (body t)) ti;
      do '(tb, cb, c7, ka) <- body ta;
      if sub tlo YI && sub thi YI && sub ti ta && sub tb ta then
        Some (ta,
              clo ++ [ILocalSet klo] ++ chi ++ [ILocalSet kk] ++ ci ++ set_vars ka (nflat ta) ++
              [IBlock None [ILoop None (
                 [ILocalGet kk; ILocalGet klo; IRel I64 RLeS; IBrIf 1;
                  ILocalGet kk; IConst I64 1; IBin I64 BSub; ILocalSet kk] ++
                 cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
              get_vars ka (nflat ta), c7)
      else None in
      match i, b with
      | XNil, XCons h (XVar 1) =>
          (* a map over the indices, in order, into a fresh array *)
          if uses 1 h || negb (sub tlo YI && sub thi YI) then general tt else
          let (klo, c3) := fresh_vt I64 c2 in
          let (kk, c4) := fresh_vt I64 c3 in
          let (kn, c5) := fresh_vt I32 c4 in
          let (ki, c6) := fresh_vt I32 c5 in
          let (kd, c7) := fresh_vt I32 c6 in
          let (kq, c8) := fresh_vt I32 c7 in
          let (kb, c9) := fresh_vt I64 c8 in
          let (ka, c10) := fresh YU c9 in
          do '(th, ch, c11) <- cexp Gs ((YI, kk) :: (YU, ka) :: Rs) h c10;
          let (kv, c12) := fresh th c11 in
          if negb (is_scalar th) then general tt else
          Some (YV th,
                clo ++ [ILocalSet klo] ++ chi ++ [ILocalSet kk;
                ILocalGet kk; ILocalGet klo; IBin I64 BSub; IConst I64 0;
                ILocalGet kk; ILocalGet klo; IRel I64 RGtS; ISelect; ILocalTee kb;
                IConst I64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
                ILocalGet kb; IWrap; ILocalSet kn] ++
                map_code th kn ki kd kq kv kb
                  [ILocalGet klo; ILocalGet ki; IExtendU; IBin I64 BAdd; ILocalSet kk] ch, c12)
      | _, _ => general tt
      end
  | XWhile n s e0 b =>
      do '(tn, cn, c1) <- cexp Gs Rs n c;
      do '(ts, cs, c2) <- cexp Gs Rs s c1;
      let (kn, c3) := fresh_vt I64 c2 in
      let body := memo_body (fun ta =>
        let (ks, c4) := fresh ta c3 in
        do '(tc, cc, c5) <- cexp Gs ((ta, ks) :: Rs) e0 c4;
        do '(tb, cb, c6) <- cexp Gs ((ta, ks) :: Rs) b c5;
        Some (tb, (tc, cc, cb), c6, ks)) in
      do 'ta <- acc_fix max_iter (fun t => option_map fst4 (body t)) ts;
      do '(tb, (tc, cc, cb), c6, ks) <- body ta;
      if sub tn YI && sub ts ta && sub tb ta && sub tc YB then
        Some (ta,
              cn ++ [ILocalSet kn] ++ cs ++ set_vars ks (nflat ta) ++
              [IBlock None [ILoop None (
                 [ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++
                 cc ++ [IEqz I32; IBrIf 1] ++
                 cb ++ set_vars ks (nflat ta) ++
                 [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn; IBr 0])]] ++
              get_vars ks (nflat ta), c6)
      else None
  | XGLet a b =>
      do '(ta, ca, c1) <- cexp Gs Rs a c;
      let (k, c2) := fresh ta c1 in
      do '(tb, cb, c3) <- cexp (Gs ++ [(ta, k)]) Rs b c2;
      Some (tb, ca ++ set_vars k (nflat ta) ++ cb, c3)
  | XMatchL l n c0 =>
      do '(tl, cl, c1) <- cexp Gs Rs l c;
      match tl with
      | YL te =>
          let (kp, c2) := fresh_vt I32 c1 in
          let (kh, c3) := fresh te c2 in
          let (kt, c4) := fresh_vt I32 c3 in
          do '(t1, cn, c5) <- cexp Gs Rs n c4;
          do '(t2, cc, c6) <- cexp Gs ((te, kh) :: (YL te, kt) :: Rs) c0 c5;
          do 't <- jc t1 t2;
          let (k, c7) := fresh t c6 in
          Some (t, cl ++ [ILocalSet kp; ILocalGet kp; IEqz I32;
                          IIf None (cn ++ coerce t1 t k ++ set_vars k (nflat t))
                                   (load_at kp payload te ++ set_vars kh (nflat te) ++
                                    [ILocalGet kp; ILoad I32 None 0; ILocalSet kt] ++
                                    cc ++ coerce t2 t k ++ set_vars k (nflat t))] ++
                   get_vars k (nflat t), c7)
      | YV te =>
          let (kp, c2) := fresh_vt I32 c1 in
          let (kn, c3) := fresh_vt I32 c2 in
          let (kh, c4) := fresh te c3 in
          let (kt, c5) := fresh (YV te) c4 in
          do '(t1, cn, c6) <- cexp Gs Rs n c5;
          do '(t2, cc, c7) <- cexp Gs ((te, kh) :: (YV te, kt) :: Rs) c0 c6;
          do 't <- jc t1 t2;
          let (k, c8) := fresh t c7 in
          Some (t, cl ++ [ILocalSet kn; ILocalSet kp; ILocalGet kn; IEqz I32;
                          IIf None (cn ++ coerce t1 t k ++ set_vars k (nflat t))
                                   (load_at kp 0 te ++ set_vars kh (nflat te) ++
                                    [ILocalGet kp; IConst I32 (Z.of_N (msize te)); IBin I32 BAdd; ILocalSet kt;
                                     ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet (S kt)] ++
                                    cc ++ coerce t2 t k ++ set_vars k (nflat t))] ++
                   get_vars k (nflat t), c8)
      | YBot => Some (YBot, cl ++ [IUnreachable], c1)
      | _ => None
      end
  | XPrim (PBin OConcat) [a; b] =>
      (* the operands of the chain, in order, each into two fresh locals *)
      let chain := fix chain (e : ge) (c : cst) {struct e} : option (list nat * list instr * cst) :=
        match e with
        | XPrim (PBin OConcat) [x; y] =>
            do '(kx, cx, c1) <- chain x c;
            do '(ky, cy, c2) <- chain y c1;
            Some (kx ++ ky, cx ++ cy, c2)
        | _ =>
            do '(t, code, c1) <- cexp Gs Rs e c;
            if gty_eqb t YS then
              let (k, c2) := fresh YS c1 in Some ([k], code ++ set_vars k 2, c2)
            else if gty_eqb t YBot then
              (* an operand that never has a value: the chain never runs on *)
              let (k, c2) := fresh YS c1 in Some ([k], code ++ [IUnreachable], c2)
            else None
        end in
      do '(ks, codes, c1) <- chain a c;
      do '(ks', codes', c2) <- chain b c1;
      (* fewer than 2^32 operands, each shorter than 2^32: the i64 sum of
         their lengths cannot wrap *)
      if (N.of_nat (length (ks ++ ks')) <? 2 ^ 32)%N then
      let (kt, c3) := fresh_vt I64 c2 in
      let (kn, c4) := fresh_vt I32 c3 in
      let (kp, c5) := fresh_vt I32 c4 in
      let (kd, c6) := fresh_vt I32 c5 in
      Some (YS, codes ++ codes' ++ concat_code (ks ++ ks') kt kn kp kd, c6)
      else None
  | XPrim p es =>
      do '(ats, codes, c1) <- cexps es c;
      do '(rt, cp, c2) <- cprim p ats c1;
      Some (rt, codes ++ cp, c2)
  | XBail => Some (YBot, [IUnreachable], c)
  end.

(** ** Programs *)

(** The definitions in order, each into fresh locals, as further globals. *)
Fixpoint cdefs (Gs : list (gty * nat)) (ds : list ge) (c : cst) : option (list (gty * nat) * list instr * cst) :=
  match ds with
  | [] => Some (Gs, [], c)
  | d :: ds' =>
      do '(t, code, c1) <- cexp Gs [] d c;
      let (k, c2) := fresh t c1 in
      do '(Gs', codes, c3) <- cdefs (Gs ++ [(t, k)]) ds' c2;
      Some (Gs', code ++ set_vars k (nflat t) ++ codes, c3)
  end.

(** ** Entry points

    [tick(inputs : i32) -> i32]: [inputs] is the address of a header of one
    (ptr : i32, count : i32) pair per input relation, each the relation's
    rows one after another in [WasmCodec]'s row layout (as
    [WasmCodec.encode_rels] writes them); the result is the address of the
    same kind of header for the output relations, whose rows the entry
    copies out of the program's result lists into fresh arrays. *)

(** The flat column types the boundary handles ([WasmCodec.wc_flat]). *)
Definition flat_col (t : ty) : bool :=
  match t with TInt | TBool | TStr | TUnit => true | _ => false end.

(** Loads input [i]'s (ptr, count) from the header in local 0 into fresh
    locals: its global. *)
Fixpoint in_globals (i : nat) (tss : list (list ty)) (c : cst) : list (gty * nat) * list instr * cst :=
  match tss with
  | [] => ([], [], c)
  | tys :: r =>
      let (k, c1) := fresh (YV (YRaw tys)) c in
      let '(Gs, code, c2) := in_globals (S i) r c1 in
      ((YV (YRaw tys), k) :: Gs,
       [ILocalGet 0; ILoad I32 None (N.of_nat (8 * i)); ILocalSet k;
        ILocalGet 0; ILoad I32 None (N.of_nat (8 * i + 4)); ILocalSet (S k)] ++ code, c2)
  end.

(** Output [j] of the result record in local [kr] (at offset [off], a list
    of rows of size [rs]) into an array, its (ptr, count) into the header in
    local [kh]. Scratch locals: [kq], [kc], [kd], [ki] (i32), [kn], [kb] (i64). *)
Definition out_code (kr kh kq kc kd ki kn kb : nat) (j : nat) (off rs : N) : list instr :=
  [ILocalGet kr; ILoad I32 None off; ILocalSet kq;
   IConst I64 0; ILocalSet kn; ILocalGet kq; ILocalSet kc;
   IBlock None [ILoop None [
     ILocalGet kc; IEqz I32; IBrIf 1;
     ILocalGet kn; IConst I64 1; IBin I64 BAdd; ILocalSet kn;
     ILocalGet kc; ILoad I32 None 0; ILocalSet kc; IBr 0]];
   ILocalGet kn; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
   ILocalGet kn; IConst I64 (Z.of_N rs); IBin I64 BMul; ILocalTee kb;
   IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
   ILocalGet kb; IWrap; ICall 0; ILocalSet kd;
   ILocalGet kq; ILocalSet kc; ILocalGet kd; ILocalSet ki;
   IBlock None [ILoop None [
     ILocalGet kc; IEqz I32; IBrIf 1;
     ILocalGet ki; ILocalGet kc; IConst I32 (Z.of_N payload); IBin I32 BAdd; IConst I32 (Z.of_N rs); IMemCopy;
     ILocalGet ki; IConst I32 (Z.of_N rs); IBin I32 BAdd; ILocalSet ki;
     ILocalGet kc; ILoad I32 None 0; ILocalSet kc; IBr 0]];
   ILocalGet kh; ILocalGet kd; IStore I32 None (N.of_nat (8 * j));
   ILocalGet kh; ILocalGet kn; IWrap; IStore I32 None (N.of_nat (8 * j + 4))].

Fixpoint outs_code (kr kh kq kc kd ki kn kb : nat) (j : nat) (ts : list gty) (offs : list N) (outs : list (list ty))
    : list instr :=
  match ts, offs, outs with
  | t :: ts', off :: offs', tys :: outs' =>
      match t with
      | YV _ =>
          (* already an array: its (ptr, count) into the header *)
          [ILocalGet kh; ILocalGet kr; ILoad I32 None off; IStore I32 None (N.of_nat (8 * j));
           ILocalGet kh; ILocalGet kr; ILoad I32 None (off + 4); IStore I32 None (N.of_nat (8 * j + 4))]
      | _ => out_code kr kh kq kc kd ki kn kb j off (msize (YRaw tys))
      end ++ outs_code kr kh kq kc kd ki kn kb (S j) ts' offs' outs'
  | _, _, _ => []
  end.

Definition out_ok (x : gty * list ty) : bool :=
  sub (fst x) (YL (YRaw (snd x))) || gty_eqb (fst x) (YV (YRaw (snd x))).

(** The tick entry of [p], input relations of column types [ins], output
    relations [outs]: the function and the state. *)
Definition ctick (p : gprog) (ins outs : list (list ty)) : option (func * cst) :=
  if forallb (forallb flat_col) outs then
    let '(Gs0, pro, c0) := in_globals 0 ins (mk_cst [I32] [] []) in
    do '(Gs, cd, c1) <- cdefs Gs0 (gp_defs p) c0;
    do '(rt, cm, c2) <- cexp Gs [] (gp_main p) c1;
    match rt with
    | YT ts =>
        if Nat.eqb (length ts) (length outs) && forallb out_ok (combine ts outs) then
          let (kr, c3) := fresh_vt I32 c2 in
          let (kh, c4) := fresh_vt I32 c3 in
          let (kq, c5) := fresh_vt I32 c4 in
          let (kc, c6) := fresh_vt I32 c5 in
          let (kd, c7) := fresh_vt I32 c6 in
          let (ki, c8) := fresh_vt I32 c7 in
          let (kn, c9) := fresh_vt I64 c8 in
          let (kb, c10) := fresh_vt I64 c9 in
          let epi := [ILocalSet kr] ++ alloc_into (8 * N.of_nat (length outs)) kh ++
                     outs_code kr kh kq kc kd ki kn kb 0 ts (offsets 0 ts) outs ++ [ILocalGet kh] in
          Some (mk_func [I32] [I32] (skipn 1 (c_locals c10)) (pro ++ cd ++ cm ++ epi), c10)
        else None
    | _ => None
    end
  else None.

(** ** Carried state: load, step, dump

    The state relations' tables live in the module's memory between calls:
    table [j]'s header {ptr, count, capacity} is at [tab_hdr j]; its rows
    are below global 1 (the carried region's top), which [reset] leaves
    alone. A step's next table [j] is either the carried table itself (its
    header, as [PInsRows] updated it in place) or a new array, whose
    (ptr, count) the step writes into the header. After a normal return,
    every byte the tables' rows reference lies below global 1: the step
    moves row buffers and strings at or above it into the gap the host
    leaves below the inputs ([move_tab], [keep_tab]) and raises global 1
    over them only; when the gap is too small it keeps everything it
    allocated (global 1 becomes the arena's top).

    - [load(inputs) -> i32]: from the state relations' facts (a header like
      [tick]'s), builds the tables; returns 0. Call [clear] first.
    - [step(inputs) -> i32]: one tick on the carried tables; returns the
      header of the row results (outputs, then each state relation's added
      rows, then its removed rows), [tick]'s layout.
    - [dump() -> i32]: the state relations' facts, as a header.

    The tables are globals [nr ..] of the step and [0 ..] of the dump, each
    the constant address of its header ([YRef]). *)

(** Globals for the carried tables [j0 ..]: their headers' addresses in fresh
    locals. *)
Fixpoint tab_globals (j : nat) (tss : list (list ty)) (c : cst) : list (gty * nat) * list instr * cst :=
  match tss with
  | [] => ([], [], c)
  | tys :: r =>
      let (k, c1) := fresh_vt I32 c in
      let '(Gs, code, c2) := tab_globals (S j) r c1 in
      ((YRef (YT (map ty_gty tys)), k) :: Gs,
       [IConst I32 (Z.of_N (tab_hdr j)); ILocalSet k] ++ code, c2)
  end.

(** Table result [j] (of type [t], at offset [off] of the result record in
    local [kr]) into header [j]; local [kf] becomes nonzero when its rows
    are above global 1. *)
Definition tab_out (kr kf : nat) (j : nat) (t : gty) (off : N) : option (list instr) :=
  let h := Z.of_N (tab_hdr j) in
  match t with
  | YRef _ =>
      (* the carried table itself: its header must be table [j]'s *)
      Some [ILocalGet kr; ILoad I32 None off; IConst I32 h; IRel I32 RNe; IIf None [IUnreachable] [];
            IConst I32 h; ILoad I32 None 0; IGlobalGet 1; IRel I32 RGeU; ILocalGet kf; IBin I32 BOr; ILocalSet kf]
  | YA _ =>
      Some [IConst I32 h; ILocalGet kr; ILoad I32 None off; IStore I32 None 0;
            IConst I32 h; ILocalGet kr; ILoad I32 None (off + 4); IStore I32 None 4;
            IConst I32 h; ILocalGet kr; ILoad I32 None (off + 4); IStore I32 None 8;
            IConst I32 1; ILocalGet kf; IBin I32 BOr; ILocalSet kf]
  | _ => None
  end.

Fixpoint tabs_out (kr kf : nat) (j : nat) (ts : list gty) (offs : list N) : option (list instr) :=
  match ts, offs with
  | [], _ => Some []
  | t :: ts', off :: offs' =>
      do 'a <- tab_out kr kf j t off;
      do 'b <- tabs_out kr kf (S j) ts' offs';
      Some (a ++ b)
  | _, _ => None
  end.

(** The row results' header (as [tick]'s epilogue) for the first [length
    outs] components of the result record in local [kr], whose types are
    [ts]. *)
Definition rows_epi (kr : nat) (ts : list gty) (outs : list (list ty)) (c : cst) : option (list instr * nat * cst) :=
  if Nat.leb (length outs) (length ts) && forallb out_ok (combine ts outs) then
    let (kh, c4) := fresh_vt I32 c in
    let (kq, c5) := fresh_vt I32 c4 in
    let (kc, c6) := fresh_vt I32 c5 in
    let (kd, c7) := fresh_vt I32 c6 in
    let (ki, c8) := fresh_vt I32 c7 in
    let (kn, c9) := fresh_vt I64 c8 in
    let (kb, c10) := fresh_vt I64 c9 in
    Some (alloc_into (8 * N.of_nat (length outs)) kh ++
          outs_code kr kh kq kc kd ki kn kb 0 (firstn (length outs) ts) (offsets 0 ts) outs, kh, c10)
  else None.

(** Strings of rows inserted in place. [PInsRows] copies a row's string
    columns as (ptr, len): the bytes stay where the row came from, in the
    tick's inputs or the step's scratch, above global 1, which the next
    [reset] reclaims; so do the rows of a new array, or of a buffer an
    insertion outgrew. So the epilogue moves every such row buffer, and
    then every string of the tables' rows whose bytes lie at or above
    global 1, into the gap the host leaves between global 1 and the inputs
    (local 0), at local [kd], patching the pointers. If the gap is too
    small, [kf] becomes 1 (the whole arena is kept, as before). Afterwards
    global 1 is [kd] (when [kf] is 0): the carried region grows by the
    moved bytes only. *)

(** The offsets of the string columns of a row of types [tys]. *)
Definition str_offs (tys : list ty) : list N :=
  map snd (filter (fun x => match fst x with TStr => true | _ => false end)
                  (combine tys (offsets 0 (map ty_gty tys)))).

(** One string column at offset [o] of the row at local [kp]: copied into
    the gap when its bytes are at or above global 1 ([ks], [kl] scratch). *)
Definition keep_str (kp ks kl kd kf : nat) (o : N) : list instr :=
  [ILocalGet kp; ILoad I32 None o; ILocalSet ks;
   ILocalGet ks; IGlobalGet 1; IRel I32 RGeU;
   IIf None
     [ILocalGet kp; ILoad I32 None (o + 4); ILocalSet kl;
      (* kl <= local 0 - kd (kd <= local 0 holds throughout) *)
      ILocalGet kl; ILocalGet 0; ILocalGet kd; IBin I32 BSub; IRel I32 RLeU;
      IIf None
        [ILocalGet kd; ILocalGet ks; ILocalGet kl; IMemCopy;
         ILocalGet kp; ILocalGet kd; IStore I32 None o;
         ILocalGet kd; ILocalGet kl; IBin I32 BAdd; ILocalSet kd]
        [IConst I32 1; ILocalSet kf]]
     []].

(** Table [j] (row types [tys]): each row's strings kept ([kp], [ke]
    scratch), from the row whose index is in the header's fourth word
    (offset 12) to the count; nothing when that word is not below the
    count. The prologue sets the word to the count; an in-place insertion
    lowers it to the lowest index it wrote ([GirWasmBench.ins_fn]), so rows
    below it are as at the step's start, their strings below global 1; a
    table moved into the gap ([move_tab]) or replaced by an array has it 0. *)
Definition keep_tab (kp ke ks kl kd kf : nat) (j : nat) (tys : list ty) : list instr :=
  let h := Z.of_N (tab_hdr j) in
  let rs := Z.of_N (msize (YT (map ty_gty tys))) in
  match str_offs tys with
  | [] => []
  | so =>
      [IConst I32 h; ILoad I32 None 12; IConst I32 h; ILoad I32 None 4; IRel I32 RLtU;
       IIf None
         [IConst I32 h; ILoad I32 None 0; ILocalSet kp;
          ILocalGet kp; IConst I32 h; ILoad I32 None 4; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalSet ke;
          ILocalGet kp; IConst I32 h; ILoad I32 None 12; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalSet kp;
          IBlock None [ILoop None (
            [ILocalGet kp; ILocalGet ke; IRel I32 RGeU; IBrIf 1] ++
            flat_map (keep_str kp ks kl kd kf) so ++
            [ILocalGet kp; IConst I32 rs; IBin I32 BAdd; ILocalSet kp; IBr 0])]]
         []]
  end.

(** Table [j]'s row buffer, when it lies at or above global 1 (a new array,
    or a buffer an insertion outgrew): its rows copied into the gap at
    [kd], with room for its capacity reserved, and the header's ptr moved
    there and its fourth word set to 0 (every row's strings are then
    checked, [keep_tab]). When the gap is too small, [kf] becomes 1 (the
    whole arena is kept). [kp], [kq] scratch. *)
Definition move_tab (kp kq kd kf : nat) (j : nat) (tys : list ty) : list instr :=
  let h := Z.of_N (tab_hdr j) in
  let rs := Z.of_N (msize (YT (map ty_gty tys))) in
  [IConst I32 h; ILoad I32 None 0; ILocalSet kp;
   ILocalGet kp; IGlobalGet 1; IRel I32 RGeU;
   IIf None
     [IConst I32 h; ILoad I32 None 8; IExtendU; IConst I64 rs; IBin I64 BMul;
      ILocalGet 0; ILocalGet kd; IBin I32 BSub; IExtendU; IRel I64 RLeU;
      IIf None
        [IConst I32 h; ILoad I32 None 8; IConst I32 rs; IBin I32 BMul; ILocalSet kq;
         ILocalGet kd; ILocalGet kp; IConst I32 h; ILoad I32 None 4; IConst I32 rs; IBin I32 BMul; IMemCopy;
         IConst I32 h; ILocalGet kd; IStore I32 None 0;
         IConst I32 h; IConst I32 0; IStore I32 None 12;
         ILocalGet kd; ILocalGet kq; IBin I32 BAdd; ILocalSet kd]
        [IConst I32 1; ILocalSet kf]]
     []].

(** Each table's count at the step's start, into locals [kcs] and into its
    header's fourth word (the lowest row an insertion may have written). *)
Fixpoint counts_pro (j : nat) (kcs : list nat) : list instr :=
  match kcs with
  | [] => []
  | k :: r => [IConst I32 (Z.of_N (tab_hdr j)); ILoad I32 None 4; ILocalSet k;
               IConst I32 (Z.of_N (tab_hdr j)); ILocalGet k; IStore I32 None 12] ++ counts_pro (S j) r
  end.

(** Every table, by the type [t] the step returns it at: an array's
    header gets fourth word 0 (all its rows checked: they may be another
    table's rows, a view); then [move_tab], then [keep_tab]. *)
Fixpoint keep_tabs (kp ke ks kl kd kf kq : nat) (j : nat) (tgs : list gty) (sts : list (list ty)) : list instr :=
  match tgs, sts with
  | t :: tgs', tys :: sts' =>
      (match t with YA _ => [IConst I32 (Z.of_N (tab_hdr j)); IConst I32 0; IStore I32 None 12] | _ => [] end) ++
      move_tab kp kq kd kf j tys ++ keep_tab kp ke ks kl kd kf j tys ++ keep_tabs kp ke ks kl kd kf kq (S j) tgs' sts'
  | _, _ => []
  end.

(** [n] fresh i32 locals. *)
Fixpoint fresh_i32s (n : nat) (c : cst) : list nat * cst :=
  match n with
  | O => ([], c)
  | S n' => let (k, c1) := fresh_vt I32 c in let (ks, c2) := fresh_i32s n' c1 in (k :: ks, c2)
  end.

(** [step]: inputs [ins] (all relations), carried tables of the state
    relations [sts], row results [outs] (outputs, adds, dels). The host
    writes the inputs at local 0, at or above global 1; the bytes between
    global 1 and local 0 (the gap) are where inserted rows' strings are
    kept ([keep_str]). Invariant after a normal return: every byte a
    carried table's rows reference (row buffers and string bytes) lies
    below global 1. *)

(** The carried header must describe rows of the declared state schema. *)
Definition tab_type_ok (x : gty * list ty) : bool :=
  match fst x with
  | YA t | YRef t => gty_eqb t (YT (map ty_gty (snd x)))
  | _ => false
  end.

(** A state schema whose row size fits the i32 arithmetic of [keep_tabs]. *)
Definition row_size_ok (tys : list ty) : bool := N.ltb (msize (YT (map ty_gty tys))) (2 ^ 32)%N.

(** As [cload], the step checks that its next tables are rows of the
    declared schemas ([tab_type_ok]: the header it writes describes them),
    and that each schema's row size fits [keep_tabs]' i32 arithmetic. *)
Definition cstep (p : gprog) (ins sts outs : list (list ty)) (c00 : cst) : option (func * cst) :=
  if forallb (forallb flat_col) outs then
    let '(Gi, pro, c0) := in_globals 0 ins (mk_cst [I32] (c_data c00) (c_insts c00)) in
    let '(Gtab, pro', c0') := tab_globals 0 sts c0 in
    let (kcs, c0'') := fresh_i32s (length sts) c0' in
    do '(Gs, cd, c1) <- cdefs (Gi ++ Gtab) (gp_defs p) c0'';
    do '(rt, cm, c2) <- cexp Gs [] (gp_main p) c1;
    match rt with
    | YT ts =>
        if Nat.eqb (length ts) (length outs + length sts) &&
           forallb tab_type_ok (combine (skipn (length outs) ts) sts) && forallb row_size_ok sts then
          let (kr, c3) := fresh_vt I32 c2 in
          let (kf, c4) := fresh_vt I32 c3 in
          do '(epi, kh, c5) <- rows_epi kr ts outs c4;
          do 'te <- tabs_out kr kf 0 (skipn (length outs) ts) (skipn (length outs) (offsets 0 ts));
          let (kp, c6) := fresh_vt I32 c5 in
          let (ke, c7) := fresh_vt I32 c6 in
          let (ks, c8) := fresh_vt I32 c7 in
          let (kl, c9) := fresh_vt I32 c8 in
          let (kd, c10) := fresh_vt I32 c9 in
          let (kq, c11) := fresh_vt I32 c10 in
          (* [tabs_out]'s flag (some table above global 1) is dropped: such
             tables move into the gap; [kf] is now the fallback *)
          let keep :=
            [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
             (* the inputs below global 1: no gap, nothing kept apart *)
             IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
             ILocalGet kf; IEqz I32;
             IIf None (keep_tabs kp ke ks kl kd kf kq 0 (skipn (length outs) ts) sts) []] in
          Some (mk_func [I32] [I32] (skipn 1 (c_locals c11))
                  (pro ++ pro' ++ counts_pro 0 kcs ++ cd ++ cm ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++
                   epi ++ te ++ keep ++
                   [ILocalGet kf; IIf None [IGlobalGet 0; IGlobalSet 1] [ILocalGet kd; IGlobalSet 1]; ILocalGet kh]), c11)
        else None
    | _ => None
    end
  else None.

(** [load]: the state relations' facts in; the tables (arrays) into their
    headers; everything allocated is kept (global 1 := global 0). *)
Definition cload (p : gprog) (sts : list (list ty)) (c00 : cst) : option (func * cst) :=
  let '(Gi, pro, c0) := in_globals 0 sts (mk_cst [I32] (c_data c00) (c_insts c00)) in
  do '(Gs, cd, c1) <- cdefs Gi (gp_defs p) c0;
  do '(rt, cm, c2) <- cexp Gs [] (gp_main p) c1;
  match rt with
  | YT ts =>
      if Nat.eqb (length ts) (length sts) && forallb tab_type_ok (combine ts sts) then
        let (kr, c3) := fresh_vt I32 c2 in
        let (kf, c4) := fresh_vt I32 c3 in
        do 'te <- tabs_out kr kf 0 ts (offsets 0 ts);
        Some (mk_func [I32] [I32] (skipn 1 (c_locals c4))
                (pro ++ cd ++ cm ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++ te ++
                 [IGlobalGet 0; IGlobalSet 1; IConst I32 0]), c4)
      else None
  | _ => None
  end.

(** [dump]: the tables' rows out, as [tick]'s outputs. *)
Definition cdump (p : gprog) (sts : list (list ty)) (c00 : cst) : option (func * cst) :=
  if forallb (forallb flat_col) sts then
    let '(Gtab, pro, c0) := tab_globals 0 sts (mk_cst [] (c_data c00) (c_insts c00)) in
    do '(Gs, cd, c1) <- cdefs Gtab (gp_defs p) c0;
    do '(rt, cm, c2) <- cexp Gs [] (gp_main p) c1;
    match rt with
    | YT ts =>
        if Nat.eqb (length ts) (length sts) then
          let (kr, c3) := fresh_vt I32 c2 in
          do '(epi, kh, c4) <- rows_epi kr ts sts c3;
          Some (mk_func [] [I32] (c_locals c4) (pro ++ cd ++ cm ++ [ILocalSet kr] ++ epi ++ [ILocalGet kh]), c4)
        else None
    | _ => None
    end
  else None.

End Compile.

(** ** Modules *)

Import String.

Definition tick_name : string := "tick".
Definition alloc_name : string := "alloc".
Definition reset_name : string := "reset".
Definition hp_name : string := "hp".
Definition mem_name : string := "memory".

Definition round8 (n : N) : N := (8 * ((n + 7) / 8))%N.

(** [reset() -> i32]: empties the arena (its top back to [top]) and returns
    [top]. The host writes a tick's inputs there, raises the top past them
    with [alloc], then calls [tick]. *)
Definition reset_func (top : N) : func :=
  mk_func [] [I32] [] [IConst I32 (Z.of_N top); IGlobalSet 0; IConst I32 (Z.of_N top)].

(** The module of a tick ([GirGen.ir_exec]): [p] on input relations of
    column types [ins], output relations [outs], with [nt] carried tables'
    headers before the static data. Functions: [alloc] (exported as
    ["alloc"]), the library, the instances, [reset] (["reset"]), the entry
    ["tick"]; the arena top is global 0 (["hp"]); the memory ["memory"]. *)
Definition compile_tick (L : prim_lib) (nt : nat) (p : gprog) (ins outs : list (list ty)) : option wmodule :=
  let db := heap_base nt in
  do '(f, c) <- ctick L db p ins outs;
  let top := round8 (db + N.of_nat (List.length (c_data c))) in
  let k := (inst_base L + List.length (c_insts c))%nat in
  Some (mk_wmodule (alloc :: pl_funcs L ++ c_insts c ++ [reset_func top; f])
                   [mk_global I32 true (Z.of_N top)]
                   (top / page_size + 1) None
                   [mk_data db (c_data c)]
                   [(tick_name, EFunc (S k)); (reset_name, EFunc k); (alloc_name, EFunc 0);
                    (hp_name, EGlobal 0); (mem_name, EMem)]).

(** The entry's index. *)
Definition entry_index (M : wmodule) : nat := pred (List.length (wm_funcs M)).

(** A program with no inputs whose main is any value, for tests: the
    entry takes nothing and returns the main's flat value. *)
Definition compile_value (L : prim_lib) (p : gprog) : option (wmodule * gty) :=
  let db := heap_base 0 in
  do '(Gs, cd, c1) <- cdefs L db [] (gp_defs p) (mk_cst [] [] []);
  do '(rt, cm, c2) <- cexp L db Gs [] (gp_main p) c1;
  let f := mk_func [] (flat rt) (c_locals c2) (cd ++ cm) in
  let top := round8 (db + N.of_nat (List.length (c_data c2))) in
  Some (mk_wmodule (alloc :: pl_funcs L ++ c_insts c2 ++ [f])
                   [mk_global I32 true (Z.of_N top)]
                   (top / page_size + 1) None
                   [mk_data db (c_data c2)] [], rt).

(** [clear() -> i32]: empties the carried region and the arena (both tops
    back to [top]); returns [top]. *)
Definition clear_func (top : N) : func :=
  mk_func [] [I32] [] [IConst I32 (Z.of_N top); IGlobalSet 1; IConst I32 (Z.of_N top); IGlobalSet 0; IConst I32 (Z.of_N top)].

(** [reset() -> i32] of a carried-state module: the arena back to the
    carried region's top. *)
Definition reset_carried : func := mk_func [] [I32] [] [IGlobalGet 1; IGlobalSet 0; IGlobalGet 1].

Definition load_name : string := "load".
Definition step_name : string := "step".
Definition dump_name : string := "dump".
Definition clear_name : string := "clear".

(** The carried-state module of [GirGen.genh]'s programs: [step] on all
    relations [ins], tables of the state relations [sts], row results
    [outs]; [load] and [dump]. Functions: [alloc], the library, the
    instances, [reset], [clear], [load], [step], [dump]. Globals: the
    arena's top (0, "hp") and the carried region's top (1). *)
Definition compile_carried (L : prim_lib) (step load dump : gprog) (ins sts outs : list (list ty)) : option wmodule :=
  let k := List.length sts in
  let db := heap_base k in
  do '(fs, c1) <- cstep L db step ins sts outs (mk_cst [] [] []);
  do '(fl, c2) <- cload L db load sts c1;
  do '(fd, c3) <- cdump L db dump sts c2;
  let top := round8 (db + N.of_nat (List.length (c_data c3))) in
  let b := (inst_base L + List.length (c_insts c3))%nat in
  Some (mk_wmodule (alloc :: pl_funcs L ++ c_insts c3 ++ [reset_carried; clear_func top; fl; fs; fd])
                   [mk_global I32 true (Z.of_N top); mk_global I32 true (Z.of_N top)]
                   (top / page_size + 1) None
                   [mk_data db (c_data c3)]
                   [(reset_name, EFunc b); (clear_name, EFunc (S b)); (load_name, EFunc (S (S b)));
                    (step_name, EFunc (S (S (S b)))); (dump_name, EFunc (S (S (S (S b)))));
                    (alloc_name, EFunc 0); (hp_name, EGlobal 0); (mem_name, EMem)]).
