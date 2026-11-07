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
      ptr, i32 count, i32 capacity; rows as an array at ptr.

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

(** The least type above both, if any. *)
Fixpoint join (a b : gty) {struct a} : option gty :=
  match a, b with
  | YBot, _ => Some b
  | _, YBot => Some a
  | YU, YU => Some YU
  | YB, YB => Some YB
  | YI, YI => Some YI
  | YS, YS => Some YS
  | YT xs, YT ys =>
      match (fix go (xs ys : list gty) : option (list gty) :=
               match xs, ys with
               | [], [] => Some []
               | x :: xs', y :: ys' =>
                   match join x y, go xs' ys' with Some z, Some zs => Some (z :: zs) | _, _ => None end
               | _, _ => None
               end) xs ys with
      | Some zs => Some (YT zs)
      | None => None
      end
  | YSum a1 b1, YSum a2 b2 =>
      match join a1 a2, join b1 b2 with Some x, Some y => Some (YSum x y) | _, _ => None end
  | YL x, YL y => option_map YL (join x y)
  | YA x, YA y => option_map YA (join x y)
  | YRef x, YRef y => option_map YRef (join x y)
  | YRaw x, YRaw y => if tys_eqb x y then Some a else None
  | _, _ => None
  end.

Fixpoint gty_eqb (a b : gty) {struct a} : bool :=
  match a, b with
  | YBot, YBot | YU, YU | YB, YB | YI, YI | YS, YS => true
  | YT xs, YT ys =>
      (fix go (xs ys : list gty) : bool :=
         match xs, ys with
         | [], [] => true
         | x :: xs', y :: ys' => gty_eqb x y && go xs' ys'
         | _, _ => false
         end) xs ys
  | YSum a1 b1, YSum a2 b2 => gty_eqb a1 a2 && gty_eqb b1 b2
  | YL x, YL y | YA x, YA y | YRef x, YRef y => gty_eqb x y
  | YRaw x, YRaw y => tys_eqb x y
  | _, _ => false
  end.

(** [a] is below [b]. *)
Definition sub (a b : gty) : bool :=
  match join a b with Some c => gty_eqb c b | None => false end.

(** ** Layout *)

(** The inline size of an ol type's native value ([msize (ty_gty t)]). *)
Fixpoint msize_ty (t : ty) : N :=
  match t with
  | TUnit => 0
  | TBool => 4
  | TInt | TStr => 8
  | TProd a b => msize_ty a + msize_ty b
  | TSum _ _ | TList _ => 4
  end%N.

Fixpoint msize (t : gty) : N :=
  match t with
  | YBot | YU => 0
  | YB => 4
  | YI => 8
  | YS => 8
  | YT ts => fold_right (fun x acc => msize x + acc)%N 0%N ts
  | YSum _ _ => 4
  | YL _ => 4
  | YA _ => 8
  | YRef _ => 4
  | YRaw tys => fold_right (fun x acc => msize_ty x + acc)%N 0%N tys
  end.

Definition flat (t : gty) : list vt :=
  match t with
  | YBot | YU => []
  | YB => [I32]
  | YI => [I64]
  | YS | YA _ => [I32; I32]
  | YT _ | YRaw _ | YSum _ _ | YL _ | YRef _ => [I32]
  end.

(** Field offsets of a record. *)
Fixpoint offsets (off : N) (ts : list gty) : list N :=
  match ts with
  | [] => []
  | t :: ts' => off :: offsets (off + msize t)%N ts'
  end.

(** The header of carried table [loc]. *)
Definition tab_base : N := 8%N.
Definition tab_hdr (loc : nat) : N := (tab_base + 12 * N.of_nat loc)%N.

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
  | x :: r => p <> 0%N /\ inb lim p 4 /\ R (p + 4)%N x /\ cells R m lim (ldN m p) r
  end.

(** Elements one after another from [p], [sz] bytes apart. *)
Fixpoint elems (R : N -> gv -> Prop) (sz p : N) (l : list gv) : Prop :=
  match l with
  | [] => True
  | x :: r => R p x /\ elems R sz (p + sz)%N r
  end.

(** Record fields from [a], each by its type. *)
Fixpoint flds (R : gty -> N -> gv -> Prop) (ts : list gty) (a : N) (l : list gv) : Prop :=
  match ts, l with
  | [], [] => True
  | t :: ts', x :: l' => R t a x /\ flds R ts' (a + msize t)%N l'
  | _, _ => False
  end.

(** A sum block at [p]. *)
Definition sumb (Ra Rb : N -> gv -> Prop) (m : N -> byte) (lim p : N) (v : gv) : Prop :=
  inb lim p 4 /\
  match v with
  | GInl x => ld m p 4 = 0 /\ Ra (p + 4)%N x
  | GInr x => ld m p 4 = 1 /\ Rb (p + 4)%N x
  | _ => False
  end.

(** An array of [l] at [p]. *)
Definition arr (R : N -> gv -> Prop) (sz : N) (lim p : N) (c : Z) (l : list gv) : Prop :=
  c = Z.of_nat (length l) /\ inb lim p (sz * N.of_nat (length l))%N /\ elems R sz p l.

(** A table header at [h]. *)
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
  | TProd ta tb, GT [x; y] => rmem_ty m lim ta a x /\ rmem_ty m lim tb (a + msize_ty ta)%N y
  | TSum ta tb, (GInl _ | GInr _) =>
      inb lim a 4 /\ sumb (rmem_ty m lim ta) (rmem_ty m lim tb) m lim (ldN m a) v
  | TList te, GL l => inb lim a 4 /\ cells (rmem_ty m lim te) m lim (ldN m a) l
  | _, _ => False
  end.

Fixpoint flds_ty (m : N -> byte) (lim : N) (tys : list ty) (a : N) (l : list gv) : Prop :=
  match tys, l with
  | [], [] => True
  | t :: ts', x :: l' => rmem_ty m lim t a x /\ flds_ty m lim ts' (a + msize_ty t)%N l'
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
  | YT ts, GT l => flds (rmem m lim) ts a l
  | YRaw tys, GL l => exists gs, raw_row tys l gs /\ flds_ty m lim tys a gs
  | YSum ta tb, (GInl _ | GInr _) => inb lim a 4 /\ sumb (rmem m lim ta) (rmem m lim tb) m lim (ldN m a) v
  | YL te, GL l => inb lim a 4 /\ cells (rmem m lim te) m lim (ldN m a) l
  | YA te, GA l => inb lim a 8 /\ arr (rmem m lim te) (msize te) lim (ldN m a) (ld m (a + 4)%N 4) l
  | YRef te, GRef _ _ => inb lim a 4 /\ hdr (rmem m lim te) (msize te) m lim (ldN m a) v
  | _, _ => False
  end.

(** An i32 Wasm value holding [p]. *)
Definition is32 (w : val) (p : N) : Prop := w = V32 (Z.of_N p) /\ (p < 2 ^ 32)%N.

(** [v] as the flat values [ws] of type [t]. *)
Definition rflat (m : N -> byte) (lim : N) (t : gty) (ws : list val) (v : gv) : Prop :=
  match t, ws, v with
  | YU, [], GU => True
  | YB, [V32 z], GB b => z = (if b then 1 else 0)
  | YI, [V64 z], GI n => in_range n = true /\ z = wrap I64 n
  | YS, [V32 p; V32 n], GS s =>
      0 <= p < 2 ^ 32 /\ n = Z.of_nat (String.length s) /\ str_at m lim (Z.to_N p) s
  | YT ts, [V32 p], GT l => 0 <= p < 2 ^ 32 /\ flds (rmem m lim) ts (Z.to_N p) l
  | YRaw tys, [V32 p], GL l => 0 <= p < 2 ^ 32 /\ exists gs, raw_row tys l gs /\ flds_ty m lim tys (Z.to_N p) gs
  | YSum ta tb, [V32 p], (GInl _ | GInr _) =>
      0 <= p < 2 ^ 32 /\ sumb (rmem m lim ta) (rmem m lim tb) m lim (Z.to_N p) v
  | YL te, [V32 p], GL l => 0 <= p < 2 ^ 32 /\ cells (rmem m lim te) m lim (Z.to_N p) l
  | YA te, [V32 p; V32 c], GA l => 0 <= p < 2 ^ 32 /\ arr (rmem m lim te) (msize te) lim (Z.to_N p) c l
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

(** The arena's top is global 0, inside the memory. *)
Definition arena (g : list val) (m : mem) (hp : N) : Prop :=
  exists g', g = V32 (Z.of_N hp) :: g' /\ (hp <= mem_size m)%N /\ (8 <= hp)%N.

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

(** What a call's outcome must be: a normal return gives [res] of type [rt]
    for [v] in a memory that kept every byte below the old top, with a top
    no lower. *)
Definition call_spec (M : wmodule) (o : outcome) (hp : N) (m : mem) (rt : gty) (r : option gv) : Prop :=
  match o with
  | ONormal s st =>
      exists v hp', r = Some v /\ arena (s_globals s) (s_mem s) hp' /\ (hp <= hp')%N /\
        same_below hp (mem_bytes m) (mem_bytes (s_mem s)) /\
        rflat (mem_bytes (s_mem s)) hp' rt (rev st) v
  | OTrap | OOutOfFuel => True
  | _ => False
  end.

(** The obligation on an instance: called on arguments [vs] of types [ats],
    laid out below the arena top, it returns [prim_sem p vs] laid out at
    the result type, or traps; and it returns or traps when [prim_sem p vs]
    has a value. *)
Definition inst_ok (alloc : func) (L : prim_lib) (p : prim) (ats : list gty) (rt : gty) (f : func) : Prop :=
  fn_params f = flat_map flat ats /\ fn_results f = flat rt /\
  forall M k g m hp ws vs,
    lib_prefix alloc L M -> nth_error (wm_funcs M) k = Some f ->
    arena g m hp -> rflats (mem_bytes m) hp ats ws vs ->
    (forall fuel, call_spec M (invoke fuel M k ws g m) hp m rt (prim_sem p vs)) /\
    (forall v, prim_sem p vs = Some v -> exists fuel, invoke fuel M k ws g m <> OOutOfFuel).

Definition lib_ok (alloc : func) (L : prim_lib) : Prop :=
  forall p ats rt f, pl_inst L p ats = Some (rt, f) -> inst_ok alloc L p ats rt f.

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
