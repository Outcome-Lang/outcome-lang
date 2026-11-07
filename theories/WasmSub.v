(** * WasmSub: the subset of WebAssembly the GIR compiler emits

    wasm32, one linear memory, no floats, no SIMD, no tables, no imports.
    Integers are [i32] and [i64]; structured control only ([block], [loop],
    [if], [br], [br_if], [return]); direct calls; globals; loads and stores
    of every integer width with a static offset; [memory.size],
    [memory.grow], [memory.fill], [memory.copy]; [unreachable] (a trap, which
    the host treats as a bail).

    The semantics is big-step, functional and fuel-indexed: [exec fuel M is
    s st] runs the instructions [is] of module [M] from state [s] (locals,
    globals, memory) and operand stack [st] (top first). Fuel is spent only
    by loop iterations (re-entering a loop) and calls; straight-line code and
    nesting of blocks cost nothing. The outcomes are [ONormal] (fell off the
    end), [OBranch n] (a [br n] leaving this sequence), [OReturn], [OTrap]
    and [OOutOfFuel]. Every stack shape the Wasm type system rules out (a
    pop from an empty stack, an operand of the wrong type, a block ending
    with the wrong number of values) is a trap here, so that a [ONormal]
    result is one a validating Wasm engine reaches too.

    Values: [V32 z], [V64 z] hold the unsigned representative in
    [0, 2^32) / [0, 2^64). Every operation reads its operands modulo the
    width ([wrap]), so a non-canonical [z] means the same as its canonical
    one; every operation writes canonical values. [signed] gives the two's
    complement reading.

    Memory: a total function from addresses ([N]) to Stdlib bytes, and a
    size in 64 KiB pages; the bytes at and beyond the size are not
    observable (an access there traps) and [memory.grow] zeroes them.
    Little-endian loads and stores. Injected into WasmCert's [memory_list]
    by [map mem_bytes (0 .. size-1)].

    This file depends only on Stdlib. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require String.
From Stdlib Require Import Strings.Byte.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Types and values *)

Inductive vt : Type := I32 | I64.

Definition vt_eqb (a b : vt) : bool :=
  match a, b with I32, I32 | I64, I64 => true | _, _ => false end.

Inductive val : Type :=
| V32 (z : Z)
| V64 (z : Z).

Definition typeof (v : val) : vt := match v with V32 _ => I32 | V64 _ => I64 end.

Definition width (t : vt) : Z := match t with I32 => 32 | I64 => 64 end.
Definition modulus (t : vt) : Z := 2 ^ width t.

(** The canonical (unsigned) representative. *)
Definition wrap (t : vt) (z : Z) : Z := z mod modulus t.

(** The two's complement reading of a representative. *)
Definition signed (t : vt) (z : Z) : Z :=
  let u := wrap t z in if u <? 2 ^ (width t - 1) then u else u - modulus t.

Definition mkval (t : vt) (z : Z) : val :=
  match t with I32 => V32 (wrap I32 z) | I64 => V64 (wrap I64 z) end.

Definition default_val (t : vt) : val := mkval t 0.

(** The representative of a value of type [t]. *)
Definition as_t (t : vt) (v : val) : option Z :=
  match t, v with
  | I32, V32 z => Some (wrap I32 z)
  | I64, V64 z => Some (wrap I64 z)
  | _, _ => None
  end.

(** ** Operators *)

Inductive binop : Type :=
| BAdd | BSub | BMul | BDivS | BDivU | BRemS | BRemU
| BAnd | BOr | BXor | BShl | BShrS | BShrU.

Inductive relop : Type :=
| REq | RNe | RLtS | RLtU | RLeS | RLeU | RGtS | RGtU | RGeS | RGeU.

(** [a], [b] are canonical representatives. [None] is a trap (division
    by zero, signed division overflow). Shift counts are taken modulo the
    width. *)
Definition eval_bin (t : vt) (o : binop) (a b : Z) : option Z :=
  match o with
  | BAdd => Some (wrap t (a + b))
  | BSub => Some (wrap t (a - b))
  | BMul => Some (wrap t (a * b))
  | BDivS =>
      if b =? 0 then None
      else let q := Z.quot (signed t a) (signed t b) in
           if q =? 2 ^ (width t - 1) then None else Some (wrap t q)
  | BDivU => if b =? 0 then None else Some (a / b)
  | BRemS => if b =? 0 then None else Some (wrap t (Z.rem (signed t a) (signed t b)))
  | BRemU => if b =? 0 then None else Some (a mod b)
  | BAnd => Some (Z.land a b)
  | BOr => Some (Z.lor a b)
  | BXor => Some (Z.lxor a b)
  | BShl => Some (wrap t (Z.shiftl a (b mod width t)))
  | BShrS => Some (wrap t (Z.shiftr (signed t a) (b mod width t)))
  | BShrU => Some (Z.shiftr a (b mod width t))
  end.

Definition eval_rel (t : vt) (o : relop) (a b : Z) : bool :=
  match o with
  | REq => a =? b
  | RNe => negb (a =? b)
  | RLtS => signed t a <? signed t b
  | RLtU => a <? b
  | RLeS => signed t a <=? signed t b
  | RLeU => a <=? b
  | RGtS => signed t b <? signed t a
  | RGtU => b <? a
  | RGeS => signed t b <=? signed t a
  | RGeU => b <=? a
  end.

Definition bool_val (b : bool) : val := V32 (if b then 1 else 0).

(** ** Memory *)

Definition page_size : N := 65536%N.

(** Pages a wasm32 memory may have at most. *)
Definition max_pages : N := 65536%N.

Record mem : Type := mk_mem {
  mem_bytes : N -> byte;
  mem_pages : N
}.

Definition mem_size (m : mem) : N := (mem_pages m * page_size)%N.

Definition byte_of_Z (z : Z) : byte :=
  match Byte.of_N (Z.to_N (z mod 256)) with Some b => b | None => x00 end.

Definition Z_of_byte (b : byte) : Z := Z.of_N (Byte.to_N b).

(** [k] bytes of [z], least significant first (two's complement for a
    negative [z]). *)
Fixpoint le_bytes (k : nat) (z : Z) : list byte :=
  match k with
  | O => []
  | S k' => byte_of_Z z :: le_bytes k' (z / 256)
  end.

(** The unsigned number of little-endian bytes. *)
Fixpoint le_Z (bs : list byte) : Z :=
  match bs with
  | [] => 0
  | b :: r => Z_of_byte b + 256 * le_Z r
  end.

Fixpoint read_bytes (f : N -> byte) (a : N) (k : nat) : list byte :=
  match k with
  | O => []
  | S k' => f a :: read_bytes f (N.succ a) k'
  end.

Definition write_bytes (f : N -> byte) (a : N) (bs : list byte) : N -> byte :=
  fun x =>
    if (a <=? x)%N && (x <? a + N.of_nat (length bs))%N
    then nth (N.to_nat (x - a)%N) bs x00
    else f x.

Definition fill_bytes (f : N -> byte) (a n : N) (b : byte) : N -> byte :=
  fun x => if (a <=? x)%N && (x <? a + n)%N then b else f x.

(** [memory.copy]: memmove semantics (the source is read before any write). *)
Definition copy_bytes (f : N -> byte) (d s n : N) : N -> byte :=
  fun x => if (d <=? x)%N && (x <? d + n)%N then f (s + (x - d))%N else f x.

(** Whether [k] bytes from [a] are inside the memory. *)
Definition in_bounds (m : mem) (a : N) (k : N) : bool := (a + k <=? mem_size m)%N.

(** ** Instructions *)

Inductive packsize : Type := P8 | P16 | P32.
Inductive sx : Type := SX_S | SX_U.

(** Block types have no parameters and at most one result (Wasm 1.0
    block types); function types have any number of results. *)
Definition blocktype := option vt.

Definition bt_arity (bt : blocktype) : nat := match bt with Some _ => 1 | None => 0 end.

Inductive instr : Type :=
| IConst (t : vt) (z : Z)               (* t.const z (taken modulo the width) *)
| IBin (t : vt) (o : binop)
| IRel (t : vt) (o : relop)
| IEqz (t : vt)
| IWrap                                 (* i32.wrap_i64 *)
| IExtendS                              (* i64.extend_i32_s *)
| IExtendU                              (* i64.extend_i32_u *)
| IDrop
| ISelect
| INop
| ILocalGet (n : nat)
| ILocalSet (n : nat)
| ILocalTee (n : nat)
| IGlobalGet (n : nat)
| IGlobalSet (n : nat)
| ILoad (t : vt) (p : option (packsize * sx)) (off : N)
                                        (* t.load / t.load8_s ... with a static offset *)
| IStore (t : vt) (p : option packsize) (off : N)
| IMemSize
| IMemGrow
| IMemFill
| IMemCopy
| IBlock (bt : blocktype) (body : list instr)
| ILoop (bt : blocktype) (body : list instr)
| IIf (bt : blocktype) (a b : list instr)
| IBr (n : nat)
| IBrIf (n : nat)
| IReturn
| ICall (n : nat)
| IUnreachable.

(** The bytes a load or store accesses; [None] for a combination Wasm does
    not have ([i32.load32]). *)
Definition access_width (t : vt) (p : option packsize) : option nat :=
  match p, t with
  | None, I32 => Some 4%nat
  | None, I64 => Some 8%nat
  | Some P8, _ => Some 1%nat
  | Some P16, _ => Some 2%nat
  | Some P32, I64 => Some 4%nat
  | Some P32, I32 => None
  end.

(** Sign extension of a [k]-byte unsigned number. *)
Definition sign_extend (k : nat) (z : Z) : Z :=
  if z <? 2 ^ (8 * Z.of_nat k - 1) then z else z - 2 ^ (8 * Z.of_nat k).

(** ** Modules *)

Record func : Type := mk_func {
  fn_params : list vt;
  fn_results : list vt;
  fn_locals : list vt;       (* beyond the parameters, zero-initialized *)
  fn_body : list instr
}.

Record global : Type := mk_global {
  gl_type : vt;
  gl_mut : bool;
  gl_init : Z
}.

(** An active data segment of the memory. *)
Record data : Type := mk_data {
  d_offset : N;
  d_bytes : list byte
}.

Inductive export_desc : Type :=
| EFunc (n : nat)
| EMem
| EGlobal (n : nat).

Record wmodule : Type := mk_wmodule {
  wm_funcs : list func;
  wm_globals : list global;
  wm_mem_min : N;                 (* pages *)
  wm_mem_max : option N;
  wm_data : list data;
  wm_exports : list (String.string * export_desc)
}.

Definition functype : Type := (list vt * list vt)%type.

(** The type section: one type per function, in order. *)
Definition wm_types (M : wmodule) : list functype :=
  map (fun f => (fn_params f, fn_results f)) (wm_funcs M).

Definition mem_limit (M : wmodule) : N :=
  match wm_mem_max M with Some x => N.min x max_pages | None => max_pages end.

(** ** States and outcomes *)

Record state : Type := mk_state {
  s_locals : list val;
  s_globals : list val;
  s_mem : mem
}.

Definition with_locals (s : state) (l : list val) : state := mk_state l (s_globals s) (s_mem s).
Definition with_globals (s : state) (g : list val) : state := mk_state (s_locals s) g (s_mem s).
Definition with_mem (s : state) (m : mem) : state := mk_state (s_locals s) (s_globals s) m.

Inductive outcome : Type :=
| ONormal (s : state) (st : list val)
| OBranch (n : nat) (s : state) (st : list val)
| OReturn (s : state) (st : list val)
| OTrap
| OOutOfFuel.

(** Replace element [n] by a value of the same type. *)
Fixpoint set_val (l : list val) (n : nat) (v : val) : option (list val) :=
  match l, n with
  | [], _ => None
  | x :: r, O => if vt_eqb (typeof x) (typeof v) then Some (v :: r) else None
  | x :: r, S n' => match set_val r n' v with Some r' => Some (x :: r') | None => None end
  end.

(** ** Instructions without nested code *)

Definition exec_load (s : state) (st : list val) (t : vt) (p : option (packsize * sx)) (off : N) : outcome :=
  match st with
  | V32 a :: st' =>
      match access_width t (option_map fst p) with
      | Some k =>
          let ea := (Z.to_N (wrap I32 a) + off)%N in
          if in_bounds (s_mem s) ea (N.of_nat k) then
            let u := le_Z (read_bytes (mem_bytes (s_mem s)) ea k) in
            let z := match p with Some (_, SX_S) => sign_extend k u | _ => u end in
            ONormal s (mkval t z :: st')
          else OTrap
      | None => OTrap
      end
  | _ => OTrap
  end.

Definition exec_store (s : state) (st : list val) (t : vt) (p : option packsize) (off : N) : outcome :=
  match st with
  | v :: V32 a :: st' =>
      match as_t t v, access_width t p with
      | Some z, Some k =>
          let ea := (Z.to_N (wrap I32 a) + off)%N in
          if in_bounds (s_mem s) ea (N.of_nat k) then
            let m := s_mem s in
            ONormal (with_mem s (mk_mem (write_bytes (mem_bytes m) ea (le_bytes k z)) (mem_pages m))) st'
          else OTrap
      | _, _ => OTrap
      end
  | _ => OTrap
  end.

Definition grow_mem (m : mem) (n : N) : mem :=
  let old := mem_size m in
  mk_mem (fun x => if (x <? old)%N then mem_bytes m x else x00) (mem_pages m + n).

Definition exec_basic (M : wmodule) (i : instr) (s : state) (st : list val) : outcome :=
  match i, st with
  | IConst t z, _ => ONormal s (mkval t z :: st)
  | IBin t o, vb :: va :: st' =>
      match as_t t va, as_t t vb with
      | Some a, Some b =>
          match eval_bin t o a b with Some r => ONormal s (mkval t r :: st') | None => OTrap end
      | _, _ => OTrap
      end
  | IRel t o, vb :: va :: st' =>
      match as_t t va, as_t t vb with
      | Some a, Some b => ONormal s (bool_val (eval_rel t o a b) :: st')
      | _, _ => OTrap
      end
  | IEqz t, va :: st' =>
      match as_t t va with Some a => ONormal s (bool_val (a =? 0) :: st') | None => OTrap end
  | IWrap, V64 z :: st' => ONormal s (V32 (wrap I32 z) :: st')
  | IExtendS, V32 z :: st' => ONormal s (V64 (wrap I64 (signed I32 z)) :: st')
  | IExtendU, V32 z :: st' => ONormal s (V64 (wrap I32 z) :: st')
  | IDrop, _ :: st' => ONormal s st'
  | ISelect, V32 c :: v2 :: v1 :: st' =>
      if vt_eqb (typeof v1) (typeof v2)
      then ONormal s ((if wrap I32 c =? 0 then v2 else v1) :: st')
      else OTrap
  | INop, _ => ONormal s st
  | ILocalGet n, _ =>
      match nth_error (s_locals s) n with Some v => ONormal s (v :: st) | None => OTrap end
  | ILocalSet n, v :: st' =>
      match set_val (s_locals s) n v with Some l => ONormal (with_locals s l) st' | None => OTrap end
  | ILocalTee n, v :: st' =>
      match set_val (s_locals s) n v with Some l => ONormal (with_locals s l) (v :: st') | None => OTrap end
  | IGlobalGet n, _ =>
      match nth_error (s_globals s) n with Some v => ONormal s (v :: st) | None => OTrap end
  | IGlobalSet n, v :: st' =>
      match set_val (s_globals s) n v with Some g => ONormal (with_globals s g) st' | None => OTrap end
  | ILoad t p off, _ => exec_load s st t p off
  | IStore t p off, _ => exec_store s st t p off
  | IMemSize, _ => ONormal s (V32 (Z.of_N (mem_pages (s_mem s))) :: st)
  | IMemGrow, V32 n :: st' =>
      let m := s_mem s in
      let new := (mem_pages m + Z.to_N (wrap I32 n))%N in
      if (new <=? mem_limit M)%N
      then ONormal (with_mem s (grow_mem m (Z.to_N (wrap I32 n)))) (V32 (Z.of_N (mem_pages m)) :: st')
      else ONormal s (V32 (wrap I32 (-1)) :: st')
  | IMemFill, V32 n :: V32 v :: V32 d :: st' =>
      let m := s_mem s in
      let d' := Z.to_N (wrap I32 d) in
      let n' := Z.to_N (wrap I32 n) in
      if in_bounds m d' n'
      then ONormal (with_mem s (mk_mem (fill_bytes (mem_bytes m) d' n' (byte_of_Z v)) (mem_pages m))) st'
      else OTrap
  | IMemCopy, V32 n :: V32 a :: V32 d :: st' =>
      let m := s_mem s in
      let d' := Z.to_N (wrap I32 d) in
      let a' := Z.to_N (wrap I32 a) in
      let n' := Z.to_N (wrap I32 n) in
      if in_bounds m d' n' && in_bounds m a' n'
      then ONormal (with_mem s (mk_mem (copy_bytes (mem_bytes m) d' a' n') (mem_pages m))) st'
      else OTrap
  | IBr n, _ => OBranch n s st
  | IBrIf n, V32 c :: st' => if wrap I32 c =? 0 then ONormal s st' else OBranch n s st'
  | IReturn, _ => OReturn s st
  | IUnreachable, _ => OTrap
  | _, _ => OTrap
  end.

(** ** Sequences, blocks and calls *)

(** Running a sequence, one instruction after another, by [ei]. *)
Fixpoint seq (ei : instr -> state -> list val -> outcome) (is : list instr) (s : state) (st : list val) : outcome :=
  match is with
  | [] => ONormal s st
  | i :: r =>
      match ei i s st with
      | ONormal s' st' => seq ei r s' st'
      | o => o
      end
  end.

(** Leaving a block of arity [n] whose body ended in [o], with [outer]
    the stack below the block. *)
Definition block_out (n : nat) (outer : list val) (o : outcome) : outcome :=
  match o with
  | ONormal s vs => if Nat.eqb (length vs) n then ONormal s (vs ++ outer) else OTrap
  | OBranch O s vs => if Nat.leb n (length vs) then ONormal s (firstn n vs ++ outer) else OTrap
  | OBranch (S k) s vs => OBranch k s vs
  | o => o
  end.

(** Returning from a call made from state [caller]: the callee's globals
    and memory, the caller's locals. *)
Definition call_out (caller : state) (nres : nat) (rest : list val) (o : outcome) : outcome :=
  match o with
  | ONormal s vs =>
      if Nat.eqb (length vs) nres then ONormal (mk_state (s_locals caller) (s_globals s) (s_mem s)) (vs ++ rest)
      else OTrap
  | OReturn s vs | OBranch O s vs =>
      if Nat.leb nres (length vs)
      then ONormal (mk_state (s_locals caller) (s_globals s) (s_mem s)) (firstn nres vs ++ rest)
      else OTrap
  | OBranch (S _) _ _ => OTrap
  | OTrap => OTrap
  | OOutOfFuel => OOutOfFuel
  end.

Fixpoint args_ok (ts : list vt) (vs : list val) : bool :=
  match ts, vs with
  | [], [] => true
  | t :: ts', v :: vs' => vt_eqb t (typeof v) && args_ok ts' vs'
  | _, _ => false
  end.

(** The locals a call starts with. *)
Definition call_locals (fn : func) (args : list val) : list val :=
  args ++ map default_val (fn_locals fn).

(** One instruction, with [run] running code at the next lower fuel (the
    body of a callee, or a loop re-entered). *)
Fixpoint step (M : wmodule) (run : list instr -> state -> list val -> outcome)
    (i : instr) (s : state) (st : list val) {struct i} : outcome :=
  match i with
  | IBlock bt body => block_out (bt_arity bt) st (seq (step M run) body s [])
  | ILoop bt body =>
      match seq (step M run) body s [] with
      | OBranch O s' _ => run [ILoop bt body] s' st
      | o => block_out (bt_arity bt) st o
      end
  | IIf bt a b =>
      match st with
      | V32 c :: st' =>
          if wrap I32 c =? 0
          then block_out (bt_arity bt) st' (seq (step M run) b s [])
          else block_out (bt_arity bt) st' (seq (step M run) a s [])
      | _ => OTrap
      end
  | ICall k =>
      match nth_error (wm_funcs M) k with
      | Some fn =>
          let np := length (fn_params fn) in
          if Nat.leb np (length st) then
            let args := rev (firstn np st) in
            if args_ok (fn_params fn) args then
              call_out s (length (fn_results fn)) (skipn np st)
                (run (fn_body fn) (mk_state (call_locals fn args) (s_globals s) (s_mem s)) [])
            else OTrap
          else OTrap
      | None => OTrap
      end
  | _ => exec_basic M i s st
  end.

(** The semantics: [is] from state [s] and stack [st] (top first). *)
Fixpoint exec (fuel : nat) (M : wmodule) (is : list instr) (s : state) (st : list val) {struct fuel} : outcome :=
  match fuel with
  | O => OOutOfFuel
  | S f => seq (step M (exec f M)) is s st
  end.

(** ** Instantiation and invocation *)

Definition init_globals (M : wmodule) : list val :=
  map (fun g => mkval (gl_type g) (gl_init g)) (wm_globals M).

Definition empty_mem (pages : N) : mem := mk_mem (fun _ => x00) pages.

Fixpoint load_data (m : mem) (ds : list data) : option mem :=
  match ds with
  | [] => Some m
  | d :: ds' =>
      if in_bounds m (d_offset d) (N.of_nat (length (d_bytes d)))
      then load_data (mk_mem (write_bytes (mem_bytes m) (d_offset d) (d_bytes d)) (mem_pages m)) ds'
      else None
  end.

(** The store a fresh instance starts with: globals and memory. [None] when
    a data segment does not fit (instantiation fails). *)
Definition instantiate (M : wmodule) : option (list val * mem) :=
  if (wm_mem_min M <=? mem_limit M)%N then
    match load_data (empty_mem (wm_mem_min M)) (wm_data M) with
    | Some m => Some (init_globals M, m)
    | None => None
    end
  else None.

Fixpoint find_export (name : String.string) (es : list (String.string * export_desc)) : option export_desc :=
  match es with
  | [] => None
  | (n, d) :: r => if String.eqb n name then Some d else find_export name r
  end.

(** Calling function [k] with arguments [args] (in order) on globals [g]
    and memory [m]; the callee runs with [fuel]. A normal outcome has the
    results on its stack (the last result on top) and no locals. *)
Definition invoke (fuel : nat) (M : wmodule) (k : nat) (args : list val) (g : list val) (m : mem) : outcome :=
  step M (exec fuel M) (ICall k) (mk_state [] g m) (rev args).

(** The results of an outcome, first result first, and its store. *)
Definition results (o : outcome) : option (list val * list val * mem) :=
  match o with
  | ONormal s st => Some (rev st, s_globals s, s_mem s)
  | _ => None
  end.

(** ** Unfolding *)

Lemma exec_S : forall f M is s st, exec (S f) M is s st = seq (step M (exec f M)) is s st.
Proof. reflexivity. Qed.

Lemma seq_nil : forall ei s st, seq ei [] s st = ONormal s st.
Proof. reflexivity. Qed.

Lemma seq_cons : forall ei i r s st,
  seq ei (i :: r) s st = match ei i s st with ONormal s' st' => seq ei r s' st' | o => o end.
Proof. reflexivity. Qed.

Lemma seq_app : forall ei a b s st,
  seq ei (a ++ b) s st = match seq ei a s st with ONormal s' st' => seq ei b s' st' | o => o end.
Proof.
  induction a as [|i a IH]; intros b s st; [reflexivity |].
  cbn [app seq]. destruct (ei i s st); try reflexivity. apply IH.
Qed.

Lemma seq_normal_app : forall ei a b s st s' st',
  seq ei a s st = ONormal s' st' -> seq ei (a ++ b) s st = seq ei b s' st'.
Proof. intros. rewrite seq_app, H. reflexivity. Qed.

(** ** Fuel *)

(** Induction over instructions, through the nested sequences. *)
Lemma instr_ind' : forall (P : instr -> Prop),
  (forall bt body, Forall P body -> P (IBlock bt body)) ->
  (forall bt body, Forall P body -> P (ILoop bt body)) ->
  (forall bt a b, Forall P a -> Forall P b -> P (IIf bt a b)) ->
  (forall i, (forall bt body, i <> IBlock bt body) -> (forall bt body, i <> ILoop bt body) ->
             (forall bt a b, i <> IIf bt a b) -> P i) ->
  forall i, P i.
Proof.
  intros P HB HL HI HLeaf. fix IH 1. intros i.
  assert (all : forall l : list instr, Forall P l).
  { fix ALL 1. intros [|j r]; [constructor | constructor; [apply IH | apply ALL]]. }
  destruct i; try (apply HLeaf; intros; discriminate).
  - apply HB, all.
  - apply HL, all.
  - apply HI; apply all.
Qed.

Definition agrees (r1 r2 : list instr -> state -> list val -> outcome) : Prop :=
  forall is s st, r1 is s st <> OOutOfFuel -> r2 is s st = r1 is s st.

Lemma block_out_oof : forall n outer o, block_out n outer o <> OOutOfFuel -> o <> OOutOfFuel.
Proof. intros n outer o H E. subst. apply H. reflexivity. Qed.

Lemma call_out_oof : forall c n rest o, call_out c n rest o <> OOutOfFuel -> o <> OOutOfFuel.
Proof. intros c n rest o H E. subst. apply H. reflexivity. Qed.

Lemma seq_agree : forall (e1 e2 : instr -> state -> list val -> outcome) is,
  Forall (fun i => forall s st, e1 i s st <> OOutOfFuel -> e2 i s st = e1 i s st) is ->
  forall s st, seq e1 is s st <> OOutOfFuel -> seq e2 is s st = seq e1 is s st.
Proof.
  intros e1 e2 is Hall. induction Hall as [| i r Hi Hr IH]; intros s st H; [reflexivity |].
  cbn [seq] in *. destruct (e1 i s st) eqn:E1.
  - rewrite (Hi s st) by (rewrite E1; discriminate). rewrite E1. apply IH. exact H.
  - rewrite (Hi s st) by (rewrite E1; discriminate). rewrite E1. reflexivity.
  - rewrite (Hi s st) by (rewrite E1; discriminate). rewrite E1. reflexivity.
  - rewrite (Hi s st) by (rewrite E1; discriminate). rewrite E1. reflexivity.
  - exfalso. apply H. reflexivity.
Qed.

Lemma step_agree : forall M r1 r2, agrees r1 r2 ->
  forall i s st, step M r1 i s st <> OOutOfFuel -> step M r2 i s st = step M r1 i s st.
Proof.
  intros M r1 r2 Hr i.
  induction i as [bt body IHb | bt body IHb | bt a b IHa IHb | i Hn1 Hn2 Hn3] using instr_ind';
    intros s st H.
  - cbn [step] in *.
    rewrite (seq_agree (step M r1) (step M r2) body IHb s []) by exact (block_out_oof _ _ _ H).
    reflexivity.
  - cbn [step] in *.
    pose proof (seq_agree (step M r1) (step M r2) body IHb s []) as Hs.
    destruct (seq (step M r1) body s []) as [s' st' | [|k] s' st' | s' st' | |] eqn:E.
    all: try (exfalso; apply H; reflexivity).
    all: rewrite Hs by discriminate; try reflexivity.
    apply Hr. exact H.
  - cbn [step] in *. destruct st as [|[c|c] st']; try reflexivity.
    destruct (wrap I32 c =? 0).
    + rewrite (seq_agree (step M r1) (step M r2) b IHb s []) by exact (block_out_oof _ _ _ H). reflexivity.
    + rewrite (seq_agree (step M r1) (step M r2) a IHa s []) by exact (block_out_oof _ _ _ H). reflexivity.
  - destruct i; try (exfalso; eapply Hn1; reflexivity); try (exfalso; eapply Hn2; reflexivity);
      try (exfalso; eapply Hn3; reflexivity); try reflexivity.
    cbn [step] in *. destruct (nth_error (wm_funcs M) n) as [fn|]; [| reflexivity].
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; try reflexivity.
    unfold agrees in Hr. rewrite Hr by exact (call_out_oof _ _ _ _ H). reflexivity.
Qed.

(** More fuel does not change an outcome that did not run out of fuel. *)
Lemma exec_mono : forall f f' M is s st, (f <= f')%nat ->
  exec f M is s st <> OOutOfFuel -> exec f' M is s st = exec f M is s st.
Proof.
  induction f as [|f IH]; intros f' M is s st Hle H; [exfalso; apply H; reflexivity |].
  destruct f' as [|f']; [lia |]. rewrite !exec_S in *.
  apply seq_agree; [| exact H].
  apply Forall_forall. intros i _ s0 st0 Hi. apply step_agree; [| exact Hi].
  intros is' s1 st1 H1. apply IH; [lia | exact H1].
Qed.

Lemma step_mono : forall f f' M i s st, (f <= f')%nat ->
  step M (exec f M) i s st <> OOutOfFuel -> step M (exec f' M) i s st = step M (exec f M) i s st.
Proof.
  intros. apply step_agree; [| exact H0]. intros is s' st' H1. apply exec_mono; [exact H | exact H1].
Qed.

Lemma invoke_mono : forall f f' M k args g m, (f <= f')%nat ->
  invoke f M k args g m <> OOutOfFuel -> invoke f' M k args g m = invoke f M k args g m.
Proof. intros. unfold invoke in *. apply step_mono; assumption. Qed.
