(** * WasmTabFold: [PGroupFoldT] by hash grouping over a table (bench library, NOT proved)

    The instance of the fusion pass's [PGroupFoldT] (rewrite 7 over the
    table, [GirFuseTab]) for a table of rows of three integers, key field
    [kc], the step [acc + x.(v2)] from the integer [z], where the value
    fields [v1 < v2] are the two fields other than [kc] ([GirFuseTab.tchoose]).

    Why one pass over the table gives [Gir.prim_sem]'s rows: for a strictly
    sorted table of integer rows (checked first: a trap, the fallback to the
    interpreter, otherwise), the pairs [((x.kc), (x.v1, x.v2))] are distinct
    (each holds the whole row), so [sort_dedup pair_cmp] only sorts them by
    (key, v1, v2); the rows of one key are then in table order (the table is
    sorted by (x0, x1, x2), and with [kc] fixed that is (v1, v2) order). So
    [cfold]'s right fold over a group's values is the sum of the group's
    rows taken from the LAST row of the table to the first, with [enc]'s
    range check after each step: one backward scan of the table, adding each
    row's [v2] field to its key's slot (a failed step makes the group
    [GInr GU] and stops its sum). The keys are then sorted (heapsort over
    the used-slot list) and the output list ([(key, sum block)] cells, sum
    block: tag 0 and the sum at 8, or tag 1) built from the largest key
    down, so it is in key order.

    Not proved. Locals: 0 the rows (ptr), 1 their count n (for a carried
    table, the parameter is its header and the prologue loads both), 2 i,
    3 cap, 4 T (slots of 16 bytes: key, sum), 5 F (a byte per slot: 0 empty,
    1 summing, 2 failed), 6 U (used slots), 7 m, 8 the row, 9 the key (i64),
    10 h, 11 the slot, 12 the new sum (i64), 13 the output, 14 the output's
    memory, 15 tmp, 16 child, 17 the heap's bound, 18 a key (i64), 19 root. *)

From Stdlib Require Import ZArith NArith List.
From OC Require Import Types Gir WasmSub.
Import ListNotations.

Local Open Scope Z_scope.

(** 0x9E3779B97F4A7C15 as a signed 64-bit constant (Fibonacci hashing). *)
Definition tf_hconst : Z := -7046029254386353131.

Definition li := 2%nat. Definition lcap := 3%nat. Definition lT := 4%nat. Definition lF := 5%nat.
Definition lU := 6%nat. Definition lm := 7%nat. Definition lrow := 8%nat. Definition lkey := 9%nat.
Definition lh := 10%nat. Definition ls := 11%nat. Definition lx := 12%nat. Definition lout := 13%nat.
Definition lmem := 14%nat. Definition lj := 15%nat. Definition lc := 16%nat. Definition lt := 17%nat.
Definition lk2 := 18%nat. Definition lr := 19%nat.

Definition tf_locals : list vt :=
  [I32; I32; I32; I32; I32; I32; I32; I64; I32; I32; I64; I32; I32; I32; I32; I32; I64; I32].

(** The rows are strictly increasing (lexicographic, signed); a trap otherwise. *)
Definition tf_field (off : N) : list instr :=
  [ILocalGet lrow; ILoad I64 None off; ILocalGet lrow; ILoad I64 None (off + 24); IRel I64 RLtS; IBrIf 0;
   ILocalGet lrow; ILoad I64 None off; ILocalGet lrow; ILoad I64 None (off + 24); IRel I64 RNe;
   IIf None [IUnreachable] []].

Definition tf_check : list instr :=
  [IConst I32 1; ILocalSet li;
   IBlock None [ILoop None
     ([ILocalGet li; ILocalGet 1; IRel I32 RGeU; IBrIf 1;
       ILocalGet 0; ILocalGet li; IConst I32 1; IBin I32 BSub; IConst I32 24; IBin I32 BMul; IBin I32 BAdd;
       ILocalSet lrow;
       IBlock None (tf_field 0 ++ tf_field 8 ++
         [ILocalGet lrow; ILoad I64 None 16; ILocalGet lrow; ILoad I64 None 40; IRel I64 RLtS; IBrIf 0;
          IUnreachable]);
       ILocalGet li; IConst I32 1; IBin I32 BAdd; ILocalSet li; IBr 0])]].

(** cap: the least power of 2 from 16 at least 2n; the slots, flags (zeroed) and used list. *)
Definition tf_setup : list instr :=
  [IConst I32 16; ILocalSet lcap;
   IBlock None [ILoop None
     [ILocalGet lcap; ILocalGet 1; IConst I32 1; IBin I32 BShl; IRel I32 RGeU; IBrIf 1;
      ILocalGet lcap; IConst I32 1; IBin I32 BShl; ILocalSet lcap; IBr 0]];
   ILocalGet lcap; IConst I32 4; IBin I32 BShl; ICall 0; ILocalSet lT;
   ILocalGet lcap; ICall 0; ILocalSet lF;
   ILocalGet lF; IConst I32 0; ILocalGet lcap; IMemFill;
   ILocalGet 1; IConst I32 3; IBin I32 BShl; IConst I32 8; IBin I32 BAdd; ICall 0; ILocalSet lU;
   IConst I32 0; ILocalSet lm].

Definition slot_of (h : nat) : list instr := [ILocalGet lT; ILocalGet h; IConst I32 4; IBin I32 BShl; IBin I32 BAdd].
Definition flag_of (h : nat) : list instr := [ILocalGet lF; ILocalGet h; IBin I32 BAdd].

(** The backward scan: each row's key found or claimed, its [v2] field added. *)
Definition tf_scan (z : Z) (kc v2 : nat) : list instr :=
  let z0 := if in_range z then z else 0 in
  let f0 := if in_range z then 1 else 2 in
  [ILocalGet 1; ILocalSet li;
   IBlock None [ILoop None
     ([ILocalGet li; IEqz I32; IBrIf 1;
       ILocalGet li; IConst I32 1; IBin I32 BSub; ILocalSet li;
       ILocalGet 0; ILocalGet li; IConst I32 24; IBin I32 BMul; IBin I32 BAdd; ILocalSet lrow;
       ILocalGet lrow; ILoad I64 None (N.of_nat (8 * kc)); ILocalSet lkey;
       ILocalGet lkey; IConst I64 tf_hconst; IBin I64 BMul; IConst I64 32; IBin I64 BShrU; IWrap;
       ILocalGet lcap; IConst I32 1; IBin I32 BSub; IBin I32 BAnd; ILocalSet lh;
       IBlock None [ILoop None
         (flag_of lh ++ [ILoad I32 (Some (P8, SX_U)) 0; IEqz I32;
          IIf None
            (slot_of lh ++ [ILocalTee ls; ILocalGet lkey; IStore I64 None 0;
             ILocalGet ls; IConst I64 z0; IStore I64 None 8] ++
             flag_of lh ++ [IConst I32 f0; IStore I32 (Some P8) 0;
             ILocalGet lU; ILocalGet lm; IConst I32 2; IBin I32 BShl; IBin I32 BAdd; ILocalGet lh; IStore I32 None 0;
             ILocalGet lm; IConst I32 1; IBin I32 BAdd; ILocalSet lm;
             IBr 2])
            []] ++
          slot_of lh ++ [ILocalTee ls; ILoad I64 None 0; ILocalGet lkey; IRel I64 REq; IBrIf 1;
          ILocalGet lh; IConst I32 1; IBin I32 BAdd; ILocalGet lcap; IConst I32 1; IBin I32 BSub; IBin I32 BAnd;
          ILocalSet lh; IBr 0])]] ++
      flag_of lh ++ [ILoad I32 (Some (P8, SX_U)) 0; IConst I32 1; IRel I32 REq;
      IIf None
        [ILocalGet ls; ILoad I64 None 8; ILocalGet lrow; ILoad I64 None (N.of_nat (8 * v2)); IBin I64 BAdd;
         ILocalTee lx; IConst I64 (2 ^ 62); IBin I64 BAdd; IConst I64 63; IBin I64 BShrU; IEqz I64;
         IIf None [ILocalGet ls; ILocalGet lx; IStore I64 None 8]
           (flag_of lh ++ [IConst I32 2; IStore I32 (Some P8) 0])]
        [];
       IBr 0])]].

(** The used list's entry [i] (its address), and the key of the slot an entry names. *)
Definition uaddr (i : nat) : list instr := [ILocalGet lU; ILocalGet i; IConst I32 2; IBin I32 BShl; IBin I32 BAdd].
Definition ukey (i : nat) (off : N) : list instr :=
  [ILocalGet lT] ++ uaddr i ++ [ILoad I32 None off; IConst I32 4; IBin I32 BShl; IBin I32 BAdd; ILoad I64 None 0].

(** Sift the entry at root (local 19) down in the heap of the first (local 17) entries. *)
Definition tf_sift : instr :=
  IBlock None [ILoop None
    ([ILocalGet lr; IConst I32 1; IBin I32 BShl; IConst I32 1; IBin I32 BAdd; ILocalTee lc;
      ILocalGet lt; IRel I32 RGeU; IBrIf 1;
      ILocalGet lc; IConst I32 1; IBin I32 BAdd; ILocalGet lt; IRel I32 RLtU;
      IIf None
        (ukey lc 4 ++ ukey lc 0 ++ [IRel I64 RGtS;
         IIf None [ILocalGet lc; IConst I32 1; IBin I32 BAdd; ILocalSet lc] []])
        []] ++
     ukey lr 0 ++ ukey lc 0 ++ [IRel I64 RGeS; IBrIf 1] ++
     uaddr lr ++ [ILoad I32 None 0; ILocalSet lj] ++
     uaddr lr ++ uaddr lc ++ [ILoad I32 None 0; IStore I32 None 0] ++
     uaddr lc ++ [ILocalGet lj; IStore I32 None 0;
     ILocalGet lc; ILocalSet lr; IBr 0])].

(** Heapsort of the used list by key. *)
Definition tf_sort : list instr :=
  [ILocalGet lm; IConst I32 1; IBin I32 BShrU; ILocalSet li;
   IBlock None [ILoop None
     [ILocalGet li; IEqz I32; IBrIf 1;
      ILocalGet li; IConst I32 1; IBin I32 BSub; ILocalTee li; ILocalSet lr;
      ILocalGet lm; ILocalSet lt; tf_sift; IBr 0]];
   ILocalGet lm; ILocalSet li;
   IBlock None [ILoop None
     ([ILocalGet li; IConst I32 1; IRel I32 RLeU; IBrIf 1;
       ILocalGet li; IConst I32 1; IBin I32 BSub; ILocalSet li;
       ILocalGet lU; ILoad I32 None 0; ILocalSet lj;
       ILocalGet lU] ++ uaddr li ++ [ILoad I32 None 0; IStore I32 None 0] ++
      uaddr li ++ [ILocalGet lj; IStore I32 None 0;
       IConst I32 0; ILocalSet lr; ILocalGet li; ILocalSet lt; tf_sift; IBr 0])]].

(** The output list from the largest key down: per key a cell (next; the
    key at 8; the sum block's pointer at 16) and its sum block at 24 (tag;
    the sum at 8), 40 bytes from one allocation. *)
Definition tf_emit : list instr :=
  [ILocalGet lm; IConst I32 40; IBin I32 BMul; ICall 0; ILocalSet lmem;
   IConst I32 0; ILocalSet lout;
   ILocalGet lm; ILocalSet li;
   IBlock None [ILoop None
     ([ILocalGet li; IEqz I32; IBrIf 1;
       ILocalGet li; IConst I32 1; IBin I32 BSub; ILocalSet li] ++
      uaddr li ++ [ILoad I32 None 0; ILocalSet lh] ++
      slot_of lh ++ [ILocalSet ls;
       ILocalGet lmem] ++ flag_of lh ++ [ILoad I32 (Some (P8, SX_U)) 0; IConst I32 1; IRel I32 RNe; IStore I32 None 24;
       ILocalGet lmem; ILocalGet ls; ILoad I64 None 8; IStore I64 None 32;
       ILocalGet lmem; ILocalGet lout; IStore I32 None 0;
       ILocalGet lmem; ILocalGet ls; ILoad I64 None 0; IStore I64 None 8;
       ILocalGet lmem; ILocalGet lmem; IConst I32 24; IBin I32 BAdd; IStore I32 None 16;
       ILocalGet lmem; ILocalSet lout;
       ILocalGet lmem; IConst I32 40; IBin I32 BAdd; ILocalSet lmem;
       IBr 0])];
   ILocalGet lout].

Definition tf_body (z : Z) (kc v2 : nat) : list instr := tf_check ++ tf_setup ++ tf_scan z kc v2 ++ tf_sort ++ tf_emit.

(** For a carried table (its header the one parameter) or an array view (ptr, count). *)
Definition f_tabfold (z : Z) (kc v2 : nat) (byref : bool) : func :=
  if byref then
    mk_func [I32] [I32] (I32 :: tf_locals)
      ([ILocalGet 0; ILoad I32 None 4; ILocalSet 1; ILocalGet 0; ILoad I32 None 0; ILocalSet 0] ++ tf_body z kc v2)
  else mk_func [I32; I32] [I32] tf_locals (tf_body z kc v2).
