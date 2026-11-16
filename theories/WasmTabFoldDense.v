(** * WasmTabFoldDense: [PGroupFoldT] without hashing or sorting when the keys are dense
    (bench library, NOT proved)

    The same contract and layout as [WasmTabFold.f_tabfold] (a table of rows
    of three integers, key field [kc], the step [acc + x.(v2)] from [z]; the
    rows checked strictly increasing first, a trap otherwise; the output
    list of [(key, sum block)] cells in key order), with one more decision
    made at run time. The pass that checks the rows' order also takes the
    least and the greatest key. When the keys span fewer than [4 n + 16]
    values ([n] rows; and [n] is below 2^24), a slot per value of the span
    replaces the hash table: the backward scan adds each row's field to the
    slot at [key - least] (no hash, no probe, no used list), and the output
    is read off the slots from the greatest key down, so nothing is sorted.
    Otherwise [WasmTabFold]'s code runs as it is (hash grouping, heapsort of
    the keys). Integer ids are the usual key, so the dense case is the usual
    one; report-300x1500's 300 customers took about half of the step's
    instructions in the heapsort.

    Why the dense scan gives the same rows: as in [WasmTabFold] (for a
    strictly sorted table the rows of one key are in table order, so the
    right fold over a group's values is the backward scan); a slot per key
    value holds exactly what the hash slot of that key held; and reading
    the slots downwards visits the keys in decreasing order, which is the
    order [tf_emit] takes them after its sort.

    Not proved; checked by [OL_GEN=check] agreement and by
    runtime/test/tabfold_wasm_agree.ml against [Gir.prim_sem]. Selected by
    runtime/wasmrt/girwasm.ml for the mixed library only.

    Locals: [WasmTabFold]'s (0 the rows, 1 their count, 2 .. 19), then 20
    the least key and 21 the greatest (i64), 22 the rows' end (i32), 23 the
    previous row's first field (i64). Dense slots are 16 bytes: the
    sum, then a flag word (0 empty, 1 summing, 2 failed), zeroed. *)

From Stdlib Require Import ZArith NArith List.
From OC Require Import Types Gir WasmSub WasmTabFold.
Import ListNotations.

Local Open Scope Z_scope.

Definition lmin := 20%nat. Definition lmax := 21%nat.

(** The rows strictly increasing (a trap otherwise), and the least and the
    greatest key, in one pass with a row pointer: the previous row's first
    field is kept in a local, so a row whose first field is above it (the
    usual case: the first field is the table's key) costs one load and one
    comparison; otherwise the full lexicographic comparison. With no row
    the two locals stay 0 and are not used. The rows' end is left in
    [lend] for the scan. *)
Definition lend := 22%nat. Definition lprev := 23%nat.

Definition tfd_check (kc : nat) : list instr :=
  [ILocalGet 1; IEqz I32;
   IIf None []
     [ILocalGet 0; ILocalSet lrow;
      ILocalGet 0; ILocalGet 1; IConst I32 24; IBin I32 BMul; IBin I32 BAdd; ILocalSet lend;
      ILocalGet lrow; ILoad I64 None (N.of_nat (8 * kc)); ILocalSet lmin; ILocalGet lmin; ILocalSet lmax;
      ILocalGet lrow; ILoad I64 None 0; ILocalSet lprev;
      ILocalGet lrow; IConst I32 24; IBin I32 BAdd; ILocalSet lrow;
      IBlock None [ILoop None
        [ILocalGet lrow; ILocalGet lend; IRel I32 RGeU; IBrIf 1;
         ILocalGet lrow; ILoad I64 None 0; ILocalSet lx;
         IBlock None
           [ILocalGet lprev; ILocalGet lx; IRel I64 RLtS; IBrIf 0;
            ILocalGet lprev; ILocalGet lx; IRel I64 RNe; IIf None [IUnreachable] [];
            ILocalGet lrow; IConst I32 24; IBin I32 BSub; ILocalSet lj;
            ILocalGet lj; ILoad I64 None 8; ILocalGet lrow; ILoad I64 None 8; IRel I64 RLtS; IBrIf 0;
            ILocalGet lj; ILoad I64 None 8; ILocalGet lrow; ILoad I64 None 8; IRel I64 RNe; IIf None [IUnreachable] [];
            ILocalGet lj; ILoad I64 None 16; ILocalGet lrow; ILoad I64 None 16; IRel I64 RLtS; IBrIf 0;
            IUnreachable];
         ILocalGet lx; ILocalSet lprev;
         ILocalGet lrow; ILoad I64 None (N.of_nat (8 * kc)); ILocalSet lkey;
         ILocalGet lkey; ILocalGet lmin; ILocalGet lkey; ILocalGet lmin; IRel I64 RLtS; ISelect; ILocalSet lmin;
         ILocalGet lkey; ILocalGet lmax; ILocalGet lkey; ILocalGet lmax; IRel I64 RGtS; ISelect; ILocalSet lmax;
         ILocalGet lrow; IConst I32 24; IBin I32 BAdd; ILocalSet lrow; IBr 0]]]].

(** Whether the dense slots are used: some row, fewer than 2^24 rows, and a
    span of keys (unsigned, so a wrapped difference is large) below
    [4 n + 16]. *)
Definition tfd_cond : list instr :=
  [ILocalGet 1; IEqz I32; IEqz I32;
   ILocalGet 1; IConst I32 16777216; IRel I32 RLtU; IBin I32 BAnd;
   ILocalGet lmax; ILocalGet lmin; IBin I64 BSub;
   ILocalGet 1; IExtendU; IConst I64 2; IBin I64 BShl; IConst I64 16; IBin I64 BAdd; IRel I64 RLtU;
   IBin I32 BAnd].

(** The slots (their number in [lcap]), zeroed; no group yet. *)
Definition tfd_setup : list instr :=
  [ILocalGet lmax; ILocalGet lmin; IBin I64 BSub; IWrap; IConst I32 1; IBin I32 BAdd; ILocalSet lcap;
   ILocalGet lcap; IConst I32 4; IBin I32 BShl; ICall 0; ILocalSet lT;
   ILocalGet lT; IConst I32 0; ILocalGet lcap; IConst I32 4; IBin I32 BShl; IMemFill;
   IConst I32 0; ILocalSet lm].

(** The backward scan: each row's field added to its key's slot, as
    [WasmTabFold.tf_scan] adds it to the key's hash slot; a row pointer
    from the rows' end ([lend]) down, the slot's flag kept in [lh]. *)
Definition tfd_scan (z : Z) (kc v2 : nat) : list instr :=
  let z0 := if in_range z then z else 0 in
  let f0 := if in_range z then 1 else 2 in
  [ILocalGet lend; ILocalSet lrow;
   IBlock None [ILoop None
     [ILocalGet lrow; ILocalGet 0; IRel I32 RLeU; IBrIf 1;
      ILocalGet lrow; IConst I32 24; IBin I32 BSub; ILocalSet lrow;
      ILocalGet lT; ILocalGet lrow; ILoad I64 None (N.of_nat (8 * kc)); ILocalGet lmin; IBin I64 BSub; IWrap;
      IConst I32 4; IBin I32 BShl; IBin I32 BAdd; ILocalTee ls;
      ILoad I32 None 8; ILocalTee lh; IEqz I32;
      IIf None
        [ILocalGet ls; IConst I64 z0; IStore I64 None 0;
         ILocalGet ls; IConst I32 f0; IStore I32 None 8;
         IConst I32 f0; ILocalSet lh;
         ILocalGet lm; IConst I32 1; IBin I32 BAdd; ILocalSet lm]
        [];
      ILocalGet lh; IConst I32 1; IRel I32 REq;
      IIf None
        [ILocalGet ls; ILoad I64 None 0; ILocalGet lrow; ILoad I64 None (N.of_nat (8 * v2)); IBin I64 BAdd;
         ILocalTee lx; IConst I64 (2 ^ 62); IBin I64 BAdd; IConst I64 63; IBin I64 BShrU; IEqz I64;
         IIf None [ILocalGet ls; ILocalGet lx; IStore I64 None 0]
           [ILocalGet ls; IConst I32 2; IStore I32 None 8]]
        [];
      IBr 0]]].

(** The output list from the greatest key down, in [WasmTabFold.tf_emit]'s
    layout (per key a cell: next, the key at 8, the sum block's pointer at
    16; its sum block at 24: tag, the sum at 8), one allocation for all. *)
Definition tfd_emit : list instr :=
  [ILocalGet lm; IConst I32 40; IBin I32 BMul; ICall 0; ILocalSet lmem;
   IConst I32 0; ILocalSet lout;
   ILocalGet lcap; ILocalSet li;
   IBlock None [ILoop None
     [ILocalGet li; IEqz I32; IBrIf 1;
      ILocalGet li; IConst I32 1; IBin I32 BSub; ILocalSet li;
      ILocalGet lT; ILocalGet li; IConst I32 4; IBin I32 BShl; IBin I32 BAdd; ILocalSet ls;
      ILocalGet ls; ILoad I32 None 8; ILocalTee lh; IEqz I32; IBrIf 0;
      ILocalGet lmem; ILocalGet lh; IConst I32 1; IRel I32 RNe; IStore I32 None 24;
      ILocalGet lmem; ILocalGet ls; ILoad I64 None 0; IStore I64 None 32;
      ILocalGet lmem; ILocalGet lout; IStore I32 None 0;
      ILocalGet lmem; ILocalGet lmin; ILocalGet li; IExtendU; IBin I64 BAdd; IStore I64 None 8;
      ILocalGet lmem; ILocalGet lmem; IConst I32 24; IBin I32 BAdd; IStore I32 None 16;
      ILocalGet lmem; ILocalSet lout;
      ILocalGet lmem; IConst I32 40; IBin I32 BAdd; ILocalSet lmem;
      IBr 0]];
   ILocalGet lout].

Definition tfd_body (z : Z) (kc v2 : nat) : list instr :=
  tfd_check kc ++ tfd_cond ++
  [IIf (Some I32) (tfd_setup ++ tfd_scan z kc v2 ++ tfd_emit)
                  (tf_setup ++ tf_scan z kc v2 ++ tf_sort ++ tf_emit)].

(** For a carried table (its header the one parameter) or an array view (ptr, count). *)
Definition f_tabfold_dense (z : Z) (kc v2 : nat) (byref : bool) : func :=
  if byref then
    mk_func [I32] [I32] (I32 :: tf_locals ++ [I64; I64; I32; I64])
      ([ILocalGet 0; ILoad I32 None 4; ILocalSet 1; ILocalGet 0; ILoad I32 None 0; ILocalSet 0] ++ tfd_body z kc v2)
  else mk_func [I32; I32] [I32] (tf_locals ++ [I64; I64; I32; I64]) (tfd_body z kc v2).
