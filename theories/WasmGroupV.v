(** * WasmGroupV: [PSortPairs] by hash grouping (the Wasm side of [GroupCore])

    [f_groupv kts vt] sorts a list of pairs [(k, v)] (key row [k] of flat
    columns [kts], flat value [v]) as [f_sortpairs] does, but groups the
    pairs by key before sorting:

    - phases 1 and 2 of [WasmSortV] (count, sortedness, copy into an array
      X); a sorted input is answered with X at once;
    - otherwise one allocation holds X, Y (n rows each), [cap = 2n] i32
      slots (zeroed), an i32 [next] per pair and three tables of key rows
      [K0], [K], [KY] (n rows of [YT [YT kts; YI]] each: a key and a slot
      index);
    - the hash pass ([hblk]): for i from n-1 down to 0, hash the key row's
      words (Fibonacci: [h = (h xor w) * 0x9E3779B97F4A7C15]), take the
      slot [((h >> 32) * cap) >> 32] and probe linearly; an empty slot is
      claimed (the key and the slot index appended to [K0]: the used-slot
      list), a slot whose head has an equal key ([WasmRows.cmpb] on the key
      columns) is joined; either way the pair is prepended to the slot's
      chain ([next[i] = slot; slot = i + 1]), so each chain is in input
      order. The probe gives up (traps) after [cap] slots;
    - the distinct keys are sorted: [K0] copied to [K] and sorted by
      [WasmSortV]'s generic passes ([outer_body] on [YT [YT kts; YI]] with
      [WasmPairs.pcmpb]);
    - the emit pass ([eblk]): for each sorted key row, its slot's chain is
      copied into Y (a trap if Y would overflow);
    - Y is copied back to X and [WasmSortV]'s passes sort X ([ph3]): when
      each key's values came in order, that is one scan.

    Correctness does not depend on the hash, on the probe finding the key,
    or on the chains being disjoint: the proof only uses that the pairs
    emitted are exactly the input's pairs as a set (every pair is on the
    chain of a claimed slot, every claimed slot is in [K0], the sort of
    [K0] keeps its elements), and the final passes sort and deduplicate.

    Locals: those of [f_sortv] ([WasmSortV.SL]); during the grouping, 14
    holds X and 15 the count n (the generic passes keep 10, 14 and 15). *)

From Stdlib Require Import ZArith NArith List Bool String Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall WasmCopy WasmPairs.
Import ListNotations.

Local Open Scope Z_scope.

(** 0x9E3779B97F4A7C15 as a signed 64-bit constant. *)
Definition hconst : Z := -7046029254386353131.

(** [h = (h xor w) * hconst] over [k] words of the row at local 2. *)
Fixpoint hash_words (k : nat) (off : N) : list instr :=
  match k with
  | O => []
  | S k' => [ILocalGet 9; ILocalGet 2; ILoad I64 None off; IBin I64 BXor; IConst I64 hconst; IBin I64 BMul; ILocalSet 9]
             ++ hash_words k' (off + 8)
  end.

Section GCode.
  Variables (kts : list gty) (vt : gty).
  Let sz := Z.of_N (msize (YT [YT kts; vt])).
  Let ksz := Z.of_N (msize (YT kts)).
  Let krow := Z.of_N (msize (YT [YT kts; YI])).

  (** The address of slot [l1] (slots at local 11). *)
  Definition slot_addr : list instr := [ILocalGet 11; ILocalGet 1; IConst I32 4; IBin I32 BMul; IBin I32 BAdd].

  (** Claim: the key of the row at local 2 and the slot index, at [K0]'s end (local 13). *)
  Definition claim : list instr :=
    copy_row_w ksz 13 2 0 ++
    [ILocalGet 13; ILocalGet 1; IExtendU; IStore I64 None (Z.to_N ksz);
     ILocalGet 13; IConst I32 krow; IBin I32 BAdd; ILocalSet 13].

  Definition probe_body : list instr :=
    slot_addr ++ [ILoad I32 None 0; ILocalTee 0; IEqz I32;
     IIf None (claim ++ [IBr 2]) [];
     ILocalGet 14; ILocalGet 0; IConst I32 1; IBin I32 BSub; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 0;
     cmpb 1 0 2 8 kts; IEqz I64; IBrIf 1;
     ILocalGet 1; IConst I32 1; IBin I32 BAdd; ILocalTee 1; ILocalGet 7; IRel I32 REq;
     IIf None [IConst I32 0; ILocalSet 1] [];
     ILocalGet 6; IConst I32 1; IBin I32 BSub; ILocalTee 6; IEqz I32; IIf None [IUnreachable] [];
     IBr 0].

  Definition probeblk : instr := IBlock None [ILoop None probe_body].

  (** Prepend pair [l5] to slot [l1]'s chain (next array at local 12). *)
  Definition insert : list instr :=
    [ILocalGet 12; ILocalGet 5; IConst I32 4; IBin I32 BMul; IBin I32 BAdd] ++ slot_addr ++ [ILoad I32 None 0; IStore I32 None 0] ++
    slot_addr ++ [ILocalGet 5; IConst I32 1; IBin I32 BAdd; IStore I32 None 0].

  Definition hstart : list instr :=
    [ILocalGet 5; IEqz I32; IBrIf 1;
     ILocalGet 5; IConst I32 1; IBin I32 BSub; ILocalSet 5;
     ILocalGet 14; ILocalGet 5; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 2;
     IConst I64 0; ILocalSet 9].

  Definition hslot : list instr :=
    [ILocalGet 9; IConst I64 32; IBin I64 BShrU; ILocalGet 7; IExtendU; IBin I64 BMul; IConst I64 32; IBin I64 BShrU; IWrap; ILocalSet 1;
     ILocalGet 7; ILocalSet 6].

  Definition hbody : list instr :=
    hstart ++ hash_words (Z.to_nat (ksz / 8)) 0 ++ hslot ++ [probeblk] ++ insert ++ [IBr 0].

  Definition hblk : instr := IBlock None [ILoop None hbody].

  (** After phase 2 (X at local 4, n at 3, X's end at 5): the stash, the
      slot, next and [K0] addresses, the zeroed slots, i = n. *)
  Definition gsetup : list instr :=
    [ILocalGet 4; ILocalSet 14; ILocalGet 3; ILocalSet 15;
     ILocalGet 5; ILocalGet 15; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 11;
     ILocalGet 15; IConst I32 2; IBin I32 BMul; ILocalSet 7;
     ILocalGet 11; ILocalGet 7; IConst I32 4; IBin I32 BMul; IBin I32 BAdd; ILocalSet 12;
     ILocalGet 12; ILocalGet 15; IConst I32 4; IBin I32 BMul; IBin I32 BAdd; ILocalSet 13;
     ILocalGet 11; IConst I32 0; ILocalGet 7; IConst I32 4; IBin I32 BMul; IMemFill;
     ILocalGet 15; ILocalSet 5].

  (** [K0] (from local 12 + 4n to local 13) copied to [K]; the key sort's
      locals: X = K, Y = K + n rows, eX = K's end. *)
  Definition ksetup : list instr :=
    [ILocalGet 12; ILocalGet 15; IConst I32 4; IBin I32 BMul; IBin I32 BAdd; ILocalSet 0;
     ILocalGet 0; ILocalGet 15; IConst I32 krow; IBin I32 BMul; IBin I32 BAdd; ILocalSet 4;
     ILocalGet 4; ILocalGet 0; ILocalGet 13; ILocalGet 0; IBin I32 BSub; IMemCopy;
     ILocalGet 4; ILocalGet 15; IConst I32 krow; IBin I32 BMul; IBin I32 BAdd; ILocalSet 11;
     ILocalGet 4; ILocalGet 13; ILocalGet 0; IBin I32 BSub; IBin I32 BAdd; ILocalSet 12].

  Definition ksortblk : instr := IBlock None [ILoop None (outer_body krow (pcmpb 1 0 2 8 kts YI))].

  (** The emit pass: sorted key rows from local 1 to local 12; output
      cursor 5, its end 13 (the slots), next array at 6. *)
  Definition wbody : list instr :=
    [ILocalGet 2; IEqz I32; IBrIf 1;
     ILocalGet 5; ILocalGet 13; IRel I32 REq; IIf None [IUnreachable] [];
     ILocalGet 14; ILocalGet 2; IConst I32 1; IBin I32 BSub; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 0] ++
    copy_row_w sz 5 0 0 ++
    [ILocalGet 5; IConst I32 sz; IBin I32 BAdd; ILocalSet 5;
     ILocalGet 6; ILocalGet 2; IConst I32 1; IBin I32 BSub; IConst I32 4; IBin I32 BMul; IBin I32 BAdd; ILoad I32 None 0; ILocalSet 2;
     IBr 0].

  Definition wblk : instr := IBlock None [ILoop None wbody].

  Definition ebody : list instr :=
    [ILocalGet 1; ILocalGet 12; IRel I32 REq; IBrIf 1;
     ILocalGet 13; ILocalGet 1; ILoad I64 None (Z.to_N ksz); IWrap; IConst I32 4; IBin I32 BMul; IBin I32 BAdd; ILoad I32 None 0; ILocalSet 2;
     wblk;
     ILocalGet 1; IConst I32 krow; IBin I32 BAdd; ILocalSet 1;
     IBr 0].

  Definition eblk : instr := IBlock None [ILoop None ebody].

  (** After the key sort (sorted rows at local 11, count at 3). *)
  Definition esetup : list instr :=
    [ILocalGet 11; ILocalSet 1;
     ILocalGet 11; ILocalGet 3; IConst I32 krow; IBin I32 BMul; IBin I32 BAdd; ILocalSet 12;
     ILocalGet 14; ILocalGet 15; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 5;
     ILocalGet 5; ILocalGet 15; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 13;
     ILocalGet 13; ILocalGet 15; IConst I32 8; IBin I32 BMul; IBin I32 BAdd; ILocalSet 6].

  (** Y (from X + n rows to local 5) back to X; the final passes' locals:
      X, n' = rows emitted, Y = X + n rows, eX = X + n' rows. *)
  Definition fsetup : list instr :=
    [ILocalGet 14; ILocalGet 15; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 11;
     ILocalGet 14; ILocalGet 11; ILocalGet 5; ILocalGet 11; IBin I32 BSub; IMemCopy;
     ILocalGet 5; ILocalGet 11; IBin I32 BSub; IConst I32 sz; IBin I32 BDivU; ILocalSet 3;
     ILocalGet 14; ILocalSet 4;
     ILocalGet 14; ILocalGet 5; ILocalGet 11; IBin I32 BSub; IBin I32 BAdd; ILocalSet 12].

  Definition fsort : list instr :=
    [ph3blk sz (pcmpb 1 0 2 8 kts vt); ILocalGet 11; ILocalSet 4].

  Definition gphase : list instr :=
    gsetup ++ [hblk] ++ ksetup ++ [ksortblk] ++ esetup ++ [eblk] ++ fsetup ++ fsort.

  (** The allocation: n rows when sorted; otherwise 2n rows, 12 bytes and
      three key rows per pair. *)
  Definition g_alloc : list instr :=
    [ILocalGet 3; IExtendU; IConst I64 sz; IBin I64 BMul;
     ILocalGet 15; IExtendU; IConst I64 1; IBin I64 BAdd; IBin I64 BMul;
     ILocalGet 3; IExtendU; IConst I64 (12 + 3 * krow); IBin I64 BMul; ILocalGet 15; IExtendU; IBin I64 BMul;
     IBin I64 BAdd; ILocalSet 10;
     ILocalGet 10; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
     ILocalGet 10; IWrap; ICall 0; ILocalTee 4; ILocalSet 5].

  Definition group_body : list instr :=
    [ILocalGet 0; ILocalSet 1; ILocalGet 0; ILocalSet 14; ph1blk (pcmpb 1 0 2 8 kts vt)] ++
    g_alloc ++
    [ILocalGet 1; ILocalSet 14; ph2blk sz;
     ILocalGet 15; IIf None gphase [];
     ILocalGet 4; ILocalGet 3].
End GCode.

Definition f_groupv (kts : list gty) (vt : gty) : func :=
  mk_func [I32] [I32; I32] [I32; I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32]
    (group_body kts vt).
