(** * WasmGroupFold: [PGroupFold] by hash grouping (bench library, NOT proved)

    The instance of the fusion pass's [PGroupFold] (rewrite 7,
    [GirFuseFold]) for what report makes: one integer key, values [(o, a)]
    of two integers, the step [acc + a] from the integer [z]. [f_groupfold
    z] runs [WasmGroupV.f_groupv]'s passes (the pairs grouped by a hash of
    the key, the keys sorted, each group's values sorted: the pairs'
    [sort_dedup], in an array X of n rows), then one pass from the last row
    down: each run of equal keys is one group, its values' [a]s summed from
    the last to the first (the right fold of [cfold]) with the range check
    of [enc] after each step (a step out of range makes the group [GInr GU]
    and stops its sum), and the row [(key, sum block)] is put in front of
    the output list. So the output list is in key order: [map grefold] of
    the group rows, as [Gir.prim_sem] says.

    Not proved: [GroupCore] (theories/WasmGroup.v) is the value-level core
    a proof would refine; [WasmGroupV]'s own instance is not proved either.
    Locals: [f_groupv]'s (0-15), then 16 i, 17 k, 18 acc (i64), 19 ok, 20
    the output list, 21 the sum block, 22 the step's value (i64), 23 the
    group's key (i64), 24 the cell. Sum blocks and cells hold their payload
    at [GirWasm.payload] (8). *)

From Stdlib Require Import ZArith NArith List.
From OC Require Import Types Gir WasmSub GirWasm WasmGroupV.
Import ListNotations.

Local Open Scope Z_scope.

(** Row [j] (local) of X (local 4): rows of 24 bytes (key, o, a). *)
Definition rowa (j : nat) : list instr := [ILocalGet 4; ILocalGet j; IConst I32 24; IBin I32 BMul; IBin I32 BAdd].

(** One step: if the sum is still in range, add row k's [a] and check. *)
Definition gf_step : list instr :=
  [ILocalGet 19;
   IIf None
     ([ILocalGet 18] ++ rowa 17 ++ [ILoad I64 None 16; IBin I64 BAdd; ILocalTee 22;
      IConst I64 (2 ^ 62); IBin I64 BAdd; IConst I64 63; IBin I64 BShrU; IEqz I64;
      IIf None [ILocalGet 22; ILocalSet 18] [IConst I32 0; ILocalSet 19]])
     []].

(** The group of row i - 1: k down while the row above has the same key. *)
Definition gf_group : instr :=
  IBlock None [ILoop None
    (gf_step ++
     [ILocalGet 17; IEqz I32; IBrIf 1;
      ILocalGet 4; ILocalGet 17; IConst I32 1; IBin I32 BSub; IConst I32 24; IBin I32 BMul; IBin I32 BAdd;
      ILoad I64 None 0; ILocalGet 23; IRel I64 RNe; IBrIf 1;
      ILocalGet 17; IConst I32 1; IBin I32 BSub; ILocalSet 17;
      IBr 0])].

Definition gf_emit (z : Z) : list instr :=
  [IConst I32 0; ILocalSet 20; ILocalGet 3; ILocalSet 16;
   IBlock None [ILoop None
     ([ILocalGet 16; IEqz I32; IBrIf 1;
       ILocalGet 16; IConst I32 1; IBin I32 BSub; ILocalSet 17] ++
      rowa 17 ++ [ILoad I64 None 0; ILocalSet 23;
       IConst I64 z; ILocalSet 18; IConst I32 1; ILocalSet 19;
       gf_group;
       (* the sum block: tag 0 and the sum, or tag 1 (payload at
          [GirWasm.payload] = 8) *)
       IConst I32 16; ICall 0; ILocalSet 21;
       ILocalGet 21; ILocalGet 19; IEqz I32; IStore I32 None 0;
       ILocalGet 21; ILocalGet 18; IStore I64 None 8;
       (* the cell: next, then the row at 8: the key, the sum block *)
       IConst I32 20; ICall 0; ILocalSet 24;
       ILocalGet 24; ILocalGet 20; IStore I32 None 0;
       ILocalGet 24; ILocalGet 23; IStore I64 None 8;
       ILocalGet 24; ILocalGet 21; IStore I32 None 16;
       ILocalGet 24; ILocalSet 20;
       ILocalGet 17; ILocalSet 16;
       IBr 0])];
   ILocalGet 20].

(** [f_groupv]'s body without its result (X at local 4, n at local 3). *)
Definition gf_groups : list instr :=
  let b := group_body [YI] (YT [YI; YI]) in firstn (length b - 2) b.

Definition f_groupfold (z : Z) : func :=
  mk_func [I32] [I32]
    [I32; I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32;
     I32; I32; I64; I32; I32; I32; I64; I64; I32]
    (gf_groups ++ gf_emit z).
