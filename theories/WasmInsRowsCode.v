(** * Carried insertion through fresh merge scratch, with proved growth *)
From Stdlib Require Import ZArith NArith List.
From OC Require Import Types Gir WasmSub GirWasm WasmRows WasmMergeV WasmSortV.
Import ListNotations.
Local Open Scope Z_scope.

Definition ins_list_setup (sz : Z) : list instr :=
  [ILocalGet 0; ILocalSet 11; ILocalGet 1; ILocalSet 0; ILocalGet 1; ILocalSet 14;
   ph1blk (IConst I64 (-1))] ++ ph_alloc sz ++
  [ILocalGet 1; ILocalSet 14; ph2blk sz; ILocalGet 4; ILocalSet 2].

Definition ins_vec_setup : list instr :=
  [ILocalGet 0; ILocalSet 11; ILocalGet 2; ILocalSet 3; ILocalGet 1; ILocalSet 2].

Definition ins_load : list instr :=
  [ILocalGet 11; ILoad I32 None 0; ILocalSet 0;
   ILocalGet 11; ILoad I32 None 4; ILocalSet 1].

Definition ins_guard : list instr :=
  [ILocalGet 1; ILocalGet 3; IBin I32 BAdd;
   ILocalGet 11; ILoad I32 None 8; IRel I32 RGtU;
   IIf None [IUnreachable] []].

Definition ins_back (sz : Z) : list instr :=
  [ILocalGet 11; ILoad I32 None 0; ILocalGet 4;
   ILocalGet 1; ILocalGet 3; IBin I32 BAdd; IConst I32 sz; IBin I32 BMul; IMemCopy;
   ILocalGet 11; ILocalSet 0;
   ILocalGet 1; ILocalGet 3; IBin I32 BAdd; ILocalSet 1;
   IConst I32 0; ILocalSet 2;
   ILocalGet 0; ILocalGet 1; IStore I32 None 4;
   ILocalGet 0; ILocalGet 2; IStore I32 None 12; ILocalGet 0].

Definition ins_grow_stores : list instr :=
  [ILocalGet 11; ILocalGet 4; IStore I32 None 0;
   ILocalGet 11; ILocalGet 1; ILocalGet 3; IBin I32 BAdd; IStore I32 None 4;
   ILocalGet 11; ILocalGet 1; ILocalGet 3; IBin I32 BAdd;
   IConst I32 2; IBin I32 BMul; IStore I32 None 8; ILocalGet 11].

(** The merge scratch is the first half of the fresh capacity. Reserve
    its adjacent second half, then publish it; low-water stays unchanged. *)
Definition ins_grow (sz : Z) : list instr :=
  [ILocalGet 1; ILocalGet 3; IBin I32 BAdd; IConst I32 sz; IBin I32 BMul;
   ICall 0; IDrop] ++ ins_grow_stores.

Definition ins_choose (sz : Z) : list instr :=
  [ILocalGet 1; ILocalGet 3; IBin I32 BAdd;
   ILocalGet 11; ILoad I32 None 8; IRel I32 RGtU;
   IIf (Some I32) (ins_grow sz) (ins_back sz)].

Definition ins_merge (ts : list gty) : list instr :=
  let sz := Z.of_N (msize (YT ts)) in
  mv_pre sz ++
  (IBlock None [ILoop None (mvg sz (cmpb 1 0 2 8 ts) false)] :: mtail false) ++
  ins_choose sz.

Definition ins_types : list vt :=
  [I32; I32; I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32].

(** Within capacity, copy back and set low-water zero. Growth publishes
    a fresh doubled buffer and preserves the previous low-water word. *)
Definition f_insrows (tl : gty) (ts : list gty) : func :=
  let pars := I32 :: flat tl in
  mk_func pars [I32] (skipn (List.length pars) ins_types)
    (if (msize (YT ts) <? 2 ^ 31)%N then
       (match tl with
        | YL _ => ins_list_setup (Z.of_N (msize (YT ts)))
        | YV _ => ins_vec_setup
        | _ => [IUnreachable]
        end) ++ ins_load ++ ins_merge ts
     else [IUnreachable]).
