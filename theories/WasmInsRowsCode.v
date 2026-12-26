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

(** ** Within the capacity: only the rows from the new rows' place on

    [ins_find]: how many old rows (locals 0 and 1: their address and count)
    lie below the first new row (local 2), by binary search: local 12 (13
    and 14: the search's end and middle, 15: the first old row's address).
    Afterwards locals 0 and 1 are the old rows from there on. *)
Definition ins_find_loop (sz : Z) (ts : list gty) : list instr :=
  [ILocalGet 12; ILocalGet 13; IRel I32 REq; IBrIf 1;
   ILocalGet 12; ILocalGet 13; IBin I32 BAdd; IConst I32 2; IBin I32 BDivU; ILocalSet 14;
   ILocalGet 15; ILocalGet 14; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 0;
   cmpb 1 0 2 8 ts; IConst I64 0; IRel I64 RLtS;
   IIf None [ILocalGet 14; IConst I32 1; IBin I32 BAdd; ILocalSet 12] [ILocalGet 14; ILocalSet 13];
   IBr 0].

Definition ins_find_pre : list instr :=
  [ILocalGet 0; ILocalSet 15; IConst I32 0; ILocalSet 12; ILocalGet 1; ILocalSet 13].

Definition ins_find_post (sz : Z) : list instr :=
  [ILocalGet 15; ILocalGet 12; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalTee 15; ILocalSet 0;
   ILocalGet 1; ILocalGet 12; IBin I32 BSub; ILocalSet 1].

Definition ins_find (sz : Z) (ts : list gty) : list instr :=
  ins_find_pre ++ IBlock None [ILoop None (ins_find_loop sz ts)] :: ins_find_post sz.

(** The merged tail (local 4) back to its place (local 15); then the count,
    and the low-water word lowered to the first row written: the rows below
    it are as they were, so the step's epilogue does not check them again. *)
Definition ins_tail_copy (sz : Z) : list instr :=
  [ILocalGet 15; ILocalGet 4;
   ILocalGet 1; ILocalGet 3; IBin I32 BAdd; IConst I32 sz; IBin I32 BMul; IMemCopy;
   ILocalGet 12; ILocalGet 1; IBin I32 BAdd; ILocalGet 3; IBin I32 BAdd; ILocalSet 1;
   ILocalGet 12; ILocalGet 11; ILoad I32 None 12;
   ILocalGet 12; ILocalGet 11; ILoad I32 None 12; IRel I32 RLtU; ISelect; ILocalSet 2;
   ILocalGet 11; ILocalSet 0;
   ILocalGet 0; ILocalGet 1; IStore I32 None 4;
   ILocalGet 0; ILocalGet 2; IStore I32 None 12; ILocalGet 0].

Definition ins_tail (ts : list gty) : list instr :=
  let sz := Z.of_N (msize (YT ts)) in
  ins_find sz ts ++
  (mv_pre sz ++ (IBlock None [ILoop None (mvg sz (cmpb 1 0 2 8 ts) false)] :: mtail false)) ++
  ins_tail_copy sz.

(** No new row: the table as it is. Past the capacity: the whole merge into
    a buffer of twice the rows ([ins_grow]). Else the tail alone, so that a
    row added at the end costs a search and one row. *)
Definition ins_body (ts : list gty) : list instr :=
  [ILocalGet 3; IEqz I32;
   IIf (Some I32) [ILocalGet 11]
     [ILocalGet 1; ILocalGet 3; IBin I32 BAdd; ILocalGet 11; ILoad I32 None 8; IRel I32 RGtU;
      IIf (Some I32) (ins_load ++ ins_merge ts) (ins_tail ts)]].

Definition ins_types : list vt :=
  [I32; I32; I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32].

(** Growth publishes a fresh doubled buffer and preserves the previous
    low-water word ([ins_merge], whose own copy-back [ins_back] this never
    reaches: [ins_body] takes the tail where the rows fit). *)
Definition f_insrows (tl : gty) (ts : list gty) : func :=
  let pars := I32 :: flat tl in
  mk_func pars [I32] (skipn (List.length pars) ins_types)
    (if (msize (YT ts) <? 2 ^ 31)%N then
       (match tl with
        | YL _ => ins_list_setup (Z.of_N (msize (YT ts)))
        | YV _ => ins_vec_setup
        | _ => [IUnreachable]
        end) ++ ins_load ++ ins_body ts
     else [IUnreachable]).
