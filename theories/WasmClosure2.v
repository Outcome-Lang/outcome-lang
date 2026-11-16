(** * WasmClosure2: [PClosure] by breadth-first search, fewer passes (bench library, NOT proved)

    The instance of the reach pass's [PClosure] ([GirFuseReach]) for rows of
    two integers, as [WasmClosure.f_closure] (the same arguments, result,
    traps and locals convention), with one pass over the edges per call
    instead of four:

    - One pass over each of [tab] and [del] ([clq_scan]): the rows strictly
      increase (lexicographic, signed), or a trap ([cl_go] needs none of
      that but [E]'s; the search relies on it, and a trap is always
      allowed); and [lo], [hi], the least and greatest second column.
    - [E]'s first column ranges from its first row's to its last row's
      ([lo1], [hi1]): [R1 = hi1 - lo1 + 1] run entries (8 bytes each:
      the index range of an id's rows in [E]), zeroed. A range wider than
      [2^24], or than [8 |E| + 1024], traps; so does [hi1 < lo1].
    - One pass over [E] ([clq_epass]): the rows strictly increase (a first
      column above [hi1] traps too, so the run entries stay in bounds),
      [lo], [hi] take in the second column, and each id's run is written
      where the first column changes.
    - The node ids: [R = hi - lo + 1] seen bytes ([lo] and [hi] include
      [lo1], [hi1]). A range wider than [2^24], or than
      [8 (|tab| + |del| + |E|) + 1024], traps (the definition that asks for
      the closure keeps the loop for those, [GirFuseReach]; a trap is the
      server's fallback). A queued id's run entry is at [id - (lo1 - lo)]
      when that is below [R1]; others have no edges.
    - Per key [k] of [tab] and [del] (a merge of the two sorted arrays): the
      seen bytes of [tab]'s nodes of [k] set; [del]'s nodes of [k] queued;
      then level by level, each queued node's edges [(x, z)] (a row
      pointer from the run's start to its end): an unseen [z] is set and
      queued. A level that sets something is a round of [cl_go]'s that
      adds rows ([lv]); the levels of the key with the most give the
      rounds. The key's rows are then the seen ids in order ([(k, lo + i)],
      16 bytes each, appended to the arena, so the keys' rows are one
      array in [row_cmp] order), each byte cleared as it is read.
    - The fuel: [cl_go] has a value when [f >= rounds + 2]; otherwise a
      trap.

    Proof plan (docs/archive/research/wasm_backend.md, "Reach closure"):
    [ClosureSet.cl_go_is_depth] reduces the obligation to a search in any
    order: the output is the strictly sorted list of [tab]'s rows and the
    rows [ClosureSet.creach] reaches, and the fuel is two more than a
    bound on the edges each is reached by (the level a node is queued at).
    Locals: 0-3 [tab] and [del]'s pointers and counts, then [E] (one i32
    or two), then [f]; from [b] on the locals below. *)

From Stdlib Require Import ZArith NArith List.
From OC Require Import Types Gir WasmSub GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

Section Code.
  (** [b]: the first local after the parameters; [fl]: the fuel's. *)
  Variables (b fl : nat).

  Let Lep := b. Let Len := (b + 1)%nat. Let Li := (b + 2)%nat. Let Llo := (b + 3)%nat. Let Lhi := (b + 4)%nat.
  Let Lx := (b + 5)%nat. Let Ly := (b + 6)%nat. Let LR := (b + 7)%nat. Let Lruns := (b + 8)%nat.
  Let Lseen := (b + 9)%nat. Let Lq := (b + 10)%nat. Let Lti := (b + 11)%nat. Let Ldi := (b + 12)%nat.
  Let Lkey := (b + 13)%nat. Let Lqh := (b + 14)%nat. Let Lqt := (b + 15)%nat. Let Llend := (b + 16)%nat.
  Let Llv := (b + 17)%nat. Let Lmaxlv := (b + 18)%nat. Let Lcnt := (b + 19)%nat. Let Lout := (b + 20)%nat.
  Let Loutn := (b + 21)%nat. Let Lj := (b + 22)%nat. Let Ljend := (b + 23)%nat. Let Lz := (b + 24)%nat.
  Let Lp := (b + 25)%nat. Let La := (b + 26)%nat. Let Lb := (b + 27)%nat. Let Lpp := (b + 28)%nat.
  Let Llo1 := (b + 29)%nat. Let LR1 := (b + 30)%nat. Let Loff := (b + 31)%nat. Let Lhi1 := (b + 32)%nat.

  Definition clq_max64 : Z := 2 ^ 63 - 1.
  Definition clq_min64 : Z := - 2 ^ 63.

  (** Row [i] (local) of the array at local [p]: 16 bytes a row. *)
  Definition clq_rowa (p i : nat) : list instr := [ILocalGet p; ILocalGet i; IConst I32 4; IBin I32 BShl; IBin I32 BAdd].

  Definition clq_incr (k : nat) : list instr := [ILocalGet k; IConst I32 1; IBin I32 BAdd; ILocalSet k].

  (** Local [i] from 0 up to local [n] (unsigned). *)
  Definition clq_fori (i n : nat) (body : list instr) : list instr :=
    [IConst I32 0; ILocalSet i;
     IBlock None [ILoop None ([ILocalGet i; ILocalGet n; IRel I32 RGeU; IBrIf 1] ++ body ++ clq_incr i ++ [IBr 0])]].

  (** [lo], [hi] take in the value at [Ly]. *)
  Definition clq_mm : list instr :=
    [ILocalGet Ly; ILocalGet Llo; IRel I64 RLtS; IIf None [ILocalGet Ly; ILocalSet Llo] [];
     ILocalGet Ly; ILocalGet Lhi; IRel I64 RGtS; IIf None [ILocalGet Ly; ILocalSet Lhi] []].

  (** The rows at local [p] (count at [n]) strictly increase, or a trap;
      [lo], [hi] take in their second column. With a row, [Lx] is then the
      last row's first column. *)
  Definition clq_scan (p n : nat) : list instr :=
    [ILocalGet n; IEqz I32;
     IIf None [] (
       [ILocalGet p; ILocalTee Lp; ILoad I64 None 0; ILocalSet Lx;
        ILocalGet Lp; ILoad I64 None 8; ILocalSet Ly] ++ clq_mm ++
       [IConst I32 1; ILocalSet Li;
        IBlock None [ILoop None (
          [ILocalGet Li; ILocalGet n; IRel I32 RGeU; IBrIf 1;
           ILocalGet Lp; IConst I32 16; IBin I32 BAdd; ILocalTee Lp; ILoad I64 None 0; ILocalSet La;
           ILocalGet Lp; ILoad I64 None 8; ILocalSet Lb;
           ILocalGet Lx; ILocalGet La; IRel I64 RLtS;
           IIf None []
             [ILocalGet Lx; ILocalGet La; IRel I64 RNe; ILocalGet Ly; ILocalGet Lb; IRel I64 RGeS; IBin I32 BOr;
              IIf None [IUnreachable] []];
           ILocalGet La; ILocalSet Lx; ILocalGet Lb; ILocalSet Ly] ++ clq_mm ++ clq_incr Li ++ [IBr 0])]])].

  (** [E]'s first column's range from its first and last rows, and its run
      entries, zeroed. *)
  Definition clq_epre : list instr :=
    [ILocalGet Len; IEqz I32;
     IIf None [IConst I32 0; ILocalSet LR1; IConst I64 0; ILocalSet Llo1; IConst I64 0; ILocalSet Lhi1]
       [ILocalGet Lep; ILoad I64 None 0; ILocalSet Llo1;
        ILocalGet Lep; ILocalGet Len; IConst I32 4; IBin I32 BShl; IBin I32 BAdd; IConst I32 16; IBin I32 BSub;
        ILoad I64 None 0; ILocalSet Lhi1;
        ILocalGet Lhi1; ILocalGet Llo1; IBin I64 BSub; ILocalTee Lx;
        IConst I64 (2 ^ 24); IRel I64 RGeU; IIf None [IUnreachable] [];
        ILocalGet Lx; ILocalGet Len; IExtendU; IConst I64 3; IBin I64 BShl; IConst I64 1024; IBin I64 BAdd;
        IRel I64 RGeU; IIf None [IUnreachable] [];
        ILocalGet Lx; IWrap; IConst I32 1; IBin I32 BAdd; ILocalSet LR1];
     ILocalGet LR1; IConst I32 3; IBin I32 BShl; ICall 0; ILocalSet Lruns;
     ILocalGet Lruns; IConst I32 0; ILocalGet LR1; IConst I32 3; IBin I32 BShl; IMemFill].

  (** The run entry of the id at [x] (an i64 local), by [lo1]. *)
  Definition clq_runp (x : nat) : list instr :=
    [ILocalGet Lruns; ILocalGet x; ILocalGet Llo1; IBin I64 BSub; IWrap; IConst I32 3; IBin I32 BShl; IBin I32 BAdd].

  (** The one pass over [E]: sorted, or a trap; [lo], [hi]; the runs. *)
  Definition clq_epass : list instr :=
    [ILocalGet Len; IEqz I32;
     IIf None [] (
       [ILocalGet Lep; ILocalTee Lp; ILoad I64 None 0; ILocalSet Lx;
        ILocalGet Lp; ILoad I64 None 8; ILocalSet Ly] ++ clq_mm ++
       clq_runp Lx ++ [ILocalTee Lpp; IConst I32 0; IStore I32 None 0;
        IConst I32 1; ILocalSet Li;
        IBlock None [ILoop None (
          [ILocalGet Li; ILocalGet Len; IRel I32 RGeU; IBrIf 1;
           ILocalGet Lp; IConst I32 16; IBin I32 BAdd; ILocalTee Lp; ILoad I64 None 0; ILocalSet La;
           ILocalGet Lp; ILoad I64 None 8; ILocalSet Lb;
           ILocalGet Lx; ILocalGet La; IRel I64 RLtS;
           IIf None
             ([ILocalGet La; ILocalGet Lhi1; IRel I64 RGtS; IIf None [IUnreachable] [];
               ILocalGet Lpp; ILocalGet Li; IStore I32 None 4] ++
              clq_runp La ++ [ILocalTee Lpp; ILocalGet Li; IStore I32 None 0])
             [ILocalGet Lx; ILocalGet La; IRel I64 RNe; ILocalGet Ly; ILocalGet Lb; IRel I64 RGeS; IBin I32 BOr;
              IIf None [IUnreachable] []];
           ILocalGet La; ILocalSet Lx; ILocalGet Lb; ILocalSet Ly] ++ clq_mm ++ clq_incr Li ++ [IBr 0])];
        ILocalGet Lpp; ILocalGet Len; IStore I32 None 4])].

  (** The scans, the id range, its size [R], and the scratch: seen bytes
      (R, rounded to 8, zeroed), the queue (4 (R + |del|)). *)
  Definition clq_setup : list instr :=
    [IConst I64 clq_max64; ILocalSet Llo; IConst I64 clq_min64; ILocalSet Lhi] ++
    clq_scan 0 1 ++ clq_scan 2 3 ++ clq_epre ++ clq_epass ++
    [ILocalGet Len;
     IIf None
       [ILocalGet Lhi1; ILocalGet Lhi; IRel I64 RGtS; IIf None [ILocalGet Lhi1; ILocalSet Lhi] [];
        ILocalGet Llo1; ILocalGet Llo; IRel I64 RLtS; IIf None [ILocalGet Llo1; ILocalSet Llo] []]
       [];
     ILocalGet Llo; ILocalGet Lhi; IRel I64 RGtS;
     IIf None [IConst I32 0; ILocalSet LR; IConst I64 0; ILocalSet Llo]
       [ILocalGet Lhi; ILocalGet Llo; IBin I64 BSub; ILocalTee Lx;
        IConst I64 (2 ^ 24); IRel I64 RGeU; IIf None [IUnreachable] [];
        ILocalGet Lx; ILocalGet 1; ILocalGet 3; IBin I32 BAdd; ILocalGet Len; IBin I32 BAdd; IExtendU;
        IConst I64 3; IBin I64 BShl; IConst I64 1024; IBin I64 BAdd; IRel I64 RGeU; IIf None [IUnreachable] [];
        ILocalGet Lx; IWrap; IConst I32 1; IBin I32 BAdd; ILocalSet LR];
     ILocalGet Llo1; ILocalGet Llo; IBin I64 BSub; IWrap; ILocalSet Loff;
     ILocalGet LR; IConst I32 7; IBin I32 BAdd; IConst I32 (-8); IBin I32 BAnd; ICall 0; ILocalSet Lseen;
     ILocalGet Lseen; IConst I32 0; ILocalGet LR; IMemFill;
     ILocalGet LR; ILocalGet 3; IBin I32 BAdd; IConst I32 2; IBin I32 BShl; ICall 0; ILocalSet Lq].

  (** Queue [z] (an id, at local [Lz]) and count it. *)
  Definition clq_push : list instr :=
    [ILocalGet Lq; ILocalGet Lqt; IConst I32 2; IBin I32 BShl; IBin I32 BAdd; ILocalGet Lz; IStore I32 None 0] ++
    clq_incr Lqt.

  (** A run's bound (an index at [off] of the entry at [Lp]) as a row address. *)
  Definition clq_bound (off : N) : list instr :=
    [ILocalGet Lp; ILoad I32 None off; IConst I32 4; IBin I32 BShl; ILocalGet Lep; IBin I32 BAdd].

  (** Level by level from the queue; [lv] counts the levels that set a byte. *)
  Definition clq_bfs : list instr :=
    [IBlock None [ILoop None (
      [ILocalGet Lqh; ILocalGet Lqt; IRel I32 RGeU; IBrIf 1;
       ILocalGet Lqt; ILocalSet Llend;
       IBlock None [ILoop None (
         [ILocalGet Lqh; ILocalGet Llend; IRel I32 RGeU; IBrIf 1;
          ILocalGet Lq; ILocalGet Lqh; IConst I32 2; IBin I32 BShl; IBin I32 BAdd; ILoad I32 None 0;
          ILocalGet Loff; IBin I32 BSub; ILocalTee Lz; ILocalGet LR1; IRel I32 RLtU;
          IIf None
            ([ILocalGet Lruns; ILocalGet Lz; IConst I32 3; IBin I32 BShl; IBin I32 BAdd; ILocalSet Lp] ++
             clq_bound 0 ++ [ILocalSet Lj] ++ clq_bound 4 ++ [ILocalSet Ljend])
            [IConst I32 0; ILocalSet Lj; IConst I32 0; ILocalSet Ljend]] ++
         clq_incr Lqh ++
         [IBlock None [ILoop None (
            [ILocalGet Lj; ILocalGet Ljend; IRel I32 RGeU; IBrIf 1;
             ILocalGet Lj; ILoad I64 None 8; ILocalGet Llo; IBin I64 BSub; IWrap; ILocalTee Lz;
             ILocalGet Lseen; IBin I32 BAdd; ILocalTee Lp; ILoad I32 (Some (P8, SX_U)) 0; IEqz I32;
             IIf None ([ILocalGet Lp; IConst I32 1; IStore I32 (Some P8) 0] ++ clq_incr Lcnt ++ clq_push) [];
             ILocalGet Lj; IConst I32 16; IBin I32 BAdd; ILocalSet Lj; IBr 0])]] ++
         [IBr 0])];
       ILocalGet Lqt; ILocalGet Llend; IRel I32 RGtU; IIf None (clq_incr Llv) [];
       IBr 0])]].

  (** The key's rows: the seen ids in order, each byte cleared. *)
  Definition clq_emit : list instr :=
    [ILocalGet Lcnt; IConst I32 4; IBin I32 BShl; ICall 0; ILocalSet Lp;
     ILocalGet Loutn; ILocalGet Lcnt; IBin I32 BAdd; ILocalSet Loutn] ++
    clq_fori Li LR
      [ILocalGet Lseen; ILocalGet Li; IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0;
       IIf None [ILocalGet Lp; ILocalGet Lkey; IStore I64 None 0;
                 ILocalGet Lp; ILocalGet Li; IExtendU; ILocalGet Llo; IBin I64 BAdd; IStore I64 None 8;
                 ILocalGet Lp; IConst I32 16; IBin I32 BAdd; ILocalSet Lp;
                 ILocalGet Lseen; ILocalGet Li; IBin I32 BAdd; IConst I32 0; IStore I32 (Some P8) 0] []].

  (** One key: the smallest of the two arrays' next keys. *)
  Definition clq_group : list instr :=
    [ILocalGet Lti; ILocalGet 1; IRel I32 RLtU;
     IIf None (clq_rowa 0 Lti ++ [ILoad I64 None 0; ILocalSet Lkey]) [IConst I64 clq_max64; ILocalSet Lkey];
     ILocalGet Ldi; ILocalGet 3; IRel I32 RLtU;
     IIf None (clq_rowa 2 Ldi ++ [ILoad I64 None 0; ILocalTee Lx; ILocalGet Lkey; IRel I64 RLtS;
                              IIf None [ILocalGet Lx; ILocalSet Lkey] []]) [];
     IConst I32 0; ILocalSet Lcnt; IConst I32 0; ILocalSet Llv; IConst I32 0; ILocalSet Lqh; IConst I32 0; ILocalSet Lqt;
     (* the table's rows of the key: seen *)
     IBlock None [ILoop None (
       [ILocalGet Lti; ILocalGet 1; IRel I32 RGeU; IBrIf 1] ++
       clq_rowa 0 Lti ++
       [ILocalTee Lp; ILoad I64 None 0; ILocalGet Lkey; IRel I64 RNe; IBrIf 1;
        ILocalGet Lseen; ILocalGet Lp; ILoad I64 None 8; ILocalGet Llo; IBin I64 BSub; IWrap; IBin I32 BAdd;
        IConst I32 1; IStore I32 (Some P8) 0] ++
       clq_incr Lcnt ++ clq_incr Lti ++ [IBr 0])];
     (* the delta's rows of the key: queued *)
     IBlock None [ILoop None (
       [ILocalGet Ldi; ILocalGet 3; IRel I32 RGeU; IBrIf 1] ++
       clq_rowa 2 Ldi ++
       [ILocalTee Lp; ILoad I64 None 0; ILocalGet Lkey; IRel I64 RNe; IBrIf 1;
        ILocalGet Lp; ILoad I64 None 8; ILocalGet Llo; IBin I64 BSub; IWrap; ILocalSet Lz] ++
       clq_push ++ clq_incr Ldi ++ [IBr 0])]] ++
    clq_bfs ++
    [ILocalGet Llv; ILocalGet Lmaxlv; IRel I32 RGtU; IIf None [ILocalGet Llv; ILocalSet Lmaxlv] []] ++
    clq_emit.

  Definition clq_body : list instr :=
    clq_setup ++
    [IGlobalGet 0; ILocalSet Lout; IConst I32 0; ILocalSet Loutn; IConst I32 0; ILocalSet Lmaxlv;
     IConst I32 0; ILocalSet Lti; IConst I32 0; ILocalSet Ldi;
     IBlock None [ILoop None (
       [ILocalGet Lti; ILocalGet 1; IRel I32 RGeU; ILocalGet Ldi; ILocalGet 3; IRel I32 RGeU; IBin I32 BAnd; IBrIf 1] ++
       clq_group ++ [IBr 0])];
     (* the fuel: the rounds that add rows, one that adds none, and one more test *)
     ILocalGet fl; ILocalGet Lmaxlv; IExtendU; IConst I64 2; IBin I64 BAdd; IRel I64 RLtS; IIf None [IUnreachable] [];
     ILocalGet Lout; ILocalGet Loutn].
End Code.

Definition clq_locals : list vt :=
  [I32; I32; I32; I64; I64; I64; I64; I32; I32; I32; I32; I32; I32; I64; I32; I32; I32; I32; I32; I32; I32; I32; I32; I32;
   I32; I32; I64; I64; I32; I64; I32; I32; I64].

(** [eref]: the edges are a carried table (its header's pointer, whose
    first two words are the rows' pointer and count); else an array. *)
Definition f_closure2 (eref : bool) : func :=
  if eref then
    mk_func [I32; I32; I32; I32; I32; I64] [I32; I32] clq_locals
      ([ILocalGet 4; ILoad I32 None 0; ILocalSet 6; ILocalGet 4; ILoad I32 None 4; ILocalSet 7] ++ clq_body 6 5)
  else
    mk_func [I32; I32; I32; I32; I32; I32; I64] [I32; I32] clq_locals
      ([ILocalGet 4; ILocalSet 7; ILocalGet 5; ILocalSet 8] ++ clq_body 7 6).
