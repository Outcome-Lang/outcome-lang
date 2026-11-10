(** * WasmClosure: [PClosure] by breadth-first search (bench library, NOT proved)

    The instance of the reach pass's [PClosure] ([GirFuseReach]) for rows of
    two integers: [f_closure eref] takes the table [tab] and the delta [del]
    (arrays of [(k, n)] rows, 16 bytes each), the edges [E] (a carried table,
    its header's pointer, when [eref]; else an array) and the fuel [f] (an
    i64), and returns the table [cl_go] ends with, as an array.

    - Checks: [E], [tab] and [del] strictly sorted (lexicographic, signed);
      otherwise a trap. ([cl_go] needs none of them but [E]'s; the search
      relies on all three, and a trap is always allowed.)
    - The node ids: [lo], [hi] the least and greatest second column of
      [tab], [del] and [E]; [R = hi - lo + 1] seen bytes. A range wider
      than [2^24], or than [8 (|tab| + |del| + |E|) + 1024], traps (the
      fallback; a sorted seen-set with binary-search membership is the
      planned general case).
    - [E]'s runs: per node id, the index range of its rows in [E] (one pass:
      [E] is sorted by its first column), 8 bytes per id, zeroed first.
    - Per key [k] of [tab] and [del] (a merge of the two sorted arrays): the
      seen bytes of [tab]'s nodes of [k] set; [del]'s nodes of [k] queued;
      then level by level, each queued node's edges [(x, z)]: an unseen [z]
      is set and queued. A level that sets something is a round of
      [cl_go]'s that adds rows ([lv]); the levels of the key with the most
      give the rounds. The key's rows are then the seen ids in order
      ([(k, lo + i)], 16 bytes each, appended to the arena, so the keys'
      rows are one array in [row_cmp] order), each byte cleared as it is
      read.
    - The fuel: [cl_go] has a value when [f >= rounds + 2]; otherwise a
      trap.

    Proof plan (research_notes/wasm_backend.md, "Reach piece"): the BFS is
    [cl_go] with sets for the sorted lists: after level r of key k, the
    seen bytes are the rows of key k of [cl_go]'s table after round r, the
    queue's level-r segment its round-r delta of key k (as a set), and the
    output scan is [sort_dedup] of a set. Locals: 0-3 [tab] and [del]'s
    pointers and counts, then [E] (one i32 or two), then [f]; from [b] on
    the locals below. *)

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
  Let Lp := (b + 25)%nat.

  Definition cl_max64 : Z := 2 ^ 63 - 1.
  Definition cl_min64 : Z := - 2 ^ 63.

  (** Row [i] (local) of the array at local [p]: 16 bytes a row. *)
  Definition cl_rowa (p i : nat) : list instr := [ILocalGet p; ILocalGet i; IConst I32 4; IBin I32 BShl; IBin I32 BAdd].

  Definition cl_incr (k : nat) : list instr := [ILocalGet k; IConst I32 1; IBin I32 BAdd; ILocalSet k].

  (** Local [i] from 0 up to local [n] (unsigned). *)
  Definition cl_fori (i n : nat) (body : list instr) : list instr :=
    [IConst I32 0; ILocalSet i;
     IBlock None [ILoop None ([ILocalGet i; ILocalGet n; IRel I32 RGeU; IBrIf 1] ++ body ++ cl_incr i ++ [IBr 0])]].

  (** The rows at local [p] (count at [n]) strictly increase, or a trap. *)
  Definition cl_chk_sorted (p n : nat) : list instr :=
    [IConst I32 1; ILocalSet Li;
     IBlock None [ILoop None (
       [ILocalGet Li; ILocalGet n; IRel I32 RGeU; IBrIf 1] ++
       cl_rowa p Li ++
       [ILocalTee Lp; ILoad I64 None 0; ILocalSet Ly;
        ILocalGet Lp; IConst I32 16; IBin I32 BSub; ILoad I64 None 0; ILocalSet Lx;
        ILocalGet Lx; ILocalGet Ly; IRel I64 RGtS; IIf None [IUnreachable] [];
        ILocalGet Lx; ILocalGet Ly; IRel I64 REq;
        IIf None [ILocalGet Lp; IConst I32 16; IBin I32 BSub; ILoad I64 None 8; ILocalGet Lp; ILoad I64 None 8;
                  IRel I64 RGeS; IIf None [IUnreachable] []] []] ++
       cl_incr Li ++ [IBr 0])]].

  (** [lo], [hi] over the second column of the rows at [p] (count [n]). *)
  Definition cl_minmax (p n : nat) : list instr :=
    cl_fori Li n (cl_rowa p Li ++
      [ILoad I64 None 8; ILocalSet Lx;
       ILocalGet Lx; ILocalGet Llo; IRel I64 RLtS; IIf None [ILocalGet Lx; ILocalSet Llo] [];
       ILocalGet Lx; ILocalGet Lhi; IRel I64 RGtS; IIf None [ILocalGet Lx; ILocalSet Lhi] []]).

  (** The id range, its size [R], and the scratch: runs (8R bytes, zeroed),
      seen bytes (R, rounded to 8, zeroed), the queue (4 (R + |del|)). *)
  Definition cl_setup : list instr :=
    [IConst I64 cl_max64; ILocalSet Llo; IConst I64 cl_min64; ILocalSet Lhi] ++
    cl_minmax 0 1 ++ cl_minmax 2 3 ++ cl_minmax Lep Len ++
    [ILocalGet Llo; ILocalGet Lhi; IRel I64 RGtS;
     IIf None [IConst I32 0; ILocalSet LR; IConst I64 0; ILocalSet Llo]
       [ILocalGet Lhi; ILocalGet Llo; IBin I64 BSub; ILocalTee Lx;
        IConst I64 (2 ^ 24); IRel I64 RGeU; IIf None [IUnreachable] [];
        ILocalGet Lx; ILocalGet 1; ILocalGet 3; IBin I32 BAdd; ILocalGet Len; IBin I32 BAdd; IExtendU;
        IConst I64 3; IBin I64 BShl; IConst I64 1024; IBin I64 BAdd; IRel I64 RGeU; IIf None [IUnreachable] [];
        ILocalGet Lx; IWrap; IConst I32 1; IBin I32 BAdd; ILocalSet LR];
     ILocalGet LR; IConst I32 3; IBin I32 BShl; ICall 0; ILocalSet Lruns;
     ILocalGet Lruns; IConst I32 0; ILocalGet LR; IConst I32 3; IBin I32 BShl; IMemFill;
     ILocalGet LR; IConst I32 7; IBin I32 BAdd; IConst I32 (-8); IBin I32 BAnd; ICall 0; ILocalSet Lseen;
     ILocalGet Lseen; IConst I32 0; ILocalGet LR; IMemFill;
     ILocalGet LR; ILocalGet 3; IBin I32 BAdd; IConst I32 2; IBin I32 BShl; ICall 0; ILocalSet Lq].

  (** Each id's run of rows in [E]: [beg] at +0, [end] at +4. *)
  Definition cl_runs : list instr :=
    cl_fori Lj Len (cl_rowa Lep Lj ++
      [ILoad I64 None 0; ILocalSet Lx;
       ILocalGet Lx; ILocalGet Llo; IRel I64 RGeS; ILocalGet Lx; ILocalGet Lhi; IRel I64 RLeS; IBin I32 BAnd;
       IIf None
         [ILocalGet Lruns; ILocalGet Lx; ILocalGet Llo; IBin I64 BSub; IWrap; IConst I32 3; IBin I32 BShl; IBin I32 BAdd;
          ILocalSet Lp;
          ILocalGet Lp; ILoad I32 None 4; IEqz I32; IIf None [ILocalGet Lp; ILocalGet Lj; IStore I32 None 0] [];
          ILocalGet Lp; ILocalGet Lj; IConst I32 1; IBin I32 BAdd; IStore I32 None 4]
         []]).

  (** Queue [z] (an id, at local [Lz]) and count it. *)
  Definition cl_push : list instr :=
    [ILocalGet Lq; ILocalGet Lqt; IConst I32 2; IBin I32 BShl; IBin I32 BAdd; ILocalGet Lz; IStore I32 None 0] ++
    cl_incr Lqt.

  (** Level by level from the queue; [lv] counts the levels that set a byte. *)
  Definition cl_bfs : list instr :=
    [IBlock None [ILoop None (
      [ILocalGet Lqh; ILocalGet Lqt; IRel I32 RGeU; IBrIf 1;
       ILocalGet Lqt; ILocalSet Llend;
       IBlock None [ILoop None (
         [ILocalGet Lqh; ILocalGet Llend; IRel I32 RGeU; IBrIf 1;
          ILocalGet Lruns; ILocalGet Lq; ILocalGet Lqh; IConst I32 2; IBin I32 BShl; IBin I32 BAdd; ILoad I32 None 0;
          IConst I32 3; IBin I32 BShl; IBin I32 BAdd; ILocalTee Lp;
          ILoad I32 None 0; ILocalSet Lj; ILocalGet Lp; ILoad I32 None 4; ILocalSet Ljend] ++
         cl_incr Lqh ++
         [IBlock None [ILoop None (
            [ILocalGet Lj; ILocalGet Ljend; IRel I32 RGeU; IBrIf 1] ++
            cl_rowa Lep Lj ++
            [ILoad I64 None 8; ILocalGet Llo; IBin I64 BSub; IWrap; ILocalTee Lz;
             ILocalGet Lseen; IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0; IEqz I32;
             IIf None ([ILocalGet Lseen; ILocalGet Lz; IBin I32 BAdd; IConst I32 1; IStore I32 (Some P8) 0] ++
                       cl_incr Lcnt ++ cl_push) []] ++
            cl_incr Lj ++ [IBr 0])]] ++
         [IBr 0])];
       ILocalGet Lqt; ILocalGet Llend; IRel I32 RGtU; IIf None (cl_incr Llv) [];
       IBr 0])]].

  (** The key's rows: the seen ids in order, each byte cleared. *)
  Definition cl_emit : list instr :=
    [ILocalGet Lcnt; IConst I32 4; IBin I32 BShl; ICall 0; ILocalSet Lp;
     ILocalGet Loutn; ILocalGet Lcnt; IBin I32 BAdd; ILocalSet Loutn] ++
    cl_fori Li LR
      [ILocalGet Lseen; ILocalGet Li; IBin I32 BAdd; ILoad I32 (Some (P8, SX_U)) 0;
       IIf None [ILocalGet Lp; ILocalGet Lkey; IStore I64 None 0;
                 ILocalGet Lp; ILocalGet Li; IExtendU; ILocalGet Llo; IBin I64 BAdd; IStore I64 None 8;
                 ILocalGet Lp; IConst I32 16; IBin I32 BAdd; ILocalSet Lp;
                 ILocalGet Lseen; ILocalGet Li; IBin I32 BAdd; IConst I32 0; IStore I32 (Some P8) 0] []].

  (** One key: the smallest of the two arrays' next keys. *)
  Definition cl_group : list instr :=
    [ILocalGet Lti; ILocalGet 1; IRel I32 RLtU;
     IIf None (cl_rowa 0 Lti ++ [ILoad I64 None 0; ILocalSet Lkey]) [IConst I64 cl_max64; ILocalSet Lkey];
     ILocalGet Ldi; ILocalGet 3; IRel I32 RLtU;
     IIf None (cl_rowa 2 Ldi ++ [ILoad I64 None 0; ILocalTee Lx; ILocalGet Lkey; IRel I64 RLtS;
                              IIf None [ILocalGet Lx; ILocalSet Lkey] []]) [];
     IConst I32 0; ILocalSet Lcnt; IConst I32 0; ILocalSet Llv; IConst I32 0; ILocalSet Lqh; IConst I32 0; ILocalSet Lqt;
     (* the table's rows of the key: seen *)
     IBlock None [ILoop None (
       [ILocalGet Lti; ILocalGet 1; IRel I32 RGeU; IBrIf 1] ++
       cl_rowa 0 Lti ++
       [ILocalTee Lp; ILoad I64 None 0; ILocalGet Lkey; IRel I64 RNe; IBrIf 1;
        ILocalGet Lseen; ILocalGet Lp; ILoad I64 None 8; ILocalGet Llo; IBin I64 BSub; IWrap; IBin I32 BAdd;
        IConst I32 1; IStore I32 (Some P8) 0] ++
       cl_incr Lcnt ++ cl_incr Lti ++ [IBr 0])];
     (* the delta's rows of the key: queued *)
     IBlock None [ILoop None (
       [ILocalGet Ldi; ILocalGet 3; IRel I32 RGeU; IBrIf 1] ++
       cl_rowa 2 Ldi ++
       [ILocalTee Lp; ILoad I64 None 0; ILocalGet Lkey; IRel I64 RNe; IBrIf 1;
        ILocalGet Lp; ILoad I64 None 8; ILocalGet Llo; IBin I64 BSub; IWrap; ILocalSet Lz] ++
       cl_push ++ cl_incr Ldi ++ [IBr 0])]] ++
    cl_bfs ++
    [ILocalGet Llv; ILocalGet Lmaxlv; IRel I32 RGtU; IIf None [ILocalGet Llv; ILocalSet Lmaxlv] []] ++
    cl_emit.

  Definition cl_body : list instr :=
    cl_chk_sorted Lep Len ++ cl_chk_sorted 0 1 ++ cl_chk_sorted 2 3 ++
    cl_setup ++ cl_runs ++
    [IGlobalGet 0; ILocalSet Lout; IConst I32 0; ILocalSet Loutn; IConst I32 0; ILocalSet Lmaxlv;
     IConst I32 0; ILocalSet Lti; IConst I32 0; ILocalSet Ldi;
     IBlock None [ILoop None (
       [ILocalGet Lti; ILocalGet 1; IRel I32 RGeU; ILocalGet Ldi; ILocalGet 3; IRel I32 RGeU; IBin I32 BAnd; IBrIf 1] ++
       cl_group ++ [IBr 0])];
     (* the fuel: the rounds that add rows, one that adds none, and one more test *)
     ILocalGet fl; ILocalGet Lmaxlv; IExtendU; IConst I64 2; IBin I64 BAdd; IRel I64 RLtS; IIf None [IUnreachable] [];
     ILocalGet Lout; ILocalGet Loutn].
End Code.

Definition cl_locals : list vt :=
  [I32; I32; I32; I64; I64; I64; I64; I32; I32; I32; I32; I32; I32; I64; I32; I32; I32; I32; I32; I32; I32; I32; I32; I32;
   I32; I32].

(** [eref]: the edges are a carried table (its header's pointer, whose
    first two words are the rows' pointer and count); else an array. *)
Definition f_closure (eref : bool) : func :=
  if eref then
    mk_func [I32; I32; I32; I32; I32; I64] [I32; I32] cl_locals
      ([ILocalGet 4; ILoad I32 None 0; ILocalSet 6; ILocalGet 4; ILoad I32 None 4; ILocalSet 7] ++ cl_body 6 5)
  else
    mk_func [I32; I32; I32; I32; I32; I32; I64] [I32; I32] cl_locals
      ([ILocalGet 4; ILocalSet 7; ILocalGet 5; ILocalSet 8] ++ cl_body 7 6).
