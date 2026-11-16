(** * WasmAppendP: [PAppend]'s proved instance (the code)

    The fusion pass's string builder ([Gir.PAppend ps]: a string, then the
    pieces [ps] over the other arguments, [Gir.render]) as one function: the
    accumulator in parameters 0 and 1, then the arguments. It reserves the
    worst case [W] (the literals' lengths, 20 per number, each string piece's
    length, 6 per escaped byte; computed in i64, a trap when the result
    would reach 2^31 bytes), extends the accumulator in place when it ends
    at the arena top (the allocator, function 0, is called only to grow the
    memory), else allocates [len + W] bytes and copies it first; writes the
    pieces; puts the arena top back at the end written.

    The pieces: a literal (and either literal of an [RIf]) as 8-, 4-, 2-
    and 1-byte stores of constants ([GirWasmBench.put_lit]); a string by
    [memory.copy]; a number by its sign, its digit count from comparisons
    with the powers of ten, then its digits backwards, [x / 10] by a
    multiplication and a shift when [x < 2^31] (exact there), by an i64
    division otherwise; an escaped string a byte at a time, one test per
    byte (below 64 and in the mask of the five rewritten bytes).

    It is [WasmAppendFast.f_append_fast] (bench, unproved) without its
    word-at-a-time escape and inline short copies. The proofs are in
    [WasmAppendPRun] (the pieces), [WasmAppendPCall] ([inst_ok],
    [inst_okF]). *)

From Stdlib Require Import ZArith NArith List Bool String Ascii Lia.
From OC Require Import Types Expr Gir WasmSub GirWasm GirWasmBench.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The number piece *)

(** [x / 10] for [0 <= x < 2^31]: [(x * 3435973837) >> 35]; in general by
    division. *)
Definition div_fast (x : nat) : list instr := [get x; i64 3435973837; IBin I64 BMul; i64 35; IBin I64 BShrU].
Definition div_slow (x : nat) : list instr := [get x; i64 10; IBin I64 BDivU].

(** [p], [10 p], ... ([K] of them). *)
Fixpoint pw (K : nat) (p : Z) : list Z := match K with O => [] | S K' => p :: pw K' (10 * p) end.

(** The digit count of the i64 in local [x] (below [10^(K+1)]): one plus the
    number of powers [10^1 .. 10^K] at most [x]. *)
Definition cnt_code (x : nat) (K : nat) : list instr :=
  [i32 1] ++ flat_map (fun p => [get x; i64 p; IRel I64 RGeU; add32]) (pw K 10).

(** One digit, backwards from local [q]: the last digit of [x] at [q - 1],
    [x] becomes [x / 10] (by [dv]); again while [x] is not 0. *)
Definition dig_body (x t q : nat) (dv : list instr) : list instr :=
  [get q; i32 1; sub32; set q] ++ dv ++
  [set t;
   get q; get x; get t; i64 10; IBin I64 BMul; IBin I64 BSub; IWrap; i32 48; add32; IStore I32 (Some P8) 0;
   get t; set x; get x; i64 0; IRel I64 RNe; IBrIf 0].

Definition dig_code (d x t cnt q : nat) (K : nat) (dv : list instr) : list instr :=
  cnt_code x K ++ [set cnt; get d; get cnt; add32; set q; get q; set d; ILoop None (dig_body x t q dv)].

(** The decimal of the i64 in local [px] at the address in local [d], then
    [d] past it. *)
Definition show_p (px d x t cnt q : nat) : list instr :=
  [get px; set x; get x; i64 0; IRel I64 RLtS;
   IIf None [get d; i32 45; IStore I32 (Some P8) 0; get d; i32 1; add32; set d; i64 0; get x; IBin I64 BSub; set x] [];
   get x; i64 (2 ^ 31); IRel I64 RLtU;
   IIf None (dig_code d x t cnt q 9 (div_fast x)) (dig_code d x t cnt q 18 (div_slow x))].

(** ** The escape piece *)

(** 1 when the byte in local [ch] is one of the five [Expr.escape]
    rewrites, else 0 (a shift count is taken modulo 64: the first test
    masks it). *)
Definition esc_test (ch : nat) : list instr :=
  [get ch; i32 64; IRel I32 RLtU; i64 esc_mask; get ch; IExtendU; IBin I64 BShrU; IWrap; IBin I32 BAnd].

(** The entity of the rewritten byte in local [ch] at [d]. *)
Definition esc_ent (d ch : nat) : list instr :=
  [get ch; i32 60; IRel I32 REq;
   IIf None (put_lit d [38; 108; 116; 59])
    [get ch; i32 62; IRel I32 REq;
     IIf None (put_lit d [38; 103; 116; 59])
      [get ch; i32 38; IRel I32 REq;
       IIf None (put_lit d [38; 97; 109; 112; 59])
        [get ch; i32 34; IRel I32 REq;
         IIf None (put_lit d [38; 113; 117; 111; 116; 59])
                  (put_lit d [38; 35; 51; 57; 59])]]]].

Definition esc_put1 (d ch : nat) : list instr :=
  [get d; get ch; IStore I32 (Some P8) 0; get d; i32 1; add32; set d].

Definition esc_lbody (pp d i ch : nat) : list instr :=
  [get i; get (S pp); IRel I32 RGeU; IBrIf 1;
   get pp; get i; add32; ILoad I32 (Some (P8, SX_U)) 0; set ch;
   get i; i32 1; add32; set i] ++ esc_test ch ++
  [IIf None (esc_ent d ch) (esc_put1 d ch); IBr 0].

(** The escape of the string in locals [pp], [S pp] at [d], then [d] past
    it; [i] counts the bytes read. *)
Definition esc_p (pp d i ch : nat) : list instr :=
  [i32 0; set i; IBlock None [ILoop None (esc_lbody pp d i ch)]].

(** ** The function

    Locals: the parameters (the accumulator, then the arguments: [np] of
    them), then [np + 0] the reservation [W] (i64), [np + 1] the result's
    start, [np + 2] the cursor, [np + 3], [np + 4] (i64) and [np + 5],
    [np + 6] (i32) the number piece's, [np + 7], [np + 8] the escape's. *)
Definition ap_locals : list vt := [I64; I32; I32; I64; I64; I32; I32; I32; I32].

Definition ap_piece (np : nat) (pa : nat -> nat) (p : rpiece) : list instr :=
  match p with
  | RLit s => put_lit (np + 2) (str_zs s)
  | RStr a => [get (np + 2); get (pa a); get (S (pa a)); IMemCopy; get (np + 2); get (S (pa a)); add32; set (np + 2)]
  | RIf a s1 s2 => [get (pa a); IIf None (put_lit (np + 2) (str_zs s1)) (put_lit (np + 2) (str_zs s2))]
  | RShow a => show_p (pa a) (np + 2) (np + 3) (np + 4) (np + 5) (np + 6)
  | REsc a => esc_p (pa a) (np + 2) (np + 7) (np + 8)
  end.

(** The reservation's part that depends on the arguments. *)
Definition ap_dyn (pa : nat -> nat) (p : rpiece) : list instr :=
  match p with
  | RStr a => [get (S (pa a)); IExtendU; IBin I64 BAdd]
  | REsc a => [get (S (pa a)); IExtendU; i64 6; IBin I64 BMul; IBin I64 BAdd]
  | _ => []
  end.

Definition ap_lits (ps : list rpiece) : Z := fold_right Z.add 0 (map lit_max ps).

(** The reservation [W] into local [np + 0]; a trap when [len + W >= 2^31];
    the start into [np + 1] and the cursor into [np + 2]: in place (the
    memory grown by the allocator when [cursor + W] passes its end), or a
    fresh [len + W] bytes with the accumulator copied. *)
Definition ap_pre (np : nat) (pa : nat -> nat) (ps : list rpiece) : list instr :=
  [i64 (ap_lits ps)] ++ flat_map (ap_dyn pa) ps ++
  [set (np + 0); get (np + 0); get 1; IExtendU; IBin I64 BAdd; i64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
   get 0; get 1; add32; IGlobalGet 0; IRel I32 REq;
   IIf None
     [IGlobalGet 0; set (np + 2); get 0; set (np + 1);
      get (np + 2); IExtendU; get (np + 0); IBin I64 BAdd; IMemSize; IExtendU; i64 16; IBin I64 BShl; IRel I64 RGeU;
      IIf None [get (np + 0); IWrap; ICall 0; IDrop] []]
     [get 1; IExtendU; get (np + 0); IBin I64 BAdd; IWrap; ICall 0; set (np + 1);
      get (np + 1); get 0; get 1; IMemCopy; get (np + 1); get 1; add32; set (np + 2)]].

Definition ap_post (np : nat) : list instr :=
  [get (np + 2); IGlobalSet 0; get (np + 1); get (np + 2); get (np + 1); sub32].

Definition ap_body (np : nat) (pa : nat -> nat) (ps : list rpiece) : list instr :=
  ap_pre np pa ps ++ flat_map (ap_piece np pa) ps ++ ap_post np.

(** The pieces' types, and bounds that keep the reservation in i64 (fewer
    than 2^20 pieces, literals under 2^31 bytes). *)
Definition ap_ok (ats : list gty) (ps : list rpiece) : bool :=
  forallb (piece_ty ats) ps && (Z.of_nat (List.length ps) <? 2 ^ 20) && (ap_lits ps <? 2 ^ 31).

Definition f_append_p (ps : list rpiece) (ats : list gty) : option func :=
  if ap_ok ats ps then
    let np := (2 + List.length (flat_map flat ats))%nat in
    let pa := fun a => nth a (arg_offs 2 ats) O in
    Some (mk_func ([I32; I32] ++ flat_map flat ats) [I32; I32] ap_locals (ap_body np pa ps))
  else None.
