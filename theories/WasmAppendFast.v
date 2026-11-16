(** * WasmAppendFast: [PAppend]'s instance, tuned (bench library, NOT proved)

    The same contract as [GirWasmBench.append_fn] (the fusion pass's string
    builder: the accumulator in parameters 0 and 1, then the arguments; the
    worst case reserved, the accumulator extended in place when it ends at
    the arena top, the pieces written, the arena top put back at the end
    written), with the three costs a rendering loop paid on every row
    removed:

    - the decimal of a number below 2^31 is written without a division: its
      digit count by nine comparisons, each digit by the quotient
      [(w * 0xCCCCCCCD) >> 35] (exact for every unsigned 32-bit [w]); other
      numbers go through [GirWasmBench.show_into] as before;
    - the escape loop takes eight bytes at a time: one word load, three
      word tests for the five rewritten bytes; a word with none of them is
      stored as it is, the bytes of any other are taken from the word (no
      load or bound per byte); only the tail under eight bytes goes a byte
      at a time, with one test per byte;
    - a string piece of sixteen bytes or fewer is copied by two loads and
      two stores instead of a [memory.copy] call into the engine;
    - when the accumulator ends at the arena top, the reservation is one
      comparison against the memory's size ([alloc], function 0, is called
      only to grow the memory): the top is set once, at the end.

    Not proved, like every instance of the bench library; checked by
    [OL_GEN=check] agreement and by runtime/test/append_wasm_agree.ml
    against [Gir.prim_sem]. Selected by runtime/wasmrt/girwasm.ml for the
    mixed library only (never under [OL_WASM_LIB=proved]). *)

From Stdlib Require Import ZArith NArith List Bool.
From OC Require Import Types Expr Plan Gir WasmSub GirWasm GirWasmBench.
Import ListNotations.

Local Open Scope Z_scope.

(** The decimal of the i64 in local [px] at [d]. Locals: [x], [t] (i64),
    [cnt], [q], [w], [qq] (i32). *)
Definition show_fast (px d x t cnt q w qq : nat) : list instr :=
  [get px; i64 (2 ^ 31); IRel I64 RLtU;
   IIf None
     ([get px; IWrap; set w; i32 1] ++
      flat_map (fun p => [get w; i32 p; IRel I32 RGeU; add32])
        [10; 100; 1000; 10000; 100000; 1000000; 10000000; 100000000; 1000000000] ++
      [set cnt;
       get d; get cnt; add32; set q;
       ILoop None
         [get q; i32 1; sub32; set q;
          get w; IExtendU; i64 3435973837; IBin I64 BMul; i64 35; IBin I64 BShrU; IWrap; set qq;
          get q; get w; get qq; i32 10; mul32; sub32; i32 48; add32; IStore I32 (Some P8) 0;
          get qq; set w; get w; IBrIf 0];
       get d; get cnt; add32; set d])
     (show_into px d x t cnt q)].

(** Eight bytes at once: the flags (bit 7 of a byte's place) of the bytes
    of the i64 in local [xx] that [Expr.escape] rewrites, left on the stack.
    A byte is one of the five exactly when [b | 1 = 39] (the ampersand and
    the apostrophe), [b | 2 = 62] (the two angle brackets) or [b = 34] (the
    quote). [nz_flags] flags the bytes of [y] that are not zero, each byte
    on its own (the low seven bits plus 127 carry into bit 7 exactly when
    they are not all zero, and no carry leaves the byte); a byte is
    rewritten when one of the three tests gives a zero byte. [yy] is
    scratch. *)
Definition k01 : Z := 72340172838076673.

Definition nz_flags (yy : nat) : list instr :=
  [set yy; get yy; i64 (127 * k01); IBin I64 BAnd; i64 (127 * k01); IBin I64 BAdd; get yy; IBin I64 BOr].

Definition esc_flags (xx yy : nat) : list instr :=
  [get xx; i64 k01; IBin I64 BOr; i64 (39 * k01); IBin I64 BXor] ++ nz_flags yy ++
  [get xx; i64 (2 * k01); IBin I64 BOr; i64 (62 * k01); IBin I64 BXor] ++ nz_flags yy ++ [IBin I64 BAnd] ++
  [get xx; i64 (34 * k01); IBin I64 BXor] ++ nz_flags yy ++ [IBin I64 BAnd] ++
  [i64 (-1); IBin I64 BXor; i64 (sgn 64 (128 * k01)); IBin I64 BAnd].

(** The entity of the rewritten byte in local [ch] at [d]. *)
Definition esc_entity (d ch : nat) : list instr :=
  [get ch; i32 60; IRel I32 REq;
   IIf None (put_lit d [38; 108; 116; 59])
    [get ch; i32 62; IRel I32 REq;
     IIf None (put_lit d [38; 103; 116; 59])
      [get ch; i32 38; IRel I32 REq;
       IIf None (put_lit d [38; 97; 109; 112; 59])
        [get ch; i32 34; IRel I32 REq;
         IIf None (put_lit d [38; 113; 117; 111; 116; 59])
                  (put_lit d [38; 35; 51; 57; 59])]]]].

(** The escape of the string in locals [pp], [S pp] at [d]. While eight
    bytes or more are left, the next eight are loaded as one word and their
    flags computed: none flagged, the word is stored as it is; else its
    eight bytes are taken from the word one by one (no load, no bound to
    test), each stored or replaced by its entity as its flag says. The
    tail, under eight bytes, a byte at a time: one test (below 64 and in
    the mask of the five) decides. [k] counts a word's bytes. *)
Definition esc_fast (pp d i ch xx yy hh k : nat) : list instr :=
  [i32 0; set i;
   IBlock None [ILoop None (
     [get (S pp); get i; sub32; i32 8; IRel I32 RLtU; IBrIf 1;
      get pp; get i; add32; ILoad I64 None 0; set xx] ++ esc_flags xx yy ++
     [set hh;
      get i; i32 8; add32; set i;
      get hh; IEqz I64;
      IIf None
        [get d; get xx; IStore I64 None 0; get d; i32 8; add32; set d]
        [i32 8; set k;
         ILoop None
           [get xx; IWrap; i32 255; IBin I32 BAnd; set ch;
            get hh; IWrap; i32 128; IBin I32 BAnd;
            IIf None (esc_entity d ch)
                     [get d; get ch; IStore I32 (Some P8) 0; get d; i32 1; add32; set d];
            get xx; i64 8; IBin I64 BShrU; set xx;
            get hh; i64 8; IBin I64 BShrU; set hh;
            get k; i32 1; sub32; set k; get k; IBrIf 0]];
      IBr 0])];
   IBlock None [ILoop None
     [get i; get (S pp); IRel I32 RGeU; IBrIf 1;
      get pp; get i; add32; ILoad I32 (Some (P8, SX_U)) 0; set ch;
      get i; i32 1; add32; set i;
      get ch; i32 64; IRel I32 RLtU; i64 esc_mask; get ch; IExtendU; IBin I64 BShrU; IWrap; IBin I32 BAnd;
      IIf None (esc_entity d ch)
               [get d; get ch; IStore I32 (Some P8) 0; get d; i32 1; add32; set d];
      IBr 0]]].

(** A copy of the [len] bytes at [src] to [d] (three locals), then [d]
    past them. A short string without a call: four to sixteen bytes as two
    words that may overlap (the first and the last four or eight bytes:
    every byte read is the string's, every byte written is the copy's),
    fewer than four a byte at a time; a longer one by [memory.copy]. *)
Definition copy_str (src len d i : nat) : list instr :=
  [get len; i32 16; IRel I32 RGtU;
   IIf None [get d; get src; get len; IMemCopy]
    [get len; i32 8; IRel I32 RGeU;
     IIf None
       [get d; get src; ILoad I64 None 0; IStore I64 None 0;
        get d; get len; add32; i32 8; sub32; get src; get len; add32; i32 8; sub32; ILoad I64 None 0; IStore I64 None 0]
       [get len; i32 4; IRel I32 RGeU;
        IIf None
          [get d; get src; ILoad I32 None 0; IStore I32 None 0;
           get d; get len; add32; i32 4; sub32; get src; get len; add32; i32 4; sub32; ILoad I32 None 0; IStore I32 None 0]
          [i32 0; set i;
           IBlock None [ILoop None
             [get i; get len; IRel I32 RGeU; IBrIf 1;
              get d; get i; add32; get src; get i; add32; ILoad I32 (Some (P8, SX_U)) 0; IStore I32 (Some P8) 0;
              get i; i32 1; add32; set i; IBr 0]]]]];
   get d; get len; add32; set d].

Definition f_append_fast (ps : list rpiece) (ats : list gty) : option func :=
  if forallb (piece_ty ats) ps then
    let offs := arg_offs 2 ats in
    let pa := fun a => nth a offs O in
    Some (mkfn ([I32; I32] ++ flat_map flat ats) [I32; I32] (fun c =>
      let (w, c) := fresh_vt I64 c in
      let (base, c) := fresh_vt I32 c in
      let (d, c) := fresh_vt I32 c in
      let (x, c) := fresh_vt I64 c in
      let (t, c) := fresh_vt I64 c in
      let (cnt, c) := fresh_vt I32 c in
      let (q, c) := fresh_vt I32 c in
      let (i, c) := fresh_vt I32 c in
      let (ch, c) := fresh_vt I32 c in
      let (w32, c) := fresh_vt I32 c in
      let (qq, c) := fresh_vt I32 c in
      let (xx, c) := fresh_vt I64 c in
      let (yy, c) := fresh_vt I64 c in
      let (hh, c) := fresh_vt I64 c in
      let (kk, c) := fresh_vt I32 c in
      let dyn := flat_map (fun p => match p with
                   | RStr a => [get (S (pa a)); IExtendU; IBin I64 BAdd]
                   | REsc a => [get (S (pa a)); IExtendU; i64 6; IBin I64 BMul; IBin I64 BAdd]
                   | _ => [] end) ps in
      let code := fun p => match p with
        | RLit s => put_lit d (str_zs s)
        | RStr a => copy_str (pa a) (S (pa a)) d i
        | RIf a s1 s2 => [get (pa a); IIf None (put_lit d (str_zs s1)) (put_lit d (str_zs s2))]
        | RShow a => show_fast (pa a) d x t cnt q w32 qq
        | REsc a => esc_fast (pa a) d i ch xx yy hh kk
        end in
      ([i64 (fold_right Z.add 0 (map lit_max ps))] ++ dyn ++
       [set w; get w; get 1; IExtendU; IBin I64 BAdd; i64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
        get 0; get 1; add32; IGlobalGet 0; IRel I32 REq;
        IIf None
          [IGlobalGet 0; set d; get 0; set base;
           get d; IExtendU; get w; IBin I64 BAdd; IMemSize; IExtendU; i64 16; IBin I64 BShl; IRel I64 RGeU;
           IIf None [get w; IWrap; ICall 0; IDrop] []]
          [get 1; IExtendU; get w; IBin I64 BAdd; IWrap; ICall 0; set base;
           get base; get 0; get 1; IMemCopy; get base; get 1; add32; set d]] ++
       flat_map code ps ++
       [get d; IGlobalSet 0; get base; get d; get base; sub32], c)))
  else None.
