(** * An UNPROVED primitives library, for benchmarks only

    [bench_lib] gives [GirWasm.compile_tick] instances for the primitives
    the suite programs use, written directly as WasmSub code, so that the
    backend can be run end to end and measured before the proved library
    ([WasmPrims], the primitives piece) lands. Nothing here is proved, no
    theorem uses it, and it is never on a default path: [OL_GEN_KIND=w]
    with [OL_GEN=check] (or the suite's agreement check) compares every
    tick with the interpreter. Primitives on values whose layout it does
    not handle are refused ([None]), and the compiler then refuses the
    program. *)

From Stdlib Require Import ZArith NArith List Bool.
From OC Require Import Types Expr Plan Gir WasmSub GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

(** A function of [params] and [results] whose body is built with fresh
    locals after the parameters. *)
Definition mkfn (params results : list vt) (body : cst -> list instr * cst) : func :=
  let c0 := mk_cst params [] [] in
  let (code, c) := body c0 in
  mk_func params results (skipn (length params) (c_locals c)) code.

Definition get (k : nat) : instr := ILocalGet k.
Definition set (k : nat) : instr := ILocalSet k.
Definition i32 (z : Z) : instr := IConst I32 z.
Definition i64 (z : Z) : instr := IConst I64 z.
Definition add32 : instr := IBin I32 BAdd.
Definition sub32 : instr := IBin I32 BSub.
Definition mul32 : instr := IBin I32 BMul.
Definition ld32 (off : N) : instr := ILoad I32 None off.
Definition st32 (off : N) : instr := IStore I32 None off.
Definition sz (t : gty) : Z := Z.of_N (msize t).

(** [-1, 0, 1] from two i32 (or i64) on the stack, unsigned or signed. *)
Definition sign3 (t : vt) (lt gt : relop) (ka kb : list instr) : list instr :=
  ka ++ kb ++ [IRel t gt] ++ ka ++ kb ++ [IRel t lt; sub32].

(** ** Comparison of two values of type [t] inline at the addresses in
    locals [ka], [kb]: pushes -1, 0 or 1 ([value_cmp] on what they stand
    for). *)

Definition str_cmp_code (ka kb : nat) (c : cst) : list instr * cst :=
  let (pa, c1) := fresh_vt I32 c in
  let (la, c2) := fresh_vt I32 c1 in
  let (pb, c3) := fresh_vt I32 c2 in
  let (lb, c4) := fresh_vt I32 c3 in
  let (i, c5) := fresh_vt I32 c4 in
  let (n, c6) := fresh_vt I32 c5 in
  let (x, c7) := fresh_vt I32 c6 in
  let (y, c8) := fresh_vt I32 c7 in
  ([get ka; ld32 0; set pa; get ka; ld32 4; set la; get kb; ld32 0; set pb; get kb; ld32 4; set lb;
    i32 0; set i; get la; get lb; get la; get lb; IRel I32 RLtU; ISelect; set n;
    IBlock (Some I32) [ILoop None (
      [get i; get n; IRel I32 REq;
       IIf None (sign3 I32 RLtU RGtU [get la] [get lb] ++ [IBr 2]) [];
       get pa; get i; add32; ILoad I32 (Some (P8, SX_U)) 0; set x;
       get pb; get i; add32; ILoad I32 (Some (P8, SX_U)) 0; set y;
       get x; get y; IRel I32 RNe;
       IIf None (sign3 I32 RLtU RGtU [get x] [get y] ++ [IBr 2]) [];
       get i; i32 1; add32; set i; IBr 0]); IUnreachable]], c8).

Section Cmp.
  Variable cmpf : gty -> nat -> nat -> cst -> list instr * cst.

  (** Record fields from offset [off]: the first that differs decides. *)
  Fixpoint cmp_fields (ts : list gty) (off : N) (ka kb kr : nat) (c : cst) : list instr * cst :=
    match ts with
    | [] => ([], c)
    | t :: ts' =>
        let o := up (galign t) off in
        let (fa, c1) := fresh_vt I32 c in
        let (fb, c2) := fresh_vt I32 c1 in
        let (code, c3) := cmpf t fa fb c2 in
        let (rest, c4) := cmp_fields ts' (o + msize t) ka kb kr c3 in
        ([get ka; i32 (Z.of_N o); add32; set fa; get kb; i32 (Z.of_N o); add32; set fb] ++ code ++
         [ILocalTee kr; get kr; IBrIf 0; IDrop] ++ rest, c4)
    end.
End Cmp.

Fixpoint cmp_code (t : gty) (ka kb : nat) (c : cst) {struct t} : list instr * cst :=
  match t with
  | YBot | YU | YA _ | YRef _ | YRaw _ => ([i32 0], c)
  | YB => (sign3 I32 RLtU RGtU [get ka; ld32 0] [get kb; ld32 0], c)
  | YI => (sign3 I64 RLtS RGtS [get ka; ILoad I64 None 0] [get kb; ILoad I64 None 0], c)
  | YS => str_cmp_code ka kb c
  | YT ts =>
      let (kr, c1) := fresh_vt I32 c in
      let (code, c2) := cmp_fields cmp_code ts 0 ka kb kr c1 in
      ([IBlock (Some I32) (code ++ [i32 0])], c2)
  | YSum ta tb =>
      let (pa, c1) := fresh_vt I32 c in
      let (pb, c2) := fresh_vt I32 c1 in
      let (xa, c3) := fresh_vt I32 c2 in
      let (xb, c4) := fresh_vt I32 c3 in
      let (ca, c5) := cmp_code ta xa xb c4 in
      let (cb, c6) := cmp_code tb xa xb c5 in
      ([get ka; ld32 0; set pa; get kb; ld32 0; set pb;
        get pa; i32 (Z.of_N payload); add32; set xa; get pb; i32 (Z.of_N payload); add32; set xb;
        IBlock (Some I32)
          [get pa; ld32 0; get pb; ld32 0; IRel I32 RNe;
           IIf None ([get pa; ld32 0; get pb; ld32 0; sub32; IBr 1]) [];
           get pa; ld32 0; IEqz I32; IIf (Some I32) ca cb]], c6)
  | YL te =>
      let (pa, c1) := fresh_vt I32 c in
      let (pb, c2) := fresh_vt I32 c1 in
      let (xa, c3) := fresh_vt I32 c2 in
      let (xb, c4) := fresh_vt I32 c3 in
      let (kr, c5) := fresh_vt I32 c4 in
      let (ce, c6) := cmp_code te xa xb c5 in
      ([get ka; ld32 0; set pa; get kb; ld32 0; set pb;
        IBlock (Some I32) [ILoop None (
          [get pa; IEqz I32; get pb; IEqz I32; IBin I32 BAnd; IIf None [i32 0; IBr 2] [];
           get pa; IEqz I32; IIf None [i32 (-1); IBr 2] [];
           get pb; IEqz I32; IIf None [i32 1; IBr 2] [];
           get pa; i32 (Z.of_N payload); add32; set xa; get pb; i32 (Z.of_N payload); add32; set xb] ++
          ce ++ [ILocalTee kr; get kr; IBrIf 1; IDrop;
                 get pa; ld32 0; set pa; get pb; ld32 0; set pb; IBr 0]); IUnreachable]], c6)
  | YV te =>
      let (pa, c1) := fresh_vt I32 c in
      let (na, c2) := fresh_vt I32 c1 in
      let (pb, c3) := fresh_vt I32 c2 in
      let (nb, c4) := fresh_vt I32 c3 in
      let (kr, c5) := fresh_vt I32 c4 in
      let (ce, c6) := cmp_code te pa pb c5 in
      ([get ka; ld32 0; set pa; get ka; ld32 4; set na; get kb; ld32 0; set pb; get kb; ld32 4; set nb;
        IBlock (Some I32) [ILoop None (
          [get na; IEqz I32; get nb; IEqz I32; IBin I32 BAnd; IIf None [i32 0; IBr 2] [];
           get na; IEqz I32; IIf None [i32 (-1); IBr 2] [];
           get nb; IEqz I32; IIf None [i32 1; IBr 2] []] ++
          ce ++ [ILocalTee kr; get kr; IBrIf 1; IDrop;
                 get pa; i32 (sz te); add32; set pa; get pb; i32 (sz te); add32; set pb;
                 get na; i32 1; sub32; set na; get nb; i32 1; sub32; set nb; IBr 0]); IUnreachable]], c6)
  end.

(** The value of type [t] in locals [k ..] stored in a fresh allocation; its
    address in a fresh local. Records are their own address. *)
Definition spill (t : gty) (k : nat) (c : cst) : list instr * nat * cst :=
  match t with
  | YT _ | YRaw _ => ([], k, c)
  | _ =>
      let (kp, c1) := fresh_vt I32 c in
      (alloc_into (msize t) kp ++ store_at kp 0 t k, kp, c1)
  end.

(** ** Instances *)

(** Lists: count the cells from local [kl] into [kn]. *)
Definition count_cells (kl kq kn : nat) : list instr :=
  [i32 0; set kn; get kl; set kq;
   IBlock None [ILoop None [get kq; IEqz I32; IBrIf 1; get kn; i32 1; add32; set kn; get kq; ld32 0; set kq; IBr 0]]].

(** A new cell whose element is the [n] bytes at (local [ks]), linked after
    the cell in [klast] (or as the head [khead]); [kc] scratch. *)
Definition emit (n : Z) (ks khead klast kc : nat) : list instr :=
  alloc_into (Z.to_N (8 + n)) kc ++ [get kc; i32 0; st32 0;
   get kc; i32 (Z.of_N payload); add32; get ks; i32 n; IMemCopy;
   get klast; IEqz I32; IIf None [get kc; set khead] [get klast; get kc; st32 0];
   get kc; set klast].

(** Sorting a list of [te], duplicates dropped ([sort_dedup] by
    [value_cmp]): bottom-up merge sort over the elements' addresses. *)
Definition sort_gen (to_arr : bool) (te : gty) : func :=
  mkfn [I32] (if to_arr then [I32; I32] else [I32]) (fun c =>
    let (n, c) := fresh_vt I32 c in
    let (q, c) := fresh_vt I32 c in
    let (A, c) := fresh_vt I32 c in
    let (B, c) := fresh_vt I32 c in
    let (T, c) := fresh_vt I32 c in
    let (i, c) := fresh_vt I32 c in
    let (j, c) := fresh_vt I32 c in
    let (k, c) := fresh_vt I32 c in
    let (w, c) := fresh_vt I32 c in
    let (lo, c) := fresh_vt I32 c in
    let (mid, c) := fresh_vt I32 c in
    let (hi, c) := fresh_vt I32 c in
    let (x, c) := fresh_vt I32 c in
    let (y, c) := fresh_vt I32 c in
    let (acc, c) := fresh_vt I32 c in
    let (kc, c) := fresh_vt I32 c in
    let (m, c) := fresh_vt I32 c in
    let (cmp, c) := cmp_code te x y c in
    let min a b := [a; b; a; b; IRel I32 RLtU; ISelect] in
    let ix A i := [get A; get i; i32 4; mul32; add32; ld32 0] in
    (* already strictly sorted: the list itself ([sort_dedup] keeps it) *)
    let done_ d := if to_arr then [i32 1; set acc; IBr d] else [get 0; IReturn] in
    ([i32 0; set acc; get 0; set q;
      IBlock None [
        get q; IEqz I32; IIf None (done_ 1%nat) [];
        ILoop None (
          [get q; ld32 0; set T; get T; IEqz I32; IIf None (done_ 2%nat) [];
           get q; i32 (Z.of_N payload); add32; set x; get T; i32 (Z.of_N payload); add32; set y] ++
          cmp ++ [i32 0; IRel I32 RGeS; IBrIf 1; get T; set q; IBr 0])]] ++
     count_cells 0 q n ++
     [get n; i32 4; mul32; ICall 0; set A; get n; i32 4; mul32; ICall 0; set B;
      get 0; set q; i32 0; set i;
      IBlock None [ILoop None [get q; IEqz I32; IBrIf 1;
        get A; get i; i32 4; mul32; add32; get q; i32 (Z.of_N payload); add32; st32 0;
        get i; i32 1; add32; set i; get q; ld32 0; set q; IBr 0]];
      (if to_arr then get acc else i32 0); IIf (Some I32) [get n] [i32 1]; set w;
      IBlock None [ILoop None (
        [get w; get n; IRel I32 RGeU; IBrIf 1; i32 0; set lo;
         IBlock None [ILoop None (
           [get lo; get n; IRel I32 RGeU; IBrIf 1] ++
           [get lo; get w; add32; set mid] ++ min (get mid) (get n) ++ [set mid] ++
           [get lo; get w; add32; get w; add32; set hi] ++ min (get hi) (get n) ++ [set hi] ++
           [get lo; set i; get mid; set j; get lo; set k;
            IBlock None [ILoop None (
              [get k; get hi; IRel I32 RGeU; IBrIf 1;
               get i; get mid; IRel I32 RLtU;
               IIf (Some I32)
                 ([get j; get hi; IRel I32 RGeU;
                   IIf (Some I32) [i32 1] (ix A i ++ [set x] ++ ix A j ++ [set y] ++ cmp ++ [i32 0; IRel I32 RLeS])])
                 [i32 0];
               IIf None
                 ([get B; get k; i32 4; mul32; add32] ++ ix A i ++ [st32 0; get i; i32 1; add32; set i])
                 ([get B; get k; i32 4; mul32; add32] ++ ix A j ++ [st32 0; get j; i32 1; add32; set j]);
               get k; i32 1; add32; set k; IBr 0])];
            get hi; set lo; IBr 0])];
         get A; set T; get B; set A; get T; set B;
         get w; i32 2; mul32; set w; IBr 0])]] ++ (if to_arr then [get n; i32 (sz te); mul32; ICall 0; set kc; i32 0; set m; i32 0; set i;
      IBlock None [ILoop None (
        [get i; get n; IRel I32 REq; IBrIf 1;
         get i; IEqz I32;
         IIf (Some I32) [i32 1] (ix A i ++ [set y; get A; get i; i32 1; sub32; i32 4; mul32; add32; ld32 0; set x] ++
                                 cmp ++ [i32 0; IRel I32 RNe]);
         IIf None ([get kc; get m; i32 (sz te); mul32; add32] ++ ix A i ++ [i32 (sz te); IMemCopy;
                   get m; i32 1; add32; set m]) [];
         get i; i32 1; add32; set i; IBr 0])];
      get kc; get m] else [i32 0; set acc; get n; set i;
      IBlock None [ILoop None (
        [get i; IEqz I32; IBrIf 1; get i; i32 1; sub32; set i;
         get i; get n; i32 1; sub32; IRel I32 REq;
         IIf (Some I32) [i32 1] (ix A i ++ [set x; get A; get i; i32 1; add32; i32 4; mul32; add32; ld32 0; set y] ++
                                 cmp ++ [i32 0; IRel I32 RNe]);
         IIf None (alloc_into (Z.to_N (8 + sz te)) kc ++ [get kc; get acc; st32 0;
                    get kc; i32 (Z.of_N payload); add32] ++ ix A i ++ [i32 (sz te); IMemCopy; get kc; set acc]) [];
         IBr 0])];
      get acc]), c)).

Definition sort_fn (te : gty) : func := sort_gen false te.

(** Merging two sorted lists ([gmerge]), or the first minus the second
    ([gminus]). *)
Definition merge_fn (minus : bool) (te : gty) : func :=
  mkfn [I32; I32] [I32] (fun c =>
    let (head, c) := fresh_vt I32 c in
    let (last, c) := fresh_vt I32 c in
    let (kc, c) := fresh_vt I32 c in
    let (x, c) := fresh_vt I32 c in
    let (y, c) := fresh_vt I32 c in
    let (r, c) := fresh_vt I32 c in
    let (rest, c) := fresh_vt I32 c in
    let (cmp, c) := cmp_code te x y c in
    let n := sz te in
    let emit_from k := [get k; i32 (Z.of_N payload); add32; set x] ++ emit n x head last kc in
    ([i32 0; set head; i32 0; set last;
      IBlock None [ILoop None (
        [get 0; IEqz I32; IIf None [(if minus then i32 0 else get 1); set rest; IBr 2] [];
         get 1; IEqz I32; IIf None [get 0; set rest; IBr 2] [];
         get 0; i32 (Z.of_N payload); add32; set x; get 1; i32 (Z.of_N payload); add32; set y] ++
        cmp ++ [set r;
         get r; i32 0; IRel I32 RLtS;
         IIf None (emit_from 0%nat ++ [get 0; ld32 0; set 0])
           [get r; IEqz I32;
            IIf None ((if minus then [] else emit_from 0%nat) ++ [get 0; ld32 0; set 0; get 1; ld32 0; set 1])
              ((if minus then [] else emit_from 1%nat) ++ [get 1; ld32 0; set 1])];
         IBr 0])];
      get last; IEqz I32; IIf None [get rest; set head] [get last; get rest; st32 0];
      get head], c)).

(** A cursor over an input list at parameter [k]: cells ([YL]) or an array
    ([YV], parameters [k], [k+1]): its end test, its element's address,
    its advance, its length (into local [kn], scratch [kq]). *)
Definition cur_end (t : gty) (k : nat) : list instr :=
  match t with YV _ => [get (S k); IEqz I32] | _ => [get k; IEqz I32] end.
Definition cur_elem (t : gty) (k : nat) : list instr :=
  match t with YV _ => [get k] | _ => [get k; i32 (Z.of_N payload); add32] end.
Definition cur_next (t : gty) (te : gty) (k : nat) : list instr :=
  match t with
  | YV _ => [get k; i32 (sz te); add32; set k; get (S k); i32 1; sub32; set (S k)]
  | _ => [get k; ld32 0; set k]
  end.
Definition cur_len (t : gty) (k kn kq : nat) : list instr :=
  match t with YV _ => [get (S k); set kn] | _ => count_cells k kq kn end.

Definition merge_arr_fn (minus : bool) (ta tb te : gty) : func :=
  mkfn (flat ta ++ flat tb) [I32; I32] (fun c =>
    let ka := 0%nat in
    let kb := nflat ta in
    let (na, c) := fresh_vt I32 c in
    let (nb, c) := fresh_vt I32 c in
    let (q, c) := fresh_vt I32 c in
    let (p, c) := fresh_vt I32 c in
    let (m, c) := fresh_vt I32 c in
    let (x, c) := fresh_vt I32 c in
    let (y, c) := fresh_vt I32 c in
    let (r, c) := fresh_vt I32 c in
    let (cmp, c) := cmp_code te x y c in
    let copy src := [get p; get m; i32 (sz te); mul32; add32] ++ src ++ [i32 (sz te); IMemCopy; get m; i32 1; add32; set m] in
    (cur_len ta ka na q ++ cur_len tb kb nb q ++
     [get na; get nb; add32; i32 (sz te); mul32; ICall 0; set p; i32 0; set m;
      IBlock None [ILoop None (
        cur_end ta ka ++ cur_end tb kb ++ [IBin I32 BAnd; IBrIf 1] ++
        cur_end ta ka ++ [IIf None ((if minus then [IBr 2] else copy (cur_elem tb kb)) ++ cur_next tb te kb ++ [IBr 1]) []] ++
        cur_end tb kb ++ [IIf None (copy (cur_elem ta ka) ++ cur_next ta te ka ++ [IBr 1]) []] ++
        cur_elem ta ka ++ [set x] ++ cur_elem tb kb ++ [set y] ++ cmp ++ [set r;
         get r; i32 0; IRel I32 RLtS;
         IIf None (copy [get x] ++ cur_next ta te ka)
           [get r; IEqz I32;
            IIf None ((if minus then [] else copy [get x]) ++ cur_next ta te ka ++ cur_next tb te kb)
              ((if minus then [] else copy [get y]) ++ cur_next tb te kb)];
         IBr 0])];
      get p; get m], c)).

(** Rows inserted into a carried table ([PInsRows]: the merge of the
    table and the new rows): in place when the capacity allows (a merge
    from the end), else into a new buffer of twice the size. In place, the
    header's fourth word (offset 12, which the step's prologue sets to the
    count) becomes the lowest row index written, if lower: rows below it
    are untouched ([GirWasm.keep_tab]). *)
Definition ins_fn (tl : gty) (te : gty) : func :=
  mkfn (I32 :: flat tl) [I32] (fun c =>
    let (n, c) := fresh_vt I32 c in
    let (k, c) := fresh_vt I32 c in
    let (A, c) := fresh_vt I32 c in
    let (q, c) := fresh_vt I32 c in
    let (i, c) := fresh_vt I32 c in
    let (j, c) := fresh_vt I32 c in
    let (w, c) := fresh_vt I32 c in
    let (P, c) := fresh_vt I32 c in
    let (x, c) := fresh_vt I32 c in
    let (y, c) := fresh_vt I32 c in
    let (cmp, c) := cmp_code te x y c in
    let row i := [get P; get i; i32 (sz te); mul32; add32] in
    let insr j := [get A; get j; i32 4; mul32; add32; ld32 0] in
    let move dst src := dst ++ src ++ [i32 (sz te); IMemCopy] in
    (* the new rows' addresses into an array A *)
    (cur_len tl 1 k q ++
     [get k; IEqz I32; IIf None [get 0; IReturn] [];
      get k; i32 4; mul32; ICall 0; set A; i32 0; set j] ++
     [IBlock None [ILoop None (
        cur_end tl 1 ++ [IBrIf 1; get A; get j; i32 4; mul32; add32] ++ cur_elem tl 1 ++ [st32 0;
        get j; i32 1; add32; set j] ++ cur_next tl te 1 ++ [IBr 0])]] ++
     [get 0; ld32 4; set n; get 0; ld32 0; set P;
      get n; get k; add32; get 0; ld32 8; IRel I32 RLeU;
      IIf None
        (* in place, from the end *)
        [get n; set i; get k; set j; get n; get k; add32; set w;
         IBlock None [ILoop None (
           [get j; IEqz I32; IBrIf 1; get w; i32 1; sub32; set w;
            get i; IEqz I32;
            IIf (Some I32) [i32 0]
              (row i ++ [i32 (sz te); sub32; set x] ++
               [get A; get j; i32 1; sub32; i32 4; mul32; add32; ld32 0; set y] ++ cmp ++ [i32 0; IRel I32 RGtS]);
            IIf None (move (row w) (row i ++ [i32 (sz te); sub32]) ++ [get i; i32 1; sub32; set i])
              (move (row w) [get A; get j; i32 1; sub32; i32 4; mul32; add32; ld32 0] ++ [get j; i32 1; sub32; set j]);
            IBr 0])];
         (* the lowest row index written, into the header's fourth word
            when below it (GirWasm.keep_tab scans the rows from there) *)
         get w; get 0; ld32 12; IRel I32 RLtU; IIf None [get 0; get w; st32 12] [];
         get 0; get n; get k; add32; st32 4]
        (* a new buffer of twice the rows *)
        [get n; get k; add32; i32 2; mul32; set w; get w; i32 (sz te); mul32; ICall 0; set q;
         i32 0; set i; i32 0; set j;
         IBlock None [ILoop None (
           [get i; get n; IRel I32 REq; get j; get k; IRel I32 REq; IBin I32 BAnd; IBrIf 1;
            get j; get k; IRel I32 REq;
            IIf (Some I32) [i32 1]
              [get i; get n; IRel I32 REq;
               IIf (Some I32) [i32 0] (row i ++ [set x] ++ insr j ++ [set y] ++ cmp ++ [i32 0; IRel I32 RLtS])];
            IIf None (move [get q; get i; get j; add32; i32 (sz te); mul32; add32] (row i) ++ [get i; i32 1; add32; set i])
              (move [get q; get i; get j; add32; i32 (sz te); mul32; add32] (insr j) ++ [get j; i32 1; add32; set j]);
            IBr 0])];
         get 0; get q; st32 0; get 0; get n; get k; add32; st32 4; get 0; get w; st32 8];
      get 0], c)).

(** A list of cells to an array. *)
Definition arr_fn (te : gty) : func :=
  mkfn [I32] [I32; I32] (fun c =>
    let (n, c) := fresh_vt I32 c in
    let (q, c) := fresh_vt I32 c in
    let (p, c) := fresh_vt I32 c in
    let (d, c) := fresh_vt I32 c in
    (count_cells 0 q n ++
     [get n; i32 (sz te); mul32; ICall 0; set p; get p; set d; get 0; set q;
      IBlock None [ILoop None [get q; IEqz I32; IBrIf 1;
        get d; get q; i32 (Z.of_N payload); add32; i32 (sz te); IMemCopy;
        get d; i32 (sz te); add32; set d; get q; ld32 0; set q; IBr 0]];
      get p; get n], c)).

(** An array to a list of cells, built from the last element. *)
Definition tolist_fn (te : gty) : func :=
  mkfn [I32; I32] [I32] (fun c =>
    let (i, c) := fresh_vt I32 c in
    let (acc, c) := fresh_vt I32 c in
    let (kc, c) := fresh_vt I32 c in
    ([get 1; set i; i32 0; set acc;
      IBlock None [ILoop None ([get i; IEqz I32; IBrIf 1; get i; i32 1; sub32; set i] ++
        alloc_into (Z.to_N (8 + sz te)) kc ++ [get kc; get acc; st32 0;
        get kc; i32 (Z.of_N payload); add32; get 0; get i; i32 (sz te); mul32; add32; i32 (sz te); IMemCopy;
        get kc; set acc; IBr 0])];
      get acc], c)).

(** Element [i] of an array (a trap out of bounds). *)
Definition get_fn (te : gty) : func :=
  mkfn [I32; I32; I64] (flat te) (fun c =>
    let (a, c) := fresh_vt I32 c in
    ([get 2; i64 0; IRel I64 RLtS; get 2; get 1; IExtendU; IRel I64 RGeS; IBin I32 BOr;
      IIf None [IUnreachable] [];
      get 0; get 2; IWrap; i32 (sz te); mul32; add32; set a] ++ load_at a 0 te, c)).

(** Binary search: the number of rows of the sorted array below the key
    ([gbs] with [below] by [cmp], the comparison of the row at local [x]
    with the key at local [y]; [le]: a tie counts as below). *)
Definition bsearch_body (rowsz : Z) (cmp : list instr) (le : bool) (p n x y lo hi mid : nat) : list instr :=
  [i32 0; set lo; get n; set hi;
   IBlock None [ILoop None (
     [get lo; get hi; IRel I32 RGeU; IBrIf 1;
      get lo; get hi; add32; i32 1; IBin I32 BShrU; set mid;
      get p; get mid; i32 rowsz; mul32; add32; set x] ++
     cmp ++ [i32 0; IRel I32 (if le then RLeS else RLtS);
     IIf None [get mid; i32 1; add32; set lo] [get mid; set hi]; IBr 0])];
   get lo; IExtendU].

Definition bsearch_fn (rowt : gty) (upper : bool) (kt : gty) : option func :=
  match rowt with
  | YT [] => Some (mkfn ([I32; I32] ++ flat kt) [I64] (fun c => ([get 1; IExtendU], c)))
  | YT (t0 :: _) =>
      Some (mkfn ([I32; I32] ++ flat kt) [I64] (fun c =>
        let '(sp, y, c) := spill kt 2 c in
        let (x, c) := fresh_vt I32 c in
        let (lo, c) := fresh_vt I32 c in
        let (hi, c) := fresh_vt I32 c in
        let (mid, c) := fresh_vt I32 c in
        let (cmp, c) := cmp_code t0 x y c in
        (sp ++ bsearch_body (sz rowt) cmp upper 0 1 x y lo hi mid, c)))
  | _ => None
  end.

Definition rbsearch_fn (rowt : gty) : func :=
  mkfn [I32; I32; I32] [I64] (fun c =>
    let (x, c) := fresh_vt I32 c in
    let (lo, c) := fresh_vt I32 c in
    let (hi, c) := fresh_vt I32 c in
    let (mid, c) := fresh_vt I32 c in
    let (cmp, c) := cmp_code rowt x 2 c in
    (bsearch_body (sz rowt) cmp false 0 1 x 2 lo hi mid, c)).

(** [value_cmp] of two values of type [t] given flat: -1/0/1 as i64, or as
    the boolean "equal". *)
Definition cmp2_fn (t : gty) (eq : bool) : func :=
  mkfn (flat t ++ flat t) [if eq then I32 else I64] (fun c =>
    let '(s1, x, c) := spill t 0 c in
    let '(s2, y, c) := spill t (nflat t) c in
    let (cmp, c) := cmp_code t x y c in
    (s1 ++ s2 ++ cmp ++ (if eq then [IEqz I32] else [IExtendS]), c)).

(** Strings. *)
Definition concat_fn : func :=
  mkfn [I32; I32; I32; I32] [I32; I32] (fun c =>
    let (p, c) := fresh_vt I32 c in
    ([get 1; get 3; add32; ICall 0; set p;
      get p; get 0; get 1; IMemCopy;
      get p; get 1; add32; get 2; get 3; IMemCopy;
      get p; get 1; get 3; add32], c)).

Definition show_fn : func :=
  mkfn [I64] [I32; I32] (fun c =>
    let (b, c) := fresh_vt I32 c in
    let (i, c) := fresh_vt I32 c in
    let (neg, c) := fresh_vt I32 c in
    let (x, c) := fresh_vt I64 c in
    ([i32 24; ICall 0; set b; i32 24; set i;
      get 0; i64 0; IRel I64 RLtS; set neg;
      get neg; IIf None [i64 0; get 0; IBin I64 BSub; set x] [get 0; set x];
      IBlock None [ILoop None [
        get i; i32 1; sub32; set i;
        get b; get i; add32; get x; i64 10; IBin I64 BRemU; IWrap; i32 48; add32; IStore I32 (Some P8) 0;
        get x; i64 10; IBin I64 BDivU; set x;
        get x; IEqz I64; IBrIf 1; IBr 0]];
      get neg; IIf None [get i; i32 1; sub32; set i; get b; get i; add32; i32 45; IStore I32 (Some P8) 0] [];
      get b; get i; add32; i32 24; get i; sub32], c)).

(** HTML escaping ([Expr.escape]): the output's length, then the bytes. *)
Definition esc_len (ch : nat) : list instr :=
  [get ch; i32 60; IRel I32 REq; IIf (Some I32) [i32 4]
    [get ch; i32 62; IRel I32 REq; IIf (Some I32) [i32 4]
      [get ch; i32 38; IRel I32 REq; IIf (Some I32) [i32 5]
        [get ch; i32 34; IRel I32 REq; IIf (Some I32) [i32 6]
          [get ch; i32 39; IRel I32 REq; IIf (Some I32) [i32 5] [i32 1]]]]]].

Definition put_bytes (kd : nat) (bs : list Z) : list instr :=
  flat_map (fun '(o, b) => [get kd; i32 b; IStore I32 (Some P8) (N.of_nat o)])
    (combine (List.seq 0 (length bs)) bs) ++ [get kd; i32 (Z.of_nat (length bs)); add32; set kd].

Definition escape_fn : func :=
  mkfn [I32; I32] [I32; I32] (fun c =>
    let (i, c) := fresh_vt I32 c in
    let (n, c) := fresh_vt I32 c in
    let (ch, c) := fresh_vt I32 c in
    let (p, c) := fresh_vt I32 c in
    let (d, c) := fresh_vt I32 c in
    let byte := [get 0; get i; add32; ILoad I32 (Some (P8, SX_U)) 0; set ch] in
    ([i32 0; set i; i32 0; set n;
      IBlock None [ILoop None (
        [get i; get 1; IRel I32 RGeU; IBrIf 1] ++ byte ++
        [get n] ++ esc_len ch ++ [add32; set n; get i; i32 1; add32; set i; IBr 0])];
      get n; ICall 0; set p; get p; set d; i32 0; set i;
      IBlock None [ILoop None (
        [get i; get 1; IRel I32 RGeU; IBrIf 1] ++ byte ++
        [get ch; i32 60; IRel I32 REq;
         IIf None (put_bytes d [38; 108; 116; 59])
          [get ch; i32 62; IRel I32 REq;
           IIf None (put_bytes d [38; 103; 116; 59])
            [get ch; i32 38; IRel I32 REq;
             IIf None (put_bytes d [38; 97; 109; 112; 59])
              [get ch; i32 34; IRel I32 REq;
               IIf None (put_bytes d [38; 113; 117; 111; 116; 59])
                [get ch; i32 39; IRel I32 REq;
                 IIf None (put_bytes d [38; 35; 51; 57; 59])
                  [get d; get ch; IStore I32 (Some P8) 0; get d; i32 1; add32; set d]]]]];
         get i; i32 1; add32; set i; IBr 0])];
      get p; get n], c)).

(** [Expr.lower]: ASCII A-Z to a-z, every other byte kept, into a new
    string of the same length. *)
Definition lower_fn : func :=
  mkfn [I32; I32] [I32; I32] (fun c =>
    let (i, c) := fresh_vt I32 c in
    let (ch, c) := fresh_vt I32 c in
    let (p, c) := fresh_vt I32 c in
    ([get 1; ICall 0; set p; i32 0; set i;
      IBlock None [ILoop None
        [get i; get 1; IRel I32 RGeU; IBrIf 1;
         get 0; get i; add32; ILoad I32 (Some (P8, SX_U)) 0; set ch;
         get ch; i32 65; sub32; i32 26; IRel I32 RLtU;
         IIf None [get ch; i32 32; add32; set ch] [];
         get p; get i; add32; get ch; IStore I32 (Some P8) 0;
         get i; i32 1; add32; set i; IBr 0]];
      get p; get 1], c)).

(** [OChars] ([Expr.chars_val]): the string's bytes, each a one-byte
    string (pointing into the string itself, whose bytes are never
    written), as a list built from the end. *)
Definition chars_fn : func :=
  mkfn [I32; I32] [I32] (fun c =>
    let (i, c) := fresh_vt I32 c in
    let (q, c) := fresh_vt I32 c in
    let (k, c) := fresh_vt I32 c in
    ([i32 0; set q; get 1; set i;
      IBlock None [ILoop None
        [get i; IEqz I32; IBrIf 1;
         get i; i32 1; sub32; set i;
         i32 (Z.of_N payload + 8); ICall 0; set k;
         get k; get q; st32 0;
         get k; get 0; get i; add32; st32 payload;
         get k; i32 1; st32 (payload + 4);
         get k; set q; IBr 0]];
      get q], c)).

(** [join] of a list of strings. *)
Definition join_fn : func :=
  mkfn [I32] [I32; I32] (fun c =>
    let (q, c) := fresh_vt I32 c in
    let (n, c) := fresh_vt I32 c in
    let (p, c) := fresh_vt I32 c in
    let (d, c) := fresh_vt I32 c in
    let (l, c) := fresh_vt I32 c in
    ([i32 0; set n; get 0; set q;
      IBlock None [ILoop None [get q; IEqz I32; IBrIf 1; get n; get q; ld32 (payload + 4); add32; set n;
                               get q; ld32 0; set q; IBr 0]];
      get n; ICall 0; set p; get p; set d; get 0; set q;
      IBlock None [ILoop None [get q; IEqz I32; IBrIf 1; get q; ld32 (payload + 4); set l;
                               get d; get q; ld32 payload; get l; IMemCopy; get d; get l; add32; set d;
                               get q; ld32 0; set q; IBr 0]];
      get p; get n], c)).

(** [PAppend] (the fusion pass's string builder): the accumulator (params
    0, 1), then the arguments. It reserves the worst case (literals, 20 per
    number, 6 per escaped byte), extends the accumulator in place when it
    ends at the arena top (else copies it first), writes the pieces, and
    puts the arena top back at the end written. *)
Definition str_zs (s : String.string) : list Z :=
  map (fun ch => Z.of_nat (Ascii.nat_of_ascii ch)) (String.list_ascii_of_string s).

Fixpoint arg_offs (k : nat) (ts : list gty) : list nat :=
  match ts with [] => [] | t :: r => k :: arg_offs (k + nflat t) r end.

Definition piece_ty (ats : list gty) (p : rpiece) : bool :=
  match p with
  | RLit _ => true
  | RStr a | REsc a => match nth_error ats a with Some YS => true | _ => false end
  | RShow a => match nth_error ats a with Some YI => true | _ => false end
  | RIf a _ _ => match nth_error ats a with Some YB => true | _ => false end
  end.

Definition lit_max (p : rpiece) : Z :=
  match p with
  | RLit s => Z.of_nat (String.length s)
  | RShow _ => 20
  | RIf _ t e => Z.max (Z.of_nat (String.length t)) (Z.of_nat (String.length e))
  | _ => 0
  end.

(** The decimal of the i64 in local [px] at [d]: sign, digit count, digits backwards. *)
Definition show_into (px d x t cnt q : nat) : list instr :=
  [get px; set x; get x; i64 0; IRel I64 RLtS;
   IIf None [get d; i32 45; IStore I32 (Some P8) 0; get d; i32 1; add32; set d; i64 0; get x; IBin I64 BSub; set x] [];
   i32 1; set cnt; get x; i64 10; IBin I64 BDivU; set t;
   IBlock None [ILoop None [get t; IEqz I64; IBrIf 1; get cnt; i32 1; add32; set cnt;
                            get t; i64 10; IBin I64 BDivU; set t; IBr 0]];
   get d; get cnt; add32; set q;
   IBlock None [ILoop None [get q; i32 1; sub32; set q;
                            get q; get x; i64 10; IBin I64 BRemU; IWrap; i32 48; add32; IStore I32 (Some P8) 0;
                            get x; i64 10; IBin I64 BDivU; set x; get x; IEqz I64; IBrIf 1; IBr 0]];
   get d; get cnt; add32; set d].

(** A constant's bytes at [kd], as 8-, 4-, 2- and 1-byte stores of
    constants (todo.wat's idiom), then [kd] past them. *)
Definition le_val (bs : list Z) : Z := fold_right (fun b acc => b + 256 * acc) 0 bs.
Definition sgn (bits : Z) (v : Z) : Z := if v <? 2 ^ (bits - 1) then v else v - 2 ^ bits.

Fixpoint put_lit_go (fuel : nat) (kd : nat) (off : N) (bs : list Z) : list instr :=
  match fuel with
  | O => []
  | S f =>
      match bs with
      | [] => []
      | _ =>
          if (8 <=? length bs)%nat then
            [get kd; i64 (sgn 64 (le_val (firstn 8 bs))); IStore I64 None off] ++ put_lit_go f kd (off + 8)%N (skipn 8 bs)
          else if (4 <=? length bs)%nat then
            [get kd; i32 (sgn 32 (le_val (firstn 4 bs))); IStore I32 None off] ++ put_lit_go f kd (off + 4)%N (skipn 4 bs)
          else if (2 <=? length bs)%nat then
            [get kd; i32 (le_val (firstn 2 bs)); IStore I32 (Some P16) off] ++ put_lit_go f kd (off + 2)%N (skipn 2 bs)
          else [get kd; i32 (le_val (firstn 1 bs)); IStore I32 (Some P8) off] ++ put_lit_go f kd (off + 1)%N (skipn 1 bs)
      end
  end.

Definition put_lit (kd : nat) (bs : list Z) : list instr :=
  match bs with
  | [] => []
  | _ => put_lit_go (length bs) kd 0 bs ++ [get kd; i32 (Z.of_nat (length bs)); add32; set kd]
  end.

(** The bytes [Expr.escape] rewrites, all below 64, as a bit mask. *)
Definition esc_mask : Z := 2 ^ 34 + 2 ^ 38 + 2 ^ 39 + 2 ^ 60 + 2 ^ 62.

(** The escape of the string in locals [pp], [S pp] at [d]: a byte at or
    above 64, or outside the mask, is stored as it is (one compare for
    letters); the five others as their entity in word stores. *)
Definition esc_into (pp d i ch : nat) : list instr :=
  [i32 0; set i;
   IBlock None [ILoop None (
     [get i; get (S pp); IRel I32 RGeU; IBrIf 1;
      get pp; get i; add32; ILoad I32 (Some (P8, SX_U)) 0; set ch;
      get ch; i32 64; IRel I32 RGeU;
      IIf (Some I32) [i32 1] [i64 esc_mask; get ch; IExtendU; IBin I64 BShrU; i64 1; IBin I64 BAnd; IEqz I64];
      IIf None [get d; get ch; IStore I32 (Some P8) 0; get d; i32 1; add32; set d]
       [get ch; i32 60; IRel I32 REq;
        IIf None (put_lit d [38; 108; 116; 59])
         [get ch; i32 62; IRel I32 REq;
          IIf None (put_lit d [38; 103; 116; 59])
           [get ch; i32 38; IRel I32 REq;
            IIf None (put_lit d [38; 97; 109; 112; 59])
             [get ch; i32 34; IRel I32 REq;
              IIf None (put_lit d [38; 113; 117; 111; 116; 59])
               (put_lit d [38; 35; 51; 57; 59])]]]];
      get i; i32 1; add32; set i; IBr 0])]].

Definition append_fn (ps : list rpiece) (ats : list gty) : option func :=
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
      let dyn := flat_map (fun p => match p with
                   | RStr a => [get (S (pa a)); IExtendU; IBin I64 BAdd]
                   | REsc a => [get (S (pa a)); IExtendU; i64 6; IBin I64 BMul; IBin I64 BAdd]
                   | _ => [] end) ps in
      let code := fun p => match p with
        | RLit s => put_lit d (str_zs s)
        | RStr a => [get d; get (pa a); get (S (pa a)); IMemCopy; get d; get (S (pa a)); add32; set d]
        | RIf a s1 s2 => [get (pa a); IIf None (put_lit d (str_zs s1)) (put_lit d (str_zs s2))]
        | RShow a => show_into (pa a) d x t cnt q
        | REsc a => esc_into (pa a) d i ch
        end in
      ([i64 (fold_right Z.add 0 (map lit_max ps))] ++ dyn ++
       [set w; get w; get 1; IExtendU; IBin I64 BAdd; i64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
        get 0; get 1; add32; IGlobalGet 0; IRel I32 REq;
        IIf None [get w; IWrap; ICall 0; set d; get 0; set base]
                 [get 1; IExtendU; get w; IBin I64 BAdd; IWrap; ICall 0; set base;
                  get base; get 0; get 1; IMemCopy; get base; get 1; add32; set d]] ++
       flat_map code ps ++
       [get d; IGlobalSet 0; get base; get d; get base; sub32], c)))
  else None.

(** ** String primitives the corpus needs (docs/archive/research/wasm_backend.md,
    "Corpus"); UNPROVED like everything here, checked only by
    [OL_GEN=check] agreement. Strings are (ptr, len); a result may point
    into an argument's bytes (strings are never written in place). A
    tuple argument is a pointer to its fields ([msize] layout). *)

Definition ld8 : instr := ILoad I32 (Some (P8, SX_U)) 0.
Definition max62 : Z := 2 ^ 62 - 1.

(** [OParseInt] ([Expr.parse_int]): an optional '-', then the leading
    decimal digits; 0 if none. Traps (a bail) when the value would leave
    [0, 2^62 - 1] before its sign (GIR's range). *)
Definition parse_int_fn : func :=
  mkfn [I32; I32] [I64] (fun c =>
    let (i, c) := fresh_vt I32 c in
    let (ng, c) := fresh_vt I32 c in
    let (ch, c) := fresh_vt I32 c in
    let (d, c) := fresh_vt I64 c in
    let (acc, c) := fresh_vt I64 c in
    ([i32 0; set i; i32 0; set ng; i64 0; set acc;
      get 1; IEqz I32;
      IIf None [] [get 0; ld8; i32 45; IRel I32 REq; IIf None [i32 1; set ng; i32 1; set i] []];
      IBlock None [ILoop None
        [get i; get 1; IRel I32 RGeU; IBrIf 1;
         get 0; get i; add32; ld8; i32 48; sub32; set ch;
         get ch; i32 10; IRel I32 RGeU; IBrIf 1;
         get ch; IExtendU; set d;
         get acc; i64 max62; get d; IBin I64 BSub; i64 10; IBin I64 BDivS; IRel I64 RGtS;
         IIf None [IUnreachable] [];
         get acc; i64 10; IBin I64 BMul; get d; IBin I64 BAdd; set acc;
         get i; i32 1; add32; set i; IBr 0]];
      get ng; IIf (Some I64) [i64 0; get acc; IBin I64 BSub] [get acc]], c)).

(** [OCharLen] ([Expr.char_count]): the bytes that do not continue a
    UTF-8 character (not 10xxxxxx). *)
Definition char_len_fn : func :=
  mkfn [I32; I32] [I64] (fun c =>
    let (i, c) := fresh_vt I32 c in
    let (n, c) := fresh_vt I32 c in
    ([i32 0; set i; i32 0; set n;
      IBlock None [ILoop None
        [get i; get 1; IRel I32 RGeU; IBrIf 1;
         get 0; get i; add32; ld8; i32 192; IBin I32 BAnd; i32 128; IRel I32 RNe;
         get n; add32; set n;
         get i; i32 1; add32; set i; IBr 0]];
      get n; IExtendU], c)).

(** Whether the [n] bytes at [a] and [b] are equal; locals [a b n] read,
    [k] scratch; pushes an i32 0 or 1. *)
Definition bytes_eq (a b n k : nat) : list instr :=
  [i32 0; set k;
   IBlock (Some I32) [ILoop None
     [get k; get n; IRel I32 RGeU; IIf None [i32 1; IBr 2] [];
      get a; get k; add32; ld8; get b; get k; add32; ld8; IRel I32 RNe; IIf None [i32 0; IBr 2] [];
      get k; i32 1; add32; set k; IBr 0];
    IUnreachable]].

(** [OPrefix] ([String.prefix a b]): [a] is a prefix of [b]. *)
Definition prefix_fn : func :=
  mkfn [I32; I32; I32; I32] [I32] (fun c =>
    let (k, c) := fresh_vt I32 c in
    ([get 1; get 3; IRel I32 RGtU; IIf (Some I32) [i32 0] (bytes_eq 0 2 1 k)], c)).

(** [OByte] ([Expr.str_byte]): the byte at a position, or -1. *)
Definition byte_fn : func :=
  mkfn [I32; I32; I64] [I64] (fun c =>
    ([get 2; i64 0; IRel I64 RLtS; get 2; get 1; IExtendU; IRel I64 RGeS; IBin I32 BOr;
      IIf (Some I64) [i64 (-1)] [get 0; get 2; IWrap; add32; ld8; IExtendU]], c)).

(** [OFromByte]: a single byte for 0..255, the empty string otherwise.
    This experimental instance is covered by Wasm/reference agreement,
    like the other instances in this benchmark library. *)
Definition from_byte_fn : func :=
  mkfn [I64] [I32; I32] (fun c =>
    let (p, c) := fresh_vt I32 c in
    ([get 0; i64 255; IRel I64 RGtU;
      IIf None [i32 0; i32 0; IReturn] [];
      i32 1; ICall 0; set p;
      get p; get 0; IWrap; IStore I32 (Some P8) 0;
      get p; i32 1], c)).

(** [OSlice] ([Expr.str_slice] s (i, n)): the bytes at positions from
    max i 0 to min (i + n) len, a view of [s]'s bytes. *)
Definition slice_fn : func :=
  mkfn [I32; I32; I32] [I32; I32] (fun c =>
    let (a, c) := fresh_vt I64 c in
    let (e, c) := fresh_vt I64 c in
    ([get 2; ILoad I64 None 0; set a; get 2; ILoad I64 None 0; get 2; ILoad I64 None 8; IBin I64 BAdd; set e;
      get a; i64 0; IRel I64 RLtS; IIf None [i64 0; set a] [];
      get e; get 1; IExtendU; IRel I64 RGtS; IIf None [get 1; IExtendU; set e] [];
      get e; get a; IRel I64 RLeS;
      IIf None [get 0; i32 0; IReturn] [];
      get 0; get a; IWrap; add32; get e; get a; IBin I64 BSub; IWrap], c)).

(** [OFind] ([Expr.str_find] s (sub, from)): the first position k >= from
    (and >= 0) where [sub] occurs, or -1. *)
Definition find_fn : func :=
  mkfn [I32; I32; I32] [I64] (fun c =>
    let (sp, c) := fresh_vt I32 c in
    let (sl, c) := fresh_vt I32 c in
    let (k, c) := fresh_vt I32 c in
    let (frm, c) := fresh_vt I64 c in
    let (q, c) := fresh_vt I32 c in
    let (j, c) := fresh_vt I32 c in
    ([get 2; ld32 0; set sp; get 2; ld32 4; set sl; get 2; ILoad I64 None 8; set frm;
      get frm; get 1; IExtendU; IRel I64 RGtS; IIf None [i64 (-1); IReturn] [];
      get frm; i64 0; IRel I64 RLtS; IIf (Some I32) [i32 0] [get frm; IWrap]; set k;
      IBlock None [ILoop None
        ([get k; get sl; add32; get 1; IRel I32 RGtU; IBrIf 1;
          get 0; get k; add32; set q] ++ bytes_eq q sp sl j ++
         [IIf None [get k; IExtendU; IReturn] [];
          get k; i32 1; add32; set k; IBr 0])];
      i64 (-1)], c)).

(** [ORepeat] ([Expr.str_repeat] s n): [s], n times (empty for n <= 0);
    traps past 2^31 bytes. *)
Definition repeat_fn : func :=
  mkfn [I32; I32; I64] [I32; I32] (fun c =>
    let (tot, c) := fresh_vt I64 c in
    let (q, c) := fresh_vt I32 c in
    let (k, c) := fresh_vt I64 c in
    ([get 2; i64 0; IRel I64 RLeS; IIf None [get 0; i32 0; IReturn] [];
      get 2; i64 (2 ^ 31); IRel I64 RGtS; IIf None [IUnreachable] [];
      get 1; IExtendU; get 2; IBin I64 BMul; set tot;
      get tot; i64 (2 ^ 31); IRel I64 RGtS; IIf None [IUnreachable] [];
      get tot; IWrap; ICall 0; set q; i64 0; set k;
      IBlock None [ILoop None
        [get k; get 2; IRel I64 RGeS; IBrIf 1;
         get q; get k; get 1; IExtendU; IBin I64 BMul; IWrap; add32; get 0; get 1; IMemCopy;
         get k; i64 1; IBin I64 BAdd; set k; IBr 0]];
      get q; get tot; IWrap], c)).

(** A list cell for the string (ptr, len) in locals [p n], linked after
    the cell in local [tl] (or as the head [hd] when [tl] is 0); [k]
    scratch. *)
Definition emit_str (p n hd tl k : nat) : list instr :=
  [i32 (Z.of_N payload + 8); ICall 0; set k;
   get k; i32 0; st32 0; get k; get p; st32 payload; get k; get n; st32 (payload + 4);
   get tl; IEqz I32; IIf None [get k; set hd] [get tl; get k; st32 0];
   get k; set tl].

(** [OSplit] ([Expr.str_splits] s sep): the pieces between the
    occurrences of [sep], left to right, not overlapping; [s] itself for an
    empty separator. The pieces are views of [s]'s bytes. *)
Definition split_fn : func :=
  mkfn [I32; I32; I32; I32] [I32] (fun c =>
    let (hd, c) := fresh_vt I32 c in
    let (tl, c) := fresh_vt I32 c in
    let (k, c) := fresh_vt I32 c in
    let (st, c) := fresh_vt I32 c in
    let (i, c) := fresh_vt I32 c in
    let (q, c) := fresh_vt I32 c in
    let (n, c) := fresh_vt I32 c in
    let (j, c) := fresh_vt I32 c in
    ([i32 0; set hd; i32 0; set tl; i32 0; set st; i32 0; set i;
      get 3; IEqz I32;
      IIf None [] [
        IBlock None [ILoop None
          ([get i; get 3; add32; get 1; IRel I32 RGtU; IBrIf 1;
            get 0; get i; add32; set q] ++ bytes_eq q 2 3 j ++
           [IIf None
              ([get 0; get st; add32; set q; get i; get st; sub32; set n] ++ emit_str q n hd tl k ++
               [get i; get 3; add32; set i; get i; set st])
              [get i; i32 1; add32; set i];
            IBr 0])]];
      get 0; get st; add32; set q; get 1; get st; sub32; set n] ++ emit_str q n hd tl k ++ [get hd], c)).

(** [ORev] on a list of [te]: new cells, the elements copied. *)
Definition rev_fn (te : gty) : func :=
  mkfn [I32] [I32] (fun c =>
    let (acc, c) := fresh_vt I32 c in
    let (k, c) := fresh_vt I32 c in
    let es := Z.of_N (msize te) in
    ([i32 0; set acc;
      IBlock None [ILoop None
        [get 0; IEqz I32; IBrIf 1;
         i32 (Z.of_N payload + es); ICall 0; set k;
         get k; get acc; st32 0;
         get k; i32 (Z.of_N payload); add32; get 0; i32 (Z.of_N payload); add32; i32 es; IMemCopy;
         get k; set acc; get 0; ld32 0; set 0; IBr 0]];
      get acc], c)).

Definition strlen_fn : func := mkfn [I32; I32] [I64] (fun c => ([get 1; IExtendU], c)).
Definition len_fn : func := mkfn [I32; I32] [I64] (fun c => ([get 1; IExtendU], c)).
Definition arr_id_fn : func := mkfn [I32; I32] [I32; I32] (fun c => ([get 0; get 1], c)).

(** The rows of a list of [te] that are not in the sorted array [t]
    ([not_in] in the generator uses [PRBsearch]; this is [PInsRows]'s
    merge, for arrays: a new array of the merged rows). *)

Definition bench_inst (p : prim) (ats : list gty) : option (gty * func) :=
  let rt0 := match p, ats with
             | (PMergeRows _ | PMinusRows _), [YV a; YV b] => option_map YL (join a b)
             | (PMergeRows _ | PMinusRows _), [YV a; YL b] => option_map YL (join a b)
             | (PMergeRows _ | PMinusRows _), [YL a; YV b] => option_map YL (join a b)
             (* lists of joinable element types (e.g. one of them empty) *)
             | PBin OEq, [YL a; YL b] => option_map (fun _ => YB) (join a b)
             | _, _ => prim_rt p ats
             end in
  do 'rt <- rt0;
  match p, ats with
  | PSortRows _, [YL te] | PSortPairs _ _, [YL te] => Some (YV te, sort_gen true te)
  | PMergeRows _, [ta; tb] | PMinusRows _, [ta; tb] =>
      let minus := match p with PMinusRows _ => true | _ => false end in
      match ta, tb with
      | (YL a | YV a), (YL b | YV b) =>
          match join a b with Some te => Some (YV te, merge_arr_fn minus ta tb te) | None => None end
      | _, _ => None
      end
  | PArr, [YL te] => Some (rt, arr_fn te)
  | PArr, [YV te] => Some (rt, arr_id_fn)
  | PLen, [YA _] => Some (rt, len_fn)
  | PGet, [YA te; YI] => Some (rt, get_fn te)
  | PBsearch _ upper, [YA r; kt] => do 'f <- bsearch_fn r upper kt; Some (rt, f)
  | PRBsearch _, [YA r; YT _] => Some (rt, rbsearch_fn r)
  | PRowCmp _, [YT a; YT b] => if gty_eqb (YT a) (YT b) then Some (rt, cmp2_fn (YT a) false) else None
  | PRowEq, [YT a; YT b] => if gty_eqb (YT a) (YT b) then Some (rt, cmp2_fn (YT a) true) else None
  | PCmp, [a; _] => Some (rt, cmp2_fn a false)
  | PBin OEq, [YL a; YL b] => do 't <- join a b; Some (rt, cmp2_fn (YL t) true)
  | PBin OEq, [a; _] => Some (rt, cmp2_fn a true)
  | PBin OConcat, [YS; YS] => Some (rt, concat_fn)
  | PUn OShow, [YI] => Some (rt, show_fn)
  | PUn OEscape, [YS] => Some (rt, escape_fn)
  | PUn OJoin, [YL YS] | PUn OJoin, [YL YBot] => Some (rt, join_fn)
  | PToList, [YA te] => Some (YV te, arr_id_fn)
  | PInsRows _, [YRef r; (YL _ | YV _) as tl] => Some (YRef r, ins_fn tl r)
  | PUn OStrLen, [YS] => Some (rt, strlen_fn)
  | PUn OLower, [YS] => Some (rt, lower_fn)
  | PUn OChars, [YS] => Some (rt, chars_fn)
  | PUn OParseInt, [YS] => Some (rt, parse_int_fn)
  | PUn OCharLen, [YS] => Some (rt, char_len_fn)
  | PUn ORev, [YL te] => Some (rt, rev_fn te)
  | PBin OPrefix, [YS; YS] => Some (rt, prefix_fn)
  | PBin OByte, [YS; YI] => Some (rt, byte_fn)
  | PUn OFromByte, [YI] => Some (rt, from_byte_fn)
  | PBin OSlice, [YS; YT [YI; YI]] => Some (rt, slice_fn)
  | PBin OFind, [YS; YT [YS; YI]] => Some (rt, find_fn)
  | PBin ORepeat, [YS; YI] => Some (rt, repeat_fn)
  | PBin OSplit, [YS; YS] => Some (rt, split_fn)
  | PAppend ps, YS :: ats' => do 'f <- append_fn ps ats'; Some (YS, f)
  | _, _ => None
  end.

Definition bench_lib : prim_lib := mk_prim_lib [] bench_inst.
