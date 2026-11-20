(** * In-module reclaim of the carried region

    Between steps the carried region (from the static data's end [T] to
    global 1) only grows: each step's keep moves new row buffers and new
    strings above the old ones, and what they replaced stays behind. The
    host used to reclaim it by dumping the tables, decoding them, and
    loading them again: O(state) work through the host boundary.

    [reclaim_func T sts] does it inside the module, with the step's own
    keep code ([GirWasm.keep_tabs]) run twice with the move threshold
    (global 1) at 0, so that every row buffer and every string moves:
    - copy 1: every table, rows and strings, into the free arena above the
      carried region, from global 1 up to global 0 (the arena top, which
      the host raises before the call);
    - copy 2: when the copy fits below the old carried top, everything
      again from there down to [T], where the copy-1 sources cannot be.
    Each copy's destination lies apart from everything its sources read,
    so neither overwrites a byte it has yet to read. Afterwards global 1
    (and global 0) is the end of copy 2, or, when copy 2 was not possible
    or did not fit, the end of copy 1 (the tables are then all valid
    above the old top: the region grew instead of shrinking, and the
    function returns 0 so that the host can reload instead). On success
    it returns the new top, which is never 0.

    [add_reclaim] appends the function to a carried module and exports it
    as ["reclaim"]. It accepts carried schemas of integer, boolean and unit
    columns only ([word_col]: what the proof covers; a list column's cells
    would not move at all) and a module whose every call is to one of its
    own functions ([calls_ok]), so that the appended function changes no
    other function's behaviour (GirWasmReclaimFuncs.invoke_add_func).

    Definitions only (extracted); the theorems are in GirWasmReclaim*.v. *)
From Stdlib Require Import ZArith NArith List Bool String.
From OC Require Import Types Gir WasmSub GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

Definition reclaim_name : string := "reclaim".

(** ** Calls inside the module *)

(** Every call in [i] is to a function below [n]. *)
Fixpoint calls_below (n : nat) (i : instr) {struct i} : bool :=
  match i with
  | ICall k => Nat.ltb k n
  | IBlock _ b | ILoop _ b => forallb (calls_below n) b
  | IIf _ a b => forallb (calls_below n) a && forallb (calls_below n) b
  | _ => true
  end.

Definition calls_ok (M : wmodule) : bool :=
  forallb (fun f => forallb (calls_below (List.length (wm_funcs M))) (fn_body f)) (wm_funcs M).

(** ** The function *)

(** Its locals: 0 the copy's end (global 0, then global 1 for copy 2), the
    keep's scratch and cursor ([kp ke ks kl kd kf kq]), the old top
    [kg], the top it leaves [kt], the result [kr]. *)
Definition rc_p : nat := 1.
Definition rc_e : nat := 2.
Definition rc_s : nat := 3.
Definition rc_l : nat := 4.
Definition rc_d : nat := 5.
Definition rc_f : nat := 6.
Definition rc_q : nat := 7.
Definition rc_g : nat := 8.
Definition rc_t : nat := 9.
Definition rc_r : nat := 10.

(** Every table as an array result: its low-water word reset to 0, so
    that every row's strings are checked. *)
Definition rc_tgs (sts : list (list ty)) : list gty := map (fun tys => YA (YT (map ty_gty tys))) sts.

(** One copy: [keep_tabs] from the cursor [rc_d] to local 0. *)
Definition copy_all (sts : list (list ty)) : list instr :=
  keep_tabs rc_p rc_e rc_s rc_l rc_d rc_f rc_q 0 (rc_tgs sts) sts.

(** Copy 2 when copy 1 succeeded and its size fits in [T, kg). *)
Definition copy_back (T : N) (sts : list (list ty)) : list instr :=
  [IConst I32 (Z.of_N T); ILocalGet rc_g; IRel I32 RLeU;
   IIf None
     [ILocalGet rc_d; ILocalGet rc_g; IBin I32 BSub;
      ILocalGet rc_g; IConst I32 (Z.of_N T); IBin I32 BSub; IRel I32 RLeU;
      IIf None
        ([ILocalGet rc_g; ILocalSet 0; IConst I32 (Z.of_N T); ILocalSet rc_d] ++ copy_all sts ++
         [ILocalGet rc_f; IEqz I32;
          IIf None [ILocalGet rc_d; ILocalSet rc_r; ILocalGet rc_d; ILocalSet rc_t] []])
        []]
     []].

Definition reclaim_body (T : N) (sts : list (list ty)) : list instr :=
  [IGlobalGet 1; ILocalSet rc_g;
   IGlobalGet 0; ILocalSet 0;
   IConst I32 0; IGlobalSet 1;
   ILocalGet rc_g; ILocalSet rc_d; IConst I32 0; ILocalSet rc_f] ++
  copy_all sts ++
  [ILocalGet rc_d; ILocalSet rc_t; IConst I32 0; ILocalSet rc_r;
   ILocalGet rc_f; IEqz I32; IIf None (copy_back T sts) [];
   ILocalGet rc_t; IGlobalSet 1; ILocalGet rc_t; IGlobalSet 0; ILocalGet rc_r].

Definition reclaim_func (T : N) (sts : list (list ty)) : func :=
  mk_func [] [I32] (repeat I32 11) (reclaim_body T sts).

(** ** The module with it *)

(** The columns [reclaim_func] is proved for: integers, booleans and units
    (rows without a pointer, whose bytes move as they are). The code
    itself is the keep's and also moves strings, but that is not proved
    yet (docs/archive/research/wasm_backend.md, "In-module reclaim"). *)
Definition word_col (t : ty) : bool := match t with TInt | TBool | TUnit => true | _ => false end.

(** [M] with [f] appended and exported as [name]. *)
Definition add_func (M : wmodule) (name : string) (f : func) : wmodule :=
  mk_wmodule (wm_funcs M ++ [f]) (wm_globals M) (wm_mem_min M) (wm_mem_max M) (wm_data M)
    (wm_exports M ++ [(name, EFunc (List.length (wm_funcs M)))]).

(** Every data segment lies between the headers and [T]. *)
Definition data_within (M : wmodule) (lo hi : N) : bool :=
  forallb (fun d => N.leb lo (d_offset d) && N.leb (d_offset d + N.of_nat (List.length (d_bytes d))) hi) (wm_data M).

Definition no_export (name : string) (M : wmodule) : bool :=
  match find_export name (wm_exports M) with None => true | Some _ => false end.

(** The carried module [M] (tables of [sts]) with [reclaim_func] at its
    static top [T] (global 0's initial value), checked to lie above the
    headers and every data segment, so that the theorem
    (GirWasmReclaimSound.add_reclaim_sound) needs nothing of how [M] was
    compiled. *)
Definition add_reclaim (M : wmodule) (sts : list (list ty)) : option wmodule :=
  match wm_globals M with
  | g0 :: _ =>
      let T := Z.to_N (gl_init g0) in
      let hb := heap_base (List.length sts) in
      if forallb (forallb word_col) sts && forallb row_size_ok sts && calls_ok M &&
         (0 <=? gl_init g0) && (gl_init g0 <? 2 ^ 32) && N.leb hb T && data_within M hb T &&
         no_export reclaim_name M
      then Some (add_func M reclaim_name (reclaim_func T sts))
      else None
  | [] => None
  end.
