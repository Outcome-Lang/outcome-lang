(** * Checks of the WasmSub semantics on small programs *)

From Stdlib Require Import ZArith NArith List String.
From OC Require Import WasmSub.
Import ListNotations.

Local Open Scope Z_scope.

Definition fn0 (res : list vt) (locals : list vt) (body : list instr) : func :=
  mk_func [] res locals body.

Definition mod1 (fs : list func) : wmodule :=
  mk_wmodule fs [mk_global I32 true 0] 1%N (Some 4%N) [] [("main"%string, EFunc 0)].

(** The values a function returns when called with no arguments. *)
Definition run0 (fs : list func) : option (list val) :=
  match instantiate (mod1 fs) with
  | Some (g, m) =>
      match results (invoke 100 (mod1 fs) 0 [] g m) with Some (vs, _, _) => Some vs | None => None end
  | None => None
  end.

Definition trap0 (fs : list func) : bool :=
  match instantiate (mod1 fs) with
  | Some (g, m) => match invoke 100 (mod1 fs) 0 [] g m with OTrap => true | _ => false end
  | None => false
  end.

(** A loop summing 1..10: local 0 counts down from 10, local 1 sums. *)
Definition sum_body : list instr :=
  [IConst I32 10; ILocalSet 0;
   IBlock None [ILoop None [
     ILocalGet 0; IEqz I32; IBrIf 1;
     ILocalGet 1; ILocalGet 0; IBin I32 BAdd; ILocalSet 1;
     ILocalGet 0; IConst I32 1; IBin I32 BSub; ILocalSet 0;
     IBr 0]];
   ILocalGet 1].

Example sum_1_10 : run0 [fn0 [I32] [I32; I32] sum_body] = Some [V32 55].
Proof. vm_compute. reflexivity. Qed.

(** Too little fuel for the ten iterations. *)
Example sum_out_of_fuel :
  match instantiate (mod1 [fn0 [I32] [I32; I32] sum_body]) with
  | Some (g, m) => invoke 5 (mod1 [fn0 [I32] [I32; I32] sum_body]) 0 [] g m
  | None => OTrap
  end = OOutOfFuel.
Proof. vm_compute. reflexivity. Qed.

(** A store then loads of every width, little-endian. *)
Definition store_load (load : instr) : list instr :=
  [IConst I32 8; IConst I64 0x0102030405060788; IStore I64 None 4;
   IConst I32 8; load].

Example rt_i64 : run0 [fn0 [I64] [] (store_load (ILoad I64 None 4))] = Some [V64 0x0102030405060788].
Proof. vm_compute. reflexivity. Qed.

Example rt_load8_u : run0 [fn0 [I32] [] (store_load (ILoad I32 (Some (P8, SX_U)) 4))] = Some [V32 0x88].
Proof. vm_compute. reflexivity. Qed.

Example rt_load8_s : run0 [fn0 [I32] [] (store_load (ILoad I32 (Some (P8, SX_S)) 4))] = Some [V32 (2 ^ 32 - 0x78)].
Proof. vm_compute. reflexivity. Qed.

Example rt_load16_u : run0 [fn0 [I32] [] (store_load (ILoad I32 (Some (P16, SX_U)) 5))] = Some [V32 0x0607].
Proof. vm_compute. reflexivity. Qed.

Example rt_i32 : run0 [fn0 [I32] [] (store_load (ILoad I32 None 8))] = Some [V32 0x01020304].
Proof. vm_compute. reflexivity. Qed.

Example rt_i64_load32_u : run0 [fn0 [I64] [] (store_load (ILoad I64 (Some (P32, SX_U)) 4))] = Some [V64 0x05060788].
Proof. vm_compute. reflexivity. Qed.

(** Out of bounds: one byte past the single page. *)
Example oob : trap0 [fn0 [I32] [] [IConst I32 65533; ILoad I32 None 0]] = true.
Proof. vm_compute. reflexivity. Qed.

Example oob_offset : trap0 [fn0 [I32] [] [IConst I32 0; ILoad I32 None 65533]] = true.
Proof. vm_compute. reflexivity. Qed.

Example in_bounds_last : run0 [fn0 [I32] [] [IConst I32 65532; ILoad I32 None 0]] = Some [V32 0].
Proof. vm_compute. reflexivity. Qed.

(** A [br 2] out of three nested blocks carries its value to the outermost. *)
Example br_nested :
  run0 [fn0 [I32] [] [IBlock (Some I32) [IBlock None [IBlock None [IConst I32 7; IBr 2]]; IConst I32 1]]]
  = Some [V32 7].
Proof. vm_compute. reflexivity. Qed.

Example br_if_not_taken :
  run0 [fn0 [I32] [] [IBlock (Some I32) [IConst I32 3; IConst I32 0; IBrIf 0; IDrop; IConst I32 4]]]
  = Some [V32 4].
Proof. vm_compute. reflexivity. Qed.

(** Arithmetic edge cases. *)
Definition bin32 (a b : Z) (o : binop) : list instr := [IConst I32 a; IConst I32 b; IBin I32 o].

Example div_zero : trap0 [fn0 [I32] [] (bin32 1 0 BDivS)] = true.
Proof. vm_compute. reflexivity. Qed.

Example div_overflow : trap0 [fn0 [I32] [] (bin32 (- 2 ^ 31) (-1) BDivS)] = true.
Proof. vm_compute. reflexivity. Qed.

Example rem_overflow : run0 [fn0 [I32] [] (bin32 (- 2 ^ 31) (-1) BRemS)] = Some [V32 0].
Proof. vm_compute. reflexivity. Qed.

Example rem_sign : run0 [fn0 [I32] [] (bin32 (-7) 2 BRemS)] = Some [V32 (2 ^ 32 - 1)].
Proof. vm_compute. reflexivity. Qed.

Example div_trunc : run0 [fn0 [I32] [] (bin32 (-7) 2 BDivS)] = Some [V32 (2 ^ 32 - 3)].
Proof. vm_compute. reflexivity. Qed.

Example shift_mask : run0 [fn0 [I32] [] (bin32 1 33 BShl)] = Some [V32 2].
Proof. vm_compute. reflexivity. Qed.

Example shr_s : run0 [fn0 [I32] [] (bin32 (-8) 1 BShrS)] = Some [V32 (2 ^ 32 - 4)].
Proof. vm_compute. reflexivity. Qed.

Example extend_s : run0 [fn0 [I64] [] [IConst I32 (-1); IExtendS]] = Some [V64 (2 ^ 64 - 1)].
Proof. vm_compute. reflexivity. Qed.

Example extend_u : run0 [fn0 [I64] [] [IConst I32 (-1); IExtendU]] = Some [V64 (2 ^ 32 - 1)].
Proof. vm_compute. reflexivity. Qed.

Example lt_s_u : run0 [fn0 [I32; I32] []
  [IConst I32 (-1); IConst I32 1; IRel I32 RLtS; IConst I32 (-1); IConst I32 1; IRel I32 RLtU]]
  = Some [V32 1; V32 0].
Proof. vm_compute. reflexivity. Qed.

(** Memory: grow within and past the limit, fill, overlapping copy. *)
Example grow : run0 [fn0 [I32; I32; I32] [] [IConst I32 2; IMemGrow; IConst I32 5; IMemGrow; IMemSize]]
  = Some [V32 1; V32 (2 ^ 32 - 1); V32 3].
Proof. vm_compute. reflexivity. Qed.

Example fill_copy : run0 [fn0 [I64] []
  [IConst I32 0; IConst I32 0x41; IConst I32 3; IMemFill;
   IConst I32 1; IConst I32 0; IConst I32 3; IMemCopy;
   IConst I32 0; ILoad I64 None 0]]
  = Some [V64 0x41414141].
Proof. vm_compute. reflexivity. Qed.

Example fill_oob : trap0 [fn0 [] [] [IConst I32 65535; IConst I32 0; IConst I32 2; IMemFill]] = true.
Proof. vm_compute. reflexivity. Qed.

(** Calls, return, globals. *)
Example call_ret :
  run0 [fn0 [I32] [] [IConst I32 5; ICall 1; IGlobalGet 0; IBin I32 BAdd];
        mk_func [I32] [I32] [] [ILocalGet 0; IGlobalSet 0; IConst I32 2; IReturn; IConst I32 9]]
  = Some [V32 7].
Proof. vm_compute. reflexivity. Qed.

(** Ill-typed code traps. *)
Example pop_empty : trap0 [fn0 [I32] [] [IBin I32 BAdd]] = true.
Proof. vm_compute. reflexivity. Qed.

Example block_arity : trap0 [fn0 [] [] [IBlock None [IConst I32 1]]] = true.
Proof. vm_compute. reflexivity. Qed.
