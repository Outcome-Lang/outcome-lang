(** * The binary encoder for WasmSub modules

    [encode M] is the Wasm binary (version 1, with the bulk-memory
    [memory.fill]/[memory.copy] opcodes) of a WasmSub module, or [None] when
    [M] has something wasm32 cannot express (a static offset, a data offset or
    a memory limit out of range, [i32.load32]). This is trusted code: nothing
    is proved about it. It is kept small and table-driven (LEB128, one opcode
    table per instruction group) and covers exactly WasmSub. Its agreement
    with the engine, together with WasmSub's semantics, is checked by
    runtime/test/wasmsub_agrees.ml (random programs run by the extracted
    [WasmSub.exec] and by wasmtime) and by [wasm-tools validate].

    Layout produced: type section (one type per function, in order),
    function section, memory section (one memory), global section, export
    section, code section, data section (active segments on memory 0). *)

From Stdlib Require Import ZArith NArith List String.
From Stdlib Require Import Strings.Byte.
From OC Require Import WasmSub.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition b (n : Z) : byte := byte_of_Z n.

(** ** LEB128 *)

(** Unsigned LEB128 of [n] (non-negative); [fuel] bounds the number of
    bytes (10 is enough for any 64-bit number). *)
Fixpoint uleb_aux (fuel : nat) (n : Z) : list byte :=
  match fuel with
  | O => []
  | S f =>
      let lo := n mod 128 in
      let hi := n / 128 in
      if hi =? 0 then [b lo] else b (lo + 128) :: uleb_aux f hi
  end.

Definition uleb (n : Z) : list byte := uleb_aux 10 n.
Definition ulebN (n : N) : list byte := uleb (Z.of_N n).
Definition ulebn (n : nat) : list byte := uleb (Z.of_nat n).

(** Signed LEB128 of [z] (two's complement, arithmetic shift). *)
Fixpoint sleb_aux (fuel : nat) (z : Z) : list byte :=
  match fuel with
  | O => []
  | S f =>
      let lo := z mod 128 in
      let hi := Z.shiftr z 7 in
      let sign := Z.testbit lo 6 in
      if ((hi =? 0) && negb sign) || ((hi =? -1) && sign)
      then [b lo] else b (lo + 128) :: sleb_aux f hi
  end.

Definition sleb (z : Z) : list byte := sleb_aux 10 z.

Definition vec {A} (enc : A -> list byte) (xs : list A) : list byte :=
  ulebn (List.length xs) ++ flat_map enc xs.

Definition name (s : string) : list byte := ulebn (String.length s) ++ list_byte_of_string s.

(** ** Types *)

Definition valtype (t : vt) : byte := match t with I32 => b 127 | I64 => b 126 end.

Definition blocktype_b (bt : blocktype) : byte :=
  match bt with None => b 64 | Some t => valtype t end.

Definition functype_b (ft : functype) : list byte :=
  b 96 :: vec (fun t => [valtype t]) (fst ft) ++ vec (fun t => [valtype t]) (snd ft).

(** ** Opcode tables *)

Definition binop_index (o : binop) : Z :=
  match o with
  | BAdd => 0 | BSub => 1 | BMul => 2 | BDivS => 3 | BDivU => 4 | BRemS => 5 | BRemU => 6
  | BAnd => 7 | BOr => 8 | BXor => 9 | BShl => 10 | BShrS => 11 | BShrU => 12
  end.

(** [i32.add] is 0x6A, [i64.add] 0x7C; the thirteen operators are consecutive. *)
Definition binop_op (t : vt) (o : binop) : Z :=
  (match t with I32 => 106 | I64 => 124 end) + binop_index o.

Definition relop_index (o : relop) : Z :=
  match o with
  | REq => 0 | RNe => 1 | RLtS => 2 | RLtU => 3 | RGtS => 4 | RGtU => 5
  | RLeS => 6 | RLeU => 7 | RGeS => 8 | RGeU => 9
  end.

(** [i32.eq] is 0x46, [i64.eq] 0x51; [eqz] is the opcode just before. *)
Definition relop_op (t : vt) (o : relop) : Z :=
  (match t with I32 => 70 | I64 => 81 end) + relop_index o.

Definition eqz_op (t : vt) : Z := match t with I32 => 69 | I64 => 80 end.

(** Loads: opcode and natural alignment (log2 of the width). *)
Definition load_op (t : vt) (p : option (packsize * sx)) : option (Z * Z) :=
  match t, p with
  | I32, None => Some (40, 2)
  | I64, None => Some (41, 3)
  | I32, Some (P8, SX_S) => Some (44, 0)
  | I32, Some (P8, SX_U) => Some (45, 0)
  | I32, Some (P16, SX_S) => Some (46, 1)
  | I32, Some (P16, SX_U) => Some (47, 1)
  | I64, Some (P8, SX_S) => Some (48, 0)
  | I64, Some (P8, SX_U) => Some (49, 0)
  | I64, Some (P16, SX_S) => Some (50, 1)
  | I64, Some (P16, SX_U) => Some (51, 1)
  | I64, Some (P32, SX_S) => Some (52, 2)
  | I64, Some (P32, SX_U) => Some (53, 2)
  | I32, Some (P32, _) => None
  end.

Definition store_op (t : vt) (p : option packsize) : option (Z * Z) :=
  match t, p with
  | I32, None => Some (54, 2)
  | I64, None => Some (55, 3)
  | I32, Some P8 => Some (58, 0)
  | I32, Some P16 => Some (59, 1)
  | I64, Some P8 => Some (60, 0)
  | I64, Some P16 => Some (61, 1)
  | I64, Some P32 => Some (62, 2)
  | I32, Some P32 => None
  end.

Definition u32_max : Z := 2 ^ 32.

Definition memarg (align : Z) (off : N) : option (list byte) :=
  if Z.of_N off <? u32_max then Some (uleb align ++ ulebN off) else None.

(** ** Instructions *)

Definition obind {A B} (o : option A) (f : A -> option B) : option B :=
  match o with Some x => f x | None => None end.

Fixpoint all_some (l : list (option (list byte))) : option (list byte) :=
  match l with
  | [] => Some []
  | Some x :: r => obind (all_some r) (fun y => Some (x ++ y))
  | None :: _ => None
  end.

Definition end_b : byte := b 11.

Definition mem_op (op : option (Z * Z)) (off : N) : option (list byte) :=
  match op with
  | Some (code, al) => obind (memarg al off) (fun ma => Some (b code :: ma))
  | None => None
  end.

Fixpoint instr_b (i : instr) : option (list byte) :=
  let body := fix body (is : list instr) : option (list byte) :=
    match is with
    | [] => Some []
    | j :: r => obind (instr_b j) (fun x => obind (body r) (fun y => Some (x ++ y)))
    end in
  match i with
  | IConst t z => Some ((match t with I32 => b 65 | I64 => b 66 end) :: sleb (signed t z))
  | IBin t o => Some [b (binop_op t o)]
  | IRel t o => Some [b (relop_op t o)]
  | IEqz t => Some [b (eqz_op t)]
  | IWrap => Some [b 167]
  | IExtendS => Some [b 172]
  | IExtendU => Some [b 173]
  | IDrop => Some [b 26]
  | ISelect => Some [b 27]
  | INop => Some [b 1]
  | ILocalGet n => Some (b 32 :: ulebn n)
  | ILocalSet n => Some (b 33 :: ulebn n)
  | ILocalTee n => Some (b 34 :: ulebn n)
  | IGlobalGet n => Some (b 35 :: ulebn n)
  | IGlobalSet n => Some (b 36 :: ulebn n)
  | ILoad t p off => mem_op (load_op t p) off
  | IStore t p off => mem_op (store_op t p) off
  | IMemSize => Some [b 63; b 0]
  | IMemGrow => Some [b 64; b 0]
  | IMemFill => Some [b 252; b 11; b 0]
  | IMemCopy => Some [b 252; b 10; b 0; b 0]
  | IBlock bt is => obind (body is) (fun c => Some (b 2 :: blocktype_b bt :: c ++ [end_b]))
  | ILoop bt is => obind (body is) (fun c => Some (b 3 :: blocktype_b bt :: c ++ [end_b]))
  | IIf bt is1 is2 =>
      obind (body is1) (fun c1 => obind (body is2) (fun c2 =>
        Some (b 4 :: blocktype_b bt :: c1 ++
              (match is2 with [] => [] | _ => b 5 :: c2 end) ++ [end_b])))
  | IBr n => Some (b 12 :: ulebn n)
  | IBrIf n => Some (b 13 :: ulebn n)
  | IReturn => Some [b 15]
  | ICall n => Some (b 16 :: ulebn n)
  | IUnreachable => Some [b 0]
  end.

Definition expr_b (is : list instr) : option (list byte) :=
  obind (all_some (map instr_b is)) (fun c => Some (c ++ [end_b])).

(** ** Sections *)

Definition section (id : Z) (content : list byte) : list byte :=
  b id :: ulebn (List.length content) ++ content.

(** Runs of equal local types, for the code section's local declarations. *)
Fixpoint runs (l : list vt) : list (nat * vt) :=
  match l with
  | [] => []
  | t :: r =>
      match runs r with
      | (n, t') :: rs => if vt_eqb t t' then (S n, t) :: rs else (1%nat, t) :: (n, t') :: rs
      | [] => [(1%nat, t)]
      end
  end.

Definition local_decl (p : nat * vt) : list byte := ulebn (fst p) ++ [valtype (snd p)].

Definition code_b (fn : func) : option (list byte) :=
  obind (expr_b (fn_body fn)) (fun e =>
    let c := vec local_decl (runs (fn_locals fn)) ++ e in
    Some (ulebn (List.length c) ++ c)).

Definition limits_b (min : N) (max : option N) : option (list byte) :=
  if (max_pages <? min)%N then None else
  match max with
  | None => Some (b 0 :: ulebN min)
  | Some x => if (max_pages <? x)%N then None else Some (b 1 :: ulebN min ++ ulebN x)
  end.

Definition const_b (t : vt) (z : Z) : list byte :=
  (match t with I32 => b 65 | I64 => b 66 end) :: sleb (signed t z).

Definition global_b (g : global) : list byte :=
  [valtype (gl_type g); b (if gl_mut g then 1 else 0)] ++ const_b (gl_type g) (gl_init g) ++ [end_b].

Definition export_b (e : string * export_desc) : list byte :=
  name (fst e) ++
  match snd e with
  | EFunc n => b 0 :: ulebn n
  | EMem => [b 2; b 0]
  | EGlobal n => b 3 :: ulebn n
  end.

Definition data_b (d : data) : option (list byte) :=
  if Z.of_N (d_offset d) <? u32_max then
    Some (b 0 :: const_b I32 (Z.of_N (d_offset d)) ++ [end_b] ++
          ulebn (List.length (d_bytes d)) ++ d_bytes d)
  else None.

Definition header : list byte := [b 0; b 97; b 115; b 109; b 1; b 0; b 0; b 0].

Definition encode (M : wmodule) : option (list byte) :=
  obind (limits_b (wm_mem_min M) (wm_mem_max M)) (fun lim =>
  obind (all_some (map code_b (wm_funcs M))) (fun codes =>
  obind (all_some (map data_b (wm_data M))) (fun datas =>
  Some (header ++
        section 1 (vec functype_b (wm_types M)) ++
        section 3 (vec ulebn (List.seq 0 (List.length (wm_funcs M)))) ++
        section 5 (ulebn 1 ++ lim) ++
        section 6 (vec global_b (wm_globals M)) ++
        section 7 (vec export_b (wm_exports M)) ++
        section 10 (ulebn (List.length (wm_funcs M)) ++ codes) ++
        section 11 (ulebn (List.length (wm_data M)) ++ datas))))).

(** LEB128 edge values (the examples of the Wasm spec and the extremes). *)
Example uleb_624485 : uleb 624485 = [b 229; b 142; b 38]. Proof. reflexivity. Qed.
Example sleb_m123456 : sleb (-123456) = [b 192; b 187; b 120]. Proof. reflexivity. Qed.
Example sleb_m1 : sleb (-1) = [b 127]. Proof. reflexivity. Qed.
Example sleb_64 : sleb 64 = [b 192; b 0]. Proof. reflexivity. Qed.
Example sleb_min64 : List.length (sleb (- 2 ^ 63)) = 10%nat. Proof. reflexivity. Qed.
Example uleb_max32 : List.length (uleb (2 ^ 32 - 1)) = 5%nat. Proof. reflexivity. Qed.
