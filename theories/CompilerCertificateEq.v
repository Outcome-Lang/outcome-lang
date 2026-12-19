(** Decidable structural equality used by the extracted certificate checker.
    Transport DAG IDs and native hash tables are not equality evidence. *)
From Stdlib Require Import List String Bool ZArith NArith.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Rules Plan Gir GirGen WasmSub GirWasm.
Import ListNotations.

Definition unop_dec : forall a b : Expr.unop, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition binop_dec : forall a b : Expr.binop, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition ctree_dec : forall a b : ctree, {a = b} + {a <> b}.
Proof. decide equality; auto using Nat.eq_dec, value_eq_dec, unop_dec, binop_dec. Defined.
Definition expr_dec : forall a b : expr, {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, value_eq_dec, ty_eq_dec, unop_dec, binop_dec. Defined.
Definition pat_dec : forall a b : pat, {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, value_eq_dec. Defined.
Definition literal_dec : forall a b : literal, {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, expr_dec, list_eq_dec, pat_dec. Defined.
Definition when_dec : forall a b : when, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition rule_dec : forall a b : rule, {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, expr_dec, literal_dec, when_dec, list_eq_dec.
  decide equality; apply expr_dec.
Defined.
Definition cctx_dec : forall a b : cctx, {a = b} + {a <> b}.
Proof. decide equality; apply list_eq_dec; decide equality;
  auto using string_dec, Nat.eq_dec, list_eq_dec, ty_eq_dec.
Defined.

Definition gv_dec : forall a b : gv, {a = b} + {a <> b}.
Proof.
  fix IH 1. decide equality; auto using bool_dec, Z.eq_dec, string_dec,
    value_eq_dec, Nat.eq_dec, list_eq_dec.
Defined.

Definition rpiece_dec : forall a b : rpiece, {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, Nat.eq_dec. Defined.
Definition prim_dec : forall a b : prim, {a = b} + {a <> b}.
Proof. decide equality; auto using unop_dec, binop_dec, ty_eq_dec, Nat.eq_dec,
  bool_dec, value_eq_dec, ctree_dec, rpiece_dec, list_eq_dec.
Defined.
Definition ge_dec : forall a b : ge, {a = b} + {a <> b}.
Proof. fix IH 1. decide equality; auto using Nat.eq_dec, prim_dec, gv_dec, list_eq_dec. Defined.
Definition gty_dec : forall a b : gty, {a = b} + {a <> b}.
Proof. fix IH 1. decide equality; auto using ty_eq_dec, list_eq_dec. Defined.
Definition vt_dec : forall a b : vt, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition wbinop_dec : forall a b : WasmSub.binop, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition relop_dec : forall a b : relop, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition packsize_dec : forall a b : packsize, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition sx_dec : forall a b : sx, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition pack_dec : forall a b : option (packsize * sx), {a = b} + {a <> b}.
Proof. decide equality; decide equality; auto using packsize_dec, sx_dec. Defined.
Definition opt_pack_dec : forall a b : option packsize, {a = b} + {a <> b}.
Proof. decide equality; apply packsize_dec. Defined.
Definition bt_dec : forall a b : blocktype, {a = b} + {a <> b}.
Proof. decide equality; apply vt_dec. Defined.
Definition instr_dec : forall a b : instr, {a = b} + {a <> b}.
Proof. fix IH 1. decide equality; auto using vt_dec, wbinop_dec, relop_dec,
  Nat.eq_dec, Z.eq_dec, N.eq_dec, pack_dec, opt_pack_dec, bt_dec, list_eq_dec.
Defined.
Definition func_dec : forall a b : func, {a = b} + {a <> b}.
Proof. decide equality; auto using list_eq_dec, vt_dec, instr_dec. Defined.
Definition cst_dec : forall a b : GirWasm.cst, {a = b} + {a <> b}.
Proof. decide equality; auto using list_eq_dec, vt_dec, Byte.byte_eq_dec, func_dec. Defined.
Definition global_dec : forall a b : global, {a = b} + {a <> b}.
Proof. decide equality; auto using vt_dec, bool_dec, Z.eq_dec. Defined.
Definition data_dec : forall a b : data, {a = b} + {a <> b}.
Proof. decide equality; auto using N.eq_dec, list_eq_dec, Byte.byte_eq_dec. Defined.
Definition export_dec : forall a b : export_desc, {a = b} + {a <> b}.
Proof. decide equality; auto using Nat.eq_dec. Defined.
Definition wmodule_dec : forall a b : wmodule, {a = b} + {a <> b}.
Proof. decide equality; auto using N.eq_dec, list_eq_dec, func_dec, global_dec, data_dec.
  - apply list_eq_dec. decide equality; auto using string_dec, export_dec.
  - decide equality; apply N.eq_dec.
Defined.
Definition gprog_dec : forall a b : gprog, {a = b} + {a <> b}.
Proof. decide equality; auto using ge_dec, list_eq_dec. Defined.
Definition gcode_dec : forall a b : gcode, {a = b} + {a <> b}.
Proof. decide equality; auto using gprog_dec, string_dec, list_eq_dec. Defined.
Definition gcodec_dec : forall a b : gcodec, {a = b} + {a <> b}.
Proof. decide equality; auto using gprog_dec, string_dec, list_eq_dec. Defined.
