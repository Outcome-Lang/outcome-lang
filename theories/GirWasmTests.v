(** * Checks of the GIR to Wasm compiler on small programs *)

From Stdlib Require Import ZArith NArith List String.
From OC Require Import WasmSub GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

Definition amod : wmodule := mk_wmodule [alloc] [mk_global I32 true 8] 1%N None [] [].

Definition after_alloc (ns : list Z) : option (list val * list val * N) :=
  let fix go (ns : list Z) (g : list val) (m : mem) (acc : list val) :=
    match ns with
    | [] => Some (rev acc, g, mem_pages m)
    | n :: r => match invoke 10 amod 0 [V32 n] g m with
                | ONormal s st => go r (s_globals s) (s_mem s) (st ++ acc)
                | _ => None
                end
    end in
  match instantiate amod with Some (g, m) => go ns g m [] | None => None end.

Example alloc_small : after_alloc [100; 4] = Some ([V32 8; V32 108], [V32 112], 1%N).
Proof. vm_compute. reflexivity. Qed.

Example alloc_grow : after_alloc [70000; 10] = Some ([V32 8; V32 70008], [V32 70018], 2%N).
Proof. vm_compute. reflexivity. Qed.

Example alloc_too_big : match instantiate amod with
  | Some (g, m) => match invoke 10 amod 0 [V32 (-1)] g m with OTrap => true | _ => false end
  | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

From OC Require Import Types Expr Plan Gir.

Definition nolib : prim_lib := mk_prim_lib [] (fun _ _ => None).

(** Bottom conditions have no operand slot: the condition code must end
    in unreachable before any surrounding concrete i64 can be consumed. *)
Example if_bottom_condition :
  GirWasm.cexp nolib 0%N [] [(YBot, 0%nat)]
    (XIf (XVar 0) (XConst (GI 1)) (XConst (GI 0))) (mk_cst [] [] []) =
  Some (YBot, [IUnreachable], mk_cst [] [] []).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions if_bottom_condition.

(** Runs program [p] with no inputs; the flat results and the memory. *)
Definition runp (p : gprog) : option (gty * list val * mem) :=
  match compile_value nolib p with
  | Some (M, rt) =>
      match instantiate M with
      | Some (g, m) =>
          match invoke 1000 M (entry_index M) [] g m with
          | ONormal s st => Some (rt, rev st, s_mem s)
          | _ => None
          end
      | None => None
      end
  | None => None
  end.

Definition res (p : gprog) : option (gty * list val) :=
  match runp p with Some (t, ws, _) => Some (t, ws) | None => None end.

Definition I (n : Z) : ge := XConst (GI n).
Definition add (a b : ge) : ge := XPrim (PBin OAdd) [a; b].

Example t_let : res (mk_gprog [] (XLet (I 5) (add (XVar 0) (I 7)))) = Some (YI, [V64 12]).
Proof. vm_compute. reflexivity. Qed.

Example t_fold : res (mk_gprog [] (XFoldR (XConst (GL [GI 1; GI 2; GI 3])) (I 0) (add (XVar 0) (XVar 1))))
  = Some (YI, [V64 6]).
Proof. vm_compute. reflexivity. Qed.

(** foldr order: [1;2;3] folded with acc*10 + x gives 321. *)
Example t_fold_order :
  res (mk_gprog [] (XFoldR (XConst (GL [GI 1; GI 2; GI 3])) (I 0)
                     (add (XVar 0) (XPrim (PBin OMul) [XVar 1; I 10]))))
  = Some (YI, [V64 321]).
Proof. vm_compute. reflexivity. Qed.

(** A list built by a range, then summed; globals. *)
Example t_range :
  res (mk_gprog [XRange (I 0) (I 10) XNil (XCons (XVar 0) (XVar 1))]
                (XFoldR (XGlob 0) (I 0) (add (XVar 0) (XVar 1))))
  = Some (YI, [V64 45]).
Proof. vm_compute. reflexivity. Qed.

Example t_tuple_case :
  res (mk_gprog [] (XLet (XTup [I 3; XInr (I 4); XConst (GB true)])
                     (XCase (XProj 3 1 (XVar 0)) (I 100) (add (XVar 0) (XProj 3 0 (XVar 1))))))
  = Some (YI, [V64 7]).
Proof. vm_compute. reflexivity. Qed.

Example t_matchl :
  res (mk_gprog [] (XMatchL (XCons (I 8) (XCons (I 9) XNil)) (I 0)
                     (XMatchL (XVar 1) (I 1) (add (XVar 0) (XVar 2)))))
  = Some (YI, [V64 17]).
Proof. vm_compute. reflexivity. Qed.

(** while: doubling 1 until it passes 100, at most 20 rounds. *)
Example t_while :
  res (mk_gprog [] (XWhile (I 20) (I 1) (XPrim (PBin OLt) [XVar 0; I 100]) (add (XVar 0) (XVar 0))))
  = Some (YI, [V64 128]).
Proof. vm_compute. reflexivity. Qed.

Example t_while_bail :
  res (mk_gprog [] (XWhile (I 3) (I 1) (XPrim (PBin OLt) [XVar 0; I 100]) (add (XVar 0) (XVar 0))))
  = None.
Proof. vm_compute. reflexivity. Qed.

Example t_div_mod :
  res (mk_gprog [] (XTup [XPrim (PBin ODiv) [I (-7); I 2]; XPrim (PBin OMod) [I (-7); I 2];
                         XPrim (PBin ODiv) [I 7; I 0]; XPrim (PBin OMod) [I 7; I 0]]))
  <> None.
Proof. vm_compute. discriminate. Qed.

Definition int_result (p : gprog) : option Z :=
  match res p with Some (YI, [V64 z]) => Some (signed I64 z) | _ => None end.

Example t_div : int_result (mk_gprog [] (XPrim (PBin ODiv) [I (-7); I 2])) = Some (-4).
Proof. vm_compute. reflexivity. Qed.
Example t_mod : int_result (mk_gprog [] (XPrim (PBin OMod) [I (-7); I 2])) = Some 1.
Proof. vm_compute. reflexivity. Qed.
Example t_div0 : int_result (mk_gprog [] (XPrim (PBin ODiv) [I 7; I 0])) = Some 0.
Proof. vm_compute. reflexivity. Qed.
Example t_mod0 : int_result (mk_gprog [] (XPrim (PBin OMod) [I 7; I 0])) = Some 7.
Proof. vm_compute. reflexivity. Qed.
Example t_mod_neg : int_result (mk_gprog [] (XPrim (PBin OMod) [I 7; I (-2)])) = Some (-1).
Proof. vm_compute. reflexivity. Qed.

(** Overflow of the native range bails. *)
Example t_overflow : int_result (mk_gprog [] (XPrim (PBin OMul) [I (2 ^ 40); I (2 ^ 40)])) = None.
Proof. vm_compute. reflexivity. Qed.
Example t_mul_big : int_result (mk_gprog [] (XPrim (PBin OMul) [I (2 ^ 30); I (- 2 ^ 31)])) = Some (- 2 ^ 61).
Proof. vm_compute. reflexivity. Qed.
Example t_add_edge : int_result (mk_gprog [] (add (I (2 ^ 62 - 2)) (I 1))) = Some (2 ^ 62 - 1).
Proof. vm_compute. reflexivity. Qed.
Example t_add_over : int_result (mk_gprog [] (add (I (2 ^ 62 - 1)) (I 1))) = None.
Proof. vm_compute. reflexivity. Qed.

(** PArith: an intermediate out of range bails, as the printer's native path does. *)
Example t_arith : int_result (mk_gprog [] (XPrim (PArith (CBin OSub (CBin OAdd (CVar 0) (CVar 1)) (CVar 2))) [I 5; I 6; I 7]))
  = Some 4.
Proof. vm_compute. reflexivity. Qed.

(** PArith modulo a positive divisor ([mod_form]): the compiled template
    agrees with [prim_sem] where the checked path would overflow, with
    [Z.modulo]'s sign (not [rem]'s) on negative operands. *)
Definition arith_agree (t : ctree) (args : list Z) : bool :=
  match int_result (mk_gprog [] (XPrim (PArith t) (map I args))), prim_sem (PArith t) (map GI args) with
  | Some r, Some (GI r') => Z.eqb r r'
  | _, _ => false
  end.

Definition v0 := CVar 0. Definition v1 := CVar 1. Definition v2 := CVar 2.
Definition v3 := CVar 3. Definition v4 := CVar 4. Definition v5 := CVar 5.
Definition cadd a b := CBin OAdd a b. Definition csub a b := CBin OSub a b.
Definition cmul a b := CBin OMul a b. Definition cmod a b := CBin OMod a b.

(** std/text.ol's [mix], its two templates. *)
Definition mix_x := cmod (cadd (cadd (cmul v0 v1) (cmul v2 v3)) v4) v5.
Definition mix_y := cmod (cadd (cmul v0 v1) v2) v3.

Example t_mix_x : arith_agree mix_x [1800000000000; 2862933555777941757; 123456; 3202034522624059733;
                                      1013904223; 4611686018427387847] = true.
Proof. vm_compute. reflexivity. Qed.
Example t_mix_y : arith_agree mix_y [4611686018427387846; 3935559000370003845; 2691343689449507681;
                                      4611686018427387847] = true.
Proof. vm_compute. reflexivity. Qed.
(** The checked path traps on the same products ([OMul]'s overflow). *)
Example t_mix_checked : int_result (mk_gprog [] (XPrim (PArith (cadd (cmul v0 v1) v2)) (map I [1800000000000; 2862933555777941757; 1]))) = None.
Proof. vm_compute. reflexivity. Qed.
(** Operands at the ends of the range, divisor [2^62 - 1]. *)
Example t_mod_edges : arith_agree (cmod (csub (cmul v0 v1) (cmul v0 v0)) v2) [- 2 ^ 62; 2 ^ 62 - 1; 2 ^ 62 - 1] = true.
Proof. vm_compute. reflexivity. Qed.
Example t_mod_edges2 : arith_agree (cmod (cmul (cadd v0 v1) (csub v0 v1)) v2) [2 ^ 62 - 1; - 2 ^ 62; 2 ^ 62 - 3] = true.
Proof. vm_compute. reflexivity. Qed.
(** Negative operands, small (the direct product): [Z.modulo], so 1, not -2. *)
Example t_mod_neg_small : arith_agree (cmod (cmul v0 v1) v2) [-5; 7; 3] = true.
Proof. vm_compute. reflexivity. Qed.
Example t_mod_neg_value : int_result (mk_gprog [] (XPrim (PArith (cmod (cmul v0 v1) v2)) (map I [-5; 7; 3]))) = Some 1.
Proof. vm_compute. reflexivity. Qed.
(** A divisor of 1, and a negative large product. *)
Example t_mod_one : arith_agree (cmod (cmul v0 v1) v2) [- 2 ^ 61; 2 ^ 61; 1] = true.
Proof. vm_compute. reflexivity. Qed.
Example t_mod_neg_big : arith_agree (cmod (csub v2 (cmul v0 v1)) v3) [- 2 ^ 61 + 7; 2 ^ 60 + 3; 5; 1000000007] = true.
Proof. vm_compute. reflexivity. Qed.
(** Nested in a checked operator. *)
Example t_mod_nested : arith_agree (CBin ODiv (cmod (cmul v0 v1) v2) v3) [2 ^ 61 + 1; 2 ^ 61 - 1; 4611686018427387847; 7] = true.
Proof. vm_compute. reflexivity. Qed.
(** A divisor that is not positive traps (falls back to the interpreter). *)
Example t_mod_zero : int_result (mk_gprog [] (XPrim (PArith (cmod (cmul v0 v1) v2)) (map I [5; 7; 0]))) = None.
Proof. vm_compute. reflexivity. Qed.

(** Strings come from the static data. *)
Example t_str : match runp (mk_gprog [] (XConst (GS "hi"%string))) with
  | Some (YS, [V32 p; V32 n], m) => Some (n, read_bytes (mem_bytes m) (Z.to_N p) 2)
  | _ => None end = Some (2, str_bytes "hi"%string).
Proof. vm_compute. reflexivity. Qed.

(** ** Ticks through the boundary: inputs written by [WasmCodec.encode_rels],
    outputs read by [WasmCodec.decode_rels] *)

From Stdlib Require Import Ascii.
From OC Require Import WasmCodec.

Definition put (m : mem) (a : nat) (img : list ascii) : mem :=
  mk_mem (write_bytes (mem_bytes m) (N.of_nat a) (map byte_of_ascii img)) (mem_pages m).

Definition getm (m : mem) : nat -> option ascii :=
  fun a => if (N.of_nat a <? mem_size m)%N then Some (ascii_of_byte (mem_bytes m (N.of_nat a))) else None.

(** One tick of [p] on [facts]: reset, write the inputs at the arena's
    start, raise the top past them, call tick, decode the outputs. *)
Definition run_tick (p : gprog) (ins outs : list (list ty)) (facts : list (list (list value))) :
    option (list (list (list value))) :=
  match compile_tick nolib 0 p ins outs with
  | Some M =>
      match instantiate M with
      | Some (g, m) =>
          match invoke 10 M (pred (entry_index M)) [] g m with
          | ONormal s [V32 b] =>
              match encode_rels ins facts (Z.to_nat b) with
              | Some img =>
                  let m1 := put (s_mem s) (Z.to_nat b) img in
                  match invoke 10 M 0 [V32 (Z.of_nat (List.length img))] (s_globals s) m1 with
                  | ONormal s2 _ =>
                      match invoke 1000 M (entry_index M) [V32 b] (s_globals s2) (s_mem s2) with
                      | ONormal s3 [V32 h] => decode_rels (getm (s_mem s3)) outs (Z.to_nat h)
                      | _ => None
                      end
                  | _ => None
                  end
              | None => None
              end
          | _ => None
          end
      | None => None
      end
  | None => None
  end.

Definition row_ty : list ty := [TInt; TStr; TBool].

(** The identity on one relation: each input row decoded back out. *)
Definition copy_prog : gprog :=
  mk_gprog [] (XTup [XFoldR (XGlob 0) XNil
                       (XCons (XPrim (PRowDec row_ty) [XPrim (PRowEnc row_ty) [XVar 0]]) (XVar 1))]).

Definition facts1 : list (list (list value)) :=
  [[[VInt 1; VStr "a"; VBool true]; [VInt (-5); VStr "hello"; VBool false]; [VInt (2 ^ 40); VStr ""; VBool true]]].

Example tick_copy : run_tick copy_prog [row_ty] [row_ty] facts1 = Some facts1.
Proof. vm_compute. reflexivity. Qed.

(** Filtering and projecting: the rows whose int is positive, with their
    columns as (int + 1, string, not bool), into a second relation; the
    first output is the input as is. *)
Definition filt_prog : gprog :=
  mk_gprog [] (XTup [
    XFoldR (XGlob 0) XNil (XCons (XVar 0) (XVar 1));
    XFoldR (XGlob 0) XNil
      (XLet (XPrim (PRowEnc row_ty) [XVar 0])
        (XIf (XPrim (PBin OLt) [XConst (GI 0); XProj 3 0 (XVar 0)])
             (XCons (XPrim (PRowDec row_ty) [XTup [XPrim (PBin OAdd) [XProj 3 0 (XVar 0); XConst (GI 1)];
                                                   XProj 3 1 (XVar 0);
                                                   XPrim (PUn ONot) [XProj 3 2 (XVar 0)]]]) (XVar 2))
             (XVar 2)))]).

Example tick_filter : run_tick filt_prog [row_ty] [row_ty; row_ty] facts1 =
  Some [hd [] facts1; [[VInt 2; VStr "a"; VBool false]; [VInt (2 ^ 40 + 1); VStr ""; VBool false]]].
Proof. vm_compute. reflexivity. Qed.
