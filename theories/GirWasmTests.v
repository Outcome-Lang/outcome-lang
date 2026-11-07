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

(** Runs program [p] with no inputs; the flat results and the memory. *)
Definition runp (p : gprog) : option (gty * list val * mem) :=
  match compile_with nolib 0 p [] with
  | Some (M, rt) =>
      match instantiate M with
      | Some (g, m) =>
          match invoke 1000 M (entry_index nolib M) [] g m with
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

(** Strings come from the static data. *)
Example t_str : match runp (mk_gprog [] (XConst (GS "hi"%string))) with
  | Some (YS, [V32 p; V32 n], m) => Some (n, read_bytes (mem_bytes m) (Z.to_N p) 2)
  | _ => None end = Some (2, str_bytes "hi"%string).
Proof. vm_compute. reflexivity. Qed.
