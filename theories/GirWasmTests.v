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
