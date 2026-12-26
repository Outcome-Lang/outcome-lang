(* Untrusted exact LIA solver:
   1. Fast O(m) absurd / single-variable GCD bound checks.
   2. Connected-component decomposition over shared variables.
   3. Exact rational Phase-I Simplex with Bland's anti-cycling rule (pure Z
      rationals, compatible with both native OCaml and zarith_stubs_js).
      LP infeasibility directly yields an exact positive Farkas certificate.
   4. Chvatal-Gomory integer rounding cuts (LCCut) + branch-and-bound (LCSplit)
      for integer-infeasible LP optima.
   Every UNSAT certificate is independently checked by Rocq's [lia_cert_ok]. *)

type cert =
  | Farkas of (int * Z.t) list
  | Cut of (int * Z.t) list * Z.t * cert
  | Split of int * Z.t * cert * cert

type result =
  | Unsat of cert
  | Sat
  | Unknown

(* Pure-OCaml gcd and Euclidean remainder using only core Z primitives present in
   native Zarith, zarith_stubs_js, and runtime/play/zarith_wasm.wat. *)
let z_gcd a b =
  let rec go x y = if Z.equal y Z.zero then x else go y (Z.rem x y) in
  go (Z.abs a) (Z.abs b)

let z_erem a b =
  let r = Z.rem a b in
  if Z.lt r Z.zero then Z.add r (Z.abs b) else r

module Qz = struct
  type t = { n : Z.t; d : Z.t } (* invariant: d > 0, gcd(|n|, d) = 1 *)

  let zero = { n = Z.zero; d = Z.one }
  let one = { n = Z.one; d = Z.one }
  let neg_one = { n = Z.minus_one; d = Z.one }

  let make n d =
    if Z.equal n Z.zero then zero
    else
      let n, d = if Z.lt d Z.zero then (Z.neg n, Z.neg d) else (n, d) in
      let g = z_gcd (Z.abs n) d in
      if Z.equal g Z.one then { n; d } else { n = Z.div n g; d = Z.div d g }

  let of_z z = { n = z; d = Z.one }
  let is_zero q = Z.equal q.n Z.zero
  let is_pos q = Z.gt q.n Z.zero
  let is_neg q = Z.lt q.n Z.zero
  let is_int q = Z.equal q.d Z.one
  let neg q = if Z.equal q.n Z.zero then zero else { n = Z.neg q.n; d = q.d }

  let add a b =
    if Z.equal a.n Z.zero then b
    else if Z.equal b.n Z.zero then a
    else if Z.equal a.d b.d then make (Z.add a.n b.n) a.d
    else make (Z.add (Z.mul a.n b.d) (Z.mul b.n a.d)) (Z.mul a.d b.d)

  let sub a b = add a (neg b)
  let mul a b = if is_zero a || is_zero b then zero else make (Z.mul a.n b.n) (Z.mul a.d b.d)
  let div a b = if is_zero a then zero else make (Z.mul a.n b.d) (Z.mul a.d b.n)
  let cmp a b = Z.compare (Z.mul a.n b.d) (Z.mul b.n a.d)
  let floor_z q = if Z.equal q.d Z.one then q.n else Z.fdiv q.n q.d
  let frac q = if Z.equal q.d Z.one then zero else make (z_erem q.n q.d) q.d
  let dist_half q =
    (* |frac(q) - 1/2| *)
    let f = frac q in
    let half = { n = Z.one; d = Z.of_int 2 } in
    let diff = sub f half in
    if is_neg diff then neg diff else diff
end

let z_lcm a b =
  if Z.equal a Z.zero || Z.equal b Z.zero then Z.zero
  else Z.mul (Z.div (Z.abs a) (z_gcd a b)) (Z.abs b)

type poly = (int * Z.t) list * Z.t

let norm_poly (ts, c) : poly =
  let tbl = Hashtbl.create (List.length ts + 1) in
  List.iter
    (fun (v, k) ->
      let prev = Option.value ~default:Z.zero (Hashtbl.find_opt tbl v) in
      Hashtbl.replace tbl v (Z.add prev k))
    ts;
  let ts' =
    Hashtbl.fold (fun v k acc -> if Z.equal k Z.zero then acc else (v, k) :: acc) tbl []
    |> List.sort (fun (a, _) (b, _) -> Int.compare a b)
  in
  (ts', c)

let eval_poly (xs : Z.t array) (ts, c) : Z.t =
  List.fold_left (fun acc (v, k) -> Z.add acc (Z.mul k xs.(v))) c ts

let combine_polys (ws : (int * Z.t) list) (cs : poly array) : poly =
  let tbl = Hashtbl.create 8 in
  let c_acc = ref Z.zero in
  List.iter
    (fun (i, w) ->
      let ts, c = cs.(i) in
      c_acc := Z.add !c_acc (Z.mul w c);
      List.iter
        (fun (v, k) ->
          let prev = Option.value ~default:Z.zero (Hashtbl.find_opt tbl v) in
          Hashtbl.replace tbl v (Z.add prev (Z.mul w k)))
        ts)
    ws;
  let ts' =
    Hashtbl.fold (fun v k acc -> if Z.equal k Z.zero then acc else (v, k) :: acc) tbl []
    |> List.sort (fun (a, _) (b, _) -> Int.compare a b)
  in
  (ts', !c_acc)

let div_cut_poly (d : Z.t) (ts, c) : poly option =
  if Z.leq d Z.zero then None
  else if List.for_all (fun (_, k) -> Z.equal (z_erem k d) Z.zero) ts then
    Some (List.map (fun (v, k) -> (v, Z.fdiv k d)) ts, Z.fdiv c d)
  else None

(* Fast single-variable bound check (catches absurd 0 <= c < 0 and 1-var clashes
   including integer rounding like 2x >= 1 /\ 2x <= 1 in O(m)). *)
let fast_check (nvars : int) (cs : poly array) (orig_idx : int array) : cert option =
  let m = Array.length cs in
  let lo : (Z.t * int * Z.t) option array = Array.make nvars None in
  let hi : (Z.t * int * Z.t) option array = Array.make nvars None in
  let found = ref None in
  let i = ref 0 in
  while !i < m && !found = None do
    let ts, c = cs.(!i) in
    (match ts with
     | [] -> if Z.lt c Z.zero then found := Some (Farkas [ (orig_idx.(!i), Z.one) ])
     | [ (v, k) ] ->
         if Z.gt k Z.zero then begin
           (* k*x + c >= 0 <=> x >= -floor(c / k) *)
           let lb = Z.neg (Z.fdiv c k) in
           let better =
             match lo.(v) with None -> true | Some (lb0, _, _) -> Z.gt lb lb0
           in
           if better then lo.(v) <- Some (lb, !i, k)
         end
         else begin
           (* -a*x + c >= 0 <=> x <= floor(c / a) where a = -k > 0 *)
           let a = Z.neg k in
           let ub = Z.fdiv c a in
           let better =
             match hi.(v) with None -> true | Some (ub0, _, _) -> Z.lt ub ub0
           in
           if better then hi.(v) <- Some (ub, !i, a)
         end;
         (match (lo.(v), hi.(v)) with
          | Some (lb, ilo, klo), Some (ub, ihi, ahi) when Z.gt lb ub ->
              (* First check if direct Farkas (without integer cut) already works *)
              let g = z_gcd klo ahi in
              let wlo = Z.div ahi g in
              let whi = Z.div klo g in
              let c_lo = snd cs.(ilo) and c_hi = snd cs.(ihi) in
              if Z.lt (Z.add (Z.mul wlo c_lo) (Z.mul whi c_hi)) Z.zero then
                found := Some (Farkas [ (orig_idx.(ilo), wlo); (orig_idx.(ihi), whi) ])
              else begin
                (* Integer rounding is needed: apply 1 or 2 Chvatal-Gomory cuts.
                   Remember each Cut prepends at index 0, shifting prior indices +1. *)
                let g_lo = orig_idx.(ilo) and g_hi = orig_idx.(ihi) in
                match (Z.gt klo Z.one, Z.gt ahi Z.one) with
                | true, true ->
                    found :=
                      Some
                        (Cut
                           ( [ (g_lo, Z.one) ],
                             klo,
                             Cut ([ (g_hi + 1, Z.one) ], ahi, Farkas [ (0, Z.one); (1, Z.one) ]) ))
                | true, false ->
                    found := Some (Cut ([ (g_lo, Z.one) ], klo, Farkas [ (0, Z.one); (g_hi + 1, Z.one) ]))
                | false, true ->
                    found := Some (Cut ([ (g_hi, Z.one) ], ahi, Farkas [ (0, Z.one); (g_lo + 1, Z.one) ]))
                | false, false ->
                    found := Some (Farkas [ (g_lo, Z.one); (g_hi, Z.one) ])
              end
          | _ -> ())
     | _ -> ());
    incr i
  done;
  !found

(* Variable ids in Simplex:
   0 .. m-1      : Slack i (constrained >= 0)
   m             : Auxiliary x_aux (constrained >= 0)
   m+1 .. m+n    : Free variable Var j (unconstrained) *)
type lp_result =
  | LpInfeasible of (int * Z.t) list
  | LpFeasible of {
      x_vals : Qz.t array;
      (* For any fractional basic Var j, if all its nonzero non-basic terms are
         Slacks, we record (j, v0, (slack_idx, coeff) list) for a Gomory cut. *)
      frac_rows : (int * Qz.t * (int * Qz.t) list option) list;
    }
  | LpAbort

let run_simplex (n : int) (cs : poly array) (pivot_budget : int ref) : lp_result =
  let m = Array.length cs in
  let is_slack id = id < m in
  let is_free id = id > m in
  let free_of j = m + 1 + j in
  let aux_id = m in

  (* Dictionary: m basic rows, n non-basic columns initially (Var 0 .. Var n-1).
     basic.(r) = const.(r) + sum_{c=0}^{ncols-1} a.(r).(c) * nonbasic.(c). *)
  let basic = Array.init m (fun i -> i) in
  let nonbasic = Array.init n (fun j -> free_of j) in
  let const = Array.init m (fun i -> Qz.of_z (snd cs.(i))) in
  let a = Array.init m (fun _ -> Array.make n Qz.zero) in
  for i = 0 to m - 1 do
    List.iter (fun (v, k) -> a.(i).(v) <- Qz.add a.(i).(v) (Qz.of_z k)) (fst cs.(i))
  done;

  let pivot_raw (ncols : int) (a : Qz.t array array) (const : Qz.t array)
      (basic : int array) (nonbasic : int array) (obj_c : Qz.t ref option) (obj_a : Qz.t array option)
      (pr : int) (pc : int) =
    decr pivot_budget;
    let piv = a.(pr).(pc) in
    let inv_piv = Qz.div Qz.one piv in
    let neg_inv = Qz.neg inv_piv in
    (* Row pr: entering_var = -const/piv + (1/piv)*leaving_var + sum_{c!=pc} (-a[pr][c]/piv)*nb[c] *)
    const.(pr) <- Qz.mul const.(pr) neg_inv;
    for c = 0 to ncols - 1 do
      if c = pc then a.(pr).(c) <- inv_piv
      else if not (Qz.is_zero a.(pr).(c)) then a.(pr).(c) <- Qz.mul a.(pr).(c) neg_inv
    done;
    (* Substitute into all other rows *)
    let nrows = Array.length a in
    for r = 0 to nrows - 1 do
      if r <> pr then begin
        let f = a.(r).(pc) in
        if not (Qz.is_zero f) then begin
          const.(r) <- Qz.add const.(r) (Qz.mul f const.(pr));
          a.(r).(pc) <- Qz.zero;
          for c = 0 to ncols - 1 do
            let v = a.(pr).(c) in
            if not (Qz.is_zero v) then a.(r).(c) <- Qz.add a.(r).(c) (Qz.mul f v)
          done
        end
      end
    done;
    (* Substitute into objective row if present *)
    (match (obj_c, obj_a) with
     | Some oc, Some oa ->
         let f = oa.(pc) in
         if not (Qz.is_zero f) then begin
           oc := Qz.add !oc (Qz.mul f const.(pr));
           oa.(pc) <- Qz.zero;
           for c = 0 to ncols - 1 do
             let v = a.(pr).(c) in
             if not (Qz.is_zero v) then oa.(c) <- Qz.add oa.(c) (Qz.mul f v)
           done
         end
     | _ -> ());
    let old_b = basic.(pr) in
    basic.(pr) <- nonbasic.(pc);
    nonbasic.(pc) <- old_b
  in

  (* Phase 0: pivot every free variable into the basis wherever it appears in a Slack row. *)
  let aborted = ref false in
  for c = 0 to n - 1 do
    if (not !aborted) && is_free nonbasic.(c) then begin
      let r_found = ref (-1) in
      let r = ref 0 in
      while !r < m && !r_found < 0 do
        if is_slack basic.(!r) && not (Qz.is_zero a.(!r).(c)) then r_found := !r;
        incr r
      done;
      if !r_found >= 0 then begin
        if !pivot_budget <= 0 then aborted := true
        else pivot_raw n a const basic nonbasic None None !r_found c
      end
    end
  done;
  if !aborted then LpAbort
  else begin
    (* Check if already feasible (all basic Slacks have const >= 0). *)
    let min_r = ref (-1) in
    for r = 0 to m - 1 do
      if is_slack basic.(r) && Qz.is_neg const.(r) then
        if !min_r < 0 || Qz.cmp const.(r) const.(!min_r) < 0 then min_r := r
    done;

    let extract_feasible ncols a const basic nonbasic =
      let x_vals = Array.make n Qz.zero in
      let frac_rows = ref [] in
      for r = 0 to m - 1 do
        if is_free basic.(r) then begin
          let j = basic.(r) - (m + 1) in
          x_vals.(j) <- const.(r);
          if not (Qz.is_int const.(r)) then begin
            let all_slacks = ref true in
            let terms = ref [] in
            for c = 0 to ncols - 1 do
              if not (Qz.is_zero a.(r).(c)) then begin
                if is_slack nonbasic.(c) then terms := (nonbasic.(c), a.(r).(c)) :: !terms
                else all_slacks := false
              end
            done;
            let row_info = if !all_slacks then Some !terms else None in
            frac_rows := (j, const.(r), row_info) :: !frac_rows
          end
        end
      done;
      LpFeasible { x_vals; frac_rows = !frac_rows }
    in

    if !min_r < 0 then extract_feasible n a const basic nonbasic
    else begin
      (* Phase I: take the post-Phase-0 Slack rows B_s and non-basic Slack cols N_s.
         For every r in B_s: s_{b_r} = c_r + sum_{j in N_s} a_{r,j} s_j.
         Perturb with one auxiliary variable x_aux >= 0: t_r = s_{b_r} + x_aux >= 0.
         Maximizing -x_aux with Bland's rule either reaches x_aux = 0 (LP feasible)
         or terminates with obj_c < 0 and all obj_a <= 0, where x_aux cancels
         identically to yield exact nonnegative Farkas weights directly! *)
      let bs_rows = ref [] in
        for r = 0 to m - 1 do
          if is_slack basic.(r) then bs_rows := r :: !bs_rows
        done;
        let bs_rows = Array.of_list (List.rev !bs_rows) in
        let ns_cols = ref [] in
        for c = 0 to n - 1 do
          if is_slack nonbasic.(c) then ns_cols := c :: !ns_cols
        done;
        let ns_cols = Array.of_list (List.rev !ns_cols) in
        let mb = Array.length bs_rows in
        let nn = Array.length ns_cols in
        let p_ncols = nn + 1 in
        let p_basic = Array.init mb (fun i -> basic.(bs_rows.(i))) in
        let p_nonbasic = Array.init p_ncols (fun j -> if j < nn then nonbasic.(ns_cols.(j)) else aux_id) in
        let p_const = Array.init mb (fun i -> const.(bs_rows.(i))) in
        let p_a = Array.init mb (fun _ -> Array.make p_ncols Qz.zero) in
        for i = 0 to mb - 1 do
          let r = bs_rows.(i) in
          for j = 0 to nn - 1 do
            p_a.(i).(j) <- a.(r).(ns_cols.(j))
          done;
          p_a.(i).(nn) <- Qz.one (* +1 * x_aux *)
        done;
        let p_objc = ref Qz.zero in
        let p_obja = Array.make p_ncols Qz.zero in
        p_obja.(nn) <- Qz.neg_one;

        (* Pivot x_aux into the most negative row *)
        let worst_i = ref 0 in
        for i = 1 to mb - 1 do
          if Qz.cmp p_const.(i) p_const.(!worst_i) < 0 then worst_i := i
        done;
        pivot_raw p_ncols p_a p_const p_basic p_nonbasic (Some p_objc) (Some p_obja) !worst_i nn;

        (* Bland's rule Primal Simplex loop *)
        let done_loop = ref false in
        let hit_budget = ref false in
        while not !done_loop do
          if !pivot_budget <= 0 then (hit_budget := true; done_loop := true)
          else begin
            (* Entering column: smallest var-id with p_obja.(c) > 0 *)
            let enter_c = ref (-1) in
            for c = 0 to p_ncols - 1 do
              if Qz.is_pos p_obja.(c) then
                if !enter_c < 0 || p_nonbasic.(c) < p_nonbasic.(!enter_c) then enter_c := c
            done;
            if !enter_c < 0 then done_loop := true
            else begin
              let ec = !enter_c in
              (* Leaving row: minimize -p_const.(r) / p_a.(r).(ec) among p_a.(r).(ec) < 0,
                 breaking ties by smallest p_basic.(r) *)
              let leave_r = ref (-1) in
              let best_ratio = ref Qz.zero in
              for r = 0 to mb - 1 do
                let coeff = p_a.(r).(ec) in
                if Qz.is_neg coeff then begin
                  let ratio = Qz.div (Qz.neg p_const.(r)) coeff in
                  let better =
                    if !leave_r < 0 then true
                    else
                      let cmp = Qz.cmp ratio !best_ratio in
                      cmp < 0 || (cmp = 0 && p_basic.(r) < p_basic.(!leave_r))
                  in
                  if better then (leave_r := r; best_ratio := ratio)
                end
              done;
              if !leave_r < 0 then (hit_budget := true; done_loop := true)
              else pivot_raw p_ncols p_a p_const p_basic p_nonbasic (Some p_objc) (Some p_obja) !leave_r ec
            end
          end
        done;

        if !hit_budget then LpAbort
        else if Qz.is_neg !p_objc then begin
          (* LP infeasible! Exact Farkas weights are -p_obja.(c) for each non-basic Slack *)
          let q_weights = ref [] in
          let lcm_d = ref Z.one in
          for c = 0 to p_ncols - 1 do
            if is_slack p_nonbasic.(c) && Qz.is_neg p_obja.(c) then begin
              let w = Qz.neg p_obja.(c) in
              lcm_d := z_lcm !lcm_d w.d;
              q_weights := (p_nonbasic.(c), w) :: !q_weights
            end
          done;
          let ws =
            List.filter_map
              (fun (idx, (w : Qz.t)) ->
                let iw = Z.mul w.n (Z.div !lcm_d w.d) in
                if Z.gt iw Z.zero then Some (idx, iw) else None)
              !q_weights
          in
          if ws = [] then LpAbort else LpInfeasible ws
        end
        else begin
          (* LP feasible (x_aux = 0)! Pivot x_aux out of basis if still basic *)
          let aux_row = ref (-1) in
          for r = 0 to mb - 1 do
            if p_basic.(r) = aux_id then aux_row := r
          done;
          if !aux_row >= 0 then begin
            let r = !aux_row in
            let pc = ref (-1) in
            for c = 0 to p_ncols - 1 do
              if is_slack p_nonbasic.(c) && not (Qz.is_zero p_a.(r).(c)) && !pc < 0 then pc := c
            done;
            if !pc >= 0 then
              pivot_raw p_ncols p_a p_const p_basic p_nonbasic (Some p_objc) (Some p_obja) r !pc
          end;
          (* Reconstruct slack values at optimum (all non-basic slacks = 0, basic slacks = p_const) *)
          let slack_val = Array.make m Qz.zero in
          for r = 0 to mb - 1 do
            if is_slack p_basic.(r) then slack_val.(p_basic.(r)) <- p_const.(r)
          done;
          (* Reconstruct each slack's expression in terms of the final Phase-I non-basic slacks *)
          let nb_slacks = ref [] in
          for c = 0 to p_ncols - 1 do
            if is_slack p_nonbasic.(c) then nb_slacks := (c, p_nonbasic.(c)) :: !nb_slacks
          done;
          let nb_slacks = Array.of_list (List.rev !nb_slacks) in
          let slack_row = Array.make m (-1) in
          for r = 0 to mb - 1 do
            if is_slack p_basic.(r) then slack_row.(p_basic.(r)) <- r
          done;
          let nb_pos = Array.make m (-1) in
          Array.iteri (fun k (_, sid) -> nb_pos.(sid) <- k) nb_slacks;

          (* Compute x_vals and exact non-basic-slack representation for each free Var j *)
          let x_vals = Array.make n Qz.zero in
          let frac_rows = ref [] in
          for r = 0 to m - 1 do
            if is_free basic.(r) then begin
              let j = basic.(r) - (m + 1) in
              let v = ref const.(r) in
              let all_slacks = ref true in
              let acc = Array.make (Array.length nb_slacks) Qz.zero in
              for c = 0 to n - 1 do
                let coef = a.(r).(c) in
                if not (Qz.is_zero coef) then begin
                  if is_slack nonbasic.(c) then begin
                    let sid = nonbasic.(c) in
                    v := Qz.add !v (Qz.mul coef slack_val.(sid));
                    if nb_pos.(sid) >= 0 then
                      acc.(nb_pos.(sid)) <- Qz.add acc.(nb_pos.(sid)) coef
                    else if slack_row.(sid) >= 0 then begin
                      let sr = slack_row.(sid) in
                      Array.iteri
                        (fun k (pcol, _) ->
                          if not (Qz.is_zero p_a.(sr).(pcol)) then
                            acc.(k) <- Qz.add acc.(k) (Qz.mul coef p_a.(sr).(pcol)))
                        nb_slacks
                    end
                    else all_slacks := false
                  end
                  else all_slacks := false
                end
              done;
              x_vals.(j) <- !v;
              if not (Qz.is_int !v) then begin
                let info =
                  if !all_slacks then
                    let terms = ref [] in
                    Array.iteri
                      (fun k (_, sid) ->
                        if not (Qz.is_zero acc.(k)) then terms := (sid, acc.(k)) :: !terms)
                      nb_slacks;
                    Some !terms
                  else None
                in
                frac_rows := (j, !v, info) :: !frac_rows
              end
            end
          done;
          LpFeasible { x_vals; frac_rows = !frac_rows }
        end
    end
  end

(* Solve a connected component with exact Simplex + Chvatal-Gomory cuts + B&B.
   Every constraint i in [cs] maps to global index [orig_idx.(i)];
   every local variable j maps to global variable index [orig_var.(j)]. *)
let rec solve_comp ~(pivot_budget : int ref) ~(node_budget : int ref) ~(cut_depth : int)
    (n : int) (cs : poly array) (orig_idx : int array) (orig_var : int array) : result =
  if !node_budget <= 0 || !pivot_budget <= 0 then Unknown
  else begin
    decr node_budget;
    match fast_check n cs orig_idx with
    | Some cert -> Unsat cert
    | None -> (
        match run_simplex n cs pivot_budget with
        | LpAbort -> Unknown
        | LpInfeasible ws ->
            let gws = List.map (fun (i, w) -> (orig_idx.(i), w)) ws in
            let combined = combine_polys ws cs in
            if fst combined = [] && Z.lt (snd combined) Z.zero then Unsat (Farkas gws)
            else Unknown
        | LpFeasible { x_vals; frac_rows } -> (
            if frac_rows = [] then begin
              let xs = Array.map Qz.floor_z x_vals in
              let all_ok =
                let ok = ref true in
                for i = 0 to Array.length cs - 1 do
                  if Z.lt (eval_poly xs cs.(i)) Z.zero then ok := false
                done;
                !ok
              in
              if all_ok then Sat else Unknown
            end
            else begin
              (* 1. Try a Chvatal-Gomory integer rounding cut first (up to cut_depth) *)
              let try_cut () =
                if cut_depth <= 0 then None
                else
                  let rec pick = function
                    | [] -> None
                    | (_, _, None) :: rest -> pick rest
                    | (_, _, Some terms) :: rest ->
                        (* w_i = frac(-a_i) in [0, 1); clear denominators with D *)
                        let fracs =
                          List.filter_map
                            (fun (sid, a_i) ->
                              let r = Qz.frac (Qz.neg a_i) in
                              if Qz.is_zero r then None else Some (sid, r))
                            terms
                        in
                        if fracs = [] then pick rest
                        else begin
                          let d = List.fold_left (fun acc (_, (r : Qz.t)) -> z_lcm acc r.d) Z.one fracs in
                          if Z.leq d Z.one || Z.gt (Z.abs d) (Z.of_int 1_000_000) then pick rest
                          else
                            let ws =
                              List.filter_map
                                (fun (sid, (r : Qz.t)) ->
                                  let w = Z.mul r.n (Z.div d r.d) in
                                  if Z.gt w Z.zero then Some (sid, w) else None)
                                fracs
                            in
                            let comb = combine_polys ws cs in
                            if Z.equal (z_erem (snd comb) d) Z.zero then pick rest
                            else
                              match div_cut_poly d comb with
                              | None -> pick rest
                              | Some cut_p -> Some (ws, d, cut_p)
                        end
                  in
                  pick frac_rows
              in
              match try_cut () with
              | Some (ws, d, cut_p) -> (
                  let gws = List.map (fun (i, w) -> (orig_idx.(i), w)) ws in
                  (* Prepending cut_p shifts all prior global indices by +1! *)
                  let cs' = Array.append [| cut_p |] cs in
                  let orig_idx' = Array.append [| 0 |] (Array.map (fun k -> k + 1) orig_idx) in
                  match solve_comp ~pivot_budget ~node_budget ~cut_depth:(cut_depth - 1) n cs' orig_idx' orig_var with
                  | Unsat sub -> Unsat (Cut (gws, d, sub))
                  | Sat -> Sat
                  | Unknown -> Unknown)
              | None -> (
                  (* 2. Branch-and-bound on the most fractional variable *)
                  let best_j, best_v, _ =
                    List.fold_left
                      (fun ((_, _, bd) as best) (j, v, _) ->
                        let d = Qz.dist_half v in
                        if Qz.cmp d bd < 0 then (j, v, d) else best)
                      (let j0, v0, _ = List.hd frac_rows in
                       (j0, v0, Qz.dist_half v0))
                      (List.tl frac_rows)
                  in
                  let bound = Qz.floor_z best_v in
                  let le_p : poly = ([ (best_j, Z.minus_one) ], bound) in
                  let ge_p : poly = ([ (best_j, Z.one) ], Z.sub (Z.neg bound) Z.one) in
                  let orig_idx' = Array.append [| 0 |] (Array.map (fun k -> k + 1) orig_idx) in
                  match
                    solve_comp ~pivot_budget ~node_budget ~cut_depth n (Array.append [| le_p |] cs) orig_idx' orig_var
                  with
                  | Sat -> Sat
                  | Unknown -> Unknown
                  | Unsat cl -> (
                      match
                        solve_comp ~pivot_budget ~node_budget ~cut_depth n (Array.append [| ge_p |] cs) orig_idx' orig_var
                      with
                      | Sat -> Sat
                      | Unknown -> Unknown
                      | Unsat cr -> Unsat (Split (orig_var.(best_j), bound, cl, cr))))
            end))
  end

let solve (nvars : int) (raw_cs : poly list) : result =
  let cs_all = Array.of_list (List.map norm_poly raw_cs) in
  let m_all = Array.length cs_all in
  if m_all = 0 then Sat
  else begin
    (* Check 0-term absurd constraints immediately *)
    let absurd = ref None in
    for i = 0 to m_all - 1 do
      if !absurd = None then
        let ts, c = cs_all.(i) in
        if ts = [] && Z.lt c Z.zero then absurd := Some (Farkas [ (i, Z.one) ])
    done;
    match !absurd with
    | Some cert -> Unsat cert
    | None ->
        if nvars <= 0 then Sat
        else begin
          (* Union-Find connected components over variables *)
          let parent = Array.init nvars Fun.id in
          let rec find x =
            if parent.(x) = x then x
            else (let r = find parent.(x) in parent.(x) <- r; r)
          in
          let union a b =
            let ra = find a and rb = find b in
            if ra <> rb then parent.(ra) <- rb
          in
          for i = 0 to m_all - 1 do
            match fst cs_all.(i) with
            | [] -> ()
            | (v0, _) :: rest -> List.iter (fun (v, _) -> union v0 v) rest
          done;
          let comp_cs : (int, int list) Hashtbl.t = Hashtbl.create 8 in
          for i = 0 to m_all - 1 do
            match fst cs_all.(i) with
            | [] -> ()
            | (v0, _) :: _ ->
                let r = find v0 in
                let prev = Option.value ~default:[] (Hashtbl.find_opt comp_cs r) in
                Hashtbl.replace comp_cs r (i :: prev)
          done;
          let comps =
            Hashtbl.fold (fun _ idxs acc -> List.rev idxs :: acc) comp_cs []
            |> List.sort (fun a b -> Int.compare (List.length a) (List.length b))
          in
          let pivot_budget = ref 2000 in
          let node_budget = ref 64 in
          let rec run_comps all_sat = function
            | [] -> if all_sat then Sat else Unknown
            | idxs :: rest ->
                (* Build local variable and constraint maps *)
                let vmap = Hashtbl.create 16 in
                let rev_vars = ref [] in
                let local_v v =
                  match Hashtbl.find_opt vmap v with
                  | Some lv -> lv
                  | None ->
                      let lv = Hashtbl.length vmap in
                      Hashtbl.add vmap v lv;
                      rev_vars := v :: !rev_vars;
                      lv
                in
                let orig_idx = Array.of_list idxs in
                let lcs =
                  Array.map
                    (fun gi ->
                      let ts, c = cs_all.(gi) in
                      (List.map (fun (v, k) -> (local_v v, k)) ts, c))
                    orig_idx
                in
                let orig_var = Array.of_list (List.rev !rev_vars) in
                let n_local = Array.length orig_var in
                match solve_comp ~pivot_budget ~node_budget ~cut_depth:6 n_local lcs orig_idx orig_var with
                | Unsat cert -> Unsat cert
                | Sat -> run_comps all_sat rest
                | Unknown -> run_comps false rest
          in
          run_comps true comps
        end
  end
