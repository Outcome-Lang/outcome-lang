(* The native extraction's bounded pure table cache must agree with the
   original definitions, including context changes and retained closures. *)
open Oc_core
let require b m = if not b then failwith m
let rec reference sg = function
  | BC k -> N.of_nat k | BV i -> sg i
  | BAdd(p,q) -> N.add (reference sg p) (reference sg q)
  | BMul(p,q) -> N.mul (reference sg p) (reference sg q)
  | BMax(p,q) -> N.max (reference sg p) (reference sg q)
  | BW p -> wdsN (reference sg p)
  | BDiv16 p -> N.div (reference sg p) (N.of_nat 16)
  | BShowC p -> show_costN (reference sg p)
let source n = Printf.sprintf {|
input request(rid: int, method: str, path: str)
state item(name: str, n: int) { key name. keep. limit 4. }
view label(rid: int, value: str) { key rid. }
label(r,p ++ "%d") :- request(r,_,p).
output response(rid: int, status: int, mime: str, body: str) { key rid. }
response(r,200,"text/plain",v) :- label(r,v).
answers request(rid) by response(rid) else response(rid,204,"text/plain","").
|} n
let () =
  let unary=ref Big_int_Z.zero_big_int in
  for n=0 to 4096 do
    require (Big_int_Z.eq_big_int (N.of_nat n) !unary) "native natural conversion differs";
    unary:=Big_int_Z.succ_big_int !unary
  done;
  List.iter (fun n -> require (Big_int_Z.string_of_big_int (N.of_nat n)=string_of_int n) "large natural conversion differs") [1_000_000;32_000_000;max_int];
  Random.init 42;
  let rec tree n = if n=0 then (if Random.bool() then BC(Random.int 100) else BV(Random.int 5)) else
    let a=tree(n-1) in let b=if Random.bool() then a else tree(n-1) in
    match Random.int 4 with 0 -> BAdd(a,b) | 1 -> BMul(a,b) | 2 -> BMax(a,b) | _ -> BW a in
  for n=0 to 299 do
    let b=tree 6 in
    let sg i=N.of_nat(n+i+1) in
    require (Big_int_Z.eq_big_int (bevalN sg b) (reference sg b)) "shared bound evaluation changed";
    let other i=N.of_nat(i+1) in
    require (Big_int_Z.eq_big_int (bevalN other b) (reference other b)) "symbol environment cache leaked"
  done;
  let dag=ref(BC 1) in for _=1 to 40 do dag:=BAdd(!dag,!dag) done;
  require (Big_int_Z.eq_big_int (bevalN (fun _ -> N.of_nat 0) !dag) (Big_int_Z.power_int_positive_int 2 40)) "deep shared DAG evaluation failed";
  let previous = ref None in
  for n=0 to 11 do
    let p=Elab.compile (source n) in
    let cp=cplan_of p.prog in
    let keys=(if n mod 2=0 then ["item",[0]] else []) @ input_keys in
    let lims=[("item",0),n+8] in
    let original=tab_upto cp keys lims [] (List.map fst cp.cp_strata) in
    require (an_tab cp keys lims=original) "cached shape table differs";
    let raw=dtab_upto cp keys lims [] (List.map fst cp.cp_strata) in
    let current=an_dm cp keys lims in
    List.iter (fun r -> for k=0 to an_A cp do
      require (current r k=tdom cp raw r k) "cached domain table differs"
    done) (an_R cp);
    (* Same plan with changed limits and keys must miss the old cache. *)
    let altered=[("item",0),n+24] in
    require (an_tab cp [] altered=tab_upto cp [] altered [] (List.map fst cp.cp_strata)) "column limit/key cache collision";
    (match !previous with None -> () | Some (old,cp,raw) ->
       List.iter (fun r -> require (old r 0=tdom cp raw r 0) "retained analysis closure changed") (an_R cp));
    previous:=Some(current,cp,raw)
  done;
  print_endline "cost analysis: 300 bound DAGs/two environments, a depth-40 shared bound, and table caches across 12 programs/keys/limits agree"
