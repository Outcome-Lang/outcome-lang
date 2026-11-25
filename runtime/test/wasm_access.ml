(* Exercise maintained equality and range indexes on the same mutable table. *)
module C = Oc_core

let source = {|
state job(id: int, queue: int, due: int)
input put(id: int, queue: int, due: int)
input erase(id: int)
input ask(queue: int, deadline: int)
view changed(id: int)
changed(i) :- put(i,_,_).
changed(i) :- erase(i).
next job(i,q,d) :- job(i,q,d), not changed(i).
next job(i,q,d) :- put(i,q,d).
output listed(queue: int, id: int, due: int)
listed(q,i,d) :- ask(q,_), job(i,q,d).
output ready(queue: int, deadline: int, id: int)
ready(q,t,i) :- ask(q,t), job(i,q,d), d <= t.
output early(queue: int, deadline: int, id: int)
early(q,t,i) :- ask(q,t), job(i,q,d), d < t.
|}

let fact rel xs = rel,List.map (fun i -> C.VInt (Z.of_int i)) xs
let get msg = function Some x -> x | None -> failwith msg
let ok = function Ok x -> x | Error msg -> failwith msg

let check_page () =
  let row i = C.GT1 [C.GI (Z.of_int i)] in
  let base = C.GA0 (List.init 100 row) in
  let kg = {C.kg_b=0; kg_p=1; kg_m=2; kg_in=3} in
  let window = C.kwindow_table kg [C.TInt] (C.XConst (C.GI (Z.of_int 100))) in
  let table plus minus = get "page table" (C.geval [base;C.GA0 plus;C.GA0 minus] [] window) in
  if table [] [] != base then failwith "clean page copied the sorted base";
  match table [row 101] [row 0] with
  | C.GA0 rows when List.nth rows 49 = row 50 && List.nth rows 99 = row 101 -> ()
  | _ -> failwith "middle or last page omitted a pending change"

let check_range_choice () =
  let int i = C.GI (Z.of_int i) in
  let row q due id = C.GT1 [int q; int due; int id] in
  let group q n = List.init n (fun i -> row q (i/2) i) in
  let base = group 1 32 @ group 2 64 in
  let check ~keyed q op limit rows added removed want =
    let test = Girwasm.Access_indexes.prefer_scan ~keyed [C.TInt;C.TInt;C.TInt] 0
      (C.XVar 0) op (C.XVar 1) in
    let tables = List.map (fun rs -> C.GA0 rs) [rows;added;removed] in
    if C.geval tables [int q;int limit] test <> Some (C.GB want) then
      failwith "range choice disagreed with visible match and candidate counts" in
  (* At the threshold (2/32), keep the index. A full scan would visit 96 rows. *)
  check ~keyed:true 1 C.OLe 0 base [] [] false;
  check ~keyed:true 1 C.OLe 1 base [] [] true;
  check ~keyed:true 1 C.OLt 1 base [] [] false;
  check ~keyed:false 1 C.OLe 1 base [] [] false;
  check ~keyed:true 3 C.OLe max_int base [] [] false;
  (* Moves across keys or deadlines can cross the threshold in either direction. *)
  check ~keyed:true 1 C.OLe 0 base [row 1 0 100] [row 2 0 0] true;
  check ~keyed:true 1 C.OLe 0 base [] [row 1 15 31] true;
  check ~keyed:true 1 C.OLe 1 base [row 1 9 0;row 1 9 1] [row 1 0 0;row 1 0 1] false;
  check ~keyed:true 1 C.OLe max_int [] (group 1 32) [] true;
  check ~keyed:true 1 C.OLt min_int base [] [] false

let () =
  check_page ();
  check_range_choice ();
  let fuel = 100 in
  let p = (Elab.compile source).Elab.prog in
  let public = get "public codec" (C.gendko fuel p) in
  let _,indexed,_,stores = get "index generation" (Girwasm.Access_indexes.generate ~pages:true fuel p public) in
  let orders = List.sort_uniq compare (List.map (fun s -> s.C.access_order) stores) in
  if orders <> [[1;0;2];[1;2;0]] then failwith "expected equality and deadline indexes";
  let seed = C.norm (fact "job" [min_int;0;min_int] :: fact "job" [max_int;0;max_int] ::
    List.init 96 (fun i -> fact "job" [i; i mod 3; (96-i) mod 7 - 3])) in
  let before = get "index load" (C.genc_load indexed seed) in
  let (((after,_),_),_) = get "move across keys" (C.genc_tick indexed before [fact "put" [5;0;-1]]) in
  let rows tabs i = match List.nth tabs i with
    | C.GRef (_,rs) | C.GA0 rs -> rs | _ -> failwith "expected an index table" in
  let first = List.length before - 3 * List.length stores in
  List.iteri (fun i _ ->
    let base = first + 3*i in
    if rows before base != rows after base || List.length (rows after (base+1)) <> 1 ||
       List.length (rows after (base+2)) <> 1 then failwith "expected a one-row index patch") stores;
  let reads = List.concat_map (fun q -> List.map (fun t -> fact "ask" [q;t])
    [min_int;-1;0;3;max_int]) [0;1;2;4] in
  let events = List.map (fun writes -> C.norm (reads @ writes))
    [[]; [fact "job" [201;2;-1]]; []; [fact "put" [5;0;-1];fact "erase" [8]]; [];
     List.init 86 (fun i -> fact "put" [i;1;i mod 4]); [];
     List.init 96 (fun i -> fact "erase" [i]); [];
     [fact "erase" [min_int];fact "erase" [max_int]]; []; [fact "put" [5;2;0]]; []] in
  let run code initial events =
    let tabs = get "load" (C.genc_load code initial) in
    ignore (List.fold_left (fun (state,tabs) inputs ->
      let next,outs = get "reference" (C.tick fuel p state inputs) in
      let (((tabs,added),removed),out) = get "compiled tick" (C.genc_tick code tabs inputs) in
      if out <> outs || added <> C.fresh next state || removed <> C.fresh state next ||
         C.genc_dump code tabs <> Some next then failwith "indexed query, delta or dump differed";
      next,tabs) (initial,tabs) events) in
  run indexed seed events;
  if Wasmrt.available then begin
    let prepared = ok (Girwasm.prepare_server p fuel) in
    let k = match prepared with
      | k,_,Some (Girwasm.Access _),_ -> k | _ -> failwith "server did not select the indexes" in
    ok (Girwasm.register_prepared prepared);
    run k seed events;
    run k [] events
  end
