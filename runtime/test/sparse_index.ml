(* Sparse index repair: membership, structural sharing and retained ticks. *)
module C = Oc_core
let v n = C.VInt (Z.of_int n)
let f r xs = r, List.map v xs
let stock k n = f "stock" [k;n]
let check label b = if not b then failwith ("sparse_index: " ^ label)
let require = function Some x -> x | None -> failwith "sparse_index: unexpected failure"
let lookup ix k = C.norm (C.kix_find (C.first_key (stock k 0)) ix)
let repair before after ix =
  C.patch_index (lazy (C.Rows after)) ix (C.fresh (C.norm after) (C.norm before)) (C.fresh (C.norm before) (C.norm after))
let verify fs ix =
  check "materialized index rows" (C.index_rows ix = C.norm fs);
  for k = -2 to 66 do
    let wanted = C.norm (List.filter (fun x -> C.first_key x = C.first_key (stock k 0)) fs) in
    check "lookup membership" (lookup ix k = wanted)
  done

let rec shared old fresh =
  match old, fresh with
  | C.IxLeaf, C.IxLeaf -> 0
  | C.IxNode (l,_,_,r), C.IxNode (l',_,_,r') ->
      (if old == fresh then 1 else 0) + shared l l' + shared r r'
  | _ -> 0

let () =
  let before = C.norm (List.init 1023 (fun k -> stock k 100)) in
  let after = C.norm (stock 1 101 :: List.filter ((<>) (stock 1 100)) before) in
  let ix = C.build_kindex C.first_key before in
  let ix' = repair before after ix in
  let kept = match ix,ix' with C.IxTree (a,[]),C.IxTree (b,[]) -> shared a b | _ -> 0 in
  check "unaffected subtrees physically shared" (kept >= 1013);
  check "old snapshot remains unchanged" (lookup ix 1 = [stock 1 100]);
  check "updated key" (lookup ix' 1 = [stock 1 101]);
  let bulk = C.norm (List.init 1023 (fun k -> stock k 101)) in
  let bulk_ix = repair before bulk ix in
  (match ix,bulk_ix with
   | C.IxTree (a,[]),C.IxTree (b,[]) -> check "bulk replacement rebuilds" (shared a b = 0)
   | _ -> failwith "unexpected bulk index");
  check "bounded delta accepts 64 edits" (C.small_delta 64 (List.init 32 (fun k -> stock k 1)) (List.init 32 (fun k -> stock k 0)));
  check "bounded delta rejects 65 edits" (not (C.small_delta 64 (List.init 33 (fun k -> stock k 1)) (List.init 32 (fun k -> stock k 0))));
  let rng = Random.State.make [|431;17|] in
  let fs = ref (C.norm (List.init 64 (fun k -> stock k 100))) in
  let index = ref (C.build_kindex C.first_key !fs) in
  for step = 0 to 299 do
    let k = Random.State.int rng 67 in
    let next =
      match step mod 7 with
      | 0 -> List.filter (fun x -> C.first_key x <> C.first_key (stock k 0)) !fs
      | 1 -> stock k step :: !fs
      | 2 -> stock k step :: stock k (step+1) :: !fs
      | 3 -> []
      | 4 -> List.init 64 (fun j -> stock j step)
      | _ -> stock k step :: List.filter (fun x -> C.first_key x <> C.first_key (stock k 0)) !fs
    in
    let next = C.norm next in
    let repaired = repair !fs next !index in
    verify next repaired;
    verify !fs !index;
    fs := next; index := repaired
  done;
  List.iter (fun rows ->
    let before = [stock 1 0; stock 2 0] in
    let ix = C.build_kindex C.first_key before in
    verify rows (repair before rows ix))
    [[stock 2 3;stock 1 4];[stock 1 4;stock 1 4];[]];
  (* Non-tree and column-index representations must remain sound. *)
  let rows = [stock 1 3;stock 2 4] in
  List.iter (fun ix -> verify rows (repair [stock 1 0;stock 2 0] rows ix))
    [C.build_kindex C.first_key [stock 2 0;stock 1 0];
     C.IxCols (C.build_kindex C.first_key [stock 1 0;stock 2 0], [])];
  (* kix_ok specifies reachable buckets. A malformed search tree may contain
     unreachable nodes; snapshot materialization must not expose them. *)
  let hidden = C.IxTree (C.IxNode (C.IxNode (C.IxLeaf, C.first_key (stock 9 0), [stock 9 0], C.IxLeaf),
    C.first_key (stock 4 0), [stock 4 0], C.IxLeaf), []) in
  check "unreachable bucket stays hidden" (C.index_rows hidden = [stock 4 0]);
  let source = {|
input put(k: int, v: int)
input drop(k: int)
input ask(k: int)
state stock(k: int, v: int)
output found(k: int, v: int)
found(k, v) :- ask(k), stock(k, v).
next stock(k, v) :- stock(k, v), not put(k, _), not drop(k).
next stock(k, v) :- put(k, v).
|} in
  let p = (Elab.compile source).Elab.prog in
  let seed = C.norm (List.init 32 (fun k -> stock k 100)) in
  let s = ref seed and carried = ref (C.ist_new 100 p seed) in
  let step ins =
    let ins = C.norm ins in
    let next,out = require (C.tick 100 p !s ins) in
    let (((i,a),d),o) = require (C.ist_tick !carried ins) in
    check "full tick state/output/deltas"
      (next=(C.ist_db i) && out=o && a=C.fresh next !s && d=C.fresh !s next);
    s := next; carried := i
  in
  step [f "ask" [1]]; step [f "ask" [2]];
  let state_index i = match i.C.ist_c with
    | C.CId (t,m,_,_,_) -> (match C.ifind t m "stock" with Some (_,Some ix) -> ix | _ -> failwith "missing retained index")
    | _ -> failwith "missing id carry"
  in
  let previous = state_index !carried in
  step [f "put" [1;777];f "ask" [1]];
  check "production retained index updated" (lookup (state_index !carried) 1 = [stock 1 777]);
  check "production snapshot isolation" (lookup previous 1 = [stock 1 100]);
  (match (!carried).C.ist_c with
   | C.CId (t,m,_,_,_) -> check "no-op repair preserves map identity"
       (C.repair_maps (fun _ -> false) ["stock"] t m [] [] t m == m)
   | _ -> failwith "missing id carry");
  for j = 0 to 199 do
    if j mod 31 = 0 then (s := seed; carried := C.ist_with !carried seed);
    let k = Random.State.int rng 35 in
    step (f "ask" [k] :: if j mod 4 = 0 then [f "drop" [k]] else [f "put" [k;j]])
  done;
  step (List.init 35 (fun k -> f "drop" [k]));
  check "empty table" (!s=[]);
  (match (!carried).C.ist_c with
   | C.CId (t,m,_,_,_) -> check "empty table has no visible rows" (C.ientry_facts (C.ifind t m "stock") = [])
   | _ -> failwith "missing id carry");
  step [f "put" [8;99]];
  Printf.printf "sparse_index: 300 index cases, 205 differential ticks, restores, snapshots, empty tables; %d/1023 tree nodes shared\n" kept
