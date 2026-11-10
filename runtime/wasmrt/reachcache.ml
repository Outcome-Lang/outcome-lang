(* Experimental memoization of PClosure, used only by OL_WASM_FUSE=rc.
   A private, host-reserved region below ctop survives arena resets. Its
   first page owns an exact copy of E; eight pages hold bounded FIFO entries.
   An entry contains the ordered second columns of tab, del and the result.
   All tab/del keys must be the same; the current key is restored on a hit.
   Exact comparisons, rather than hashes or table addresses, guard reuse.
   This code is differential-tested, not part of the proved primitive lib. *)
module C = Oc_core
open C

let page = 65536
let slots = 8
let bytes = (slots + 1) * page
let enabled () = Sys.getenv_opt "OL_WASM_REACH_CACHE" = Some "1"
let z = Big_int_Z.big_int_of_int
let c n = IConst (I32, z n)
let c64 n = IConst (I64, z n)
let get n = ILocalGet n
let set n = ILocalSet n
let add = IBin (I32, BAdd0)
let mul = IBin (I32, BMul0)
let load off = ILoad (I32, None, z off)
let store off = IStore (I32, None, z off)
let load64 off = ILoad (I64, None, z off)
let store64 off = IStore (I64, None, z off)
let ne = IRel (I32, RNe)
let ne64 = IRel (I64, RNe)
let incr n = [get n; c 1; add; set n]
let bump p off = [get p; get p; load off; c 1; add; store off]
let row p i = [get p; get i; c 16; mul; add]
let loop i n body =
  [c 0; set i; IBlock (None, [ILoop (None,
    [get i; get n; IRel (I32, RGeU); IBrIf 1] @ body @ incr i @ [IBr 0])])]

(* Header: hits@0, misses@4, graph changes@8, graph valid@12,
   edge count@16, next victim@20; edges@64.
   Entry: valid@0, nt@4, nd@8, no@12, fuel:i64@16; node ids@32.
   A larger input/result simply runs BFS without storing an entry. *)
let wrap eref (f : func) : func =
  let b = List.length f.fn_params + List.length f.fn_locals in
  let base = b and ep = b+1 and en = b+2 and key = b+3 in
  let j = b+4 and n = b+5 and p = b+6 and slot = b+7 in
  let si = b+8 and same = b+9 and save = b+10 and dst = b+11 in
  let rp = b+12 and rn = b+13 and total = b+14 in
  let fuel = if eref then 5 else 6 in
  let edge_init = if eref then
      [get 4; load 0; set ep; get 4; load 4; set en]
    else [get 4; set ep; get 5; set en] in
  let slot_address = [get base; c page; add; get si; c page; mul; add; set slot] in
  let one_key ptr count = loop j count
    (row ptr j @ [load64 0; get key; ne64; IBrIf 2]) in
  (* On a mismatch break out of the current candidate, not the search. *)
  let compare_nodes ptr count = loop j count
    (row ptr j @ [load64 8; get p; load64 0; ne64; IBrIf 2;
                  get p; c 8; add; set p]) in
  let copy_nodes ptr count = loop j count
    ([get dst] @ row ptr j @ [load64 8; store64 0;
                             get dst; c 8; add; set dst]) in
  let lookup =
    [c 0; set save; IGlobalGet 2; set base;
     IBlock (None,
       [get base; IEqz I32; IBrIf 0;
        get 1; IEqz I32; IBrIf 0; get 3; IEqz I32; IBrIf 0;
        get en; c ((page - 64) / 16); IRel (I32, RGtU); IBrIf 0;
        get 1; c ((page - 32) / 8); IRel (I32, RGtU); IBrIf 0;
        get 3; c ((page - 32) / 8); IRel (I32, RGtU); IBrIf 0;
        get 0; load64 0; set key] @
       one_key 0 1 @ one_key 2 3 @
       [get base; load 12; get base; load 16; get en; IRel (I32, REq);
        IBin (I32, BAnd); set same;
        get same; IIf0 (None,
          [get base; c 64; add; set p;
           IBlock (None, loop j en
             (row ep j @ [load64 0; get p; load64 0; ne64;
                          get p; load64 8] @ row ep j @ [load64 8; ne64;
                          IBin (I32, BOr); IIf0 (None, [c 0; set same; IBr 3], []);
                          get p; c 16; add; set p]))], []);
        get same; IEqz I32; IIf0 (None,
          [get base; load 12; IIf0 (None, bump base 8, []);
           get base; c 0; store 12; c slots; set n] @
          loop si n (slot_address @ [get slot; c 0; store 0]) @
          [get base; c 64; add; get ep; get en; c 16; mul; IMemCopy;
           get base; get en; store 16; get base; c 0; store 20;
           get base; c 1; store 12], []);
        c slots; set n] @
       loop si n (slot_address @
         [IBlock (None,
           [get slot; load 0; IEqz I32; IBrIf 0;
            get slot; load 4; get 1; ne; IBrIf 0;
            get slot; load 8; get 3; ne; IBrIf 0;
            (* A cached success may be reused with at least its fuel;
               smaller budgets run BFS and retain its failure behavior. *)
            get fuel; get slot; load64 16; IRel (I64, RLtS); IBrIf 0;
            get slot; c 32; add; set p] @
           compare_nodes 0 1 @ compare_nodes 2 3 @
           [get slot; load 12; set rn;
            get rn; c 16; mul; ICall 0; set rp; get rp; set dst] @
           loop j rn [get dst; get key; store64 0;
                      get dst; get p; load64 0; store64 8;
                      get dst; c 16; add; set dst; get p; c 8; add; set p] @
           bump base 0 @ [get rp; get rn; IReturn])]) @
       bump base 4 @
       [get base; load 20; set si] @ slot_address @ [get slot; set save])]
  in
  let publish =
    [set rn; set rp;
     IBlock (None,
       [get save; IEqz I32; IBrIf 0;
        get rn; c ((page - 32) / 8); IRel (I32, RGtU); IBrIf 0;
        get 1; get 3; add; get rn; add; ILocalTee total;
        c ((page - 32) / 8); IRel (I32, RGtU); IBrIf 0;
        get save; c 0; store 0;
        get save; get 1; store 4; get save; get 3; store 8;
        get save; get rn; store 12; get save; get fuel; store64 16;
        get save; c 32; add; set dst] @
       copy_nodes 0 1 @ copy_nodes 2 3 @ copy_nodes rp rn @
       [get save; c 1; store 0;
        get base; get base; load 20; c 1; add; c slots; IBin (I32, BRemU); store 20]);
     get rp; get rn]
  in
  { f with fn_locals = f.fn_locals @
      [I32; I32; I32; I64; I32; I32; I32; I32; I32; I32; I32; I32; I32; I32; I32];
    fn_body = edge_init @ lookup @ f.fn_body @ publish }
