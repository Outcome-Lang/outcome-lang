(* Differential checks for trusted extraction sharing, plus executable
   regressions for the proved shape and fold refinements. *)
open Oc_core

let require ok message = if not ok then failwith message
let nat = Big_int_Z.big_int_of_int
let eqz = Big_int_Z.eq_big_int
let rec single i q = function
  | BC k -> BC k | BV j -> if i = j then q else BV j
  | BAdd(a,b) -> BAdd(single i q a,single i q b)
  | BMul(a,b) -> BMul(single i q a,single i q b)
  | BMax(a,b) -> BMax(single i q a,single i q b)
  | BW a -> BW(single i q a)
  | BDiv16 a -> BDiv16(single i q a)
  | BShowC a -> BShowC(single i q a)
let rec multiple n f = function
  | BC k -> BC k | BV i -> if n <= i && i-n < List.length f then List.nth f (i-n) else BV i
  | BAdd(a,b) -> BAdd(multiple n f a,multiple n f b)
  | BMul(a,b) -> BMul(multiple n f a,multiple n f b)
  | BMax(a,b) -> BMax(multiple n f a,multiple n f b)
  | BW a -> BW(multiple n f a)
  | BDiv16 a -> BDiv16(multiple n f a)
  | BShowC a -> BShowC(multiple n f a)
let rec original_max_has a b = a=b || match a,b with
  | BC 0,_ -> true | BC x,BC y -> x<=y
  | _,BMax(l,r) -> original_max_has a l || original_max_has a r
  | _ -> false

let rec original_shapes cp keys lims table = function
  | [] -> table
  | sp::rest -> original_shapes cp keys lims
      (List.map (fun h -> h,List.init (an_A cp) (fun k -> hcol cp keys (tcol cp lims table) sp h k)) sp.sp_heads @ table) rest
let rec original_domains cp keys lims table = function
  | [] -> table
  | sp::rest -> original_domains cp keys lims
      (List.map (fun h -> h,List.init (an_A cp) (fun k -> hdom cp keys lims (tdom cp table) sp h k)) sp.sp_heads @ table) rest

let expression typ source =
  let p = Elab.compile ("input sample(b:str)\noutput probe(v:" ^ typ ^ ")\nprobe(" ^ source ^ ") :- sample(b).") in
  List.hd (List.find (fun r -> r.head = "probe") (List.concat p.prog.strata)).head_args

let () =
  Random.init 6102;
  let rec tree depth = if depth = 0 then if Random.bool () then BC(Random.int 50) else BV(Random.int 8)
    else let a = tree (depth-1) in let b = if Random.bool () then a else tree (depth-1) in
    match Random.int 6 with 0 -> BAdd(a,b) | 1 -> BMul(a,b) | 2 -> BMax(a,b) | 3 -> BW a | 4 -> BDiv16 a | _ -> BShowC a in
  for j = 0 to 499 do
    let p = tree 6 and q = tree 2 in
    let f = [q;BC j;BV 1] in
    require (bsubst (j mod 8) q p = single (j mod 8) q p) "single substitution differs";
    require (msubst (j mod 5) f p = multiple (j mod 5) f p) "multiple substitution differs";
    require (bsubst 99 q p == p) "unchanged bound was copied";
    require (bexp_eq_dec p q = (p=q)) "DAG equality differs";
    require (bmax_has p q = original_max_has p q) "maximum absorption differs";
    List.iter (fun seed -> let sg i = nat(seed+i) in
      require (eqz (bevalN sg p) (bevalN sg (bsimpl p))) "simplification changes a bound") [0;42]
  done;
  List.iter (fun k -> List.iter (fun j ->
    List.iter (fun p -> require (eqz (bevalN (fun _ -> nat 0) p) (bevalN (fun _ -> nat 0) (bsimpl p)))
      "constant simplification overflow") [BAdd(BC k,BC j); BMul(BC k,BC j); BMax(BC k,BC j)])
    [0;1;32767;32768;max_int-1;max_int]) [0;1;32767;32768;max_int-1;max_int];
  require (not (bfresh 0 (BV max_int))) "natural comparison overflowed at zero";
  require (not (bfresh max_int (BV max_int))) "natural comparison overflowed at equality";
  require (bfresh max_int (BV (max_int-1))) "natural comparison lost its upper boundary";
  List.iter (fun k -> require (eqz (nat(wds k)) (wdsN(nat k))) "native word bound differs")
    [0;1;2;3;255;256;32767;32768;1_000_000;max_int];
  List.iter (fun p -> List.iter (fun q -> List.iter (fun op ->
    let a=VInt(nat p) and b=VInt(nat q) in
    match eval_binop op a b with
    | Some(VInt v) -> (match bshape op (SN(BC(abs p))) (SN(BC(abs q))) with
        | SN bound -> require (Big_int_Z.le_big_int (Big_int_Z.abs_big_int v) (bevalN (fun _ -> nat 0) bound))
            "signed division or remainder exceeds its magnitude bound"
        | _ -> failwith "integer arithmetic lost its numeric shape")
    | _ -> failwith "integer arithmetic failed") [ODiv;OMod]) [-100;-7;-1;0;1;7;100]) [-101;-8;-1;0;1;8;101];
  let dag leaf = let p = ref leaf in for _ = 1 to 40 do p := BAdd(!p,!p) done; !p in
  let a = dag (BV 0) and b = dag (BV 0) in
  require (bexp_eq_dec a b) "copied shared DAGs differ";
  require (not (bexp_eq_dec a (dag (BV 1)))) "different shared DAGs compare equal";
  require (eqz (bevalN (fun _ -> nat 0) (bsubst 0 (BC 1) a)) (Big_int_Z.power_int_positive_int 2 40)) "deep substitution failed";
  let maximum = BMax(BV 0,BV 1) in
  require (bsimpl (BMax(BV 0,maximum)) = maximum) "nested maximum was not absorbed";
  require (bsimpl (BMax(maximum,BV 1)) = maximum) "replacement maximum was not absorbed";
  require (bsimpl (BMax(BC 0,BV 0)) = BV 0) "nonnegative maximum was not simplified";
  let max_dag = ref(BV 0) in for _=1 to 40 do max_dag := BMax(!max_dag,!max_dag) done;
  require (not (bmax_has (BV 1) !max_dag)) "absent bound was found in shared maxima";
  (match ebound 1 ["b",SL(BV 0)]
    (expression "int" "fold chars(b) from 0 with (c,a) => if c==\"x\" then len(b) else a") with
   | Some(SN m,_) -> require (bsimpl m = BV 0) "replacement fold accumulated a per-step maximum"
   | _ -> failwith "replacement fold lost its numeric shape");
  let calls = ref 0 in
  let eb = memo_eb (fun n g -> incr calls; Some(SL(BC(n+List.length g)),BC n)) in
  ignore(eb 2 ["b",SL(BC 3)]); ignore(eb 2 ["b",SL(BC 3)]);
  require (!calls = 1) "identical fold-body analysis was repeated";
  ignore(eb 3 ["b",SL(BC 3)]); ignore(eb 3 ["b",SL(BC 4)]);
  require (!calls = 3) "fold memo leaked between contexts";
  List.iter (fun text -> require (ebound 1 ["b",SL(BV 0)] (expression "str" text) = None)
    "exponential accumulator admitted")
    ["fold chars(b) from \"x\" with (c,a) => a++a";
     "fold chars(b) from \"x\" with (c,a) => a++a++c"];
  let cases = [
    "list<str>","chars(b)";
    "list<(int,str)>","enumerate(chars(b))";
    "int","byte(b,12)";
    "str","from_byte(byte(b,12))";
    "str","from_byte(-1)";
    "str","from_byte(256)";
    "str","slice(b,-3,8)";
    "str","slice(b,12,-1)";
    "str","slice(b,12,1)";
    "str","fold enumerate(chars(b)) from \".\" with (item,a) => if item.0==12 then item.1 else a";
    "str","join(fold enumerate(chars(b)) from nil<str> with (item,a) => (if item.0==12 then \".\" else item.1)::a)";
    "list<int>","fold [1,2,3,4] from nil<int> with (x,a) => if x%2==0 then x::a else a";
    "list<int>","fold [1,2,3] from [7] with (x,a) => fold [1,2] from a with (y,items) => if x+y<5 then x+y::items else items";
    "(int,str)","fold chars(b) from (0,\".\") with (c,a) => (if c==\"x\" then 7 else a.0,if c==\"x\" then c else a.1)"
  ] in
  List.iter (fun (typ,text) -> let e = expression typ text in
    List.iter (fun len ->
      let board = String.init len (fun _ -> if Random.bool () then 'x' else '.') in
      let env = ["b",VStr board] in
      match ebound 1 ["b",SL(BC(len+1))] e, eval env e, eval_b env e 10_000_000 with
      | Some(s,c),Some v,ROk(_,left) ->
          require (Big_int_Z.le_big_int (nat(vsize v)) (bevalN (fun _ -> nat 0) (flat s))) "result exceeds size bound";
          require (Big_int_Z.le_big_int (nat(10_000_000-left)) (bevalN (fun _ -> nat 0) c)) "execution exceeds cost bound"
      | _ -> failwith "bounded fixture failed") [0;1;8;32;64;128]) cases;
  List.iter (fun (typ,text,expected) ->
    match ebound 1 ["b",SL(BC 65)] (expression typ text) with
    | Some(s,_) -> require (eqz (bevalN (fun _ -> nat 0) (flat s)) (nat expected)) "collection precision regressed"
    | None -> failwith "collection bound missing")
    ["list<str>","chars(b)",193;
     "list<(int,str)>","enumerate(chars(b))",385;
     "str","join(fold chars(b) from nil<str> with (c,a) => c::a)",65;
     "str","join(fold enumerate(chars(b)) from nil<str> with (item,a) => (if item.0==12 then \".\" else item.1)::a)",65];
  List.iter (fun (source,expected) ->
    match ebound 1 [] (expression "list<int>" source) with
    | Some(SV(count,SN _),_) -> require (eqz (bevalN (fun _ -> nat 0) count) (nat expected)) "list cardinality regressed"
    | _ -> failwith "integer list shape was flattened")
    ["[1,2,3]",3;
     "if true then nil<int> else [1,2]",2;
     "fold [1,2,3,4] from nil<int> with (x,a) => if x%2==0 then x::a else a",4;
     "fold [1,2,3] from [7] with (x,a) => fold [1,2] from a with (y,items) => if x+y<5 then x+y::items else items",7];
  let selector = Elab.compile
    "input rows(xs:list<(int,str)>)\noutput selected(row:(int,str))\nselected(fold xs from (0,\"\") with (x,a) => x) :- rows(xs)." in
  let select_expr = List.hd (List.find (fun r -> r.head="selected") (List.concat selector.prog.strata)).head_args in
  List.iter (fun count ->
    let rows = List.init count (fun i -> VPair(VInt(nat i),VStr(String.make i 'x'))) in
    let value = List.fold_right (fun h t -> VCons(h,t)) rows VNil in
    let size = vsize value in
    match ebound 1 ["xs",SL(BC size)] select_expr, eval ["xs",value] select_expr,
      eval_b ["xs",value] select_expr 10_000_000 with
    | Some(s,c),Some v,ROk(_,left) ->
        require (Big_int_Z.le_big_int (nat(vsize v)) (bevalN (fun _ -> nat 0) (flat s))) "record selector exceeds fallback shape";
        require (Big_int_Z.le_big_int (nat(10_000_000-left)) (bevalN (fun _ -> nat 0) c)) "record selector exceeds fallback cost"
    | _ -> failwith "record selection from an unstructured list has no safe bound") [0;1;2;8;32];
  for n = 1 to 12 do
    let source = Printf.sprintf "input request(r:int,m:str,p:str)\nstate kept(k:int,s:str) { key k. keep. limit 2. }\nview a(r:int,s:str)\na(r,p++\"%d\") :- request(r,_,p).\nview b(s:str)\nb(s) :- a(_,s).\noutput rows(s:list<str>)\nrows(collect(s)) :- b(s).\n" n in
    let p = Elab.compile source in let cp = cplan_of p.prog in
    let lims = [("request",2),n+8] and sps = List.map fst cp.cp_strata in
    require (an_deptab cp input_keys = dep_keys_upto cp input_keys [] sps) "dependency table cache changed a result";
    require (an_deptab cp [] = dep_keys_upto cp [] [] sps) "dependency table cache ignored changed keys";
    require (tab_upto cp input_keys lims [] sps = original_shapes cp input_keys lims [] sps) "shape table changed";
    require (dtab_upto cp input_keys lims [] sps = original_domains cp input_keys lims [] sps) "domain table changed";
    List.iter (fun keys -> List.iter (fun limits ->
      let saved = an_rbl cp keys limits (an_lg cp) in
      List.iter (fun r -> List.iter (fun lg ->
        let raw = rbd(rbound (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys limits) (an_dm cp keys limits)
          (an_A cp) (an_L cp) (an_MC cp) (an_n cp) lg r) in
        require (an_rbl cp keys limits lg r = raw) "rule bound cache changed a result") [an_lg cp;BC n]) (List.concat_map (fun sp -> sp.sp_rules) sps);
      List.iter (fun np ->
        let raw = nbd(dbound (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys limits) (an_dm cp keys limits)
          (an_A cp) (an_L cp) (an_MC cp) (an_n cp) (an_lg cp) np) in
        require (an_nb cp keys limits np = raw) "next-state bound cache changed a result") (an_pl cp).ip_next;
      List.iter (fun r -> require (saved r = an_rb cp keys limits r) "retained rule-bound closure changed")
        (List.concat_map (fun sp -> sp.sp_rules) sps)) [lims;[("request",2),n+24]]) [input_keys;[]]
  done;
  let dependency_case source keys target expected =
    let p = Elab.compile source in let cp = cplan_of p.prog in
    require (an_ok cp keys []) "inferred key certificate failed admission";
    require (List.mem expected (dep_keys cp keys target)) ("missing inferred key for " ^ target);
    cp
  in
  ignore (dependency_case
    "input a(id:int,x:str)\ninput b(id:int,y:str)\noutput joined(id:int,row:(str,str))\njoined(id,(x,y)) :- a(id,x), b(id,y)."
    ["a",[0];"b",[0]] "joined" [0]);
  let routes = "input request(r:int,m:str,p:str)\ninput form(r:int,k:str,v:str)\nview any(r:int)\nany(r) :- request(r,_,_).\noutput route(r:int,v:str)\nroute(r,z) :- any(r),request(r,_,_),form(r,\"x\",x), z=x++\"!\"." in
  let cp = dependency_case routes input_keys "route" [] in
  let sg = sandbox_symbols cp input_keys [] [] (nat 64) (nat 16) (nat 16) (nat 100) in
  require (eqz (bevalN sg (an_ct cp "route")) (nat 1)) "singleton view was multiplied by input cardinality";
  require (key_lit ["r"] [LPos("broad",[PVar "r";PWild]);LPos("anchor",[PVar "r"])] =
    Some("anchor",[PVar "r"])) "narrow column provenance was ignored";
  let bad source keys target =
    let p = Elab.compile source in let cp = cplan_of p.prog in
    require (not (List.mem [0] (dep_keys cp keys target))) "ambiguous derived key was inferred"
  in
  bad "input a(id:int,x:str)\ninput b(id:int,y:str)\noutput joined(id:int,row:(str,str))\njoined(id,(x,y)) :- a(id,x),b(id,y)."
    ["a",[0]] "joined";
  bad "input a(id:int,x:str)\noutput mixed(id:int,x:str)\nmixed(id,x) :- a(id,x).\nmixed(id,\"other\") :- a(id,_)."
    ["a",[0]] "mixed";
  bad "input a(id:int,x:str)\noutput many(id:int,x:int)\nmany(id,x) :- a(id,_),x in [1,2]."
    ["a",[0]] "many";
  (* Final-environment dependency certificates must reject shadowing. *)
  let r = { head="shadow"; head_args=[EVar "k";EVar "v"]; rwhen=Now; ragg=None;
    body=[LPos("a",[PVar "k";PVar "v"]);LBind("k",EConst(VInt(nat 0),TInt))] } in
  require (not (dep_rule (fun r -> if r="a" then [[0]] else []) r [0])) "shadowed source key was trusted";
  print_endline "cost refinements: substitutions, simplification overflow, shared DAGs, memo contexts, fold bounds and original analysis tables agree"
