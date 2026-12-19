(* Generate the mixed backend's compiler from the checked-in extraction.
   Locals, new function instances and data use reverse accumulation and cached
   lengths instead of repeatedly copying the growing compiler-state lists.
   Refuse to build if the extracted implementation no longer matches. *)
let find text pattern start =
  let rec go n =
    if n + String.length pattern > String.length text then
      failwith ("compiler extraction changed: missing " ^ pattern)
    else if String.sub text n (String.length pattern) = pattern then n else go (n+1) in
  go start
let between text first last =
  let a = find text first 0 in
  let b = find text last a in
  String.sub text a (b-a)
let replace text first last replacement =
  let a = find text first 0 in
  let b = find text last a in
  String.sub text 0 a ^ replacement ^ String.sub text b (String.length text-b)
let () =
  let text = In_channel.with_open_bin Sys.argv.(1) In_channel.input_all in
  let text = String.concat "" (String.split_on_char '\r' text) in
  let expect first last expected =
    if String.trim (between text first last) <> String.trim expected then
      failwith ("compiler extraction changed: review representation rewrite for " ^ first) in
  expect "let fresh0 t0 c =" "(** val fresh_vt" {|
let fresh0 t0 c =
  ((length c.c_locals), { c_locals = (List.append c.c_locals (flat0 t0));
    c_data = c.c_data; c_insts = c.c_insts })
|};
  expect "let fresh_vt t0 c =" "(** val fresh_many" {|
let fresh_vt t0 c =
  ((length c.c_locals), { c_locals = (List.append c.c_locals (t0 :: []));
    c_data = c.c_data; c_insts = c.c_insts })
|};
  expect "let add_data bs c =" "(** val elem" {|
let add_data bs c =
  { c_locals = c.c_locals; c_data = (List.append c.c_data bs); c_insts =
    c.c_insts }
|};
  expect "let add_inst f c =" "(** val int_op" {|
let add_inst f c =
  { c_locals = c.c_locals; c_data = c.c_data; c_insts =
    (List.append c.c_insts (f :: [])) }
|};
  expect "let data_at db0 c =" "(** val cconst" {|
let data_at db0 c =
  N.add db0 (N.of_nat (length c.c_data))
|};
  expect "let lib_call l0 p ats c =" "(** val cprim0" {|
let lib_call l0 p ats c =
  match l0.pl_inst p ats with
  | Some p0 ->
    let (rt, f) = p0 in
    Some ((rt, ((ICall (add (inst_base l0) (length c.c_insts))) :: [])),
    (add_inst f c))
  | None -> None
|};
  let body = between text "let fresh0 t0 c =" "(** val flat_col : ty -> bool **)" in
  let body = replace body "let fresh0 t0 c =" "(** val fresh_many" {|
let fresh0 t c =
  let fields = flat0 t in
  c.c_local_count, {c with c_locals=List.rev_append fields c.c_locals;
    c_local_count=c.c_local_count + List.length fields}
let fresh_vt t c =
  c.c_local_count, {c with c_locals=t::c.c_locals; c_local_count=c.c_local_count+1}

|} in
  let body = replace body "let add_data bs c =" "(** val elem" {|
let add_data bs c = {c with pending_data=bs::c.pending_data; data_count=c.data_count+List.length bs}

|} in
  let body = replace body "let data_at db0 c =" "(** val cconst" {|
let data_at db c = N.add db (N.of_nat (c.data_base+c.data_count))

|} in
  let body = replace body "let add_inst f c =" "(** val int_op" {|
let add_inst f c = {c with pending_insts=f::c.pending_insts; inst_count=c.inst_count+1}

|} in
  let body = replace body "let lib_call l0 p ats c =" "(** val cprim0" {|
let lib_call lib p args c = match lib.pl_inst p args with
  | None -> None
  | Some (rt,f) -> Some ((rt,[ICall (inst_base lib+c.inst_base+c.inst_count)]),add_inst f c)

|} in
  print_string {|
(* Generated from core/oc_core.ml by config/compiler_rewrite.ml. *)
open Oc_core
type cst0 = {c_locals:vt list; c_local_count:int; c_data:char list; c_insts:func list;
  pending_data:char list list; data_base:int; data_count:int;
  pending_insts:func list; inst_base:int; inst_count:int}
let of_core (c:Oc_core.cst0) = {c_locals=List.rev c.c_locals;
  c_local_count=List.length c.c_locals; c_data=c.c_data; c_insts=c.c_insts;
  pending_data=[];data_base=0;data_count=0;pending_insts=[];inst_base=0;inst_count=0}
let to_core c : Oc_core.cst0 = {c_locals=List.rev c.c_locals;
  c_data=c.c_data @ List.concat (List.rev c.pending_data);
  c_insts=c.c_insts @ List.rev c.pending_insts}
let with_locals c locals = {c with c_locals=List.rev locals; c_local_count=List.length locals}
let local_types c = List.rev c.c_locals
let start c = {c with data_base=List.length c.c_data;data_count=0;pending_data=[];
  inst_base=List.length c.c_insts;inst_count=0;pending_insts=[]}
let finish c = {c with c_data=c.c_data @ List.concat (List.rev c.pending_data);
  c_insts=c.c_insts @ List.rev c.pending_insts; pending_data=[];pending_insts=[];data_count=0;inst_count=0}
|};
  let body =
    (* Mixed/bench backend only (the proved and certified backends use Oc_core directly):
       a variable of the empty type YBot has no flat slots; emit unreachable for its
       dead use so the module stays valid Wasm, matching XProj/XCase/XIf0. *)
    let pat = "Some ((t0, (get_vars k0 (nflat t0))), c)" in
    let rep = "Some ((t0, (if gty_eqb t0 YBot then IUnreachable :: [] else get_vars k0 (nflat t0))), c)" in
    let parts = Str.split_delim (Str.regexp_string pat) body in
    if List.length parts <> 3 then failwith "compiler extraction changed: variable cases";
    String.concat rep parts in
  print_string body;
  print_string {|
let cexp0 lib db gs rs e c = Option.map (fun (r,c) -> r,finish c) (cexp0 lib db gs rs e (start c))
let cprim0 lib p args c = Option.map (fun (r,c) -> r,finish c) (cprim0 lib p args (start c))
let bridge f c = let result,c = f (to_core c) in result,of_core c
let bridge_opt f c = Option.map (fun (result,c) -> result,of_core c) (f (to_core c))
let in_globals i ts c = bridge (Oc_core.in_globals i ts) c
let tab_globals i ts c = bridge (Oc_core.tab_globals i ts) c
let fresh_i32s n c = bridge (Oc_core.fresh_i32s n) c
let rows_epi kr ts outs c = bridge_opt (Oc_core.rows_epi kr ts outs) c
let cload lib db p sts c = bridge_opt (Oc_core.cload lib db p sts) c
|}
