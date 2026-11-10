(* Conservative event specialization. Impossible positive joins are removed;
   no branch is accepted on the strength of a negative fact. The runner checks
   every residual tick against the original unspecialized program. *)
module C=Oc_core
type domain=C.expr option list
let str s=C.EConst(C.VStr s,C.TStr)
let unknown decl=List.map(fun _->None)decl.C.rcols
let eq a b=a=b
let constant env e=match Closed.expression env e with C.EConst _ as e->Some e|_->None
let possible domains rule =
  let env=ref []and live=ref true in
  let bind name value=match value with None->()|Some value->
    match List.assoc_opt name !env with
    |Some old when not(eq old value)->live:=false
    |Some _->()|None->env:=(name,value)::!env in
  List.iter(function
    |C.LPos(rel,patterns)->(match Hashtbl.find_opt domains rel with
      |None->live:=false
      |Some values->List.iter2(fun pat value->match pat,value with
        |C.PConst v,Some(C.EConst(w,_)) when v<>w->live:=false
        |C.PVar name,value->bind name value|_->())patterns values)
    |C.LBind(name,e)->bind name(constant !env e)
    |C.LGuard e->(match constant !env e with Some(C.EConst(C.VBool false,_))->live:=false|_->())
    |C.LIn(_,e)->(match constant !env e with Some(C.EConst(C.VNil,_))->live:=false|_->())
    |C.LNeg _->())rule.C.body;
  if not !live then None else
    Some(List.map(constant !env)rule.C.head_args@(match rule.C.ragg with None->[]|Some _->[None]))
let join a b=List.map2(fun x y->if x=y then x else None)a b
let residual p kind reply =
  let domains=Hashtbl.create 128 in
  List.iter(fun d->if d.C.rrole=C.State then Hashtbl.replace domains d.C.rname(unknown d)
    else if d.C.rrole=C.Input then(
      let row=unknown d in
      let tagged key=match row with rid::_::rest->rid::Some(str key)::rest|_->row in
      let value=match d.C.rname with
        |"tick"->Some row|"host_event"->Some(tagged kind)
        |"host_boot_raw"|"host_argument_raw" when kind="host_boot"->Some row
        |"host_result_raw"|"host_field_raw" when kind="host_result"->Some(match reply with Some id->tagged id|None->row)
        |"host_interrupt_raw" when kind="host_result"->Some row
        |name when name=kind^"_raw" && kind<>"host_result"->Some row
        |_->None in Option.iter(fun value->Hashtbl.replace domains d.C.rname value)value))p.C.decls;
  let rules=List.concat p.C.strata in
  let changed=ref true and rounds=ref 0 in
  while !changed do
    incr rounds;if !rounds>4096 then failwith"specialization did not converge";
    changed:=false;
    List.iter(fun rule->match possible domains rule with None->()|Some row->
      let row=match Hashtbl.find_opt domains rule.C.head with None->row|Some old->join old row in
      if Hashtbl.find_opt domains rule.C.head<>Some row then(changed:=true;Hashtbl.replace domains rule.C.head row))rules
  done;
  let keep rule=possible domains rule<>None in
  {p with C.strata=List.map(List.filter keep)p.C.strata;next_rules=List.filter keep p.C.next_rules}
let scenarios p =
  let kinds=ref["host_boot";"host_result"]and replies=ref[]in
  let rules=List.concat p.C.strata@p.C.next_rules in
  let positions=ref["host_request",1]and seen=Hashtbl.create 16 in
  while !positions<>[]do
    let rel,col=List.hd !positions in positions:=List.tl !positions;
    if not(Hashtbl.mem seen(rel,col))then(
      Hashtbl.add seen(rel,col)();
      List.iter(fun r->if r.C.head=rel then match List.nth_opt r.C.head_args col with
        |Some(C.EConst(C.VStr id,_))->replies:=id::!replies
        |Some(C.EVar variable)->List.iter(function C.LPos(name,pats)->
            List.iteri(fun i pat->if pat=C.PVar variable then positions:=(name,i)::!positions)pats
          |_->())r.C.body
        |_->())rules)
  done;
  List.iter(fun rule->List.iter(function
    |C.LPos("host_event",[_;C.PConst(C.VStr kind)])->kinds:=kind::!kinds
    |C.LPos(("host_result"|"host_field"),_::C.PConst(C.VStr id)::_)
    |C.LNeg(("host_result"|"host_field"),_::C.PConst(C.VStr id)::_)->replies:=id::!replies
    |_->())rule.C.body)rules;
  List.concat_map(fun kind->if kind="host_result"then
    List.map(fun id->kind,Some id)(List.sort_uniq String.compare !replies)
    else[kind,None])(List.sort_uniq String.compare !kinds)
let key kind reply=kind^(match reply with None->""|Some id->"\000"^id)

