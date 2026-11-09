(* Preserve the original program, sharing equal immutable syntax nodes before
   serialization. This changes object identity only, never OL expressions. *)
module C=Oc_core
let program p =
  let nodes=Hashtbl.create 8192 and literals=Hashtbl.create 4096 in
  let intern table node=match Hashtbl.find_opt table node with
    |Some old->old|None->Hashtbl.add table node node;node in
  let rec expression e=intern nodes(match e with
    |C.EVar _|C.EConst _|C.ENil _->e
    |C.ELet(x,a,b)->C.ELet(x,expression a,expression b)
    |C.EIf(c,a,b)->C.EIf(expression c,expression a,expression b)
    |C.EUn(o,a)->C.EUn(o,expression a)
    |C.EBin(o,a,b)->C.EBin(o,expression a,expression b)
    |C.EPair(a,b)->C.EPair(expression a,expression b)
    |C.EFst a->C.EFst(expression a)|C.ESnd a->C.ESnd(expression a)
    |C.EInl(t,a)->C.EInl(t,expression a)|C.EInr(t,a)->C.EInr(t,expression a)
    |C.ECons(a,b)->C.ECons(expression a,expression b)
    |C.ECase(a,x,l,y,r)->C.ECase(expression a,x,expression l,y,expression r)
    |C.EFold(l,i,x,a,b)->C.EFold(expression l,expression i,x,a,expression b))in
  let literal l=intern literals(match l with
    |C.LBind(x,e)->C.LBind(x,expression e)|C.LGuard e->C.LGuard(expression e)
    |C.LIn(x,e)->C.LIn(x,expression e)|l->l)in
  let rule r={r with C.head_args=List.map expression r.C.head_args;
    body=List.map literal r.C.body;ragg=Option.map expression r.C.ragg}in
  let shared={p with C.strata=List.map(List.map rule)p.C.strata;next_rules=List.map rule p.C.next_rules}in
  if shared<>p then failwith"syntax sharing changed the reference program";
  shared
