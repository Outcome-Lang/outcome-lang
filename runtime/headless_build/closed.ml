(* Build-time specialization of closed expressions using the extracted,
   fuel-bounded evaluator. The bundle retains the ORIGINAL program: the
   runner compares every generated state and output against that program
   before releasing effects. This optimizer is not a new proof assumption. *)
module C=Oc_core
let constant e =
  if Elab.fv e<>[] then e else
  match C.typeof [] e with
  | None->e
  | Some ty->match C.eval_b [] e 1000000 with C.ROk(value,_)->C.EConst(value,ty)|_->e
let rec expression env e =
  let f=expression env in
  let drop x=List.remove_assoc x env in
  match e with
  | C.EVar x->Option.value(List.assoc_opt x env)~default:e
  | C.EConst _|C.ENil _->e
  | C.ELet(x,a,b)->
      let a=f a in
      (match a with C.EConst _->expression((x,a)::drop x)b
       | _->constant(C.ELet(x,a,expression(drop x)b)))
  | C.EIf(c,a,b)->
      (match f c with C.EConst(C.VBool true,_)->f a|C.EConst(C.VBool false,_)->f b
       | c->constant(C.EIf(c,f a,f b)))
  | C.EUn(o,a)->constant(C.EUn(o,f a))
  | C.EBin(o,a,b)->constant(C.EBin(o,f a,f b))
  | C.EPair(a,b)->constant(C.EPair(f a,f b))
  | C.EFst a->constant(C.EFst(f a))
  | C.ESnd a->constant(C.ESnd(f a))
  | C.EInl(t,a)->constant(C.EInl(t,f a))
  | C.EInr(t,a)->constant(C.EInr(t,f a))
  | C.ECons(a,b)->constant(C.ECons(f a,f b))
  | C.ECase(a,x,l,y,r)->constant(C.ECase(f a,x,expression(drop x)l,y,expression(drop y)r))
  | C.EFold(l,i,x,a,b)->constant(C.EFold(f l,f i,x,a,expression(List.remove_assoc a(drop x))b))
let rule r =
  let e=expression []in
  {r with C.head_args=List.map e r.C.head_args;ragg=Option.map e r.C.ragg;
    body=List.map(function C.LBind(x,a)->C.LBind(x,e a)|C.LGuard a->C.LGuard(e a)
      |C.LIn(x,a)->C.LIn(x,e a)|l->l)r.C.body}
let program p={p with C.strata=List.map(List.map rule)p.C.strata;next_rules=List.map rule p.C.next_rules}
