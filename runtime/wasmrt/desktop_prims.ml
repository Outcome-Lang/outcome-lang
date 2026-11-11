(* Additional mixed-library instances used by desktop programs. They are
   differential-tested; the proved-only primitive library is unchanged. *)
open Oc_core

let upper_fn =
  let rec rewrite = function
    | IConst (I32, n) when Big_int_Z.eq_big_int n (Big_int_Z.big_int_of_int 65) ->
        IConst (I32, Big_int_Z.big_int_of_int 97)
    | IIf0 (bt, yes, no) ->
        let yes = match yes with
          | [ILocalGet ch; IConst (I32, n); IBin (I32, BAdd0); ILocalSet dst]
            when Big_int_Z.eq_big_int n (Big_int_Z.big_int_of_int 32) ->
              [ILocalGet ch; IConst (I32, n); IBin (I32, BSub); ILocalSet dst]
          | _ -> List.map rewrite yes in
        IIf0 (bt, yes, List.map rewrite no)
    | IBlock (bt, xs) -> IBlock (bt, List.map rewrite xs)
    | ILoop (bt, xs) -> ILoop (bt, List.map rewrite xs)
    | i -> i in
  { lower_fn with fn_body = List.map rewrite lower_fn.fn_body }

let slice_chars_fn =
  let z = Big_int_Z.big_int_of_int in
  let i32 n = IConst (I32,z n) and i64 n = IConst (I64,z n) in
  mkfn [I32;I32;I32] [I32;I32] (fun c ->
    let pos,c = fresh_vt I32 c in
    let char,c = fresh_vt I64 c in
    let lo,c = fresh_vt I64 c in
    let hi,c = fresh_vt I64 c in
    let first,c = fresh_vt I32 c in
    let last,c = fresh_vt I32 c in
    ([ILocalGet 2; ILoad(I64,None,z 0); ILocalSet lo;
      ILocalGet lo; ILocalGet 2; ILoad(I64,None,z 8); IBin(I64,BAdd0); ILocalSet hi;
      i32 0; ILocalSet pos; i64 (-1); ILocalSet char;
      ILocalGet 1; ILocalSet first; i32 0; ILocalSet last;
      IBlock(None,[ILoop(None,[
        ILocalGet pos; ILocalGet 1; IRel(I32,RGeU); IBrIf 1;
        ILocalGet 0; ILocalGet pos; IBin(I32,BAdd0); ILoad(I32,Some(P8,SX_U),z 0);
        i32 192; IBin(I32,BAnd); i32 128; IRel(I32,RNe);
        IIf0(None,[ILocalGet char; i64 1; IBin(I64,BAdd0); ILocalSet char],[]);
        ILocalGet char; i64 0; IRel(I64,RGeS);
        ILocalGet char; ILocalGet lo; IRel(I64,RGeS); IBin(I32,BAnd);
        ILocalGet char; ILocalGet hi; IRel(I64,RLtS); IBin(I32,BAnd);
        IIf0(None,[
          ILocalGet first; ILocalGet 1; IRel(I32,REq);
          IIf0(None,[ILocalGet pos; ILocalSet first],[]);
          ILocalGet pos; i32 1; IBin(I32,BAdd0); ILocalSet last],[]);
        ILocalGet pos; i32 1; IBin(I32,BAdd0); ILocalSet pos; IBr 0])]);
      ILocalGet last; ILocalGet first; IRel(I32,RGtU);
      IIf0(None,[],[i32 0; ILocalSet first; i32 0; ILocalSet last]);
      ILocalGet 0; ILocalGet first; IBin(I32,BAdd0);
      ILocalGet last; ILocalGet first; IBin(I32,BSub)],c))

let instance primitive args =
  match primitive, args with
  | PUn OUpper, [YS] -> Some (YS, upper_fn)
  | PBin OSliceChars, [YS; YT [YI;YI]] -> Some (YS,slice_chars_fn)
  | PBin OEq, [(YSum _ as a); (YSum _ as b)] ->
      Option.map (fun t -> YB, cmp2_fn t true) (join1 a b)
  | _ -> None
