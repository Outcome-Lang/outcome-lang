(* Generic bounded JSON documents, flattened with RFC 6901 pointers.
   Structural parsing remains a trusted runtime operation. Protocol semantics
   and which fields authorize an effect belong to the OL program. *)
open Common
let pointer s=String.concat "~1"(String.split_on_char '/' (String.concat "~0"(String.split_on_char '~' s)))
let validate value =
  let count=ref 0 in
  let rec go depth = function
    | _ when depth>32->invalid_arg "JSON depth limit"
    | `Assoc fields->
        let keys=Hashtbl.create 8 in List.iter(fun(k,v)->
          check(not(Hashtbl.mem keys k)) "duplicate JSON field";Hashtbl.add keys k ();incr count;go(depth+1)v)fields
    | `List xs->List.iter(fun v->incr count;go(depth+1)v)xs
    | `String s->check(String.is_valid_utf_8 s) "invalid JSON UTF-8"
    | _->()
  in go 0 value;check(!count<=8192) "JSON node limit";value
let parse s=ignore(cap 1048576 s);validate(Common.parse s)
let select path value =
  if path=""then value else(
    check(String.starts_with ~prefix:"/"path)"JSON pointer must start with slash";
    let unescape s=let b=Buffer.create(String.length s)in
      let rec go i=if i<String.length s then
        if s.[i]='~'then(check(i+1<String.length s)"invalid JSON pointer";
          Buffer.add_char b(match s.[i+1]with '0'->'~'|'1'->'/'|_->invalid_arg"invalid JSON pointer");go(i+2))
        else(Buffer.add_char b s.[i];go(i+1))in go 0;Buffer.contents b in
    List.fold_left(fun v key->let key=unescape key in match v with
      | `Assoc xs->(match List.assoc_opt key xs with Some x->x|None->invalid_arg"missing JSON member")
      | `List xs->let n=int_of_string key in check(n>=0&&string_of_int n=key)"invalid JSON index";
          (match List.nth_opt xs n with Some x->x|None->invalid_arg"missing JSON item")
      | _->invalid_arg"JSON pointer traverses a scalar")value(List.tl(String.split_on_char '/'path)))
let fields value =
  let total=ref 0 and count=ref 0 in
  let rec walk path value acc =
    incr count;check(!count<=4096) "JSON field limit";
    let kind,data=match value with
      | `String s->"string",s|`Int n->"integer",string_of_int n|`Bool b->"boolean",string_of_bool b
      | `Null->"null","null"|`Float _->"number",json value
      | `Assoc _->"object",json value|`List _->"array",json value in
    total:= !total+String.length path+String.length data;check(!total<=2097152) "decoded JSON byte limit";
    let acc=(path,kind,data)::acc in
    match value with
    | `Assoc xs->List.fold_left(fun a(k,v)->walk(path^"/"^pointer k)v a)acc xs
    | `List xs->snd(List.fold_left(fun(i,a)v->i+1,walk(path^"/"^string_of_int i)v a)(0,acc)xs)
    | _->acc
  in List.rev(walk "" value [])
