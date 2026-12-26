(* Native GIR boundary layout for products, sums and lists. Flat rows keep
   using the established codec. This host adapter is differential-tested;
   it is not a realization of WasmCodec's flat-only theorem. *)
module C = Oc_core
exception Refused
let up n x = (x + n - 1) / n * n
let align = function C.TInt | C.TProd _ -> 8 | C.TUnit -> 1 | _ -> 4
let rec size = function
  | C.TInt | C.TStr -> 8 | C.TBool | C.TSum _ | C.TList _ -> 4
  | C.TUnit -> 0
  | C.TProd (a,b) -> up 8 (up (align b) (size a) + size b)
let layout ts =
  let pos = ref 0 in
  let cols = List.map (fun t -> let at = up (align t) !pos in pos := at + size t; t, at) ts in
  cols, up 8 !pos
let structured schemas = List.exists (List.exists (function
  | C.TInt | C.TStr | C.TBool | C.TUnit -> false | _ -> true)) schemas

let encode schemas facts base =
  try
    if base < 0 || List.length schemas <> List.length facts then raise Refused;
    let data = ref (Bytes.make 4096 '\000') and used = ref 0 in
    let reserve n =
      if n < 0 || n > (1 lsl 30) - !used || base + !used + n >= 1 lsl 32 then raise Refused;
      let at = !used in
      used := at + n;
      if !used > Bytes.length !data then begin
        let next = Bytes.make (max !used (min (1 lsl 30) (2 * Bytes.length !data))) '\000' in
        Bytes.blit !data 0 next 0 at; data := next
      end;
      at in
    let alloc n = ignore (reserve (up 8 !used - !used)); reserve n in
    let word at n = Bytes.set_int32_le !data at (Int32.of_int n) in
    let rec put t value at = match t, value with
      | C.TInt, C.VInt n when Big_int_Z.is_int_big_int n ->
          Bytes.set_int64_le !data at (Int64.of_int (Big_int_Z.int_of_big_int n))
      | C.TBool, C.VBool b -> word at (if b then 1 else 0)
      | C.TUnit, C.VUnit -> ()
      | C.TStr, C.VStr s ->
          let p = reserve (String.length s) in
          word at (base + p); word (at + 4) (String.length s);
          Bytes.blit_string s 0 !data p (String.length s)
      | C.TProd (a,b), C.VPair (x,y) ->
          put a x at; put b y (at + up (align b) (size a))
      | C.TSum (a,_), C.VInl x -> sum a x 0 at
      | C.TSum (_,b), C.VInr x -> sum b x 1 at
      | C.TList t, list ->
          let rest = ref list and link = ref at in
          while !rest <> C.VNil do
            match !rest with
            | C.VCons (x,xs) ->
                let p = alloc (8 + size t) in
                word !link (base + p); put t x (p + 8);
                link := p; rest := xs
            | _ -> raise Refused
          done;
          word !link 0
      | _ -> raise Refused
    and sum t x tag at =
      let p = alloc (8 + size t) in
      word at (base + p); word p tag; put t x (p + 8) in
    ignore (reserve (8 * List.length schemas));
    List.iteri (fun k (schema,rows) ->
      let cols, width = layout schema in
      let count = List.length rows in
      if width = 0 && count > 1 then raise Refused;
      let p = alloc (width * count) in
      word (8*k) (base+p); word (8*k+4) count;
      List.iteri (fun r values ->
        if List.length values <> List.length cols then raise Refused;
        List.iter2 (fun (t,o) v -> put t v (p+r*width+o)) cols values) rows)
      (List.combine schemas facts);
    ignore (reserve (up 8 !used - !used));
    Some (Bytes.sub_string !data 0 !used)
  with Refused -> None

(* [budget]: the bytes of memory the decode may read (rows, list and sum
   cells, string bytes, each counted every time it is read); by default
   four times the memory. A malformed or hostile graph that names the same bytes
   again and again runs out and is refused. *)
let decode ?budget schemas (view : Wasmrt.view) header =
  try
    let length = Bigarray.Array1.dim view in
    let room at n = if at < 0 || n < 0 || at > length - n then raise Refused in
    let byte at = Char.code (Bigarray.Array1.get view at) in
    let word at = room at 4;
      byte at lor (byte (at+1) lsl 8) lor (byte (at+2) lsl 16) lor (byte (at+3) lsl 24) in
    (* A malformed graph cannot expand without bound in the host. *)
    let budget = ref (match budget with Some b -> b | None -> 4 * length + 65536) in
    let spend n = budget := !budget - n; if !budget < 0 then raise Refused in
    let rec get t at =
      spend (1 + size t); room at (size t);
      match t with
      | C.TUnit -> C.VUnit
      | C.TBool -> (match word at with 0 -> C.VBool false | 1 -> C.VBool true | _ -> raise Refused)
      | C.TInt ->
          let n = Int64.logor (Int64.of_int (word at)) (Int64.shift_left (Int64.of_int (word (at+4))) 32) in
          if n < Int64.of_int min_int || n > Int64.of_int max_int then raise Refused;
          C.VInt (Big_int_Z.big_int_of_int (Int64.to_int n))
      | C.TStr ->
          let p = word at and n = word (at+4) in room p n; spend n;
          C.VStr (Wasmrt.view_sub view p n)
      | C.TProd (a,b) -> C.VPair (get a at, get b (at + up (align b) (size a)))
      | C.TSum (a,b) ->
          let p = word at in
          (match word p with 0 -> C.VInl (get a (p+8)) | 1 -> C.VInr (get b (p+8)) | _ -> raise Refused)
      | C.TList t ->
          let p = ref (word at) in
          if !p = 0 then C.VNil
          else begin
            let result = ref [] and seen = Hashtbl.create 16 in
            while !p <> 0 do
              if Hashtbl.mem seen !p then raise Refused;
              Hashtbl.add seen !p ();
              result := get t (!p+8) :: !result;
              p := word !p
            done;
            List.fold_left (fun xs x -> C.VCons (x,xs)) C.VNil !result
          end in
    Some (List.mapi (fun k schema ->
      let cols, width = layout schema in
      let p = word (header+8*k) and count = word (header+8*k+4) in
      if width = 0 && count > 1 then raise Refused;
      if width > 0 && count > length / width then raise Refused;
      room p (count * width); spend (count * width + 8);
      List.init count (fun r -> List.map (fun (t,o) -> get t (p+r*width+o)) cols)) schemas)
  with Refused -> None
