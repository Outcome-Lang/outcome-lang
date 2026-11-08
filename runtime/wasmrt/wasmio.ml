(* Facts into and out of a Wasm instance's memory, through the proved codec
   (theories/WasmCodec.v, extracted into Oc_core: [encode_rels_n] and
   [decode_rels_n], defined as [encode_rels_s] and [decode_rels] and
   realized as byte loops checked against them). TRUSTED glue only: the
   bytes written are exactly [encode_rels_n]'s image, and the facts read
   are [decode_rels_n]'s result on the instance's memory ([getb] is the byte
   at an address, 256 outside memory), so [decode_rels_n_encode] applies. *)

module C = Oc_core

(* the instance's memory as the codec's [getb] (the byte at an address, or
   256 outside memory): a view of the memory itself, used at once (before
   any other call into the instance) *)
let getter (i : Wasmrt.inst) : int -> int =
  let v = Wasmrt.view i in
  let n = Bigarray.Array1.dim v in
  fun a -> if a >= 0 && a < n then Char.code (Bigarray.Array1.unsafe_get v a) else 256

(* [write_rels i schemas facts base]: the relations' image (header of
   (ptr, count) pairs, then each relation) written at [base]; its length, or
   None if the codec refuses the facts or the image does not fit memory *)
let write_rels (i : Wasmrt.inst) (schemas : C.ty list list) (facts : C.value list list list) (base : int) : int option =
  match C.encode_rels_n schemas facts base with
  | Some s when Wasmrt.write i base s -> Some (String.length s)
  | _ -> None

(* the relations whose header is at [hdr] (as a module returns its outputs) *)
let read_rels (i : Wasmrt.inst) (schemas : C.ty list list) (hdr : int) : C.value list list list option =
  let v = Wasmrt.view i in
  let n = Bigarray.Array1.dim v in
  let b a = Char.code (Bigarray.Array1.unsafe_get v a) in
  (* [getw]: the same memory, 4 bytes at a time (2^32 when one is outside,
     where [getter] gives 256); [gets]: in bulk (None exactly when a byte of
     it is outside) *)
  let getw a = if a >= 0 && a + 4 <= n then b a lor (b (a + 1) lsl 8) lor (b (a + 2) lsl 16) lor (b (a + 3) lsl 24) else 1 lsl 32 in
  let gets a k =
    if a < 0 || k < 0 || a + k > n then None
    else if k > 256 then Wasmrt.read i a k
    else begin
      let s = Bytes.create k in
      for j = 0 to k - 1 do Bytes.unsafe_set s j (Bigarray.Array1.unsafe_get v (a + j)) done;
      Some (Bytes.unsafe_to_string s)
    end in
  C.decode_rels_n (getter i) getw gets schemas hdr

(* [write_rels_after i schemas facts base room]: as [write_rels], but
   [room len] runs between encoding and writing (the host's [alloc] past
   the image, which grows the memory first), and the write happens only
   when it says true *)
let write_rels_after (i : Wasmrt.inst) (schemas : C.ty list list) (facts : C.value list list list) (base : int)
    (room : int -> bool) : int option =
  match C.encode_rels_n schemas facts base with
  | Some s when room (String.length s) && Wasmrt.write i base s -> Some (String.length s)
  | _ -> None
