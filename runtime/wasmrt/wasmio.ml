(* Facts into and out of a Wasm instance's memory, through the proved codec
   (theories/WasmCodec.v, extracted into Oc_core). TRUSTED glue only: the
   bytes written are exactly [encode_rels_s]'s image and the facts read are
   [decode_rels]'s result on the instance's memory ([get] is the byte at an
   address, None outside memory), so [decode_rels_encode] applies. *)

module C = Oc_core

(* the instance's memory as the codec's [get] *)
let getter (i : Wasmrt.inst) : int -> char option =
 fun a -> let b = Wasmrt.get_byte i a in if b < 0 then None else Some (Char.unsafe_chr b)

(* [write_rels i schemas facts base]: the relations' image (header of
   (ptr, count) pairs, then each relation) written at [base]; its length, or
   None if the codec refuses the facts or the image does not fit memory *)
let write_rels (i : Wasmrt.inst) (schemas : C.ty list list) (facts : C.value list list list) (base : int) : int option =
  match C.encode_rels_s schemas facts base with
  | Some s when Wasmrt.write i base s -> Some (String.length s)
  | _ -> None

(* the relations whose header is at [hdr] (as a module returns its outputs) *)
let read_rels (i : Wasmrt.inst) (schemas : C.ty list list) (hdr : int) : C.value list list list option =
  C.decode_rels (getter i) schemas hdr
