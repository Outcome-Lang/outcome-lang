(* The portable module carries the incremental calling convention in a Wasm
   custom section. Native caches and cross-platform packaging use the same file. *)
module C = Oc_core

type t = {
  inputs : C.rel list; states : C.rel list; outputs : C.rel list;
  ins : C.ty list list; stores : C.ty list list; rows : C.ty list list;
  layout : Girwasm.store_layout option;
}

let section = "ol.desktop.incremental"
let header = "\000asm\001\000\000\000"
let uleb n = String.of_seq (List.to_seq (C.ulebn n))

let embed key t wasm =
  let open Cdio in
  let layout (s : Girwasm.store_layout) = int s.states in
  let payload = to_string (node 1 [
    str key; list str t.inputs; list str t.states; list str t.outputs;
    C.schemas_to_cd t.ins; C.schemas_to_cd t.stores; C.schemas_to_cd t.rows;
    opt layout t.layout ]) in
  let custom = uleb (String.length section) ^ section ^ payload in
  if not (String.starts_with ~prefix:header wasm) then bad "expected a Wasm module";
  header ^ "\000" ^ uleb (String.length custom) ^ custom ^
    String.sub wasm 8 (String.length wasm - 8)

let decode key payload =
  let open Cdio in
  let tree = proved "incremental desktop metadata" of_string payload in
  match get_node 1 tree with
  | [id; inputs; states; outputs; ins; stores; rows; layout] when get_str id = key ->
      let names = get_list get_str and schemas = proved "relation schemas" C.schemas_of_cd in
      let inputs = names inputs and states = names states and outputs = names outputs in
      let ins = schemas ins and stores = schemas stores and rows = schemas rows in
      let public_slots = List.length states and module_slots = List.length stores in
      let output_count = List.length outputs in
      let layout = get_opt (fun n ->
        let real = get_int n in
        if real < 0 || real > min public_slots module_slots then bad "invalid desktop store layout";
        { Girwasm.states=real; outputs=output_count; public_slots; module_slots }) layout in
      if List.length inputs <> List.length ins || List.length rows <> output_count + 2 * module_slots
         || (layout = None && public_slots <> module_slots) then bad "inconsistent desktop schemas";
      {inputs; states; outputs; ins; stores; rows; layout}
  | _ -> bad "unexpected incremental desktop metadata version or program"

let read key ic =
  let bad () = Cdio.bad "invalid desktop Wasm section" in
  let rec uint limit shift =
    if pos_in ic >= limit || shift > 28 then bad ();
    let byte = input_byte ic in
    if shift = 28 && byte > 15 then bad ();
    let bits = (byte land 127) lsl shift in
    if byte < 128 then bits else bits lor uint limit (shift + 7) in
  let length = in_channel_length ic in
  let rec sections found =
    if pos_in ic = length then found else
    let id = input_byte ic in
    let size = uint length 0 in
    if size > length - pos_in ic then bad ();
    let stop = pos_in ic + size in
    let found =
      if id <> 0 then found else
      let n = uint stop 0 in
      if n > stop - pos_in ic then bad ();
      if n <> String.length section || really_input_string ic n <> section then found else
      let bytes = stop - pos_in ic in
      if Option.is_some found || bytes > 64 * 1024 * 1024 then bad ();
      Some (decode key (really_input_string ic bytes)) in
    seek_in ic stop;
    sections found in
  if length < 8 || really_input_string ic 8 <> header then bad ();
  sections None
