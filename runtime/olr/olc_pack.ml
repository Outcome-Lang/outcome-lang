(* olc_pack PROG.olc OUT.ml: a compiled client program, decoded once here
   and written as an OCaml string of its marshaled value (Olart.packed), for
   a host that has it built in (ol-desktop has olr).

   The .olc text repeats a function's body at every call (calls are inlined),
   so olr's is many megabytes, and parsing it took most of a second at each
   start. Here equal parts of the program are made one shared value
   (hash-consing: the values are immutable, so sharing them changes nothing
   but the memory they take), and unmarshaling that is quick. *)

let read_file f = In_channel.with_open_bin f In_channel.input_all

(* Every immutable block made the one copy of its structural equals, bottom
   up: a block's fields are shared first, so comparing two candidates
   compares their fields physically (polymorphic equality stops at physical
   equality). *)
let hashcons (v : Obj.t) : Obj.t =
  let tbl : (Obj.t, Obj.t) Hashtbl.t = Hashtbl.create 100_000 in
  let rec go (v : Obj.t) : Obj.t =
    if Obj.is_int v then v
    else
      let t = Obj.tag v in
      let v' =
        if t < Obj.no_scan_tag && t <> Obj.closure_tag && t <> Obj.object_tag && t <> Obj.lazy_tag then begin
          let n = Obj.size v in
          let b = Obj.new_block t n in
          for i = 0 to n - 1 do Obj.set_field b i (go (Obj.field v i)) done;
          b
        end
        else v
      in
      match Hashtbl.find_opt tbl v' with
      | Some c -> c
      | None -> Hashtbl.add tbl v' v'; v'
  in
  go v

let () =
  match Sys.argv with
  | [| _; prog; out |] ->
      let a : Olart.t = Olart.decode (read_file prog) in
      let shared : Olart.t = Obj.obj (hashcons (Obj.repr a)) in
      let bin = Marshal.to_string shared [] in
      (* OLC_PACK_CHECK=1: the value unmarshaled is the one decoded *)
      if Sys.getenv_opt "OLC_PACK_CHECK" <> None then begin
        let t0 = Unix.gettimeofday () in
        let back : Olart.t = Marshal.from_string bin 0 in
        let t1 = Unix.gettimeofday () in
        Printf.eprintf "packed %d bytes; unmarshal %.1f ms; equal: %b\n" (String.length bin) ((t1 -. t0) *. 1000.)
          (back = a)
      end;
      Out_channel.with_open_bin out (fun oc -> Printf.fprintf oc "let olr_packed = %S\n" bin)
  | _ -> prerr_endline "usage: olc_pack PROG.olc OUT.ml"; exit 2
