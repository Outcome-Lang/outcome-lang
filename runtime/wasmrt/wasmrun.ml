(* wasmrun: runs exported functions of a Wasm module file through
   runtime/wasmrt (wasmtime), for differential tests and debugging.

   usage: wasmrun FILE.wasm STEP...   where each STEP is one of
     --call NAME SIG ARG...   call export NAME of type SIG (wasmrt.mli: e.g.
                              "i:" for (i32) -> (), ":i" for () -> i32, "iI:I"),
                              with one integer ARG per parameter
     --write ADDR FILE        write FILE's bytes into memory at ADDR
     --writehex ADDR HEX      write the bytes HEX (two hex digits each) at ADDR
     --dump ADDR LEN          print LEN bytes of memory from ADDR, as hex
     --dumpfile ADDR LEN FILE write them to FILE
     --memsize                print the memory's size in bytes
   Steps run in order on one instance. Output, one line per step:
     call NAME = R            (R = 0 for a function with no result)
     call NAME trap MESSAGE   (a trap or failure: a bail; later steps still run)
     dump ADDR LEN HEX | dump ADDR LEN outside-memory
     write ADDR LEN ok | write ADDR LEN outside-memory
     memsize N
   Exit 0, or 2 on a usage, compile or instantiation error (message on stderr). *)

let die fmt = Printf.ksprintf (fun s -> prerr_endline ("wasmrun: " ^ s); exit 2) fmt

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let hex s = String.concat "" (List.init (String.length s) (fun i -> Printf.sprintf "%02x" (Char.code s.[i])))

let unhex h =
  if String.length h mod 2 <> 0 then die "odd hex length";
  String.init (String.length h / 2) (fun i -> Char.chr (int_of_string ("0x" ^ String.sub h (2 * i) 2)))

let int s = match int_of_string_opt s with Some n -> n | None -> die "not an integer: %s" s

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  if not Wasmrt.available then die "built without wasmtime (use the ol-dev:wasmrt image)";
  match args with
  | file :: steps ->
      let m = match Wasmrt.compile (read_file file) with Ok m -> m | Error e -> die "%s" e in
      let i = match Wasmrt.instantiate m with Ok i -> i | Error e -> die "%s" e in
      let rec go = function
        | [] -> ()
        | "--call" :: name :: sg :: rest ->
            let np = match String.index_opt sg ':' with Some k -> k | None -> die "signature without ':': %s" sg in
            if List.length rest < np then die "%s needs %d arguments" name np;
            let a = Array.of_list (List.map int (List.filteri (fun k _ -> k < np) rest)) in
            let rest = List.filteri (fun k _ -> k >= np) rest in
            (match Wasmrt.func i name sg with
             | Error e -> die "%s" e
             | Ok f -> (
                 match Wasmrt.call f a with
                 | Some r -> Printf.printf "call %s = %d\n%!" name r
                 | None -> Printf.printf "call %s trap %s\n%!" name (Wasmrt.last_error ())));
            go rest
        | "--write" :: a :: f :: rest ->
            let s = read_file f in
            Printf.printf "write %s %d %s\n%!" a (String.length s) (if Wasmrt.write i (int a) s then "ok" else "outside-memory");
            go rest
        | "--writehex" :: a :: h :: rest ->
            let s = unhex h in
            Printf.printf "write %s %d %s\n%!" a (String.length s) (if Wasmrt.write i (int a) s then "ok" else "outside-memory");
            go rest
        | "--dump" :: a :: l :: rest ->
            (match Wasmrt.read i (int a) (int l) with
             | Some s -> Printf.printf "dump %s %s %s\n%!" a l (hex s)
             | None -> Printf.printf "dump %s %s outside-memory\n%!" a l);
            go rest
        | "--dumpfile" :: a :: l :: f :: rest ->
            (match Wasmrt.read i (int a) (int l) with
             | Some s -> let oc = open_out_bin f in output_string oc s; close_out oc; Printf.printf "dump %s %s %s\n%!" a l f
             | None -> Printf.printf "dump %s %s outside-memory\n%!" a l);
            go rest
        | "--memsize" :: rest -> Printf.printf "memsize %d\n%!" (Wasmrt.mem_size i); go rest
        | s :: _ -> die "unknown step %s" s
      in
      go steps
  | [] -> die "usage: wasmrun FILE.wasm [--call NAME SIG ARG...] [--write ADDR FILE] [--writehex ADDR HEX] [--dump ADDR LEN] [--dumpfile ADDR LEN FILE] [--memsize]"
