(* OCaml side of the wasmtime bindings (TRUSTED; see wasmrt.mli and
   docs/archive/research/wasm_backend.md, "Trusted surface"). The C stubs are in
   wasmrt_stubs.c; this file adds only the on-disk cache of compiled
   modules and keeps each function beside its instance. *)

type modl
type inst
type fn
type func = { i : inst; f : fn }

external available_ : unit -> bool = "ol_wasm_available"
external version_ : unit -> string = "ol_wasm_version"
external last_error : unit -> string = "ol_wasm_last_error"
external module_new : string -> (modl, string) result = "ol_wasm_module_new"
external module_serialize : modl -> string option = "ol_wasm_module_serialize"
external module_deserialize_file : string -> (modl, string) result = "ol_wasm_module_deserialize_file"
external instantiate_ : modl -> int -> int -> (inst, string) result = "ol_wasm_instantiate"
external set_timeout : inst -> int -> unit = "ol_wasm_set_timeout"
type view = (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t
external view : inst -> view = "ol_wasm_mem_view"
external func_ : inst -> string -> string -> (fn, string) result = "ol_wasm_func"
external call_ : inst -> fn -> int array -> int option = "ol_wasm_call"
external mem_size : inst -> int = "ol_wasm_mem_size"
external get_byte : inst -> int -> int = "ol_wasm_mem_get" [@@noalloc]
external read : inst -> int -> int -> string option = "ol_wasm_mem_read"
external call1_i32_ : inst -> fn -> int -> int = "ol_wasm_call1_i32" [@@noalloc]
type glob
external global : inst -> string -> (glob, string) result = "ol_wasm_global"
external global_get : inst -> glob -> int = "ol_wasm_global_get" [@@noalloc]
external global_set : inst -> glob -> int -> bool = "ol_wasm_global_set" [@@noalloc]
external mem_reserve : inst -> int -> bool = "ol_wasm_mem_reserve" [@@noalloc]
external mem_sum32 : inst -> int -> int -> int -> int array -> int = "ol_wasm_mem_sum32" [@@noalloc]
external view_ok : inst -> view -> bool = "ol_wasm_view_ok" [@@noalloc]
external view_blit : view -> int -> string -> bool = "ol_wasm_view_blit" [@@noalloc]
external view_sub : view -> int -> int -> string = "ol_wasm_view_sub"
external view_eq : view -> int -> string -> bool = "ol_wasm_view_eq" [@@noalloc]
external write : inst -> int -> string -> bool = "ol_wasm_mem_write" [@@noalloc]

let available = available_ ()

let env_int name default =
  match Sys.getenv_opt name with Some s -> (match int_of_string_opt s with Some n -> n | None -> default) | None -> default

(* defaults: OL_WASM_MAX_MEMORY bytes (1 GiB), OL_WASM_TIMEOUT_MS (5000) *)
let default_max_memory = env_int "OL_WASM_MAX_MEMORY" (1 lsl 30)
let default_timeout_ms = env_int "OL_WASM_TIMEOUT_MS" 5000

let instantiate ?(max_memory = default_max_memory) ?(timeout_ms = default_timeout_ms) m =
  instantiate_ m max_memory timeout_ms
let version = version_ ()

(* writes [s] to [f] through a temporary file and a rename, so a reader never
   sees a partial file *)
let write_file_atomic f s =
  let tmp = Printf.sprintf "%s.%d.tmp" f (Unix.getpid ()) in
  let oc = open_out_bin tmp in
  output_string oc s;
  close_out oc;
  Unix.rename tmp f

let cache_path dir digest =
  let key = Digestif.SHA256.(to_hex (digest_string ("wasmtime " ^ version ^ " cranelift speed epoch sha256\n" ^ digest))) in
  Filename.concat dir (key ^ ".cwasm")
let bytes_digest bytes = Digestif.SHA256.(to_raw_string (digest_string bytes))
let channel_digest ic =
  let buffer = Bytes.create 65536 in
  let rec loop ctx = match input ic buffer 0 (Bytes.length buffer) with
    | 0 -> Digestif.SHA256.(to_raw_string (get ctx))
    | n -> loop (Digestif.SHA256.feed_bytes ctx ~off:0 ~len:n buffer) in
  loop (Digestif.SHA256.init ())
let cached path =
  if Sys.file_exists path then (match module_deserialize_file path with Ok m -> Some m | Error _ -> None)
  else None
let compile ?cache_dir bytes =
  match cache_dir with
  | None -> module_new bytes
  | Some dir ->
      let path = cache_path dir (bytes_digest bytes) in
      (match cached path with
       | Some m -> Ok m
       | None -> (
           match module_new bytes with
           | Error e -> Error e
           | Ok m ->
               (match module_serialize m with
                | Some art -> (
                    try
                      (try Unix.mkdir dir 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
                      write_file_atomic path art
                    with Sys_error _ | Unix.Unix_error _ -> () (* no cache, same module *))
                | None -> ());
               Ok m))

(* Cache hits stream the portable file's digest and map the native image;
   neither complete artifact needs an OCaml string at application startup. *)
let compile_channel ?cache_dir ic =
  seek_in ic 0;
  let hit = Option.bind cache_dir (fun dir -> cached (cache_path dir (channel_digest ic))) in
  match hit with
  | Some m -> Ok m
  | None -> seek_in ic 0; compile ?cache_dir (In_channel.input_all ic)

let compile_file ?cache_dir path =
  In_channel.with_open_bin path (compile_channel ?cache_dir)

let func i name sg = match func_ i name sg with Ok f -> Ok { i; f } | Error e -> Error e

let call { i; f } args = call_ i f args

let call1_i32 { i; f } x = call1_i32_ i f x
