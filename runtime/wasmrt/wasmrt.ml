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
external free_instance : inst -> unit = "ol_wasm_instance_free"
external set_timeout : inst -> int -> unit = "ol_wasm_set_timeout"
type view = (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t
external view : inst -> view = "ol_wasm_mem_view"
external func_ : inst -> string -> string -> (fn, string) result = "ol_wasm_func"
external call_ : inst -> fn -> int array -> int option = "ol_wasm_call"
external mem_size : inst -> int = "ol_wasm_mem_size"
external get_byte : inst -> int -> int = "ol_wasm_mem_get" [@@noalloc]
external read : inst -> int -> int -> string option = "ol_wasm_mem_read"
external call1_i32_ : inst -> fn -> int -> int = "ol_wasm_call1_i32" [@@noalloc]
type glob_raw
type glob = { gi : inst; g : glob_raw }
external global_ : inst -> string -> (glob_raw, string) result = "ol_wasm_global"
external global_get_ : inst -> glob_raw -> int = "ol_wasm_global_get" [@@noalloc]
external global_set_ : inst -> glob_raw -> int -> bool = "ol_wasm_global_set" [@@noalloc]
let global i name = match global_ i name with Ok g -> Ok { gi = i; g } | Error e -> Error e
let global_get i g = if i == g.gi then global_get_ i g.g else -1
let global_set i g x = if i == g.gi then global_set_ i g.g x else false
external step_fast_ : inst -> glob_raw -> glob_raw -> fn -> view -> int array -> int -> int -> int = "ol_wasm_step_fast_byte" "ol_wasm_step_fast" [@@noalloc]
let step_fast i hp ctop step v out new_hp arg =
  if i == hp.gi && i == ctop.gi && i == step.i then step_fast_ i hp.g ctop.g step.f v out new_hp arg else -1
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

(* writes [s] to [f] through a uniquely named private temporary file and a
   rename, so readers never see a partial file and domains/symlinks cannot race *)
let write_file_atomic f s =
  let dir = Filename.dirname f in
  let tmp, oc = Filename.open_temp_file ~temp_dir:dir ~perms:0o600 ~mode:[ Open_binary ] ".cwasm-" ".tmp" in
  try
    output_string oc s;
    close_out oc;
    Unix.rename tmp f
  with e ->
    close_out_noerr oc;
    (try Sys.remove tmp with Sys_error _ -> ());
    raise e

let trusted_cache_dir dir =
  if Sys.win32 then true
  else
    try
      let st = Unix.lstat dir in
      st.Unix.st_kind = Unix.S_DIR
      && st.Unix.st_uid = Unix.geteuid ()
      && (st.Unix.st_perm land 0o022) = 0
    with Unix.Unix_error _ -> false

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
let cached dir path =
  if trusted_cache_dir dir && Sys.file_exists path then
    (match module_deserialize_file path with Ok m -> Some m | Error _ -> None)
  else None
let compile ?cache_dir bytes =
  match cache_dir with
  | None -> module_new bytes
  | Some dir ->
      let path = cache_path dir (bytes_digest bytes) in
      (match cached dir path with
       | Some m -> Ok m
       | None -> (
           match module_new bytes with
           | Error e -> Error e
           | Ok m ->
               (match module_serialize m with
                | Some art -> (
                    try
                      (try Unix.mkdir dir 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
                      if trusted_cache_dir dir then write_file_atomic path art
                    with Sys_error _ | Unix.Unix_error _ -> () (* no cache, same module *))
                | None -> ());
               Ok m))

(* Cache hits stream the portable file's digest and map the native image;
   neither complete artifact needs an OCaml string at application startup. *)
let compile_channel ?cache_dir ic =
  seek_in ic 0;
  let hit = Option.bind cache_dir (fun dir -> cached dir (cache_path dir (channel_digest ic))) in
  match hit with
  | Some m -> Ok m
  | None -> seek_in ic 0; compile ?cache_dir (In_channel.input_all ic)

let compile_file ?cache_dir path =
  In_channel.with_open_bin path (compile_channel ?cache_dir)

let func i name sg = match func_ i name sg with Ok f -> Ok { i; f } | Error e -> Error e

let call { i; f } args = call_ i f args

let call1_i32 { i; f } x = call1_i32_ i f x
