(* OCaml side of the wasmtime bindings (TRUSTED; see wasmrt.mli and
   docs/archive/research/wasm_backend.md, "Trusted surface"). The C stubs are in
   wasmrt_stubs.c; this file adds only the on-disk cache of compiled
   modules ([Cache]: what may be read back, and why) and keeps each function
   beside its instance. *)

type modl
type inst
type fn
type func = { i : inst; f : fn }

external available_ : unit -> bool = "ol_wasm_available"
external version_ : unit -> string = "ol_wasm_version"
external last_error : unit -> string = "ol_wasm_last_error"
external module_new : string -> (modl, string) result = "ol_wasm_module_new"
external module_serialize : modl -> string option = "ol_wasm_module_serialize"
external module_deserialize_ : Bytes.t -> int -> (modl, string) result = "ol_wasm_module_deserialize"
external instantiate_ : modl -> int -> int -> (inst, string) result = "ol_wasm_instantiate"
external free_instance : inst -> unit = "ol_wasm_instance_free"
external set_timeout : inst -> int -> unit = "ol_wasm_set_timeout"
type view = (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t
external view : inst -> view = "ol_wasm_mem_view"
external private_path : string -> bool = "ol_wasm_private_path"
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

(* The stubs raise [Failure] when there is no engine with a running epoch
   timer (wasmrt_stubs.c, get_engine): a refusal like any other here. *)
let guarded f = try f () with Failure e -> Error e

(* OL_WASM_MAX_MEMORY bytes (default 1 GiB) and OL_WASM_TIMEOUT_MS (default
   5000; 0 or less: no time limit). A value that is not a number, or a
   memory limit that is not positive, is refused when an instance is made:
   a mistyped limit is never read as "the default" or as "no limit". *)
let env_int name ~positive default =
  match Sys.getenv_opt name with
  | None -> Ok default
  | Some s -> (
      match int_of_string_opt (String.trim s) with
      | Some n when n > 0 || not positive -> Ok n
      | _ -> Error (Printf.sprintf "%s=%S is not %s" name s (if positive then "a positive number" else "a number")))
let default_max_memory = env_int "OL_WASM_MAX_MEMORY" ~positive:true (1 lsl 30)
let default_timeout_ms = env_int "OL_WASM_TIMEOUT_MS" ~positive:false 5000

let instantiate ?max_memory ?timeout_ms m =
  let pick given default = match given with Some x -> Ok x | None -> default in
  match pick max_memory default_max_memory, pick timeout_ms default_timeout_ms with
  | Error e, _ | _, Error e -> Error e
  | Ok max_memory, Ok timeout_ms ->
      if max_memory <= 0 then Error "instantiate: the memory limit must be positive"
      else guarded (fun () -> instantiate_ m max_memory timeout_ms)
let version = version_ ()

(* Files this process may read back as its own earlier work.

   A cache directory holds native code ([compile]'s artifacts, which
   wasmtime runs as they are) and emitted modules (girwasm.ml), so what is
   read from it is as trusted as this executable. Two things stand between
   a file and that trust:

   - Who can write there. On POSIX the directory, and each file read from
     it, must belong to this user or to root and be writable by no one else
     (no group or world write bit); the directory must be a real directory,
     not a link. Anything else is not used: the caller compiles as if there
     were no cache. This is what keeps another local user from planting a
     file. On Windows the owner and the access list say the same: this user,
     the system or the administrators, and no one else may write (a profile
     directory is like that; one made under C:\ is not).
   - What the bytes are. Every file is a header line, the SHA-256 of the
     payload in hex, and the payload; the whole file is read once into
     memory, the digest of those bytes is checked, and only those bytes are
     used (never the path again). A torn write, a truncated file or a bit
     flip is therefore found, the file is removed, and the caller makes it
     again. The digest has no key: it finds damage, not a file planted by
     someone who can already write the directory (see above for that).

   Files are written to a fresh exclusive temporary name, synced, then
   renamed, so a reader sees a whole file or none, also after a power cut. *)
module Cache = struct
  let magic = "OL-CACHE-2\n"
  let header = String.length magic + 64 + 1
  let posix = Sys.unix
  let warned = Hashtbl.create 4
  let warn what why =
    if not (Hashtbl.mem warned what) then begin
      Hashtbl.add warned what ();
      Printf.eprintf "Wasm cache %s is not used: %s\n%!" what why
    end

  (* OL_WASM_CACHE_SHARED=1 is the operator saying "I answer for who can
     write this directory" (a bind mount that shows every file as mode 777,
     an artifact directory built by another account and mounted read-only):
     the owner and mode are then not looked at. It comes from the process's
     environment, never from a program. The digest is checked either way. *)
  let shared = Sys.getenv_opt "OL_WASM_CACHE_SHARED" = Some "1"
  let owner_ok path (st : Unix.stats) =
    shared
    || if posix then (st.st_uid = Unix.geteuid () || st.st_uid = 0) && st.st_perm land 0o022 = 0
       else private_path path

  let foreign = "it must belong to this user (or root) and be writable by no one else (OL_WASM_CACHE_SHARED=1: the operator answers for it)"

  let trusted path =
    match Unix.lstat path with
    | exception Unix.Unix_error (e, _, _) -> Error (Unix.error_message e)
    | st when st.st_kind <> Unix.S_DIR && st.st_kind <> Unix.S_REG -> Error "it is not a directory or a file"
    | st -> if owner_ok path st then Ok st.st_kind else Error foreign

  let dir_ok dir =
    match trusted dir with
    | Ok Unix.S_DIR -> true
    | Ok _ -> warn dir "it is not a directory"; false
    | Error why -> if Sys.file_exists dir then warn dir why; false

  let rec read_all fd b off len =
    if len = 0 then true
    else match Unix.read fd b off len with
      | 0 -> false
      | n -> read_all fd b (off + n) (len - n)
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> read_all fd b off len

  let remove path = try Sys.remove path with Sys_error _ -> ()

  (* the file's bytes, whole, when it is ours and its digest holds: the
     payload starts at [header]. A file that fails is removed. *)
  let read_raw ~limit dir name : Bytes.t option =
    if not (dir_ok dir) then None
    else
      let path = Filename.concat dir name in
      match Unix.openfile path [ Unix.O_RDONLY; Unix.O_CLOEXEC ] 0 with
      | exception Unix.Unix_error _ -> None
      | fd ->
          let verdict =
            Fun.protect ~finally:(fun () -> try Unix.close fd with Unix.Unix_error _ -> ()) (fun () ->
                match Unix.fstat fd with
                | exception Unix.Unix_error _ -> `Bad
                | st ->
                    if st.st_kind <> Unix.S_REG || not (owner_ok path st) then `Foreign
                    else if st.st_size < header || st.st_size - header > limit then `Bad
                    else
                      let b = Bytes.create st.st_size in
                      let one = Bytes.create 1 in
                      (* exactly the size seen, and nothing after it *)
                      match read_all fd b 0 st.st_size && Unix.read fd one 0 1 = 0 with
                      | exception Unix.Unix_error _ -> `Bad
                      | false -> `Bad
                      | true ->
                          let digest = Digestif.SHA256.(to_hex (digest_bytes ~off:header ~len:(st.st_size - header) b)) in
                          if Bytes.sub_string b 0 (String.length magic) = magic
                             && Bytes.get b (header - 1) = '\n'
                             && Bytes.sub_string b (String.length magic) 64 = digest
                          then `Ok b
                          else `Bad)
          in
          (match verdict with
           | `Ok b -> Some b
           | `Bad -> remove path; None
           | `Foreign -> warn path foreign; None)

  let read ~limit dir name =
    Option.map (fun b -> Bytes.sub_string b header (Bytes.length b - header)) (read_raw ~limit dir name)

  let counter = ref 0

  let rec write_all fd s off len =
    if len > 0 then
      match Unix.write_substring fd s off len with
      | n -> write_all fd s (off + n) (len - n)
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> write_all fd s off len

  (* true when the file is in place. A cache that cannot be written (a
     read-only artifact directory, a full disk) is no error: the caller has
     the value already. *)
  let write dir name payload : bool =
    try
      (try Unix.mkdir dir 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
      if not (dir_ok dir) then false
      else begin
        let path = Filename.concat dir name in
        incr counter;
        let tmp = Printf.sprintf "%s.%d.%d.%06x.tmp" path (Unix.getpid ()) !counter
            (int_of_float (Unix.gettimeofday () *. 1e6) land 0xffffff) in
        (* O_EXCL: never through a file or link someone left under that name *)
        let fd = Unix.openfile tmp [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL; Unix.O_CLOEXEC ] 0o644 in
        match
          Fun.protect ~finally:(fun () -> try Unix.close fd with Unix.Unix_error _ -> ()) (fun () ->
              let head = magic ^ Digestif.SHA256.(to_hex (digest_string payload)) ^ "\n" in
              write_all fd head 0 (String.length head);
              write_all fd payload 0 (String.length payload);
              Unix.fsync fd)
        with
        | () ->
            (try Unix.rename tmp path with e -> remove tmp; raise e);
            (* the rename itself, on file systems that need the directory synced *)
            if posix then
              (try
                 let d = Unix.openfile dir [ Unix.O_RDONLY; Unix.O_CLOEXEC ] 0 in
                 Fun.protect ~finally:(fun () -> try Unix.close d with Unix.Unix_error _ -> ()) (fun () -> Unix.fsync d)
               with Unix.Unix_error _ -> ());
            true
        | exception e -> remove tmp; raise e
      end
    with Unix.Unix_error _ | Sys_error _ -> false
end

let cache_name digest =
  Digestif.SHA256.(to_hex (digest_string ("wasmtime " ^ version ^ " cranelift speed epoch mvp+bulk+multivalue sha256\n" ^ digest))) ^ ".cwasm"
let bytes_digest bytes = Digestif.SHA256.(to_raw_string (digest_string bytes))
let channel_digest ic =
    let buffer = Bytes.create 65536 in
    let rec loop ctx = match input ic buffer 0 (Bytes.length buffer) with
      | 0 -> Digestif.SHA256.(to_raw_string (get ctx))
      | n -> loop (Digestif.SHA256.feed_bytes ctx ~off:0 ~len:n buffer) in
    loop (Digestif.SHA256.init ())

(* native artifacts are a few times their module's size; this bounds what a
   bad file can make the host read *)
let artifact_limit = 1 lsl 30

(* a native artifact this user's earlier run wrote: read whole, its digest
   checked, then handed to wasmtime from memory. One that wasmtime refuses
   anyway (another version or configuration) is removed. *)
let cached dir name =
  match Cache.read_raw ~limit:artifact_limit dir name with
  | None -> None
  | Some b -> (
      match guarded (fun () -> module_deserialize_ b Cache.header) with
      | Ok m -> Some m
      | Error _ -> Cache.remove (Filename.concat dir name); None)

(* ---------- how large a module may be ----------

   Cranelift's time and memory grow faster than a function's size, and a few
   lines of source can stand for a function of many megabytes, so a module is
   measured before Cranelift sees it. Only the section and body lengths are
   read here (they are wasmtime's to validate).

   The largest program there is (the desktop renderer) is a module of 30 MB
   whose largest function is 1.85 MB; the largest of this repository's
   examples, benchmarks and tests is 0.6 MB, its largest function 99 KB. A
   sandbox (Girwasm) has the tighter pair, ten times the second or more. *)
type size_limits = { module_bytes : int; function_bytes : int }
let size_limits = ref { module_bytes = 128 * 1024 * 1024; function_bytes = 8 * 1024 * 1024 }
let sandbox_sizes = { module_bytes = 16 * 1024 * 1024; function_bytes = 1024 * 1024 }
let with_size_limits l f =
  let saved = !size_limits in
  size_limits := l;
  Fun.protect f ~finally:(fun () -> size_limits := saved)

(* (the module's bytes, its largest function's bytes); a malformed module
   measures as what could be read of it, and wasmtime refuses it *)
let sizes (s : string) : int * int =
  let n = String.length s in
  let exception Malformed in
  let pos = ref 8 in
  let leb () =
    let rec go shift acc =
      if !pos >= n || shift > 28 then raise Malformed;
      let b = Char.code s.[!pos] in
      incr pos;
      let acc = acc lor ((b land 127) lsl shift) in
      if b land 128 = 0 then acc else go (shift + 7) acc in
    go 0 0 in
  let largest = ref 0 in
  (try
     while !pos < n do
       let id = Char.code s.[!pos] in
       incr pos;
       let size = leb () in
       let stop = !pos + size in
       if stop > n then raise Malformed;
       if id = 10 then
         for _ = 1 to leb () do
           let body = leb () in
           if !pos + body > stop then raise Malformed;
           largest := max !largest body;
           pos := !pos + body
         done;
       pos := stop
     done
   with Malformed -> ());
  n, !largest

let check_size bytes =
  let total, largest = sizes bytes in
  let { module_bytes; function_bytes } = !size_limits in
  if total > module_bytes then
    Error (Printf.sprintf "the program's Wasm module is %d bytes, and at most %d are compiled: split the program, or keep repeated work in views"
      total module_bytes)
  else if largest > function_bytes then
    Error (Printf.sprintf "one function of the program's Wasm module is %d bytes, and at most %d are compiled: a rule (or fns that call each other several times) stands for more code than that; keep its parts in views"
      largest function_bytes)
  else Ok ()

let module_new bytes = Result.bind (check_size bytes) (fun () -> guarded (fun () -> module_new bytes))

let compile ?cache_dir bytes =
  match cache_dir with
  | None -> module_new bytes
  | Some dir ->
      let name = cache_name (bytes_digest bytes) in
      (match cached dir name with
       | Some m -> Ok m
       | None -> (
           match module_new bytes with
           | Error e -> Error e
           | Ok m ->
               (match module_serialize m with
                | Some art -> ignore (Cache.write dir name art) (* no cache, same module *)
                | None -> ());
               Ok m))

(* Cache hits stream the portable file's digest; the native image is read
   once (and checked, see [Cache]). *)
let compile_channel ?cache_dir ic =
  seek_in ic 0;
  let hit = Option.bind cache_dir (fun dir -> cached dir (cache_name (channel_digest ic))) in
  match hit with
  | Some m -> Ok m
  | None -> seek_in ic 0; compile ?cache_dir (In_channel.input_all ic)

let compile_file ?cache_dir path =
  match In_channel.with_open_bin path (compile_channel ?cache_dir) with
  | r -> r
  | exception Sys_error e -> Error e

let func i name sg = match func_ i name sg with Ok f -> Ok { i; f } | Error e -> Error e

let call { i; f } args = call_ i f args

(* an i32 result that is an address or a size: 0 .. 2^32-1 ([call]
   sign-extends, so an address of 2 GiB or more would read as negative) *)
let call_u32 fn args = match call fn args with Some r -> Some (r land 0xffffffff) | None -> None

let call1_i32 { i; f } x = call1_i32_ i f x
