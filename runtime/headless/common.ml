(* Small, bounded native I/O helpers. No scheduling or permission policy. *)
type json = Yojson.Basic.t
let json = Yojson.Basic.to_string
let parse = Yojson.Basic.from_string
let obj xs : json = `Assoc xs
let arr xs : json = `List xs
let str s : json = `String s
let num n : json = `Int n
let bool b : json = `Bool b
let get key = function `Assoc xs -> (match List.assoc_opt key xs with Some v -> v | None -> `Null) | _ -> `Null
let text = function `String s -> s | _ -> invalid_arg "expected string"
let integer = function `Int n -> n | _ -> invalid_arg "expected integer"
let boolean = function `Bool b -> b | _ -> invalid_arg "expected boolean"
let list = function `List xs -> xs | _ -> invalid_arg "expected array"
let optional key fallback f j = match get key j with `Null -> fallback | v -> f v
let check b msg = if not b then invalid_arg msg
let cap n s = check (String.length s <= n) "byte limit"; s
let truncate n s =
  if String.length s <= n then s else
  let k = ref n in
  while !k > 0 && Char.code s.[!k] land 0xc0 = 0x80 do decr k done;
  String.sub s 0 !k
let read_file ?(limit=1048576) path =
  let ch = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr ch) (fun () ->
    let b = Buffer.create (min limit 4096) and chunk = Bytes.create 4096 in
    let rec loop () =
      let n = input ch chunk 0 (min 4096 (limit + 1 - Buffer.length b)) in
      if n > 0 then (Buffer.add_subbytes b chunk 0 n; check (Buffer.length b <= limit) "file byte limit"; loop ())
    in loop (); Buffer.contents b)
let read_json ?(limit=1048576) path = parse (read_file ~limit path)
let rec mkdir path =
  if not (Sys.file_exists path) then (mkdir (Filename.dirname path); Unix.mkdir path 0o700)
let write_file path data =
  let fd = Unix.openfile path [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC; Unix.O_CLOEXEC] 0o600 in
  let ch = Unix.out_channel_of_descr fd in
  Fun.protect ~finally:(fun () -> close_out_noerr ch) (fun () ->
    output_string ch data; flush ch; Unix.fsync fd)
let sha s = Digestif.SHA256.(to_hex (digest_string s))
let utf8_lossy s =
  if String.is_valid_utf_8 s then s else
  let b=Buffer.create(String.length s) in
  let rec loop i = if i<String.length s then (
    let d=String.get_utf_8_uchar s i in Buffer.add_utf_8_uchar b (Uchar.utf_decode_uchar d);
    loop(i+Uchar.utf_decode_length d))
  in loop 0;Buffer.contents b

let safe_output s =
  let s=utf8_lossy s in
  let rec loop i = if i<String.length s then (
    let d=String.get_utf_8_uchar s i in
    let n=Uchar.to_int(Uchar.utf_decode_uchar d) and width=Uchar.utf_decode_length d in
    if n=10 || n=9 || n>=32 && (n<127 || n>159) then output_substring stdout s i width;
    loop(i+width))
  in loop 0;flush stdout
let env name fallback = match Sys.getenv_opt name with Some x -> x | None -> fallback
let protect f finally = Fun.protect ~finally f
let exists path = try ignore (Unix.lstat path); true with Unix.Unix_error(Unix.ENOENT,_,_) -> false
let entries path f =
  let d = Unix.opendir path in
  protect (fun () -> try while true do let s=Unix.readdir d in if s<>"." && s<>".." then f s done with End_of_file -> ()) (fun () -> Unix.closedir d)
