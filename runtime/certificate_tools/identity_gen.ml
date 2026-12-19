(* Stable identity for the certificate verifier's semantics, independent of
   build path, OS line endings, executable format, or Python availability.
   Produces the exact same SHA-256 digest as the former identity.py script. *)

let normalize_lf s =
  let n = String.length s in
  let b = Buffer.create n in
  let i = ref 0 in
  while !i < n do
    if s.[!i] = '\r' && !i + 1 < n && s.[!i + 1] = '\n' then (
      Buffer.add_char b '\n';
      i := !i + 2)
    else (
      Buffer.add_char b s.[!i];
      incr i)
  done;
  Buffer.contents b

let read_bytes path =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr ic) (fun () ->
    really_input_string ic (in_channel_length ic))

let be64 n =
  let b = Bytes.create 8 in
  let v = ref (Int64.of_int n) in
  for i = 7 downto 0 do
    Bytes.set b i (Char.chr (Int64.to_int (Int64.logand !v 0xffL)));
    v := Int64.shift_right_logical !v 8
  done;
  Bytes.unsafe_to_string b

let () =
  let ctx = ref (Digestif.SHA256.init ()) in
  ctx := Digestif.SHA256.feed_string !ctx "outcome-artifact-verifier-v1\000";
  for i = 1 to Array.length Sys.argv - 1 do
    let data = normalize_lf (read_bytes Sys.argv.(i)) in
    ctx := Digestif.SHA256.feed_string !ctx (be64 (String.length data));
    ctx := Digestif.SHA256.feed_string !ctx data
  done;
  let hex = Digestif.SHA256.to_hex (Digestif.SHA256.get !ctx) in
  Printf.printf "let value = %S\n" hex
