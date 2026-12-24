(* Unit checks for native TLS wrapper hardening (runtime/src/ol_tls.c & ol_tls.ml):
   1. Out-of-bounds slices passed to Ol_tls.feed / Ol_tls.write_raw raise Invalid_argument.
   2. Ol_tls.encrypt fails closed (raises Failure) rather than silently truncating
      when OpenSSL cannot accept plaintext (e.g. Want_io before handshake completion). *)

let expect_invalid_arg label f =
  match f () with
  | exception Invalid_argument _ -> ()
  | _ -> failwith ("expected Invalid_argument for " ^ label)

let expect_failure label f =
  match f () with
  | exception Failure _ -> ()
  | _ -> failwith ("expected Failure for " ^ label)

let has_openssl () =
  let devnull = if Sys.win32 then "NUL" else "/dev/null" in
  Sys.command (Printf.sprintf "openssl version >%s 2>&1" devnull) = 0

let () =
  if not (Olc.Ol_tls.available ()) then
    print_endline "tls_checks: OpenSSL 3 library unavailable, skipped"
  else if not (has_openssl ()) then
    print_endline "tls_checks: openssl CLI unavailable, skipped"
  else begin
    let tmp = Filename.get_temp_dir_name () in
    let pid = Unix.getpid () in
    let cert = Filename.concat tmp (Printf.sprintf "ol_tls_check_%d.crt" pid) in
    let key = Filename.concat tmp (Printf.sprintf "ol_tls_check_%d.key" pid) in
    let cleanup () =
      (try Sys.remove cert with Sys_error _ -> ());
      (try Sys.remove key with Sys_error _ -> ())
    in
    Fun.protect ~finally:cleanup (fun () ->
      let devnull = if Sys.win32 then "NUL" else "/dev/null" in
      let cmd =
        Printf.sprintf
          "openssl req -x509 -newkey rsa:2048 -nodes -keyout %s -out %s -days 1 -subj /CN=localhost >%s 2>&1"
          (Filename.quote key) (Filename.quote cert) devnull
      in
      if Sys.command cmd <> 0 then failwith "failed to generate self-signed test certificate";
      let ctx = Olc.Ol_tls.create_ctx ~cert ~key in
      let conn = Olc.Ol_tls.create_conn ctx in
      let buf = Bytes.of_string "abcd" in
      expect_invalid_arg "feed negative off" (fun () -> Olc.Ol_tls.feed conn buf (-1) 1);
      expect_invalid_arg "feed negative len" (fun () -> Olc.Ol_tls.feed conn buf 0 (-1));
      expect_invalid_arg "feed off past end" (fun () -> Olc.Ol_tls.feed conn buf 5 0);
      expect_invalid_arg "feed off+len past end" (fun () -> Olc.Ol_tls.feed conn buf 2 3);
      expect_invalid_arg "write_raw negative off" (fun () -> ignore (Olc.Ol_tls.write_raw conn "abcd" (-1) 1));
      expect_invalid_arg "write_raw negative len" (fun () -> ignore (Olc.Ol_tls.write_raw conn "abcd" 0 (-1)));
      expect_invalid_arg "write_raw off past end" (fun () -> ignore (Olc.Ol_tls.write_raw conn "abcd" 5 0));
      expect_invalid_arg "write_raw off+len past end" (fun () -> ignore (Olc.Ol_tls.write_raw conn "abcd" 3 2));
      (* Before TLS handshake completes, SSL_write returns Want_io (-1).
         Ol_tls.encrypt MUST raise Failure rather than returning truncated ciphertext. *)
      expect_failure "encrypt before handshake" (fun () -> ignore (Olc.Ol_tls.encrypt conn "hello world"));
      assert (Olc.Ol_tls.take_out conn = "");
      print_endline "tls_checks: ok")
  end
