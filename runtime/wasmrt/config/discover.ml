let write file flags =
  Out_channel.with_open_text file (fun oc ->
    Printf.fprintf oc "(%s)\n" (String.concat " " (List.map (Printf.sprintf "%S") flags)))
let () =
  let dir = Option.value (Sys.getenv_opt "WASMTIME_DIR") ~default:"" in
  if dir = "" then (write "c_flags.sexp" []; write "c_library_flags.sexp" [])
  else begin
    let include_dir = Filename.concat dir "include" in
    let lib_dir = Filename.concat dir "lib" in
    let library = Filename.concat lib_dir
      (if Sys.os_type = "Win32" then "libwasmtime.dll.a" else "libwasmtime.a") in
    if not (Sys.file_exists (Filename.concat include_dir "wasmtime.h") && Sys.file_exists library) then
      failwith ("WASMTIME_DIR does not contain the C API headers and library: " ^ dir);
    write "c_flags.sexp" ["-DHAVE_WASMTIME"; "-I" ^ include_dir];
    write "c_library_flags.sexp"
      (["-L" ^ lib_dir; "-lwasmtime"] @
       if Sys.os_type = "Win32" then []
       else if Sys.file_exists "/System/Library/CoreServices" then ["-lpthread"; "-lm"]
       else ["-lpthread"; "-ldl"; "-lm"])
  end
