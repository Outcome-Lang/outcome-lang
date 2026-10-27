(* The C and C++ flags of ol-desktop, for the OS it is built on. *)

let write f items =
  let oc = open_out f in
  output_string oc ("(" ^ String.concat " " (List.map (Printf.sprintf "%S") items) ^ ")\n");
  close_out oc

let pkg_config args =
  let ic = Unix.open_process_in ("pkg-config " ^ args) in
  let s = try input_line ic with End_of_file -> "" in
  ignore (Unix.close_process_in ic);
  List.filter (( <> ) "") (String.split_on_char ' ' s)

let first_line cmd =
  let ic = Unix.open_process_in cmd in
  let s = try input_line ic with End_of_file -> "" in
  ignore (Unix.close_process_in ic);
  String.trim s

(* where MinGW's g++ keeps a library, as a Windows path *)
let cxx_lib f = first_line ("x86_64-w64-mingw32-g++ -print-file-name=" ^ f)
let windows_path p = if p <> "" && p.[0] = '/' then first_line ("cygpath -m " ^ p) else p

let () =
  let cxx = [ "-std=c++17" ] in
  if Sys.os_type = "Win32" then begin
    write "c_flags.sexp" [];
    write "cxx_flags.sexp" (cxx @ [ "-DWEBVIEW_EDGE" ]);
    write "link_flags.sexp"
      (List.concat_map (fun l -> [ "-cclib"; l ])
         [ "-lole32"; "-lshell32"; "-lshlwapi"; "-luser32"; "-lversion"; "-ladvapi32"; "-lcomctl32"; "-lws2_32";
           "-ld2d1"; "-ldwrite"; "-lwindowscodecs"; "-luuid" ]
      (* the C++ runtime in the executable, not beside it (flexlink resolves
         symbols itself, so it gets the archive) *)
      @ List.concat_map (fun l -> [ "-cclib"; l ]) (List.map windows_path [ cxx_lib "libstdc++.a" ])
      @ [ "-cclib"; "-lpthread" ])
  end
  else if Sys.file_exists "/System/Library/CoreServices" then begin
    write "c_flags.sexp" [];
    write "cxx_flags.sexp" (cxx @ [ "-DWEBVIEW_COCOA" ]);
    write "link_flags.sexp"
      (List.concat_map (fun l -> [ "-cclib"; l ]) [ "-lc++"; "-framework"; "WebKit"; "-framework"; "Cocoa" ])
  end
  else begin
    let gtk = "gtk+-3.0 webkit2gtk-4.1" in
    write "c_flags.sexp" [];
    write "cxx_flags.sexp" (cxx @ [ "-DWEBVIEW_GTK" ] @ pkg_config ("--cflags " ^ gtk));
    write "link_flags.sexp"
      (List.concat_map (fun l -> [ "-cclib"; l ]) ([ "-lstdc++"; "-lutil"; "-lpthread" ] @ pkg_config ("--libs " ^ gtk)))
  end
