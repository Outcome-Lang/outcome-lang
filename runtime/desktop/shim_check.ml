(* The desktop host's natives, checked without the windows (dune test):
   the same checks as `ol-desktop --selftest`. *)

let () =
  if Array.mem "--shim-helper" Sys.argv then Ol_shim.Shim_selftest.helper ();
  exit (Ol_shim.Shim_selftest.run ())
