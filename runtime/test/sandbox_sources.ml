(* What a sandboxed compile reads: the entry program's directory, std/, and a source
   policy only when the operator names it. The program's own paths (absolute, with ..,
   or through a symbolic link) reach nothing else, and the error says nothing of what
   is there. *)
let fail fmt = Printf.ksprintf (fun s -> failwith ("sandbox sources: " ^ s)) fmt

let has text part =
  let rec at i = i + String.length part <= String.length text && (String.sub text i (String.length part) = part || at (i + 1)) in
  at 0

let root = Filename.temp_file "ol-sandbox-sources-" ""
let () = Sys.remove root; Unix.mkdir root 0o700
let path name = Filename.concat root name
let write name text = Out_channel.with_open_bin (path name) (fun out -> output_string out text)

let compile ?(sandbox = true) name text =
  write name text;
  Elab.sandbox := sandbox;
  Fun.protect ~finally:(fun () -> Elab.sandbox := false) (fun () -> Elab.compile ~file:(path name) text)

let good ?sandbox what name text =
  match compile ?sandbox name text with
  | p -> p
  | exception Ast.Error (p, m) -> fail "%s: %s: %s" what (Ast.show_pos p) m

let refused what name text needle =
  match compile name text with
  | _ -> fail "%s: compiles" what
  | exception Ast.Error (_, m) ->
      if not (has m needle) then fail "%s: expected %S, got %s" what needle m;
      if has m "hunter2" || (has m root && not (has text root)) then fail "%s: the error shows a file or path outside the program's directory: %s" what m

let () =
  Unix.mkdir (path "app") 0o700;
  Unix.mkdir (path "app/web") 0o700;
  Unix.mkdir (path "other") 0o700;
  write "app/util.ol" "fn twice(x: int) = x * 2.";
  write "app/shared.ol" "use \"util.ol\".\nfn four(x: int) = twice(twice(x)).";
  write "other/lib.ol" "fn theirs(x: int) = x.";
  write "other/secret.txt" "hunter2 = 1";
  let uses f = Printf.sprintf "use %S.\n" f in
  let no = "a sandboxed program uses modules under its own directory" in
  ignore (good "modules beside the program, and std/" "app/main.ol" (uses "shared.ol" ^ uses "std/lists.ol" ^ "view v(x: int)\nv(four(2)).\n"));
  ignore (good "a path with .. that stays inside" "app/main.ol" (uses "web/../shared.ol"));
  refused "a module above the program" "app/main.ol" (uses "../other/lib.ol") no;
  refused "a file that is no module" "app/main.ol" (uses "../other/secret.txt") no;
  refused "a file that is not there" "app/main.ol" (uses "../other/none.ol") no;
  refused "an absolute path" "app/main.ol" (uses (path "other/lib.ol")) no;
  refused "std/ and .." "app/main.ol" (uses "std/../dune-project") no;
  refused "an instance" "app/main.ol" (Printf.sprintf "use %S as o.\n" "../other/lib.ol") no;
  refused "a directory" "app/main.ol" (uses "web") no;
  if not Sys.win32 then begin
    Unix.symlink (path "other/secret.txt") (path "app/link.ol");
    refused "a symbolic link out of the directory" "app/main.ol" (uses "link.ol") no;
    Unix.symlink (path "other") (path "app/there");
    refused "a file under a linked directory" "app/main.ol" (uses "there/lib.ol") no;
    Unix.symlink (path "app/util.ol") (path "app/inside.ol");
    ignore (good "a symbolic link inside the directory" "app/main.ol" (uses "inside.ol"))
  end;
  ignore (good ~sandbox:false "outside a sandbox, any module" "app/main.ol" (uses "../other/lib.ol"));
  (* the client *)
  let serves f = Printf.sprintf "serve client %S.\nfrom client hi(x: int).\nview v(x: int)\nv(x) :- hi(_, _, x).\n" f in
  refused "a client above the program" "app/main.ol" (serves "../other/lib.ol") "under its own directory";
  write "app/web/client.ol" "";
  (match compile "app/main.ol" (serves "web/client.ol") with
   | _ -> ()
   | exception Ast.Error (_, m) -> fail "a client inside: %s" m);
  Elab.sandbox_dir := Some (path "app");
  ignore (good "a client's modules are the server's" "app/web/client.ol" (uses "../shared.ol"));
  refused "but no further" "app/web/client.ol" (uses "../../other/lib.ol") no;
  Elab.sandbox_dir := None;
  (* A policy compiles outside the sandbox, so one that came with the program is not run *)
  let policy = "use \"std/codestyles.ol\".\nviolation(f, 1, 1, \"policy ran\") :- source_file(f).\n" in
  let plain = "view v(x: int)\nv(1).\n" in
  let runs what expected f =
    match f () with
    | (p : Elab.program) -> if expected || p.source_policies <> [] then fail "%s: the policy %s" what (if expected then "did not run" else "ran")
    | exception Ast.Error (_, m) -> if not (expected && has m "policy ran") then fail "%s: %s" what m
  in
  write "app/codestyles.ol" policy;
  runs "a policy beside a sandboxed program" false (fun () -> compile "app/main.ol" plain);
  runs "a policy beside a program" true (fun () -> compile ~sandbox:false "app/main.ol" plain);
  write "app/codestyles.ol" (uses "../other/secret.txt");
  runs "a policy that names another file" false (fun () -> compile "app/main.ol" plain);
  Sys.remove (path "app/codestyles.ol");
  write "other/policy.ol"
    "use \"std/codestyles.ol\".\nviolation(f, 1, 1, \"policy ran\") :- source_file(f), f == \"shared.ol\".\n";
  Unix.putenv "OL_CODESTYLES" (path "other/policy.ol");
  runs "the operator's policy" true (fun () -> compile "app/main.ol" (uses "shared.ol"));
  runs "the operator's policy, met" false (fun () ->
      { (compile "app/main.ol" plain) with source_policies = [] });
  refused "a module above the program, with the operator's policy" "app/main.ol" (uses "../other/secret.txt") no;
  Proofcache.admitted := Some [];
  runs "loading what was admitted under it" false (fun () -> compile "app/main.ol" (uses "shared.ol"));
  Proofcache.admitted := None;
  Unix.putenv "OL_CODESTYLES" (path "other/gone.ol");
  (match compile "app/main.ol" plain with
   | _ -> fail "an operator's policy that is not there: compiles"
   | exception Ast.Error (_, m) -> if not (has m "no source policy") then fail "an operator's policy that is not there: %s" m);
  print_endline "sandbox sources: modules and clients stay under the program's directory; a found source policy is not run"
