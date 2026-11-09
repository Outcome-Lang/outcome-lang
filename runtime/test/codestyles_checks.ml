(* Source policies are evaluated on authored syntax, including code that is
   unused after elaboration. No browser or application host is involved. *)
let fail fmt = Printf.ksprintf (fun s -> failwith ("codestyles: " ^ s)) fmt
let has text part =
  let rec at i = i + String.length part <= String.length text &&
    (String.sub text i (String.length part) = part || at (i + 1)) in at 0
let root = Filename.temp_file "ol-codestyles-" ""
let () = Sys.remove root; Unix.mkdir root 0o700
let path name = Filename.concat root name
let write name text = Out_channel.with_open_bin (path name) (fun out -> output_string out text)
let compile name text = write name text; Elab.compile ~file:(path name) text
let good name text =
  try ignore (compile name text) with Ast.Error (p, m) -> fail "%s: %s: %s" name (Ast.show_pos p) m
let bad ?location name text needle =
  match compile name text with
  | _ -> fail "accepted %s: expected %s" name needle
  | exception Ast.Error (p, message) ->
      if not (has message needle) then fail "expected %s, got %s" needle message;
      Option.iter (fun expected -> if not (has (Ast.show_pos p) expected) then
        fail "expected location %s, got %s" expected (Ast.show_pos p)) location
let header = "use \"std/codestyles.ol\".\n"
let policy = header ^ {|
fn path_depth(f: str) = fold split(f, "/") from 0 with (part, n) => n + 1.
fn copy_file(f: str) = starts_with(f, "copy/en/") && path_depth(f) == 3.
violation(f, l, c, "centralize strings") :-
  source_string(f, l, c, context, value), value != "",
  (context == "expression" || context == "text" || context == "attribute:aria-label"), !copy_file(f).
view labelled(f: str, l: int, c: int)
labelled(f, l, c) :- source_attribute(f, l, c, name, "literal", role), lower(name) == "data-copy", role != "".
violation(f, l, c, "label text elements") :-
  source_element(f, l, c, tag), (lower(tag) == "p" || lower(tag) == "h1" || lower(tag) == "h2"), not labelled(f, l, c).
violation(f, l, c, "copy function name") :-
  source_declaration(f, l, c, "fn", name), copy_file(f), !starts_with(name, "copy_").
|}
let app = {|use "copy/en/settings.ol".
page { <main><h1 data-copy="heading">{copy_title()}</h1></main> }
|}

let () =
  Unix.mkdir (path "copy") 0o700;
  Unix.mkdir (path "copy/en") 0o700;
  Unix.mkdir (path "nested") 0o700;
  good "plain.ol" "page { <p>Unrestricted without a policy</p> }";
  write "codestyles.ol" policy;
  write "copy/en/settings.ol" "fn copy_title() = \"Settings\".";
  good "main.ol" app;
  if not (List.mem (path "codestyles.ol") !Elab.modules_used) then fail "policy is not watched";
  bad "main.ol" "page { <p data-copy=\"body\">Inline text</p> }" "centralize strings";
  bad "main.ol" "fn unused() = \"Still checked\"." "centralize strings";
  bad "main.ol" "page { <p data-copy=\"body\">{if true then \"yes\" else \"no\"}</p> }" "centralize strings";
  bad "main.ol" "page { <input aria-label=\"Name\"> }" "centralize strings";
  bad "main.ol" "page { <p></p> }" "label text elements";
  bad "main.ol" "page { <h2></h2> }" "label text elements";
  bad "main.ol" "page { <H2></H2> }" "label text elements";
  bad "main.ol" "part unused-part() { <p></p> } page { <main></main> }" "label text elements";
  bad "main.ol" "page { <p data-copy></p> }" "label text elements";
  good "main.ol" "page { <p data-copy=\"body\"></p><div></div> }";
  write "misplaced.ol" "fn copy_title() = \"Settings\".";
  bad ~location:"misplaced.ol:1:" "main.ol" "use \"misplaced.ol\"." "centralize strings";
  bad "main.ol" "use \"copy/../misplaced.ol\"." "centralize strings";
  if not Sys.win32 then begin
    Unix.symlink (path "misplaced.ol") (path "copy/en/linked.ol");
    bad "main.ol" "use \"copy/en/linked.ol\"." "centralize strings"
  end;
  Unix.mkdir (path "copy/en/deep") 0o700;
  write "copy/en/deep/settings.ol" "fn copy_title() = \"Wrong directory depth\".";
  bad "main.ol" "use \"copy/en/deep/settings.ol\"." "centralize strings";
  (* The std/ spelling cannot exempt project code reached with .. or a symlink. *)
  Unix.mkdir (path "std") 0o700;
  write "std/codestyles.ol" (Elab.read_text (Filename.concat (Elab.std_dir ()) "codestyles.ol"));
  write "std/helper.ol" "fn library_text() = \"Standard implementation\".";
  let previous_std = !Elab.std_path in
  Fun.protect ~finally:(fun () -> Elab.std_path := previous_std) (fun () ->
    Elab.std_path := Some (path "std");
    good "main.ol" "use \"std/helper.ol\".";
    bad "main.ol" "use \"std/../misplaced.ol\"." "centralize strings");
  write "copy/en/settings.ol" "fn title() = \"Settings\".";
  bad ~location:"settings.ol:1:" "main.ol" "use \"copy/en/settings.ol\"." "copy function name";
  write "copy/en/settings.ol" "fn copy_title() = \"Settings\".";
  good "main.ol" app;
  (* Discovery is relative to the entry point, not the process directory. *)
  good "nested/main.ol" "use \"../copy/en/settings.ol\". page { <h1 data-copy=\"heading\">{copy_title()}</h1> }";
  (* A nearer policy defines a separate project. *)
  write "nested/codestyles.ol" header;
  good "nested/main.ol" "page { <p>Nested project</p> }";
  Sys.remove (path "nested/codestyles.ol");
  (* A worktree boundary prevents accidentally inheriting another checkout. *)
  write "nested/.git" "gitdir: unused";
  good "nested/main.ol" "page { <p>Separate worktree</p> }";
  Sys.remove (path "nested/.git");
  (* Policy edits are never hidden by source/proof cache hits. *)
  write "codestyles.ol" (header ^ "violation(f, 1, 1, \"edited policy\") :- source_file(f).");
  bad "main.ol" app "edited policy";
  write "codestyles.ol" policy;
  good "main.ol" app;
  let old = !Elab.proving in
  Fun.protect ~finally:(fun () -> Elab.proving := old) (fun () ->
    Elab.proving := false;
    bad "main.ol" "page { <p></p> }" "label text elements";
    if !Elab.proving then fail "policy changed the caller's proof mode");
  (* Browser compilation has no filesystem policy discovery. *)
  ignore (Elab.compile ~browser:true ~file:(path "main.ol") "page { <p>Browser buffer</p> }");
  (match Elab.compile ~browser:true ~file:(path "main.ol") "fn broken( =" with
   | _ -> fail "browser accepted malformed source"
   | exception Ast.Error (p, _) ->
       if Ast.file_of p <> None || p.line <> 1 then fail "lost the browser's editor error location");
  write "codestyles.ol" "output violation(file: str, line: int, column: int, message: str)\ninput source_file(n: int)";
  bad "main.ol" app "wrong columns";
  write "codestyles.ol" (header ^ "input unrelated(n: int)");
  bad "main.ol" app "unsupported source input";
  write "codestyles.ol" (header ^ "extern helper = \"python3 unused.py\".");
  bad "main.ol" app "host declarations";
  write "codestyles.ol" (header ^ "state remembered(n: int) { key (). keep. }");
  bad "main.ol" app "cannot declare state";
  write "codestyles.ol" (header ^ "output response(rid: int, status: int, ctype: str, body: str)");
  bad "main.ol" app "only output";
  write "codestyles.ol" (header ^ "violation(\"missing.ol\", 0, 0, \"bad diagnostic\").");
  bad "main.ol" app "must name a source file";
  write "codestyles.ol" policy;
  (* A malformed imported file must name that file, not the entry point. *)
  write "broken.ol" "fn broken( =";
  bad ~location:"broken.ol:" "main.ol" "use \"broken.ol\"." "expected";
  good "main.ol" app;
  print_endline "codestyles: source locations, modules, templates, policy edits, discovery and pure-policy validation passed"
