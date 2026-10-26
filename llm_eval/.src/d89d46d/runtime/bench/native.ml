(* Hand-written OCaml version of bench/app.ol: same state, same HTML, same add. *)

open Benchlib

type todo = { id : int; title : string; is_done : bool }

let escape_into b s =
  String.iter
    (function
      | '<' -> Buffer.add_string b "&lt;"
      | '>' -> Buffer.add_string b "&gt;"
      | '&' -> Buffer.add_string b "&amp;"
      | '"' -> Buffer.add_string b "&quot;"
      | '\'' -> Buffer.add_string b "&#39;"
      | c -> Buffer.add_char b c)
    s

(* Todos are kept sorted by id (ids only grow), matching collect's order. *)
let render b (todos : todo array) len =
  Buffer.clear b;
  Buffer.add_string b "<ul>";
  for i = 0 to len - 1 do
    let t = todos.(i) in
    Buffer.add_string b "<li id=\"t";
    Buffer.add_string b (string_of_int t.id);
    Buffer.add_string b (if t.is_done then "\" class=\"done\">" else "\" class=\"open\">");
    escape_into b t.title;
    Buffer.add_string b "</li>"
  done;
  Buffer.add_string b "</ul>"

let () =
  let n = int_of_string Sys.argv.(1) in
  let todos = ref (Array.init (max 16 (2 * n)) (fun k -> { id = k + 1; title = title (k + 1); is_done = (k + 1) mod 3 = 0 })) in
  let len = ref n in
  let b = Buffer.create 4096 in
  render b !todos !len;
  Printf.printf "ocaml hash N=%d bytes=%d fnv=%016Lx\n" n (Buffer.length b) (fnv (Buffer.contents b));
  let sink = ref 0 in
  measure "ocaml" "GET" n (fun () -> render b !todos !len; sink := !sink + Buffer.length b);
  measure "ocaml" "POST" n (fun () ->
      if !len = Array.length !todos then
        todos := Array.append !todos (Array.make !len { id = 0; title = ""; is_done = false });
      !todos.(!len) <- { id = 1_000_000_000; title = "New item"; is_done = false };
      incr len;
      sink := !sink + !len;
      decr len (* undo, so every sample starts from the same state *));
  ignore (Sys.opaque_identity !sink)
