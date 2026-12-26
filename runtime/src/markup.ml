(* What a sandboxed program's own HTML, XML or SVG may not have.

   The sandbox's Content-Security-Policy keeps a page's fetches, frames,
   forms and scripts to this server, but no directive governs a refresh
   (<meta http-equiv=refresh> navigates the page by itself), nor the
   connections <link rel=preconnect> and rel=dns-prefetch open, and either can
   carry what the program knows in a host's name or a URL. So the markup is
   read here as a browser reads it, and refused if it has one.

   A start tag begins at a "<" and a name wherever it is, so every such place
   is read as one: also those a browser would take for text (in a comment, in
   an attribute's value). Text a program escapes has no "<". *)

let is_space c = c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\012'

exception Refused of string

(* the attributes of the start tag whose name ends at [i], as HTML reads them
   (Tokenization, 13.2.5.32 on); XML's are among them. Values as written, with
   their character references. *)
let attributes s i ~step ~f =
  let n = String.length s in
  let rec until p j = if j < n && not (p s.[j]) then (step (); until p (j + 1)) else j in
  let rec go i =
    let i = until (fun c -> not (is_space c || c = '/')) i in
    if i < n && s.[i] <> '>' then begin
      (* a leading = belongs to the name *)
      let e = until (fun c -> is_space c || c = '/' || c = '>' || c = '=') (i + 1) in
      let name = String.lowercase_ascii (String.sub s i (e - i)) in
      let v = until (fun c -> not (is_space c)) e in
      if v < n && s.[v] = '=' then begin
        let v = until (fun c -> not (is_space c)) (v + 1) in
        if v >= n then f name ""
        else
          match s.[v] with
          | ('"' | '\'') as q ->
              let e = until (( = ) q) (v + 1) in
              f name (String.sub s (v + 1) (e - v - 1));
              go (e + 1)
          | '>' -> f name ""
          | _ ->
              let e = until (fun c -> is_space c || c = '>') v in
              f name (String.sub s v (e - v));
              go e
      end
      else (f name ""; go v)
    end
  in
  go i

(* [local_url]: a URL that leads back to this server (Server.local_url) *)
let check ~xml ~local_url s : (unit, string) result =
  let n = String.length s in
  (* a tag inside a tag's text is read more than once: a page nested so deep
     that this takes long is refused, not read *)
  let left = ref ((8 * n) + 1024) in
  let step () = decr left; if !left < 0 then raise (Refused "markup with too many tags inside tags") in
  let lower i k = String.lowercase_ascii (String.sub s i (min k (n - i))) in
  let tag i =
    (* [i]: after the "<" *)
    let rec name_end j = if j < n && not (is_space s.[j] || s.[j] = '/' || s.[j] = '>') then (step (); name_end (j + 1)) else j in
    let e = name_end i in
    let name = String.lowercase_ascii (String.sub s i (e - i)) in
    (* XML: the name after its namespace's prefix *)
    let local = match String.rindex_opt name ':' with Some k -> String.sub name (k + 1) (String.length name - k - 1) | None -> name in
    attributes s e ~step ~f:(fun a v ->
        let a = match String.rindex_opt a ':' with Some k when xml -> String.sub a (k + 1) (String.length a - k - 1) | _ -> a in
        if a = "srcdoc" then raise (Refused "a page inside an attribute (srcdoc)");
        if a = "http-equiv"
           && not (List.mem (String.lowercase_ascii (String.trim v)) [ "content-type"; "content-security-policy"; "x-ua-compatible" ])
        then raise (Refused (Printf.sprintf "http-equiv=%S" v));
        if a = "href" && local = "link" then begin
          (* a character reference before the query could spell a host *)
          let path = match String.index_opt v '?' with Some k -> String.sub v 0 k | None -> v in
          if String.contains path '&' || not (local_url path) then raise (Refused (Printf.sprintf "a <link> to %S" v))
        end)
  in
  let rec go i =
    match String.index_from_opt s i '<' with
    | None -> ()
    | Some i ->
        let i = i + 1 in
        if i < n then begin
          (match s.[i] with
           | 'a' .. 'z' | 'A' .. 'Z' -> tag i
           | c when xml && (c = '_' || c >= '\x80') -> tag i
           (* an entity can stand for any markup, and a style sheet can make any *)
           | '!' when xml && lower i 7 = "!entity" -> raise (Refused "an entity declaration")
           | '?' when xml && String.starts_with ~prefix:"?xml-stylesheet" (lower i 16) -> raise (Refused "a style sheet instruction")
           | _ -> ());
          go i
        end
  in
  try Ok (go 0) with Refused what -> Error what
