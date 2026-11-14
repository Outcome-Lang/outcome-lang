(* Native embedding of a terminal program's page. Its emulator and HTML
   remain OL; this adapter only scopes node identities and routes keys. *)
module C = Oc_core

let mounts page =
  List.filter_map
    (function
      (* (<Terminal pty={id}>, kept as it is for a host that draws the typed tags) *)
      | "pattr", [ C.VStr k; C.VInt y; C.VStr ("data-term" | "pty"); C.VStr s ] ->
          Option.map (fun id -> ((k, y), id)) (int_of_string_opt s)
      | _ -> None)
    page

let embed ((host, key), id) page =
  let prefix = Printf.sprintf "\030term:%d:%s:%s:%d:" (String.length host) host (Z.to_string key) id in
  let kind k = C.VStr (prefix ^ k) in
  List.filter_map
    (function
      | "node", [ C.VStr k; y; C.VStr parent; py; order; tag ] ->
          let parent, py = if parent = "root" && py = C.VInt Z.zero then (C.VStr host, C.VInt key) else (kind parent, py) in
          Some ("pnode", [ kind k; y; parent; py; order; tag ])
      | "text", [ C.VStr k; y; text ] -> Some ("ptext", [ kind k; y; text ])
      | "attr", [ C.VStr k; y; name; value ] -> Some ("pattr", [ kind k; y; name; value ])
      | _ -> None)
    page

let key combo =
  let rec modifiers mods s =
    let take p bit =
      if String.starts_with ~prefix:p s then
        Some (modifiers (mods lor bit) (String.sub s (String.length p) (String.length s - String.length p)))
      else None in
    match take "mod+" 4 with Some v -> v | None ->
    match take "alt+" 2 with Some v -> v | None ->
    match take "shift+" 1 with Some v -> v | None -> (mods, s)
  in
  let mods, k = modifiers 0 combo in
  let name = match k with
    | "enter" -> "Enter" | "backspace" -> "Backspace" | "tab" -> "Tab" | "escape" -> "Escape"
    | "arrowup" -> "ArrowUp" | "arrowdown" -> "ArrowDown" | "arrowleft" -> "ArrowLeft" | "arrowright" -> "ArrowRight"
    | "home" -> "Home" | "end" -> "End" | "insert" -> "Insert" | "delete" -> "Delete"
    | "pageup" -> "PageUp" | "pagedown" -> "PageDown" | "space" -> " "
    | _ when String.length k > 1 && k.[0] = 'f' -> String.uppercase_ascii k
    | _ -> k in
  let text = if String.length name = 1 then name else "" in
  [ C.VStr name; C.VInt (Z.of_int mods); C.VStr text ]
