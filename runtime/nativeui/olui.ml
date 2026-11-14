(* olui: a page of typed tags in a window this program draws itself.

     olui PAGE.ol [--size WxH] [--screenshot OUT.png] [--click KIND:KEY]... [--scroll KIND:KEY:PX]...
                  [--type TEXT]... [--key COMBO]... [--move X,Y]...

   PAGE.ol is a client program whose page is written in typed tags
   (runtime/lang/uitags.ml). It is compiled with the tags kept as they are
   (Uitags.native); Nui (nui.ml) lays the page out and makes the display list,
   which the desktop host's window code draws (olr_win.cpp: Direct2D and
   DirectWrite). There is no web view and no HTML.

   Messages to a server go nowhere (so far this shows pages that keep their
   own state). With --screenshot nothing is shown: the page after the steps
   (in the order written) is written as a PNG. *)

module C = Oc_core

external nw_create : int -> string -> bool -> unit = "ol_nw_create"
external nw_size : int -> int * int = "ol_nw_size"
external nw_paint : int -> string -> unit = "ol_nw_paint"
external nw_measure : int -> string -> int = "ol_nw_measure"
external nw_cursor : int -> string -> unit = "ol_nw_cursor"
external nw_window : int -> string -> unit = "ol_nw_window"
external nw_regions : int -> string -> unit = "ol_nw_regions"
external nw_popup : int -> int -> int -> string -> unit = "ol_nw_popup"
external nw_set_clipboard : string -> unit = "ol_nw_set_clipboard"
external nw_web : int -> string -> string -> string -> unit = "ol_nw_web"
external nw_web_keep : int -> string -> unit = "ol_nw_web_keep"
external nw_screenshot : string -> int -> int -> string -> bool = "ol_nw_screenshot"
external wv_run : unit -> unit = "ol_wv_run"
external clock : unit -> float = "ol_clock"

let trace = Sys.getenv_opt "OL_UI_TRACE" <> None

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let rec opts name = function a :: v :: r when a = name -> v :: opts name r | _ :: r -> opts name r | [] -> [] in
  let file =
    match args with
    | f :: _ when String.length f > 0 && f.[0] <> '-' -> f
    | _ ->
        prerr_endline "usage: olui PAGE.ol [--size WxH] [--screenshot OUT.png] [--click KIND:KEY] [--scroll KIND:KEY:PX] [--type TEXT] [--key COMBO] [--move X,Y]";
        exit 2
  in
  Uitags.native := true;
  let p = try Elab.compile ~file (read_file file) with Ast.Error (pos, m) -> prerr_endline (Ast.show_pos pos ^ ": " ^ m); exit 1 in
  let state = ref p.Elab.init and page = ref [] and rid = ref 0 in
  let size = ref (match opts "--size" args with s :: _ -> Scanf.sscanf s "%dx%d" (fun w h -> (w, h)) | [] -> (1100, 720)) in
  let u = Nui.create ~measure:nw_measure in
  u.Nui.set_clipboard <- nw_set_clipboard;
  let tick (inputs : C.fact list) =
    let t0 = clock () in
    (match C.tick 100_000_000 p.Elab.prog !state (C.add_facts inputs []) with
     | Some (state', out) ->
         state := state';
         page := List.filter (fun (r, _) -> r = "node" || r = "attr" || r = "text") out
     | None -> prerr_endline "olui: the tick did not finish");
    if trace then Printf.printf "tick %.1f ms\n%!" ((clock () -. t0) *. 1000.)
  in
  (* an event of the app's: its tick makes the next state; the page of that state is the next tick's *)
  let app (facts : (string * C.value list) list) =
    incr rid;
    let r = C.VInt (Zint.z_of_int !rid) in
    tick (List.map (fun (name, vs) -> (Lexer.intern name, r :: vs)) facts);
    tick []
  in
  (* one draw after some events; what the app hears of them is ticked, and the page drawn again *)
  let rec draw ?(depth = 0) events : string * C.fact list =
    let t0 = clock () in
    let ops, out = Nui.draw u ~size:!size ~page:!page ~events in
    if trace then Printf.printf "draw %.1f ms (%d operations)\n%!" ((clock () -. t0) *. 1000.) (List.length ops);
    let one name = List.filter_map (fun (r, vs) -> if r = name then Some vs else None) out in
    let heard =
      (match one "app_click" with vs :: _ -> [ [ ("click", vs) ] ] | [] -> [])
      @ (match one "app_submitted" with vs :: _ -> [ ("submitted", vs) :: List.map (fun f -> ("field", f)) (one "app_field") ] | [] -> [])
      @ (match (one "app_edited", one "app_keydown") with vs :: _, [] -> [ [ ("edited", vs) ] ] | _ -> [])
      @ match one "app_keydown" with
        | vs :: _ -> [ ("keydown", vs) :: (match one "app_edited" with e :: _ -> [ ("edited", e) ] | [] -> []) ]
        | [] -> []
    in
    if heard <> [] && depth < 3 then begin
      List.iter app heard;
      let ops', out' = draw ~depth:(depth + 1) [] in
      (* (where things are is what the last draw says) *)
      let placed (r, _) = List.mem r [ "web_geo"; "widget_geo"; "widget_cell"; "drag_area"; "no_drag"; "cursor" ] in
      (ops', List.filter (fun f -> not (placed f)) out @ out')
    end
    else (String.concat "\n" ops, out)
  in
  tick [];
  match opts "--screenshot" args with
  | out :: _ ->
      ignore (draw []);
      let find kind key = Hashtbl.find_opt u.Nui.by_id (kind, key) in
      let center (n : Nui.node) = (int_of_float (n.Nui.x +. (n.Nui.w /. 2.)), int_of_float (n.Nui.y +. (n.Nui.h /. 2.))) in
      let rec steps = function
        | a :: v :: r when List.mem a [ "--click"; "--scroll"; "--type"; "--key"; "--move" ] ->
            (match (a, String.split_on_char ':' v) with
             | "--click", [ kind; key ] -> (
                 match find kind key with
                 | Some n ->
                     let x, y = center n in
                     ignore (draw [ Nui.Move (x, y); Nui.Press (x, y) ]);
                     ignore (draw [ Nui.Release (x, y) ])
                 | None -> Printf.eprintf "olui: nothing called %s is on the page\n" v)
             | "--scroll", [ kind; key; px ] ->
                 Hashtbl.replace u.Nui.scrolled (kind, key) (0., float_of_string px);
                 ignore (draw [])
             | "--type", _ -> ignore (draw [ Nui.Typed v ])
             | "--key", _ -> ignore (draw [ Nui.Key v ])
             | "--move", _ -> Scanf.sscanf v "%d,%d" (fun x y -> ignore (draw [ Nui.Move (x, y) ]))
             | _ -> Printf.eprintf "olui: cannot read the step %s %s\n" a v);
            steps r
        | _ :: r -> steps r
        | [] -> ()
      in
      steps args;
      let ops, _ = draw [] in
      let w, h = !size in
      if not (nw_screenshot ops w h out) then (prerr_endline "olui: could not write the picture"; exit 1)
  | [] ->
      let wid = 1 in
      let show events =
        let ops, out = draw events in
        nw_paint wid ops;
        List.iter
          (fun ((r, vs) : C.fact) ->
            match (r, vs) with
            | "cursor", [ C.VStr c ] -> nw_cursor wid c
            | "win_action", [ C.VStr a ] -> nw_window wid a
            | "select_menu", [ C.VInt x; C.VInt y; C.VStr items ] -> nw_popup wid (Zint.int_of_z x) (Zint.int_of_z y) items
            | _ -> ())
          out;
        (* each <Web>: the system's web view in its box, hidden while a dialog or menu is up *)
        let covered = List.exists (fun ((n : Nui.node), _) -> Nui.on_top n) u.Nui.painted in
        let webs =
          List.filter_map
            (fun ((r, vs) : C.fact) ->
              match (r, vs) with
              | "web_geo", [ C.VStr k; C.VInt key; C.VInt x; C.VInt y; C.VInt w; C.VInt h; C.VStr src ] ->
                  let id = k ^ ":" ^ Big_int_Z.string_of_big_int key in
                  let i = Zint.int_of_z in
                  nw_web wid id (if covered then "0 0 0 0" else Printf.sprintf "%d %d %d %d" (i x) (i y) (i w) (i h)) src;
                  Some id
              | _ -> None)
            out
        in
        nw_web_keep wid (String.concat "|" webs |> String.split_on_char '|' |> String.concat (String.make 1 (Char.chr 10)));
        nw_regions wid
          (String.concat "\n"
             (List.filter_map
                (fun ((r, vs) : C.fact) ->
                  let nums () = List.map (function C.VInt z -> Big_int_Z.string_of_big_int z | _ -> "0") vs in
                  match r with
                  | "drag_area" -> Some (String.concat " " ("D" :: nums ()))
                  | "no_drag" -> Some (String.concat " " ("N" :: nums ()))
                  | _ -> None)
                out))
      in
      Callback.register "ol_nw_event" (fun (_ : int) (kind : int) (a : int) (b : int) (c : int) (s : string) ->
          try
            match kind with
            | 1 -> show [ Nui.Move (a, b) ]
            | 2 -> show [ Nui.Press (a, b) ]
            | 3 -> show [ Nui.Release (a, b) ]
            | 4 -> show [ Nui.Wheel (a, b, c) ]
            | 5 -> show [ Nui.Leave ]
            | 6 -> show [ Nui.Typed s ]
            | 15 -> show [ Nui.Paste s ]
            | 7 -> show [ Nui.Key s ]
            | 9 -> show [ Nui.Double (a, b) ]
            | 14 -> ( match String.split_on_char '\t' s with k :: key :: v -> show [ Nui.Pick (k, key, String.concat "\t" v) ] | _ -> ())
            | 8 ->
                size := (a, b);
                show []
            | _ -> ()
          with e -> prerr_endline ("olui: " ^ Printexc.to_string e));
      nw_create wid (Filename.remove_extension (Filename.basename file)) false;
      size := nw_size wid;
      show [];
      wv_run ()
