(* vt.ml: a terminal's screen, from what its process prints (ol-desktop
   --native draws terminals with it, where a page in the web view has
   xterm.js).

   A VT100/xterm subset: printable text (UTF-8), CR, LF, BS, TAB; cursor
   movement, erasing, inserting and deleting lines and characters, scroll
   regions, the alternate screen, SGR colors (16, 256 and true colors, bold,
   inverse); OSC sequences and anything else are read and dropped. Trusted,
   like the widget it stands in for: it only turns bytes into a screen. *)

type cell = { mutable ch : string; mutable fg : int; mutable bg : int; mutable bold : bool }

(* colors: -1 the default; 0..255 the palette; 0x1000000 + rgb a true color *)
type t = {
  mutable cols : int;
  mutable rows : int;
  mutable grid : cell array array;
  mutable saved_main : cell array array option; (* the main screen, while the alternate one is shown *)
  mutable cx : int;
  mutable cy : int;
  mutable wrap_next : bool;
  mutable fg : int;
  mutable bg : int;
  mutable bold : bool;
  mutable inverse : bool;
  mutable top : int;
  mutable bottom : int;
  mutable save : int * int;
  mutable cursor_on : bool;
  mutable app_keys : bool; (* application cursor keys (DECCKM) *)
  mutable state : int; (* 0 text, 1 ESC, 2 CSI, 3 OSC, 4 OSC after ESC, 5 one more byte (charset) *)
  params : Buffer.t;
  utf : Buffer.t;
  mutable utf_left : int;
  mutable changed : bool;
  history : cell array Queue.t; (* rows scrolled off the top of the main screen, oldest first *)
  mutable back : int; (* rows of history shown above the screen (the wheel) *)
}

let blank () = { ch = " "; fg = -1; bg = -1; bold = false }
let line cols = Array.init cols (fun _ -> blank ())

let create cols rows =
  { cols; rows; grid = Array.init rows (fun _ -> line cols); saved_main = None; cx = 0; cy = 0; wrap_next = false;
    fg = -1; bg = -1; bold = false; inverse = false; top = 0; bottom = rows - 1; save = (0, 0); cursor_on = true;
    app_keys = false; state = 0; params = Buffer.create 32; utf = Buffer.create 4; utf_left = 0; changed = true;
    history = Queue.create (); back = 0 }

let clamp lo hi v = max lo (min hi v)

let resize t cols rows =
  let cols = max 2 cols and rows = max 1 rows in
  if cols <> t.cols || rows <> t.rows then begin
    (* the screen stays where it is (as the process's pseudo-console keeps
       it), unless the cursor would fall below it: then the top rows go *)
    let shift = max 0 (t.cy - rows + 1) in
    let fit g = Array.init rows (fun r -> Array.init cols (fun c ->
      let r0 = r + shift in
      if r0 < t.rows && c < t.cols then g.(r0).(c) else blank ())) in
    let g = fit t.grid in
    t.saved_main <- Option.map fit t.saved_main;
    t.save <- (let x, y = t.save in (clamp 0 (cols - 1) x, clamp 0 (rows - 1) (y - shift)));
    t.cy <- clamp 0 (rows - 1) (t.cy - shift);
    t.grid <- g;
    t.cols <- cols;
    t.rows <- rows;
    t.top <- 0;
    t.bottom <- rows - 1;
    t.cx <- clamp 0 (cols - 1) t.cx;
    t.changed <- true
  end

let history_max = 5000

let scroll_up t n =
  for _ = 1 to n do
    if t.top = 0 && t.saved_main = None then begin
      Queue.add t.grid.(0) t.history;
      if Queue.length t.history > history_max then ignore (Queue.pop t.history)
    end;
    for r = t.top to t.bottom - 1 do t.grid.(r) <- t.grid.(r + 1) done;
    t.grid.(t.bottom) <- line t.cols
  done

let scroll_down t n =
  for _ = 1 to n do
    for r = t.bottom downto t.top + 1 do t.grid.(r) <- t.grid.(r - 1) done;
    t.grid.(t.top) <- line t.cols
  done

let linefeed t = if t.cy = t.bottom then scroll_up t 1 else t.cy <- min (t.rows - 1) (t.cy + 1)

let put t ch =
  if t.wrap_next then begin
    t.wrap_next <- false;
    t.cx <- 0;
    linefeed t
  end;
  let c = t.grid.(t.cy).(t.cx) in
  c.ch <- ch;
  c.fg <- (if t.inverse then (if t.bg < 0 then 256 else t.bg) else t.fg);
  c.bg <- (if t.inverse then (if t.fg < 0 then 257 else t.fg) else t.bg);
  c.bold <- t.bold;
  if t.cx = t.cols - 1 then t.wrap_next <- true else t.cx <- t.cx + 1

let erase_cells t r c0 c1 =
  for c = max 0 c0 to min (t.cols - 1) c1 do
    let x = t.grid.(r).(c) in
    x.ch <- " "; x.fg <- -1; x.bg <- t.bg; x.bold <- false
  done

let params t =
  List.map (fun s -> match int_of_string_opt s with Some n -> n | None -> 0)
    (String.split_on_char ';' (Buffer.contents t.params))

let p1 l d = match l with n :: _ when n > 0 -> n | _ -> d

let sgr t l =
  let rec go = function
    | [] -> ()
    | 0 :: r -> t.fg <- -1; t.bg <- -1; t.bold <- false; t.inverse <- false; go r
    | 1 :: r -> t.bold <- true; go r
    | 22 :: r -> t.bold <- false; go r
    | 7 :: r -> t.inverse <- true; go r
    | 27 :: r -> t.inverse <- false; go r
    | 39 :: r -> t.fg <- -1; go r
    | 49 :: r -> t.bg <- -1; go r
    | 38 :: 5 :: n :: r -> t.fg <- n; go r
    | 48 :: 5 :: n :: r -> t.bg <- n; go r
    | 38 :: 2 :: rr :: g :: b :: r -> t.fg <- 0x1000000 + (rr lsl 16) + (g lsl 8) + b; go r
    | 48 :: 2 :: rr :: g :: b :: r -> t.bg <- 0x1000000 + (rr lsl 16) + (g lsl 8) + b; go r
    | n :: r when n >= 30 && n <= 37 -> t.fg <- n - 30; go r
    | n :: r when n >= 40 && n <= 47 -> t.bg <- n - 40; go r
    | n :: r when n >= 90 && n <= 97 -> t.fg <- n - 90 + 8; go r
    | n :: r when n >= 100 && n <= 107 -> t.bg <- n - 100 + 8; go r
    | _ :: r -> go r
  in
  go (if l = [] then [ 0 ] else l)

let alt_screen t on =
  match (on, t.saved_main) with
  | true, None -> t.saved_main <- Some t.grid; t.grid <- Array.init t.rows (fun _ -> line t.cols)
  | false, Some g -> t.grid <- g; t.saved_main <- None
  | _ -> ()

let csi t final =
  let raw = Buffer.contents t.params in
  let priv = String.length raw > 0 && raw.[0] = '?' in
  let other = String.length raw > 0 && (raw.[0] = '>' || raw.[0] = '<' || raw.[0] = '=') in
  if priv then begin
    Buffer.clear t.params;
    Buffer.add_string t.params (String.sub raw 1 (String.length raw - 1))
  end;
  let l = params t in
  let n = p1 l 1 in
  let nrows = min n t.rows in
  if final <> 'm' && final <> 'h' && final <> 'l' then t.wrap_next <- false;
  if not other then
  (match final with
   | 'A' -> t.cy <- max (if t.cy >= t.top then t.top else 0) (t.cy - n)
   | 'B' -> t.cy <- min (if t.cy <= t.bottom then t.bottom else t.rows - 1) (t.cy + n)
   | 'C' -> t.cx <- min (t.cols - 1) (t.cx + n)
   | 'D' -> t.cx <- max 0 (t.cx - n)
   | 'E' -> t.cy <- min (t.rows - 1) (t.cy + n); t.cx <- 0
   | 'F' -> t.cy <- max 0 (t.cy - n); t.cx <- 0
   | 'G' | '`' -> t.cx <- clamp 0 (t.cols - 1) (n - 1)
   | 'd' -> t.cy <- clamp 0 (t.rows - 1) (n - 1)
   | 'H' | 'f' ->
       let r = p1 l 1 and c = match l with _ :: c :: _ when c > 0 -> c | _ -> 1 in
       t.cy <- clamp 0 (t.rows - 1) (r - 1);
       t.cx <- clamp 0 (t.cols - 1) (c - 1)
   | 'J' -> (
       match l with
       | 1 :: _ -> for r = 0 to t.cy - 1 do erase_cells t r 0 (t.cols - 1) done; erase_cells t t.cy 0 t.cx
       | (2 | 3) :: _ -> for r = 0 to t.rows - 1 do erase_cells t r 0 (t.cols - 1) done
       | _ -> erase_cells t t.cy t.cx (t.cols - 1); for r = t.cy + 1 to t.rows - 1 do erase_cells t r 0 (t.cols - 1) done)
   | 'K' -> (
       match l with
       | 1 :: _ -> erase_cells t t.cy 0 t.cx
       | 2 :: _ -> erase_cells t t.cy 0 (t.cols - 1)
       | _ -> erase_cells t t.cy t.cx (t.cols - 1))
   | 'X' -> erase_cells t t.cy t.cx (t.cx + n - 1)
   | 'P' ->
       let row = t.grid.(t.cy) in
       for c = t.cx to t.cols - 1 do row.(c) <- (if c + n < t.cols then row.(c + n) else blank ()) done
   | '@' ->
       let row = t.grid.(t.cy) in
       for c = t.cols - 1 downto t.cx do row.(c) <- (if c - n >= t.cx then row.(c - n) else blank ()) done
   | 'L' -> if t.cy >= t.top && t.cy <= t.bottom then (let top = t.top in t.top <- t.cy; scroll_down t nrows; t.top <- top)
   | 'M' -> if t.cy >= t.top && t.cy <= t.bottom then (let top = t.top in t.top <- t.cy; scroll_up t nrows; t.top <- top)
   | 'S' -> scroll_up t nrows
   | 'T' -> scroll_down t nrows
   | 'm' -> sgr t l
   | 'r' ->
       let a = p1 l 1 and b = match l with _ :: b :: _ when b > 0 -> b | _ -> t.rows in
       t.top <- clamp 0 (t.rows - 1) (a - 1);
       t.bottom <- clamp t.top (t.rows - 1) (b - 1);
       t.cx <- 0; t.cy <- 0
   | 's' -> t.save <- (t.cx, t.cy)
   | 'u' -> let x, y = t.save in t.cx <- clamp 0 (t.cols - 1) x; t.cy <- clamp 0 (t.rows - 1) y
   | ('h' | 'l') when priv ->
       let on = final = 'h' in
       List.iter
         (function
           | 1049 | 1047 | 47 -> alt_screen t on
           | 25 -> t.cursor_on <- on
           | 1 -> t.app_keys <- on
           | _ -> ())
         l
   | _ -> ());
  t.cx <- clamp 0 (t.cols - 1) t.cx;
  t.cy <- clamp 0 (t.rows - 1) t.cy

let feed t (s : string) =
  t.changed <- true;
  String.iter
    (fun ch ->
      let b = Char.code ch in
      match t.state with
      | 0 ->
          if t.utf_left > 0 && b land 0xC0 = 0x80 then begin
            Buffer.add_char t.utf ch;
            t.utf_left <- t.utf_left - 1;
            if t.utf_left = 0 then put t (Buffer.contents t.utf)
          end
          else begin
            t.utf_left <- 0;
            if b = 27 then t.state <- 1
            else if b = 13 then (t.cx <- 0; t.wrap_next <- false)
            else if b = 10 || b = 11 || b = 12 then (linefeed t; t.wrap_next <- false)
            else if b = 8 then (t.cx <- max 0 (t.cx - 1); t.wrap_next <- false)
            else if b = 9 then t.cx <- min (t.cols - 1) ((t.cx / 8 + 1) * 8)
            else if b < 32 || b = 127 then ()
            else if b < 128 then put t (String.make 1 ch)
            else begin
              Buffer.clear t.utf;
              Buffer.add_char t.utf ch;
              t.utf_left <- (if b >= 0xF0 then 3 else if b >= 0xE0 then 2 else 1)
            end
          end
      | 1 ->
          (match ch with
           | '[' -> Buffer.clear t.params; t.state <- 2
           | ']' -> t.state <- 3
           | '(' | ')' | '*' | '+' | '#' -> t.state <- 5
           | '7' -> t.save <- (t.cx, t.cy); t.state <- 0
           | '8' -> (let x, y = t.save in t.cx <- clamp 0 (t.cols - 1) x; t.cy <- clamp 0 (t.rows - 1) y); t.state <- 0
           | 'P' | '_' | '^' | 'X' -> t.state <- 3 (* DCS, APC, PM, SOS: a string, dropped like an OSC *)
           | 'M' -> (if t.cy = t.top then scroll_down t 1 else t.cy <- max 0 (t.cy - 1)); t.state <- 0
           | 'D' -> linefeed t; t.state <- 0
           | 'E' -> linefeed t; t.cx <- 0; t.state <- 0
           | 'c' -> (let g = create t.cols t.rows in t.grid <- g.grid; t.cx <- 0; t.cy <- 0); t.state <- 0
           | _ -> t.state <- 0)
      | 2 ->
          if b >= 0x40 && b <= 0x7E then (csi t ch; t.state <- 0)
          else Buffer.add_char t.params ch
      | 3 -> if b = 7 then t.state <- 0 else if b = 27 then t.state <- 4
      | 4 -> t.state <- (if ch = '\\' then 0 else 3)
      | _ -> t.state <- 0)
    s

(* the rows shown: the screen, or (scrolled back) the last rows of history
   above its first rows *)
let shown_rows t =
  let h = Queue.length t.history in
  let back = max 0 (min t.back h) in
  if back = 0 then t.grid
  else
    let hist = Array.of_seq (Queue.to_seq t.history) in
    Array.init t.rows (fun r -> let i = h - back + r in if i < h then hist.(i) else t.grid.(i - h))

(* scroll back by n rows (forward, n < 0) *)
let scroll_back t n = t.back <- max 0 (min (Queue.length t.history) (t.back + n))

(* the screen as rows of runs: (text, fg, bg, bold); the cursor's cell, if shown *)
let runs t =
  Array.to_list
    (Array.map
       (fun row ->
         let acc = ref [] and buf = Buffer.create t.cols and cur = ref (-2, -2, false) in
         let flush () =
           if Buffer.length buf > 0 then begin
             let f, b, bo = !cur in
             acc := (Buffer.contents buf, f, b, bo) :: !acc;
             Buffer.clear buf
           end
         in
         Array.iter
           (fun (c : cell) ->
             let k = (c.fg, c.bg, c.bold) in
             if k <> !cur then (flush (); cur := k);
             Buffer.add_string buf c.ch)
           row;
         flush ();
         (* trailing blanks with the default background are no run of their own *)
         let rec trim = function
           | (s, _, -1, _) :: r when String.trim s = "" -> trim r
           | l -> l
         in
         List.rev (trim !acc))
       (shown_rows t))

let cursor t = if t.cursor_on && t.back = 0 then Some (t.cx, t.cy) else None

(* the characters (code points) of a run *)
let glyph_count s =
  let n = ref 0 in
  String.iter (fun c -> if Char.code c land 0xC0 <> 0x80 then incr n) s;
  !n

(* the bytes a key sends *)
let key_bytes t combo =
  let csi c = if t.app_keys then "\027O" ^ c else "\027[" ^ c in
  match combo with
  | "enter" -> Some "\r"
  | "backspace" -> Some "\127"
  | "tab" -> Some "\t"
  | "shift+tab" -> Some "\027[Z"
  | "escape" -> Some "\027"
  | "arrowup" -> Some (csi "A")
  | "arrowdown" -> Some (csi "B")
  | "arrowright" -> Some (csi "C")
  | "arrowleft" -> Some (csi "D")
  | "home" -> Some "\027[H"
  | "end" -> Some "\027[F"
  | "delete" -> Some "\027[3~"
  | "pageup" -> Some "\027[5~"
  | "pagedown" -> Some "\027[6~"
  | _ ->
      let n = String.length combo in
      if n = 5 && String.sub combo 0 4 = "mod+" then
        let c = combo.[4] in
        if c >= 'a' && c <= 'z' then Some (String.make 1 (Char.chr (Char.code c - 96))) else None
      else None
