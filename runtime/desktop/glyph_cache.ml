(* The renderer names fonts by weight, italic and family, not the host's
   legacy IDs 0..3. Premeasure the common fonts, then learn additional IDs
   from need_glyph. Every learned font gets the known glyphs, and every new
   glyph gets the learned fonts, before another page needs them. *)
type t = {
  widths : (int * string, int) Hashtbl.t;
  fonts : (int, unit) Hashtbl.t;
  glyphs : (string, unit) Hashtbl.t;
  measure : int -> string -> int;
}

let create measure =
  let fonts = Hashtbl.create 8 in
  (* 1000 + weight * 4 + italic * 2 + monospace: olr's font_id. *)
  List.iter (fun f -> Hashtbl.add fonts f ()) [2600; 2601; 3400; 3401];
  { widths = Hashtbl.create 512; fonts; glyphs = Hashtbl.create 256; measure }

let widths t = t.widths

let ensure t font glyph =
  if not (Hashtbl.mem t.widths (font, glyph)) then
    Hashtbl.add t.widths (font, glyph) (t.measure font glyph)

let premeasure t glyph =
  if not (Hashtbl.mem t.glyphs glyph) then begin
    Hashtbl.iter (fun font () -> ensure t font glyph) t.fonts;
    Hashtbl.add t.glyphs glyph ()
  end

let need t font glyph =
  if not (Hashtbl.mem t.fonts font) then begin
    Hashtbl.iter (fun g () -> ensure t font g) t.glyphs;
    Hashtbl.add t.fonts font ()
  end;
  premeasure t glyph;
  ensure t font glyph
