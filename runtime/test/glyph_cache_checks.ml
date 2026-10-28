module G = Olglyphs.Glyph_cache

let () =
  let calls = Hashtbl.create 32 in
  let measure font glyph =
    if Hashtbl.mem calls (font, glyph) then failwith "glyph measured twice";
    Hashtbl.add calls (font, glyph) ();
    font + String.length glyph
  in
  let cache = G.create measure in
  let widths = G.widths cache in
  let has font glyph =
    assert (Hashtbl.find_opt widths (font, glyph) = Some (font + String.length glyph))
  in
  List.iter (G.premeasure cache) ["A"; "\195\169"; "\\E921"];
  List.iter (fun f -> has f "A"; has f "\195\169"; has f "\\E921") [2600; 2601; 3400; 3401];
  List.iter (fun f -> assert (not (Hashtbl.mem widths (f, "A")))) [0; 1; 2; 3];
  (* Discover an italic weight and then a new page's character. Both the
     earlier characters and the new one must be ready in that actual font. *)
  G.need cache 3002 "A";
  has 3002 "\195\169";
  has 3002 "\\E921";
  G.premeasure cache "B";
  List.iter (fun f -> has f "B") [2600; 2601; 3400; 3401; 3002];
  let count = Hashtbl.length calls in
  G.premeasure cache "A";
  G.need cache 3002 "B";
  assert (Hashtbl.length calls = count);
  (* A request outside the pre-scanned text still gets its exact metric. *)
  G.need cache 4201 "new glyph";
  has 4201 "new glyph";
  has 4201 "A";
  print_endline "glyph cache: actual font IDs, new fonts, new text and cache hits agree"
