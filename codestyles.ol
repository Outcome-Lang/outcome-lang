// Project source conventions, checked before compiling an entry point.
// This repository teaches many styles; apply the strict copy convention to
// its dedicated example. Change in_example() to extend the policy's scope.
use "std/codestyles.ol".

fn in_example(file: str) = starts_with(file, "examples/codestyles/").
fn in_copy(file: str) = starts_with(file, "examples/codestyles/copy/").
fn path_depth(file: str) = fold split(file, "/") from 0 with (part, n) => n + 1.
fn copy_file(file: str) =
  (starts_with(file, "examples/codestyles/copy/en/") ||
   starts_with(file, "examples/codestyles/copy/es/")) && path_depth(file) == 5 &&
  slice(file, len(file) - 3, 3) == ".ol".
fn text_tag(tag: str) =
  let name = lower(tag) in
  name == "p" || name == "h1" || name == "h2" || name == "h3" ||
  name == "h4" || name == "h5" || name == "h6".
fn copy_context(context: str) =
  let name = lower(context) in
  name == "expression" || name == "text" || name == "attribute:aria-label" ||
  name == "attribute:placeholder" || name == "attribute:alt" || name == "attribute:title".

violation(file, line, column, "Declare copy in copy/<en|es>/<screen>.ol, then reference it here.") :-
  source_string(file, line, column, context, value), in_example(file),
  copy_context(context), value != "", !copy_file(file).

violation(file, 1, 1, "Copy files must use copy/<en|es>/<screen>.ol, without extra directories.") :-
  source_file(file), in_copy(file), !copy_file(file).

violation(file, line, column, "Name copy functions copy_<screen>_<purpose> (the copy_ prefix is required).") :-
  source_declaration(file, line, column, "fn", name), in_copy(file), !starts_with(name, "copy_").

view labelled(file: str, line: int, column: int)
labelled(file, line, column) :-
  source_attribute(file, line, column, name, "literal", role), lower(name) == "data-copy",
  (role == "heading" || role == "body" || role == "explanation").

violation(file, line, column, "Paragraphs and headings need data-copy=heading, body, or explanation.") :-
  source_element(file, line, column, tag), in_example(file), text_tag(tag),
  not labelled(file, line, column).

violation(file, line, column, "Eyebrow copy is not part of this project's design.") :-
  source_attribute(file, line, column, name, "literal", "eyebrow"),
  lower(name) == "data-copy", in_example(file).
