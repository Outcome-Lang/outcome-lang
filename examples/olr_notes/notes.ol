// notes: a small desktop app, to see olr draw something other than terminol.
//
//   ol build examples/olr_notes/notes.ol notes.olapp
//   ol-desktop notes.olapp --native          (or without --native: the web view)
//
// A list of notes: add one with the form, tick it off, delete it. The page,
// its stylesheet (notes.html) and what a click does are the same whichever
// draws it.

desktop "olr notes" page "notes.html".
use "std/desktop.ol".

state note(id: int, text: str, done: bool)
key note(id).
init note(1, "Parse the stylesheet in ol", true).
init note(2, "Lay out flex and grid boxes in folds", true).
init note(3, "Prove what a click can reach", false).

always note(id, t, d) => t != "" && len(t) <= 200.

add note(rid, t, false) :- submitted(rid, "new", _), field(rid, "text", t), t != "", len(t) <= 200.
change note(id, t, !d) :- click(_, "check", id), note(id, t, d).
delete note(id, _, _) :- click(_, "del", id), note(id, _, _).
keep note.

view counts(open: int, done: int)
counts(o, d) :- open_n(o), done_n(d).
view open_n(n: int)
open_n(count()) :- note(_, _, false).
view done_n(n: int)
done_n(count()) :- note(_, _, true).

page {
  <div class="app">
    <header class="top">
      <h1>notes</h1>
      <span class="sub">drawn by olr, a renderer written in ol</span>
    </header>
    <form #new class="add">
      <input name="text" placeholder="Something to do" maxlength="200" autofocus>
      <button class="go">Add</button>
    </form>
    <ul class="list">
      {for note(i, t, d)}
        <li #row[i] class={if d then "row done" else "row"}>
          <button #check[i] class="check" title={if d then "Mark as open" else "Mark as done"}>{if d then "✓" else ""}</button>
          <span class="text">{t}</span>
          <button #del[i] class="del" title="Delete">×</button>
        </li>
      {/for}
    </ul>
    <footer class="stats">
      {for counts(o, d)}
        <div #open[0] class="stat"><b>{show(o)}</b><span>open</span></div>
        <div #done[0] class="stat"><b>{show(d)}</b><span>done</span></div>
        <div #all[0] class="stat wide"><b>{show(o + d)}</b><span>in all</span></div>
      {/for}
    </footer>
  </div>
}
