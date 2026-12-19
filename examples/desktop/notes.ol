// A native desktop notes app: pure OL, with zero JS or external process bridges.
//
// Build and run natively on Windows, macOS, or Linux:
//   ol build examples/desktop/notes.ol notes.olapp --strict
//   ol-desktop notes.olapp

desktop "Notes" page "shell.html".
use "std/desktop.ol".

state appearance(dark: bool) {
  key ().
  keep.
  init (true).
}

state note(id: int, title: str, done: bool) {
  key id.
  keep.
  prefer delete.
  always title != "" && len(title) <= 200.
  init (1, "Run natively with ol-desktop", true).
  init (2, "Pick a folder with the OS dialog", false).
}

state folder(path: str) {
  key ().
  keep.
  init ("").
}

// ---------- interactions ----------

update appearance(!dark) :- click(_, "theme", _), appearance(dark).

add note(rid, title, false) :-
  submitted(rid, "new", 0), field(rid, "title", title),
  title != "", len(title) <= 200.
update note(id, title, !done) :- click(_, "toggle", id), note(id, title, done).
delete note(id: id, ..) :- click(_, "remove", id).
delete note(id: id, ..) :- click(_, "clear", _), note(id: id, done: true, ..).

// Native OS folder picker and notifications through std/desktop.ol.
pick_folder(rid, rid, "Choose notes folder") :- click(rid, "pick", _).
update folder(path) :- folder_picked(_, _, path), path != "".
notify(rid, rid, "Folder selected", path) :- folder_picked(rid, _, path), path != "".

// ---------- page (depends only on stored state) ----------

view open_count(n: int)
open_count(count()) :- note(done: false, ..).

part note-row(i: int, t: str, d: bool) {
  <li #row[i] class={if d then "done" else "open"}>
    <button #toggle[i] class="check" aria-label={if d then "Mark open" else "Mark done"}>
      {if d then "✓" else ""}
    </button>
    <span class="title">{t}</span>
    <button #remove[i] class="del" aria-label="Delete">×</button>
  </li>
}

page {
  {with appearance(dark)}
  <main class={if dark then "app dark" else "app light"}>
    <div class="shell">
      <header>
        <h1>Notes</h1>
        <button #theme class="quiet">{if dark then "Light" else "Dark"}</button>
      </header>
      <form #new class="add">
        <input name="title" placeholder="Add a note..." maxlength="200" autocomplete="off">
        <button>Add</button>
      </form>
      <ul>
        {for note(i, t, d)}
          <note-row i={i} t={t} d={d}/>
        {/for}
      </ul>
      <footer>
        <span>
          {for open_count(n)}{show(n)} open{/for}
          {for not open_count(_)}all done{/for}
        </span>
        <div class="actions">
          <button #pick class="link">Pick folder</button>
          <button #clear class="link">Clear done</button>
        </div>
      </footer>
      {with folder(path)}
        {if path != ""}<p class="folder">Folder: {path}</p>{/if}
      {/with}
    </div>
  </main>
  {/with}
}
