// std/desktop.ol: what the desktop host gives an app (runtime/desktop).
//
//   desktop "name" page "shell.html" icon "icon.png".   (the icon optional: a
//                                                        PNG, 256 px square)
//   use "std/desktop.ol".
//
// Processes, drawn like the page: a pty(id, cmd, cwd) fact says that a
// process runs in a pseudo-terminal named id. The host starts it when the
// fact appears (cmd runs as a command line: through cmd.exe semantics on
// Windows, /bin/sh -c elsewhere), kills it when the fact goes away, and
// never restarts one that exited while its fact stayed. A process sees the
// environment variable OL_PTY=id. A widget shows its terminal (the host's
// olhost.pty API carries the bytes, which never pass through ticks; a page
// is sent a process's bytes from when a widget of it attaches to it).
// The host draws only what a window shows: a terminal drawn by a terminal
// program while its element can be seen, a window's page while the window
// can be (not minimized); what comes to show is drawn then.
// A packaged app's own folder is at the end of PATH for what it starts, so
// `APP cli WORDS...` (the command line: below) is found by the app's name.
// Its words go to the app as they are; `--json FIELD...` stands for the
// values those fields have in the JSON object on its input, and such a call
// (an agent's hook) prints nothing and ends well whatever the answer.
//
// What happens in a terminal comes back as events, one per tick:
//   pty_output(rid, id)              it printed something not caused by typing
//                                    (at most once a second per process)
//   pty_exit(rid, id, code)          it ended
//   pty_status(rid, id, state, kind, msg, record)
//                                    it reported its state (OSC 7501, the
//                                    Program Status Protocol: std/term.ol)
//   pty_stopped(rid, id)             a process the app stopped (its pty fact
//                                    gone, or changed) has ended: its files
//                                    and folder are free
//   pty_title(rid, id, title)        it set its title (OSC 0 or 2)
//   pty_bell(rid, id)                it rang the bell
//   pty_notify(rid, id, title, body) it asked for a notification (OSC 9, OSC 777)
//   pty_progress(rid, id, phase, pct) it reported progress (OSC 9;4: phase 0
//                                    none, 1 running, 2 error, 3 busy, 4 paused)
//
// Commands run to completion, without a terminal (git status, a build):
//   exec(rid, id, cmd, cwd)          run cmd (as a pty's command is run) in cwd;
//                                    it gets no input, and GIT_OPTIONAL_LOCKS=0
//   exec_done(rid, id, code, out)    it ended with this code, having printed out
//                                    (standard output and error, at most 4 MB,
//                                    cut where a character ends, carriage
//                                    returns dropped); code -1: it
//                                    could not be started, and out says why
//
//   exec_batch(rid, id, cmd, cwd)    the same as exec, for many commands at a
//                                    time (a git status for each worktree):
//                                    what ended since the last tick comes
//                                    back in one tick, not one tick for each
//   exec_batch_done(rid, id, code, out)  one fact for each such command that
//                                    ended (several in a tick, each with its
//                                    own id: the key); code and out as
//                                    exec_done's. Not exec_done: that stays
//                                    one per tick, for exec and exec_input
//   exec_input(rid, id, cmd, cwd, stdin)  the same, with stdin as its standard
//                                    input (a commit message for git commit -F -)
//   pipe(rid, id, cmd, cwd)          run cmd, and give what it prints (at most
//                                    4 MB) to the pages rather than to a tick:
//                                    widgets read it with olhost.text.get(id)
//                                    and olhost.text.watch(id, cb)
//   piped(rid, id, code)             it ended with this code
//
// The app's command line, `APP cli WORDS...` (the app must be running; the
// host checks a secret token in the app's data directory):
//   cli(rid, conn, words)            a request: its words, tab-separated; run
//                                    in one of the app's terminals, the first
//                                    word is @ID (that terminal's pty id). Each
//                                    terminal's environment has OL_PTY (its id)
//                                    and OL_APP (the app's program)
//   cli_reply(rid, conn, text)       the answer (printed; text starting with
//                                    "error:" makes the command fail); one the
//                                    app leaves unanswered fails as unknown.
//                                    `APP cli read ID` is the host's: what
//                                    terminal ID shows, as text
//
// Files:
//   read_text(rid, id, path)         read a file (at most 4 MB) to the pages, as
//                                    a pipe's output is: olhost.text.get(id)
//   text_read(rid, id, code)         done: 0, or 1 (could not be read), 2 (too big)
//   read_file(rid, id, path)         read a file for the program itself:
//   file_read(rid, id, code, text)   its text (code 0), or why not: 1 could not
//                                    be read, 2 bigger than 4 MB, 3 not UTF-8
//   write_text(rid, id, path, text)  write a file (all of it, at once: a new file
//                                    beside it, renamed over it)
//   text_written(rid, id, code, msg) done: 0, or 1 and why not
//
// Choosing a folder, with the OS's own dialog:
//   pick_folder(rid, key, title)     open it (one at a time; after this tick)
//   folder_picked(rid, key, path)    what was chosen, "" when cancelled; key
//                                    says which request it answers
//
// Windows, drawn like processes: a window(id, title) fact says that a
// window named id is open, with this title. The host opens it when the fact
// appears (at the mouse, when the app is running already: a window torn off
// with dragged_out opens where it was dropped), closes it when the fact
// goes, and draws the page in each: the page of window w is what a tick with
// viewer(w) derives (from the state, the host's facts and viewer(w) alone; such
// a tick changes nothing). Every event from a window's page (a click, a key,
// a field, focus) comes in a tick with its viewer fact, so the app knows
// which window it came from. An app without window facts has one window,
// titled by window_title(title), with viewer 0.
//   viewer(rid, id)                  the window this tick's page event came from
//   window_closed(rid, id)           the user closed a window (never the last:
//                                    closing that one quits the app, and the
//                                    state keeps it, so it opens again)
//   raise_window(rid, id)            bring a window to the front
//   dragged_out(rid, kind, key)      an element drawn with data-drag-out is
//                                    being dragged out of its window (the
//                                    mouse just left it, its button down); a
//                                    window this tick opens follows the mouse
//                                    until the button is let go
//   dropped(rid, kind, key, onto, onto_key, at)
//                                    a data-drag-out element let go over an
//                                    element drawn with data-drop (kind
//                                    onto, key onto_key); data-drop lists
//                                    where on it one lands, "before after"
//                                    (its halves) or "left center right"
//                                    (thirds), and at says which; while the
//                                    mouse is over it, the element has
//                                    data-drop-at="where" for CSS
//
// A page can draw its windows' title bars itself: with
//   <meta name="ol-window" content="frameless">
// in its shell, the host draws none (the window keeps its resize borders,
// shadow and snapping). An element with data-window="drag" then moves the
// window (a double click maximizes it), buttons with data-window="min",
// "max" or "close" do that, and the page's root element has the class
// ol-maximized while the window is maximized.
//
// The OS:
//   write_text makes the folders the file goes in.
//   reveal(rid, path)                show a file or folder in the system's file
//                                    manager (Explorer, Finder, the Linux one):
//                                    a folder opens, a file's folder opens with
//                                    it selected; an absolute path that exists
//   open_url(rid, url)               open a web page (http or https only) in the
//                                    system's browser
//   browser(id, url)                 a browser window of the app's own (the
//                                    OS's web view), at url, drawn like
//                                    windows: it opens when the fact appears,
//                                    goes to a new url when it changes, and
//                                    closes when it goes
//   browser_closed(rid, id)          the user closed one
//   notify(rid, key, title, body)    show an OS notification; clicking it
//                                    gives notice_clicked (and raises the
//                                    window the tick names with raise_window,
//                                    or else the first)
//   notice_clicked(rid, key)
//   focused(rid, on)                 the window (viewer) gained or lost focus
//   window_title(title)              the title of the only window, when the
//                                    app has no window facts
//   host(rid, os, home, shell)       every tick: "windows", "macos" or
//                                    "linux", the home directory, the
//                                    user's shell
//   tz(rid, offset)                  every tick: how far local time is ahead
//                                    of UTC, in ms (now(rid, ms) + offset is
//                                    the local time)
//   boot(rid)                        the first tick after the app starts (no
//                                    process survives a restart)

input  tick(rid: int)
input  now(rid: int, ms: int)
input  boot(rid: int)
input  host(rid: int, os: str, home: str, shell: str)
input  tz(rid: int, offset: int)

output pty(id: int, cmd: str, cwd: str)
output pty_write(rid: int, id: int, text: str)
input  pty_output(rid: int, id: int)
input  pty_exit(rid: int, id: int, code: int)
input  pty_stopped(rid: int, id: int)
input  pty_status(rid: int, id: int, st: str, kind: str, msg: str, record: str)
input  pty_title(rid: int, id: int, title: str)
input  pty_bell(rid: int, id: int)
input  pty_notify(rid: int, id: int, title: str, body: str)
input  pty_progress(rid: int, id: int, phase: int, pct: int)

output exec(rid: int, id: int, cmd: str, cwd: str)
input  exec_done(rid: int, id: int, code: int, out: str)
output exec_batch(rid: int, id: int, cmd: str, cwd: str)
input  exec_batch_done(rid: int, id: int, code: int, out: str)
output exec_input(rid: int, id: int, cmd: str, cwd: str, stdin: str)
output pipe(rid: int, id: int, cmd: str, cwd: str)
output open_url(rid: int, url: str)
output reveal(rid: int, path: str)
input  cli(rid: int, conn: int, words: str)
output cli_reply(rid: int, conn: int, text: str)
output read_text(rid: int, id: int, path: str)
output read_file(rid: int, id: int, path: str)
input  file_read(rid: int, id: int, code: int, text: str)
input  text_read(rid: int, id: int, code: int)
output write_text(rid: int, id: int, path: str, text: str)
input  text_written(rid: int, id: int, code: int, msg: str)
output browser(id: int, url: str)
input  browser_closed(rid: int, id: int)
input  piped(rid: int, id: int, code: int)

output pick_folder(rid: int, key: int, title: str)
input  folder_picked(rid: int, key: int, path: str)

output notify(rid: int, key: int, title: str, body: str)

input  notice_clicked(rid: int, key: int)
input  focused(rid: int, on: bool)
output window_title(title: str)

output window(id: int, title: str)
input  viewer(rid: int, id: int)
input  window_closed(rid: int, id: int)
output raise_window(rid: int, id: int)
input  dragged_out(rid: int, kind: str, key: int)
input  dropped(rid: int, kind: str, key: int, onto: str, onto_key: int, at: str)

input  widget(rid: int, kind: str, key: int, name: str, value: str)
input  edited(rid: int, kind: str, key: int, value: str, start: int, end: int)
input  keydown(rid: int, kind: str, key: int, combo: str)
output set_text(rid: int, kind: str, key: int, value: str, start: int, end: int)

