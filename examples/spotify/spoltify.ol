// Spoltify: a bounded desktop Spotify client. OL owns state, commands and UI.
// Credentials never enter state; bridge.py receives them only over stdin.
// Reading map: state contracts -> page cache -> navigation/work selection ->
// adapter lifecycle -> playback commands -> page. Rules in a tick run together;
// their order in this file is for the reader, not an execution sequence.
desktop "Spoltify" page "shell.html" icon "assets/spoltify.png".
use "std/desktop.ol".
use "runtime_config.ol".
widget "transport.js".
use "protocol.ol".


state appearance(dark: bool) { key (). keep. init (true). }
update appearance(!dark) :- click(_, "theme", _), appearance(dark).

state screen(name: str) { key (). keep. init ("settings"). }
state location(kind: str, arg: str, offset: int, title: str) { key (). keep. init ("tracks", "", 0, "Liked songs"). }
state pagination(more: bool, step: int) { key (). keep. init (false, 50). }
state account(connected: bool) { key (). keep. init (false). }
state notice(message: str, error: bool) { key (). keep. init ("Connect your library and local player to start listening.", false). }
state job(id: int, action: str) { key (). keep. prefer update. }
state raw(id: int, payload: str) { key (). keep. prefer delete. }
state item(pos: int, uri: str, title: str, artist: str, album: str, ms: int, cover: str, kind: str, link: str) {
  key pos. keep. prefer delete. always pos >= 0 && pos < 50.
}
state device(pos: int, id: str, title: str, active: bool, restricted: bool) { key pos. keep. prefer update. }
state selected(pos: int) { key (). keep. prefer delete. }
state destination(uri: str, title: str) { key (). keep. init ("", "Choose a playlist"). }
state player(title: str, artist: str, uri: str, cover: str, playing: bool, active: bool, position: int, duration: int, volume: int, shuffle: bool, repeat: str) {
  key (). keep. init ("Nothing playing", "Choose music from your library", "", "", false, false, 0, 0, 50, false, "off").
  always position >= 0 && duration >= 0 && volume >= 0 && volume <= 100.
}
state connection(ready: bool, message: str) { key (). keep. init (false, "Local player disconnected"). }
state playback_context(uri: str, title: str, smart: bool) { key (). keep. init ("", "", false). }
state smart_help(opened: bool) { key (). keep. init (false). }
update smart_help(!opened) :- click(_, "smartshuffle", _), smart_help(opened), not pick_song(_, _, _).
update smart_help(false) :- click(_, "smartclose", _).
update smart_help(false) :- pick_song(_, _, _).
state queued(pos: int, uri: str, title: str, artist: str, ms: int) { key pos. keep. prefer update. always pos >= 0 && pos < 50. }
state command(id: int, action: str, arg: str) { key (). keep. init (0, "", ""). }

// Eight recent library pages, at most 50 items each. Successful responses only;
// a cache hit restores visible rows in the navigation tick, with no process/API call.
state cached_page(slot: int, kind: str, arg: str, offset: int, more: bool, step: int, fetched: int, used: int) {
 key slot. keep. always slot >= 0 && slot < 8.
 init (0, "", "", 0, false, 50, 0, 0). init (1, "", "", 0, false, 50, 0, 0).
 init (2, "", "", 0, false, 50, 0, 0). init (3, "", "", 0, false, 50, 0, 0).
 init (4, "", "", 0, false, 50, 0, 0). init (5, "", "", 0, false, 50, 0, 0).
 init (6, "", "", 0, false, 50, 0, 0). init (7, "", "", 0, false, 50, 0, 0).
}
state cached_item(slot: int, pos: int, uri: str, title: str, artist: str, album: str, ms: int, cover: str, kind: str, link: str) {
 key (slot, pos). keep. prefer update. always slot >= 0 && slot < 8 && pos >= 0 && pos < 50.
}
state devices_fetched(at: int) { key (). keep. init (0). }
state picker(uri: str, title: str, opened: bool, offset: int) { key (). keep. init ("", "", false, 0). }
state playlist_choice(pos: int, uri: str, title: str) { key pos. keep. prefer update. always pos >= 0 && pos < 50. }
state choices_fetched(at: int, offset: int, more: bool) { key (). keep. init (0, 0, false). }

fn q(s: str) = '"' ++ join(fold chars(s) from nil<str> with (c, acc) =>
  (if c == '"' then '\\"' else if c == '\\' then '\\\\' else if c == '\n' then '\\n' else if c == '\r' then '\\r' else if c == '\t' then '\\t' else c) :: acc) ++ '"'.
fn request(a: str, b: str, c: str) = '{"action":' ++ q(a) ++ ',"arg":' ++ q(b) ++ ',"extra":' ++ q(c) ++ '}'.
fn page_spec(k: str, o: int) = '{"kind":' ++ q(k) ++ ',"offset":' ++ show(o) ++ '}'.
fn yes(b: bool) = if b then "true" else "false".
fn clock_text(ms: int) = show(ms / 60000) ++ ":" ++ (if (ms / 1000) % 60 < 10 then "0" else "") ++ show((ms / 1000) % 60).
fn playable(k: str) = k == "track" || k == "episode" || k == "album" || k == "playlist".
fn browsable(k: str) = k == "album" || k == "playlist" || k == "artist" || k == "show".
fn collection(k: str) = k == "tracks" || k == "album" || k == "playlist".
fn context_spec(k: str, u: str, s: str) = '{"kind":' ++ q(k) ++ ',"track":' ++ q(u) ++ ',"shuffle":' ++ q(s) ++ '}'.
fn navclass(s: str, current: str) = if s == current then "nav active" else "nav".
fn work_timeout(a: str) = if a == "login" then 270000 else if a == "soloist" then 180000 else 60000.
fn edits_library(a: str) = a == "save" || a == "unsave" || a == "create_playlist" || a == "rename_playlist" || a == "add_playlist" || a == "remove_playlist".

view clear_cache() { key (). }
clear_cache() :- boot(_).
clear_cache() :- click(_, "logout", _).
clear_cache() :- submitted(_, "login", _).
clear_cache() :- api_account(_, id, false), job(id, _).
clear_cache() :- api_done(_, id, true, _), job(id, a), edits_library(a).
// Cache selection is deterministic: reuse the matching slot, or evict the
// least recently used one. min(slot) breaks ties independently of fact order.
view cache_match(slot: int) { key (). }
cache_match(min(s)) :-
  navigate(r, k, a, o, _), cached_page(slot: s, kind: k, arg: a, offset: o, fetched: at, ..), now(r, t),
  at > 0, t >= at, t - at < 300000, not click(_, "refresh", _), not clear_cache().
view cache_restore(pos: int, uri: str, title: str, artist: str, album: str, ms: int, cover: str, kind: str, link: str) { key pos. }
cache_restore(p, u, t, a, b, ms, c, k, l) :- cache_match(s), cached_item(s, p, u, t, a, b, ms, c, k, l).
view cache_response(id: int, more: bool, step: int, at: int) { key (). }
cache_response(id, m, s, t) :-
  api_done(r, id, true, _), api_page(r, id, m, s), job(id, "browse"), now(r, t), s > 0, s <= 50,
  not clear_cache().
view cache_existing(slot: int) { key (). }
cache_existing(min(s)) :- location(k, a, o, _), cached_page(slot: s, kind: k, arg: a, offset: o, ..).
view cache_oldest(at: int) { key (). }
cache_oldest(min(t)) :- cached_page(used: t, ..).
view cache_victim(slot: int) { key (). }
cache_victim(min(s)) :- cache_oldest(t), cached_page(slot: s, used: t, ..).
view cache_slot(slot: int) { key (). }
cache_slot(s) :- cache_existing(s).
cache_slot(s) :- cache_victim(s), not cache_existing(_).
update cached_page(s, "", "", 0, false, 50, 0, 0) :- cached_page(slot: s, ..), clear_cache().
update cached_page(s, k, a, o, m, step, at, t) :-
  cache_match(s), cached_page(slot: s, kind: k, arg: a, offset: o, more: m, step: step, fetched: at, ..),
  navigate(r, _, _, _, _), now(r, t), not clear_cache(), not job(_, _).
update cached_page(s, k, a, o, m, step, t, t) :-
  cache_response(id, m, step, t), cache_slot(s), location(k, a, o, _), job(id, "browse"), not clear_cache(),
  s >= 0, s < 8.
delete cached_item(slot: s, pos: p, ..) :- cached_item(slot: s, pos: p, ..), clear_cache().
delete cached_item(slot: s, pos: p, ..) :- cached_item(slot: s, pos: p, ..), cache_slot(s), cache_response(_, _, _, _).
upsert cached_item(s, p, u, t, a, b, ms, c, k, l) :-
  cache_slot(s), cache_response(id, _, _, _),
  api_item(job: id, pos: p, uri: u, title: t, artist: a, album: b, ms: ms, cover: c, kind: k, link: l, ..),
  s >= 0, s < 8, p >= 0, p < 50, not clear_cache().
update devices_fetched(0) :- clear_cache().
update devices_fetched(t) :-
  api_done(r, id, true, _), api_devices(r, id), job(id, "devices"), now(r, t), not clear_cache().

view pick_song(rid: int, uri: str, title: str) { key (). }
pick_song(r, u, t) :- click(r, "addrow", p), item(pos: p, uri: u, title: t, kind: "track", ..), tick(r), not job(_, _).
pick_song(r, u, t) :-
  click(r, "addplaying", _), player(title: t, uri: u, ..), starts_with(u, "spotify:track:"), tick(r),
  not job(_, _).
view choose_page(rid: int, offset: int) { key (). }
choose_page(r, 0) :- pick_song(r, _, _).
choose_page(r, o + 50) :-
  click(r, "pickernext", _), picker(_, _, true, o), choices_fetched(_, o, true), tick(r), not job(_, _),
  not pick_song(_, _, _).
choose_page(r, (if o >= 50 then o - 50 else 0)) :-
  click(r, "pickerprev", _), picker(_, _, true, o), o > 0, tick(r), not job(_, _), not pick_song(_, _, _).
choose_page(r, o) :-
  click(r, "pickerrefresh", _), picker(_, _, true, o), tick(r), not job(_, _), not pick_song(_, _, _).
view choices_cached() { key (). }
choices_cached() :-
  choose_page(r, o), choices_fetched(at, o, _), at > 0, now(r, t), t >= at, t - at < 300000,
  not click(_, "pickerrefresh", _), not clear_cache().
update picker("", "", false, 0) :- clear_cache().
update picker(u, t, true, 0) :- pick_song(_, u, t), not clear_cache().
update picker(u, t, true, o) :- choose_page(_, o), picker(u, t, true, _), not pick_song(_, _, _), not clear_cache().
update picker(u, t, false, o) :-
  (click(_, "pickerclose", _) || click(_, "smartshuffle", _)), picker(u, t, _, o),
  not pick_song(_, _, _), not choose_page(_, _),
  not clear_cache().
update choices_fetched(0, 0, false) :- clear_cache().
update choices_fetched(t, o, m) :-
  api_done(r, id, true, _), api_page(r, id, m, _), job(id, "playlist_choices"), picker(_, _, _, o), now(r, t),
  not clear_cache().
delete playlist_choice(p, _, _) :- playlist_choice(p, _, _), clear_cache().
delete playlist_choice(p, _, _) :-
  playlist_choice(p, _, _), api_done(_, id, true, _), api_page(_, id, _, _), job(id, "playlist_choices").
upsert playlist_choice(p, u, t) :-
  api_item(job: id, pos: p, uri: u, title: t, kind: "playlist", ..), job(id, "playlist_choices"), p >= 0,
  p < 50, not clear_cache().

// Only one Web API operation runs at a time. Replies must match its id.
view navigate(rid: int, kind: str, arg: str, offset: int, title: str) { key (). }
navigate(r, "tracks", "", 0, "Liked songs") :- click(r, "liked", _), not job(_, _), tick(r).
navigate(r, "albums", "", 0, "Albums") :- click(r, "albums", _), not job(_, _), tick(r).
navigate(r, "playlists", "", 0, "Playlists") :- click(r, "playlists", _), not job(_, _), tick(r).
navigate(r, "shows", "", 0, "Podcasts") :- click(r, "podcasts", _), not job(_, _), tick(r).
navigate(r, "search", t, 0, "Search results") :-
  submitted(r, "search", _), field(r, "query", t), t != "", len(t) <= 250, not job(_, _), tick(r),
  not click(_, _, _).
navigate(r, k, u, 0, t) :-
  click(r, "open", p), item(pos: p, uri: u, title: t, kind: k, ..), browsable(k), not job(_, _), tick(r).
navigate(r, k, a, o, t) :- click(r, "refresh", _), location(k, a, o, t), not job(_, _), tick(r).
navigate(r, k, a, o + s, t) :-
  click(r, "nextpage", _), location(k, a, o, t), pagination(true, s), not job(_, _), tick(r).
navigate(r, k, a, (if o >= s then o - s else 0), t) :-
  click(r, "prevpage", _), location(k, a, o, t), pagination(_, s), o > 0, not job(_, _), tick(r).

view work(rid: int, action: str, arg: str, extra: str) { key (). }
work(r, "status", "", "") :- boot(r), tick(r).
work(r, "play_context", c, context_spec(k, u, "keep")) :-
  click(r, "playrow", p), item(pos: p, uri: u, kind: "track", ..), location(k, c, _, _),
  collection(k), not job(_, _), tick(r), not boot(_), not navigate(_, _, _, _, _).
work(r, "play_context", c, context_spec(k, "", "keep")) :-
  click(r, "playcontext", _), location(k, c, _, _), collection(k), not job(_, _), tick(r),
  not boot(_), not navigate(_, _, _, _, _).
work(r, "play_context", c, context_spec(k, "", "on")) :-
  click(r, "shufflecontext", _), location(k, c, _, _), collection(k), not job(_, _), tick(r),
  not boot(_), not navigate(_, _, _, _, _).
work(r, "status", "", "") :-
  click(r, "playerstatus", _), not job(_, _), not boot(_), not navigate(_, _, _, _, _), tick(r).
work(r, "browse", a, page_spec(k, o)) :- navigate(r, k, a, o, _), tick(r), not boot(_), not cache_match(_).
work(r, "login", c, "") :-
  submitted(r, "login", _), field(r, "client", c), len(c) == 32, not job(_, _), tick(r), not boot(_),
  not navigate(_, _, _, _, _), not click(_, _, _).
work(r, "soloist", p, k) :-
  submitted(r, "soloist", _), field(r, "exe", p), field(r, "apikey", k), len(p) <= 2000, len(k) <= 4096,
  not job(_, _), tick(r), not boot(_), not navigate(_, _, _, _, _), not click(_, _, _).
work(r, "logout", "", "") :- click(r, "logout", _), not job(_, _), tick(r), not boot(_), not navigate(_, _, _, _, _).
work(r, "devices", "", "") :-
  click(r, "devices", _), devices_fetched(at), now(r, t), (at == 0 || t < at || t - at >= 30000),
  not job(_, _), tick(r), not boot(_), not navigate(_, _, _, _, _).
work(r, "devices", "", "") :-
  click(r, "refreshdevices", _), not job(_, _), tick(r), not boot(_), not navigate(_, _, _, _, _).
work(r, "transfer", d, "") :-
  click(r, "transfer", i), device(pos: i, id: d, restricted: false, ..), not job(_, _), tick(r), not boot(_),
  not navigate(_, _, _, _, _).
work(r, "save", u, "") :-
  click(r, "save", _), selected(p), item(pos: p, uri: u, ..), not job(_, _), tick(r), not boot(_),
  not navigate(_, _, _, _, _).
work(r, "unsave", u, "") :-
  click(r, "unsave", _), selected(p), item(pos: p, uri: u, ..), not job(_, _), tick(r), not boot(_),
  not navigate(_, _, _, _, _).
work(r, "save", u, "") :-
  click(r, "likerow", p), item(pos: p, uri: u, kind: "track", ..), not job(_, _), tick(r), not boot(_),
  not navigate(_, _, _, _, _).
work(r, "unsave", u, "") :-
  click(r, "unlikerow", p), item(pos: p, uri: u, kind: "track", ..), not job(_, _), tick(r), not boot(_),
  not navigate(_, _, _, _, _).
work(r, "save", u, "") :-
  click(r, "likeplaying", _), player(uri: u, ..), starts_with(u, "spotify:track:"), not job(_, _), tick(r),
  not boot(_), not navigate(_, _, _, _, _).
work(r, "playlist_choices", "", show(o)) :-
  choose_page(r, o), click(r, name, _),
  (name == "addrow" || name == "addplaying" || name == "pickernext" || name == "pickerprev" || name == "pickerrefresh"),
  not choices_cached(), not job(_, _), tick(r), not boot(_), not navigate(_, _, _, _, _).
work(r, "add_playlist", u, d) :-
  click(r, "pickplaylist", p), picker(u, _, true, _), playlist_choice(p, d, _), not job(_, _), tick(r),
  not boot(_), not navigate(_, _, _, _, _), not choose_page(_, _).
work(r, "create_playlist", t, "Created with Spoltify") :-
  submitted(r, "create", _), field(r, "title", t), t != "", len(t) <= 100, not job(_, _), tick(r),
  not boot(_), not navigate(_, _, _, _, _), not click(_, _, _).
work(r, "rename_playlist", u, t) :-
  submitted(r, "rename", _), field(r, "title", t), t != "", len(t) <= 100, location("playlist", u, _, _),
  not job(_, _), tick(r), not boot(_), not navigate(_, _, _, _, _), not click(_, _, _).
work(r, "add_playlist", u, d) :-
  click(r, "addplaylist", _), selected(p), item(pos: p, uri: u, kind: "track", ..), destination(d, _),
  d != "", not job(_, _), tick(r), not boot(_), not navigate(_, _, _, _, _).
work(r, "remove_playlist", u, d) :-
  click(r, "removeplaylist", _), selected(p), item(pos: p, uri: u, kind: "track", ..),
  location("playlist", d, _, _), not job(_, _), tick(r), not boot(_), not navigate(_, _, _, _, _).

exec_input(r, r, adapter_command(), "", request(a, b, c)) :- work(r, a, b, c).
set_text(r, "apikey", 0, "", 0, 0) :- work(r, "soloist", _, _).
upsert job(r, a) :- work(r, a, _, _).
delete job(_, _) :- boot(_).
delete job(id, _) :- api_done(_, id, _, _).
delete job(id, _) :- job(id, a), now(_, t), t > id + work_timeout(a).
upsert raw(id, s) :- exec_done(_, id, 0, s), job(id, _), len(s) <= 262144.
delete raw(_, _) :- api_done(_, _, _, _).
delete raw(_, _) :- boot(_).
view failure(message: str) { key (). }
failure("The Spotify adapter failed to start. Rebuild Spoltify and check that Python is installed.") :-
  exec_done(_, id, c, _), job(id, _), c != 0.
failure("Spotify took too long to respond. Try again.") :-
  job(id, a), now(_, t), t > id + work_timeout(a), not exec_done(_, _, _, _).
delete job(_, _) :- failure(_).
update notice(m, true) :- failure(m).
update notice(m, !ok) :- api_done(_, id, ok, m), job(id, _), m != "", not failure(_).
update notice("Waiting for Spotify...", false) :-
  work(_, a, _, _), a != "login", a != "soloist", not failure(_), not api_done(_, _, _, _).
update notice("Setting up your player. The download may take a couple of minutes...", false) :-
  work(_, "soloist", _, _), not failure(_), not api_done(_, _, _, _).
update notice("Finish signing in in your browser. This can take a few minutes.", false) :-
  work(_, "login", _, _), not failure(_), not api_done(_, _, _, _).
update notice(m, true) :- player_error(_, m), not work(_, _, _, _), not api_done(_, _, _, _), not failure(_).
update notice("", false) :-
  cache_match(_), not work(_, _, _, _), not player_error(_, _), not api_done(_, _, _, _), not failure(_).
update account(c) :- api_account(_, id, c), job(id, _).
update location(k, a, o, t) :- navigate(_, k, a, o, t).
update screen("library") :- navigate(_, _, _, _, _).
update screen("settings") :- click(_, "settings", _), not navigate(_, _, _, _, _).
update screen("queue") :- click(_, "queue", _), not navigate(_, _, _, _, _).
update screen("devices") :- click(_, "devices", _), not navigate(_, _, _, _, _).
update pagination(m, s) :- api_page(_, id, m, s), job(id, "browse"), s > 0, s <= 50.
update pagination(m, step) :- cache_match(s), cached_page(slot: s, more: m, step: step, ..), not job(_, _).
delete item(pos: p, ..) :-
  item(pos: p, ..), navigate(_, _, _, _, _), not click(_, "refresh", _),
  not cache_restore(p, _, _, _, _, _, _, _, _).
delete item(pos: p, ..) :- item(pos: p, ..), cache_response(id, _, _, _), not api_item(job: id, pos: p, ..).
delete item(pos: p, ..) :- item(pos: p, ..), boot(_).
delete item(pos: p, ..) :- item(pos: p, ..), work(_, "logout", _, _).
upsert item(p, u, t, a, b, ms, c, k, l) :-
  api_item(job: id, pos: p, uri: u, title: t, artist: a, album: b, ms: ms, cover: c, kind: k, link: l, ..),
  job(id, "browse"), p >= 0, p < 50.
upsert item(p, u, t, a, b, ms, c, k, l) :- cache_restore(p, u, t, a, b, ms, c, k, l), not job(_, _), p >= 0, p < 50.
delete device(pos: p, ..) :- device(pos: p, ..), api_devices(_, _).
upsert device(p, d, t, a, x) :- api_device(_, id, p, d, t, a, x), job(id, "devices"), p >= 0, p < 50.
delete selected(_) :- navigate(_, _, _, _, _).
delete selected(_) :- boot(_).
upsert selected(p) :- click(_, "select", p), item(pos: p, ..).
update destination(u, t) :- click(_, "destination", p), item(pos: p, uri: u, title: t, kind: "playlist", ..).
update connection(b, m) :- player_connection(_, b, m).
update playback_context(u, t, s) :-
  playback_context_event(_, u, t, s), not boot(_), not player_connection(_, false, _).
update playback_context("", "", false) :- boot(_) || player_connection(_, false, _).
update player(t, a, u, c, p, ac, ms, d, v, s, rep) :-
  playback(_, t, a, u, c, p, ac, ms, d, v, s, rep), ms >= 0, d >= 0, v >= 0, v <= 100.
delete queued(p, _, _, _, _) :- queued(p, _, _, _, _), queue_reset(_).
delete queued(p, _, _, _, _) :- queued(p, _, _, _, _), boot(_).
upsert queued(p, u, t, a, ms) :- queue_item(_, p, u, t, a, ms), p >= 0, p < 50.

view control(rid: int, action: str, arg: str) { key (). }
control(r, "play", u) :-
  click(r, "playrow", p), item(pos: p, uri: u, kind: k, ..), playable(k), location(context, _, _, _),
  (k != "track" || !collection(context)), tick(r).
control(r, "play", u) :- click(r, "playqueue", p), queued(p, u, _, _, _), tick(r).
control(r, "toggle", "") :- click(r, "toggle", _), tick(r).
control(r, "skip_next", "") :- click(r, "next", _), tick(r).
control(r, "skip_prev", "") :- click(r, "previous", _), tick(r).
control(r, "activate", "") :- click(r, "activate", _), tick(r).
control(r, "get_queue", "") :- (click(r, "queue", _) || click(r, "refreshqueue", _)), tick(r).
control(r, "set_shuffle", yes(!s)) :- click(r, "shuffle", _), player(shuffle: s, ..), tick(r).
control(r, "repeat", (if rep == "off" then "context" else if rep == "context" then "track" else "off")) :-
  click(r, "repeat", _), player(repeat: rep, ..), tick(r).
control(r, "add_to_queue", u) :- click(r, "enqueue", p), item(pos: p, uri: u, kind: "track", ..), tick(r).
control(r, "seek", s) :-
  widget(r, "seek", 0, "change", s), some(n) = int(s), n >= 0, player(duration: d, ..), n <= d, tick(r),
  not click(_, _, _), not submitted(_, _, _).
control(r, "set_volume", s) :-
  widget(r, "volume", 0, "change", s), some(n) = int(s), n >= 0, n <= 100, tick(r), not click(_, _, _),
  not submitted(_, _, _).
control(r, "play", s) :-
  submitted(r, "uri", _), field(r, "uri", s), starts_with(s, "spotify:"), len(s) <= 100, tick(r),
  not click(_, _, _).
update command(r, a, b) :- control(r, a, b).
open_url(r, l) :- click(r, "spotify", p), item(pos: p, link: l, ..), starts_with(l, "https://open.spotify.com/").
window_title("Spoltify").

view busy(value: bool) { key (). }
busy(true) :- job(_, _).
busy(false) :- not job(_, _).
view chosen(pos: int, uri: str, title: str, kind: str) { key (). }
chosen(p, u, t, k) :- selected(p), item(pos: p, uri: u, title: t, kind: k, ..).

page {
 {with appearance(dark)}
 <div class="layout" data-theme={if dark then "dark" else "light"}>
  <aside class="sidebar">
   <div class="wordmark"><span class="mark" aria-hidden="true"></span><span>Spoltify</span></div>
   <p class="tagline">Room for your music.</p>
   {with screen(s)}{with location(k, _, _, _)}
   <nav aria-label="Music library">
    <button #liked data-icon="heart" class={navclass("tracks", if s == "library" then k else s)}>Liked songs</button>
    <button #albums data-icon="album" class={navclass("albums", if s == "library" then k else s)}>Albums</button>
    <button #playlists data-icon="playlist" class={navclass("playlists", if s == "library" then k else s)}>Playlists</button>
    <button #podcasts data-icon="podcast" class={navclass("shows", if s == "library" then k else s)}>Podcasts</button>
    <button #queue data-icon="queue" class={navclass("queue", s)}>Up next</button>
    <button #devices data-icon="devices" class={navclass("devices", s)}>Devices</button>
   </nav>
   <button #settings data-icon="settings" class={navclass("settings", s)}>Settings</button>
   {/with}{/with}
   <button #theme class="nav theme-toggle" data-icon={if dark then "sun" else "moon"} aria-label={if dark then "Switch to light mode" else "Switch to dark mode"} title={if dark then "Switch to light mode" else "Switch to dark mode"}>{if dark then "Light mode" else "Dark mode"}</button>
   <div class="sidebar-foot"><span class="small">Music from Spotify</span><p>A little less on your desktop.</p></div>
  </aside>
  <main>
   {with busy(b)}
   <header class="topbar"><form #search class="search"><input name="query" aria-label="Search Spotify" placeholder="Songs, artists, albums, playlists" maxlength="250" required="true"><button data-icon="search" disabled={yes(b)}>Search</button></form><span class="connection">{with account(a)}{if a then "Library connected" else "Library not connected"}{/with}</span></header>
   <div class="notice" role="status" aria-live="polite">{with notice(m, e)}<p class={if e then "error" else ""}>{m}</p>{/with}</div>
   {with screen(current)}
    <section class="settings" hidden={yes(current != "settings")}>
     <h1>Connect your music</h1>
     <p class="intro">Connect your library, pair this PC, and make yourself at home.</p>
     <div class="setup-grid">
      <section><h2>Spotify library</h2><p>Create a Web API app in Spotify's dashboard, then add this redirect URI exactly.</p><p><a href="https://developer.spotify.com/dashboard">Open Spotify developer dashboard</a></p><code>http://127.0.0.1:18743/callback</code>
       <form #login><label>Client ID<input name="client" placeholder="Your app's Client ID" minlength="32" maxlength="32" required="true" autocomplete="off"></label><button data-icon="login" class="primary" disabled={yes(b)}>Sign in with Spotify</button></form>
       <button #logout data-icon="logout" class="quiet" disabled={yes(b)}>Sign out of library</button>
      </section>
      <section><h2>Playback on this PC</h2><p>Spoltify downloads and sets up Spotify's official player for you.</p><p><a href="https://developer.spotify.com/dashboard/soloist">Create your Soloist API key</a></p>
       <form #soloist><label>Soloist API key<input #apikey name="apikey" type="password" autocomplete="off" placeholder="Your key, or leave blank to reuse the saved key" maxlength="4096"></label><details><summary>Use an existing player instead</summary><label>Player executable<input name="exe" placeholder="C:\Music\Soloist\soloist.exe" maxlength="2000"></label></details><p class="small"><span>{"Downloads directly from Spotify. By using Soloist, you accept "}</span><a href="https://www.spotify.com/legal/end-user-agreement/">Spotify's terms</a><span>{". "}</span><a href="https://developer.spotify.com/documentation/soloist/reference/downloads-and-updates">Official downloads and updates</a></p><button data-icon="download" class="primary" disabled={yes(b)}>Install / update player</button></form>
       <button #playerstatus data-icon="status" class="quiet" disabled={yes(b)}>Check player status</button>
       <p class="small">Then select Spoltify in Spotify Connect once to pair. Keys are encrypted for your Windows account.</p>
      </section>
     </div>
     <details><summary>Already have a Spotify URI?</summary><form #uri class="inline"><input name="uri" placeholder="spotify:track:..." maxlength="100" required="true" aria-label="Spotify URI"><button data-icon="play">Play on this PC</button></form></details>
     <p class="small">Soloist builds expire after 90 days. Offline downloads, lyrics, video and Spotify's personalized Home are not included.</p>
    </section>
   {/with}
   {with screen(current)}
    <section class="library" hidden={yes(current != "library")}>
     {with location(k, a, o, t)}<div class="section-head"><div><p class="small">Your collection</p><h1>{t}</h1></div><button #refresh data-icon="refresh" disabled={yes(b)}>Refresh</button></div>
     {if collection(k)}<div class="collection-actions"><button #playcontext data-icon="play" class="primary" disabled={yes(b)}>{if k == "tracks" then "Play Liked songs" else "Play this " ++ k}</button><button #shufflecontext data-icon="shuffle" disabled={yes(b)}>Shuffle</button><span class="small">Plays the whole collection</span></div>{/if}
     {if k == "playlists"}<form #create class="inline"><input name="title" placeholder="New private playlist" aria-label="New playlist name" maxlength="100" required="true"><button data-icon="plus" disabled={yes(b)}>Create playlist</button></form>{/if}
     {if k == "playlist"}<form #rename class="inline"><input name="title" placeholder="New playlist name" aria-label="Rename playlist" maxlength="100" required="true"><button data-icon="edit" disabled={yes(b)}>Rename</button></form>{/if}
     <div class="table-wrap"><table><thead><tr><th class="number">#</th><th>Title</th><th class="album-col">Album / type</th><th>Time</th><th><span class="sr-only">Actions</span></th></tr></thead><tbody>
      {for item(p, u, title, artist, album, ms, cover, kind, link)}
       <tr #row[p]><td class="number">{show(o + p + 1)}</td><td><div class="song-cell">{if cover != ""}<img src={cover} alt="" loading="lazy" decoding="async" width="40" height="40">{/if}<button #select[p] class="song-title"><strong>{title}</strong><span>{artist}</span></button></div></td><td class="album-col">{if album != "" then album else kind}</td><td class="time">{if ms > 0 then clock_text(ms) else ""}</td><td><div class="row-actions">{if playable(kind)}<button #playrow[p] disabled={yes(b)} data-icon="play" class="icon-button" aria-label={"Play " ++ title} title="Play"></button>{/if}{if browsable(kind)}<button #open[p] data-icon="right" disabled={yes(b)}>Open</button>{/if}{if kind == "track"}<button #enqueue[p] data-icon="queue-add" class="icon-button" title="Add to queue" aria-label={"Queue " ++ title}></button>{if k == "tracks"}<button #unlikerow[p] data-icon="heart-filled" class="icon-button" disabled={yes(b)} title="Remove from Liked songs" aria-label={"Unlike " ++ title}></button>{/if}{if k != "tracks"}<button #likerow[p] data-icon="heart" class="icon-button" disabled={yes(b)} title="Save to Liked songs" aria-label={"Like " ++ title}></button>{/if}<button #addrow[p] data-icon="playlist-add" class="icon-button" disabled={yes(b)} title="Add to playlist" aria-label={"Add " ++ title ++ " to a playlist"}></button>{/if}{if kind == "playlist"}<button #destination[p] data-icon="check" title="Use as add-to playlist">Choose</button>{/if}<button #spotify[p] data-icon="external" class="icon-button" title="Open on Spotify" aria-label={"Open " ++ title ++ " on Spotify"}></button></div></td></tr>
      {/for}
     </tbody></table></div>
     {with not item(..)}<div class="empty"><h2>{if b then "Loading your music..." else "No music on this page"}</h2><p>{if b then "Fetching one page from Spotify." else "Try a search, pick another section, or connect your library in Settings."}</p></div>{/with}
     <div class="pagination"><button #prevpage data-icon="left" disabled={yes(b || o == 0)}>Previous</button><span>Page starting at {show(o + 1)}</span>{with pagination(m, _)}<button #nextpage data-icon="right" disabled={yes(b || !m)}>Next</button>{/with}</div>
     {/with}
     {with chosen(p, u, t, k)}<div class="selection"><strong>{t}</strong><div class="selection-actions"><button #save data-icon="heart" disabled={yes(b)}>Save to library</button><button #unsave data-icon="trash" disabled={yes(b)}>Remove from library</button>{if k == "track"}{with destination(d, name)}<button #addplaylist data-icon="playlist-add" disabled={yes(b || d == "")}>{"Add to: " ++ name}</button>{/with}{with location("playlist", _, _, _)}<button #removeplaylist data-icon="trash" disabled={yes(b)}>Remove song from playlist</button>{/with}{/if}</div></div>{/with}
    </section>
   {/with}
   {with screen(current)}<section hidden={yes(current != "queue")}><div class="section-head"><div><p class="small">{with playback_context(_, title, _)}{if title != "" then "From " ++ title else "Playback on this PC"}{/with}</p><h1>Up next</h1></div><button #refreshqueue data-icon="refresh">Refresh queue</button></div><ol class="queue-list">{for queued(p, u, t, a, ms)}<li #queued[p]><span>{show(p + 1)}</span><button #playqueue[p]><strong>{t}</strong><span>{a}</span></button><span>{clock_text(ms)}</span></li>{/for}</ol>{with not queued(_, _, _, _, _)}<div class="empty"><h2>Your queue is clear</h2><p>Use the queue icon beside a song to add it here.</p></div>{/with}</section>{/with}
   {with screen(current)}<section hidden={yes(current != "devices")}><div class="section-head"><div><p class="small">Spotify Connect</p><h1>Where to listen</h1></div><button #refreshdevices data-icon="refresh" disabled={yes(b)}>Refresh devices</button></div><button #activate data-icon="devices" class="primary">Listen on this PC</button><p>The playback bar controls this PC. Transfer to another device below.</p><ul class="devices">{for device(p, id, t, a, x)}<li #device[p]><strong>{t}</strong><span>{if a then "Playing here" else if x then "Managed by Spotify" else "Available"}</span><button #transfer[p] data-icon="transfer" disabled={yes(b || x)}>Transfer</button></li>{/for}</ul></section>{/with}
   {/with}
   {with picker(u, title, opened, o)}{with busy(b)}
   <section class="playlist-picker" hidden={yes(!opened)} aria-label="Add song to a playlist">
    <div class="picker-heading"><h2>Add to playlist</h2><button #pickerclose data-icon="close" title="Close playlist picker" class="icon-button" aria-label="Close playlist picker"></button></div>
    <p>{title}</p><div class="picker-list">{for playlist_choice(p, list, name)}<button #pickplaylist[p] data-icon="playlist" disabled={yes(b)}>{name}</button>{/for}</div>
    {with not playlist_choice(_, _, _)}<p>{if b then "Loading playlists..." else "No playlists here. Create one in Playlists first."}</p>{/with}
    <div class="picker-pages"><button #pickerprev data-icon="left" disabled={yes(b || o == 0)}>Previous</button><button #pickerrefresh data-icon="refresh" disabled={yes(b)}>Refresh</button>{with choices_fetched(_, offset, more)}<button #pickernext data-icon="right" disabled={yes(b || offset != o || !more)}>Next</button>{/with}</div>
   </section>{/with}{/with}
   {with smart_help(opened)}{with playback_context(_, _, smart)}
   <section class="playlist-picker smart-help" hidden={yes(!opened)} aria-label="Smart Shuffle">
    <div class="picker-heading"><h2>{if smart then "Smart Shuffle is on" else "Discover with Smart Shuffle"}</h2><button #smartclose class="icon-button" data-icon="close" aria-label="Close Smart Shuffle help" title="Close"></button></div>
    <p>Spotify mixes recommendations into Liked songs or a playlist. Enable Smart Shuffle in Spotify on your phone or PC while Spoltify is selected in Connect.</p>
    <p class="small">The switch is currently available in Spotify's app. New songs will play here and appear in Up next.</p>
   </section>{/with}{/with}
  </main>
  {with player(t, a, u, c, playing, active, pos, duration, volume, shuffle, repeat)}
  <footer class="player"><div class="now-playing">{if c != ""}<img src={c} alt="" width="52" height="52">{/if}<div><strong>{t}</strong><span>{a}</span><span class="small">{if active then "On this PC" else "This PC is inactive"}</span>{if starts_with(u, "spotify:track:")}<div class="song-actions">{with busy(b)}<button #likeplaying data-icon="heart" title="Like current song" aria-label="Like current song" class="icon-button" disabled={yes(b)}></button><button #addplaying data-icon="playlist-add" title="Add current song to a playlist" aria-label="Add current song to a playlist" class="icon-button" disabled={yes(b)}></button>{/with}</div>{/if}</div></div><div class="transport"><div class="transport-buttons"><button #shuffle data-icon="shuffle" aria-pressed={yes(shuffle)} class={if shuffle then "enabled" else "quiet"} aria-label="Toggle shuffle" title="Shuffle"></button>{with smart_help(opened)}{with playback_context(_, _, smart)}<button #smartshuffle data-icon="sparkles" class={if smart then "enabled smart-active" else "quiet"} aria-expanded={yes(opened)} aria-label={if smart then "Smart Shuffle is on. How to change it" else "Enable Smart Shuffle in Spotify"} title={if smart then "Smart Shuffle is on" else "Smart Shuffle: enable in Spotify"}></button>{/with}{/with}<button #previous data-icon="previous" class="icon-button" aria-label="Previous track" title="Previous"></button><button #toggle data-icon={if playing then "pause" else "play"} title={if playing then "Pause" else "Play"} class="play" aria-label={if playing then "Pause" else "Play"}></button><button #next data-icon="next" class="icon-button" aria-label="Next track" title="Next"></button><button #repeat data-icon={if repeat == "track" then "repeat-one" else "repeat"} title={"Repeat: " ++ repeat} aria-pressed={yes(repeat != "off")} class={if repeat != "off" then "enabled" else "quiet"} aria-label={"Repeat: " ++ repeat ++ ". Change repeat mode"}></button></div><ol-range #seek[0] label="Playback position" value={show(pos)} max={show(duration)} unit="time"></ol-range></div><div class="volume"><ol-range #volume[0] label="Volume" value={show(volume)} max="100" unit="volume"></ol-range>{with connection(_, m)}<span class="small">{m}</span>{/with}</div></footer>
  {/with}
  {with command(id, a, b)}<ol-spotify-io #io[0] command-id={show(id)} command={a} argument={b}></ol-spotify-io>{/with}
  {with raw(id, data)}<ol-api-result #result[0] job={show(id)} payload={data}></ol-api-result>{/with}
 </div>
 {/with}
}
