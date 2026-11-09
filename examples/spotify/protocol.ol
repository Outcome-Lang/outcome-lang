// Untrusted adapter packets are reduced deterministically before entering state.
// Grouping proves one row per position, even for a malformed duplicate packet.
// collect sorts records by fields. The right fold below selects the first
// sorted row, not the last arrival: packet order cannot change the winner.
// Empty batches produce no fact, so the fold's seed is never emitted.
// This adapter deliberately repairs duplicates. Compare range/nearby.ol for
// checked input contracts that reject a whole invalid batch before evaluation.

type ApiDonePacket = (rid: int, job: int, ok: bool, message: str).
input wire_api_done(rid: int, job: int, ok: bool, message: str)
view api_done_batch(rows: list<ApiDonePacket>) { key (). }
api_done_batch(collect((rid: rid, job: job, ok: ok, message: message))) :-
  wire_api_done(rid, job, ok, message), tick(rid).
view api_done(rid: int, job: int, ok: bool, message: str) { key (). }
api_done(x.rid, x.job, x.ok, x.message) :-
  api_done_batch(rows),
  x = fold rows from (rid: 0, job: 0, ok: false, message: "")
    with (packet, selected) => packet.

type ApiAccountPacket = (rid: int, job: int, connected: bool).
input wire_api_account(rid: int, job: int, connected: bool)
view api_account_batch(rows: list<ApiAccountPacket>) { key (). }
api_account_batch(collect((rid: rid, job: job, connected: connected))) :-
  wire_api_account(rid, job, connected), tick(rid).
view api_account(rid: int, job: int, connected: bool) { key (). }
api_account(x.rid, x.job, x.connected) :-
  api_account_batch(rows),
  x = fold rows from (rid: 0, job: 0, connected: false)
    with (packet, selected) => packet.

type ApiPagePacket = (rid: int, job: int, more: bool, step: int).
input wire_api_page(rid: int, job: int, more: bool, step: int)
view api_page_batch(rows: list<ApiPagePacket>) { key (). }
api_page_batch(collect((rid: rid, job: job, more: more, step: step))) :-
  wire_api_page(rid, job, more, step), tick(rid).
view api_page(rid: int, job: int, more: bool, step: int) { key (). }
api_page(x.rid, x.job, x.more, x.step) :-
  api_page_batch(rows),
  x = fold rows from (rid: 0, job: 0, more: false, step: 0)
    with (packet, selected) => packet.

type ApiItemPacket = (rid: int, job: int, pos: int, uri: str, title: str, artist: str, album: str, ms: int, cover: str, kind: str, link: str).
input wire_api_item(rid: int, job: int, pos: int, uri: str, title: str, artist: str, album: str, ms: int, cover: str, kind: str, link: str)
view api_item_batch(pos: int, rows: list<ApiItemPacket>) { key pos. }
api_item_batch(pos, collect((rid: rid, job: job, pos: pos, uri: uri, title: title, artist: artist, album: album, ms: ms, cover: cover, kind: kind, link: link))) :-
  wire_api_item(rid, job, pos, uri, title, artist, album, ms, cover, kind, link), tick(rid).
view api_item(rid: int, job: int, pos: int, uri: str, title: str, artist: str, album: str, ms: int, cover: str, kind: str, link: str) { key pos. }
api_item(x.rid, x.job, pos, x.uri, x.title, x.artist, x.album, x.ms, x.cover, x.kind, x.link) :-
  api_item_batch(pos, rows),
  x = fold rows from (rid: 0, job: 0, pos: 0, uri: "", title: "", artist: "", album: "", ms: 0, cover: "", kind: "", link: "")
    with (packet, selected) => packet.

type ApiDevicesPacket = (rid: int, job: int).
input wire_api_devices(rid: int, job: int)
view api_devices_batch(rows: list<ApiDevicesPacket>) { key (). }
api_devices_batch(collect((rid: rid, job: job))) :-
  wire_api_devices(rid, job), tick(rid).
view api_devices(rid: int, job: int) { key (). }
api_devices(x.rid, x.job) :-
  api_devices_batch(rows),
  x = fold rows from (rid: 0, job: 0)
    with (packet, selected) => packet.

type ApiDevicePacket = (rid: int, job: int, pos: int, id: str, title: str, active: bool, restricted: bool).
input wire_api_device(rid: int, job: int, pos: int, id: str, title: str, active: bool, restricted: bool)
view api_device_batch(pos: int, rows: list<ApiDevicePacket>) { key pos. }
api_device_batch(pos, collect((rid: rid, job: job, pos: pos, id: id, title: title, active: active, restricted: restricted))) :-
  wire_api_device(rid, job, pos, id, title, active, restricted), tick(rid).
view api_device(rid: int, job: int, pos: int, id: str, title: str, active: bool, restricted: bool) { key pos. }
api_device(x.rid, x.job, pos, x.id, x.title, x.active, x.restricted) :-
  api_device_batch(pos, rows),
  x = fold rows from (rid: 0, job: 0, pos: 0, id: "", title: "", active: false, restricted: false)
    with (packet, selected) => packet.

type PlaybackPacket = (rid: int, title: str, artist: str, uri: str, cover: str, playing: bool, active: bool, position: int, duration: int, volume: int, shuffle: bool, repeat: str).
input wire_playback(rid: int, title: str, artist: str, uri: str, cover: str, playing: bool, active: bool, position: int, duration: int, volume: int, shuffle: bool, repeat: str)
view playback_batch(rows: list<PlaybackPacket>) { key (). }
playback_batch(collect((rid: rid, title: title, artist: artist, uri: uri, cover: cover, playing: playing, active: active, position: position, duration: duration, volume: volume, shuffle: shuffle, repeat: repeat))) :-
  wire_playback(rid, title, artist, uri, cover, playing, active, position, duration, volume, shuffle, repeat), tick(rid).
view playback(rid: int, title: str, artist: str, uri: str, cover: str, playing: bool, active: bool, position: int, duration: int, volume: int, shuffle: bool, repeat: str) { key (). }
playback(x.rid, x.title, x.artist, x.uri, x.cover, x.playing, x.active, x.position, x.duration, x.volume, x.shuffle, x.repeat) :-
  playback_batch(rows),
  x = fold rows from (rid: 0, title: "", artist: "", uri: "", cover: "", playing: false, active: false, position: 0, duration: 0, volume: 0, shuffle: false, repeat: "")
    with (packet, selected) => packet.

type PlayerConnectionPacket = (rid: int, ready: bool, message: str).
input wire_player_connection(rid: int, ready: bool, message: str)
view player_connection_batch(rows: list<PlayerConnectionPacket>) { key (). }
player_connection_batch(collect((rid: rid, ready: ready, message: message))) :-
  wire_player_connection(rid, ready, message), tick(rid).
view player_connection(rid: int, ready: bool, message: str) { key (). }
player_connection(x.rid, x.ready, x.message) :-
  player_connection_batch(rows),
  x = fold rows from (rid: 0, ready: false, message: "")
    with (packet, selected) => packet.

type PlaybackContextPacket = (rid: int, uri: str, title: str, smart: bool).
input wire_playback_context(rid: int, uri: str, title: str, smart: bool)
view playback_context_batch(rows: list<PlaybackContextPacket>) { key (). }
playback_context_batch(collect((rid: rid, uri: uri, title: title, smart: smart))) :-
  wire_playback_context(rid, uri, title, smart), tick(rid).
view playback_context_event(rid: int, uri: str, title: str, smart: bool) { key (). }
playback_context_event(x.rid, x.uri, x.title, x.smart) :-
  playback_context_batch(rows),
  x = fold rows from (rid: 0, uri: "", title: "", smart: false)
    with (packet, selected) => packet.

type QueueResetPacket = (rid: int).
input wire_queue_reset(rid: int)
view queue_reset_batch(rows: list<QueueResetPacket>) { key (). }
queue_reset_batch(collect((rid: rid))) :-
  wire_queue_reset(rid), tick(rid).
view queue_reset(rid: int) { key (). }
queue_reset(x.rid) :-
  queue_reset_batch(rows),
  x = fold rows from (rid: 0)
    with (packet, selected) => packet.

type QueueItemPacket = (rid: int, pos: int, uri: str, title: str, artist: str, ms: int).
input wire_queue_item(rid: int, pos: int, uri: str, title: str, artist: str, ms: int)
view queue_item_batch(pos: int, rows: list<QueueItemPacket>) { key pos. }
queue_item_batch(pos, collect((rid: rid, pos: pos, uri: uri, title: title, artist: artist, ms: ms))) :-
  wire_queue_item(rid, pos, uri, title, artist, ms), tick(rid).
view queue_item(rid: int, pos: int, uri: str, title: str, artist: str, ms: int) { key pos. }
queue_item(x.rid, pos, x.uri, x.title, x.artist, x.ms) :-
  queue_item_batch(pos, rows),
  x = fold rows from (rid: 0, pos: 0, uri: "", title: "", artist: "", ms: 0)
    with (packet, selected) => packet.

type PlayerErrorPacket = (rid: int, message: str).
input wire_player_error(rid: int, message: str)
view player_error_batch(rows: list<PlayerErrorPacket>) { key (). }
player_error_batch(collect((rid: rid, message: message))) :-
  wire_player_error(rid, message), tick(rid).
view player_error(rid: int, message: str) { key (). }
player_error(x.rid, x.message) :-
  player_error_batch(rows),
  x = fold rows from (rid: 0, message: "")
    with (packet, selected) => packet.
