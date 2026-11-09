import fs from 'node:fs';
import path from 'node:path';
const out = process.argv[2];
if (!out) throw new Error('usage: node make-traces.mjs OUTPUT-DIRECTORY');
fs.mkdirSync(out, { recursive: true });
const value = v => typeof v === 'string' ? '#' + Buffer.byteLength(v) + ':' + v
  : typeof v === 'boolean' ? v ? 'T' : 'F' : '(z ' + v + ')';
const fact = ([r, ...vs]) => '(' + [r, ...vs.map(value)].join(' ') + ')';
const save = (name, frames) => fs.writeFileSync(path.join(out, name + '.trace'), frames.map(f => '(' + f.map(fact).join(' ') + ')').join('\n') + '\n');
const control = [];
for (let i = 0; i < 60; i++) control.push([['add', i, 'track-' + i + '-🎵']]);
for (let i = 0; i < 30; i++) control.push([['del', i]]);
for (let i = 0; i < 10; i++) control.push([]);
save('control', control);

// Cadence's actual OL state machine. Synthetic API replies only; no network,
// account, audio or real Spotify data. References are computed separately in OL.
const frames = [];
const tick = (...facts) => {
  const n = frames.length + 1;
  frames.push([['tick'], ['now', n], ...facts]);
  return n;
};
const press = name => tick(['click', name, 0]);
const done = (n, ok, message) => ['wire_api_done', n, ok, message];
const uri = 'spotify:track:' + 'a'.repeat(22);
const song = (n, i, title) => ['wire_api_item', n, i, uri, title, 'Test artist', 'Test album', 180000, '', 'track', 'https://open.spotify.com/track/' + 'a'.repeat(22)];
const boot = tick(['boot']);
tick(done(boot, true, 'Connect your library in Settings to get started.'), ['wire_api_account', boot, false]);
tick();
const liked = press('liked');
tick(song(liked - 1, 0, 'Stale'));
tick(done(liked, true, 'Ready.'), ['wire_api_page', liked, true, 50], ...Array.from({ length: 70 }, (_, i) => song(liked, i, 'Track ' + i)));
tick();
press('select');
press('playrow');
const page2 = press('nextpage');
tick(done(page2, false, 'Rate limited'));
const retry = press('prevpage');
tick(done(retry, true, 'Ready.'), song(retry, 0, 'First'), song(retry, 0, 'Conflicting duplicate'));
tick(['wire_queue_reset'], ['wire_queue_item', 0, uri, 'First queue', 'Test artist', 180000], ['wire_queue_item', 1, uri, 'Second queue', 'Test artist', 180000]);
tick(['wire_queue_reset'], ['wire_queue_item', 0, uri, 'Replacement', 'Test artist', 180000]);
press('queue');
tick(['wire_playback', 'Bad volume', '', '', '', true, true, 0, 10, 200, false, 'off']);
tick(['widget', 'volume', 0, 'change', '101']);
const devices = press('devices');
tick(done(devices, true, 'Ready.'), ['wire_api_devices', devices], ['wire_api_device', devices, 0, 'dev1', 'Living room', true, false]);
const logout = press('logout');
tick(done(logout, true, 'Signed out'), ['wire_api_account', logout, false]);
save('cadence', frames);
console.log(`wrote ${control.length} control and ${frames.length} Cadence ticks`);
