# Spoltify

A Windows Spotify client with application state, navigation, commands and UI
written in Outcome Language. It uses OL's native desktop host and Windows
WebView2, a small Python standard-library adapter for Spotify's Web API, and
Spotify's official Soloist player for local audio.

This is a working build with automated coverage and live playback confirmed on
Windows. A controlled playback-to-playback RAM comparison has not been completed.
It is not a complete replica of Spotify's desktop app.

## Run and connect

1. Open **[dist/Spoltify.lnk](dist/Spoltify.lnk)** (the launcher with the app icon),
   or **[dist/Start-Spoltify.cmd](dist/Start-Spoltify.cmd)**. Use a launcher so
   the local audio player starts and stops with Spoltify. Python and WebView2 must
   remain installed. The current build uses this PC's installed Python path.
2. In the [Spotify developer dashboard](https://developer.spotify.com/dashboard),
   create a Web API app and register this redirect URI exactly:

   ```text
   http://127.0.0.1:18743/callback
   ```

3. Enter its **Client ID** in Spoltify's Settings and choose **Sign in with
   Spotify**. Complete authorization in your browser. No client secret is used.
   Your account must be permitted to use that developer app.
4. Generate your own [Soloist API key](https://developer.spotify.com/dashboard/soloist).
   Paste it into Settings and choose **Install / update player**. Spoltify downloads
   the Windows x64 player directly from Spotify, extracts it and starts it for you.
   No manual download or executable path is needed. To use a player you already
   have, expand **Use an existing player instead** and enter its path.
5. Open Spotify on your phone or PC on the same local network, and select
   **Spoltify** in Spotify Connect to pair it once. After pairing, Spoltify can
   play through this PC's default audio output without the Spotify desktop UI.

Keep keys in Settings; do not paste them into chat or source files. Spotify
requires each Soloist user to obtain their own key, prohibits redistributing its
binary, and expires Soloist builds after 90 days. Choose **Install / update player**
again when needed; leave the key blank to reuse the saved key. Installation and
updates run only when requested in Settings. See
[Soloist setup and access](https://developer.spotify.com/documentation/soloist).

The installer streams Spotify's official archive to disk, checks the flat archive
layout and Windows x64 executable, retains license notices, and publishes each
complete build in its own folder. Existing playback and configuration remain in
place if a download fails. Older builds remain on disk so an update never overwrites
a running executable. Download authenticity relies on HTTPS directly from Spotify's
CDN; executable-header checks verify the format, not a cryptographic signature.
There is no mirrored or bundled copy.

## Features and boundaries

| Area | Implemented |
| --- | --- |
| Search | Songs, artists, albums and playlists, with pagination |
| Library | Liked songs, saved albums, playlists and podcasts; save/remove items |
| Browse | Album tracks, playlist items, artist albums and podcast episodes |
| Playlists | Create private playlists, rename, add songs and remove matching song entries |
| Playback | Local play/pause, previous/next, seek, volume, shuffle and repeat |
| Queue | Upcoming items, refresh, add songs, play an item directly |
| Connect | Local playback device, list available devices and transfer playback |
| Integration | Cover art, Spotify links, keyboard-accessible controls and Media Session handlers |
| Appearance | Generated app logo, bundled vector control icons, persistent dark/light mode |

Use the **heart** beside a track or in the playback bar to save it to Liked songs.
The filled heart in Liked songs removes it. Choose **Add to playlist** beside a track or
the playing song to open the playlist picker without leaving your screen, then
select a playlist you own or can edit. The picker supports Previous/Next and Refresh.
Removing a playlist song removes matching entries of that URI. Refresh after edits.

Liked songs, albums and playlists have **Play** and **Shuffle** controls. Selecting
a track inside one starts the full Spotify context at that track. The queue,
next/previous, shuffle and repeat then operate on the collection, including items
beyond the displayed page. This uses the Web API's context/offset playback request
targeted specifically at Spoltify; Soloist's local `play` command has no offset
parameter. Search results continue to start individual items.

Soloist supports Spotify's **Smart Shuffle** recommendations, but its current
public WebSocket and CLI APIs expose only ordinary shuffle on/off. Enable Smart
Shuffle in Spotify on your phone or PC with Spoltify selected in Connect. The
sparkles control shows help and lights up when Soloist reports recommendation
mode; it does not send an unsupported toggle or invent recommendations. Queue
contents continue to come from Soloist. See the
[Soloist API](https://developer.spotify.com/documentation/soloist/reference/websocket-api).

Spoltify starts in dark mode. Use **Light mode / Dark mode** below Settings to
switch; the choice is saved with the UI state. Theme changes preserve cached rows,
draft fields, slider instances and playback. Icon buttons have accessible names
and hover labels. All icons are bundled; no icon fonts or external requests are used.

The playback bar controls **Spoltify on this PC**. After transferring to another
device, use that device's controls or Spotify. Queue item playback starts that URI;
queue reordering/removal is not implemented. Large lists load at most 50 entries
at a time; search requests 10 results per entity type. Offline downloads, lyrics,
video, local files, personalized Home/recommendations, equalizer and full Spotify
feature parity are outside this build. Spotify may restrict endpoints or return
unavailable items depending on app mode, account, market and playlist ownership.

The adapter uses the current `/me/library`, `/me/playlists` and playlist `/items`
routes; see Spotify's [February 2026 API changes](https://developer.spotify.com/documentation/web-api/references/changes/february-2026)
and [July 2026 changes](https://developer.spotify.com/documentation/web-api/references/changes/july-2026).

## Memory and storage

Spoltify's page depends only on its stored state (checked by the app integration
test). Unchanged state reuses the cached page. Identical page facts cause no DOM
writes; a playback-progress update leaves unchanged controls and widget instances
alone. Focus, selection and typed drafts survive unrelated updates. Explicit
text-edit commands still run. There is one current page cache per window, not an
ever-growing render history. Set `OL_DESKTOP_PAGE_CACHE=check` before launch to
audit cached pages against fresh evaluation. This is a tested runtime invariant,
not a formal proof of browser painting; CSS animations can still repaint.

Library navigation also keeps eight pages of up to 50 items in an LRU cache.
Pages are keyed by section, query/URI and offset, expire after five minutes, and
restore directly in the navigation tick without an adapter or API request.
Refresh bypasses the cache and keeps the existing rows visible while fetching.
Successful library/playlist edits, login, logout and startup invalidate cached data.
Settings, library, queue and device sections stay mounted; switching screens changes
visibility, preserving their elements and draft fields. Only the active library
page's rows have DOM nodes. Devices cache for 30 seconds; the playlist picker keeps
one page for five minutes. Queue contents continue to update from the local player.

The data bounds are 400 cached library rows, 50 visible library rows, 50 playlist
choices, 50 devices and 50 queue entries. API requests run one at a time in short-lived Python
processes. Playback updates arrive over a local WebSocket; there is no continuous
Web API polling or complete-library cache. The supervisor remains running and
checks player configuration every 750 ms. WebView2 and Soloist still consume RAM;
bounded application rows do not prove a bound on total process memory.

Measure the entire live process tree, including Python, WebView2 and the owned
Soloist process, from the repository root:

```powershell
./examples/spotify/measure_memory.ps1
```

The report also measures running `Spotify.exe` processes. Compare the same
playback state, track, window visibility and warm-up time; repeat measurements.
Working-set sums can count shared pages more than once. Private bytes measure
committed private memory, not physical RAM. An unsigned-in idle measurement
without Soloist is **not evidence of playback RAM savings**.

On this PC, the isolated startup test on 2026-11-08 measured **356.31 MiB summed
working set / 183.63 MiB private bytes** across eight processes (launcher, native
host and WebView2). It was unsigned in, with no Soloist process or music playing.
The native host alone used 32.21 MiB working set. The reproducible test writes its
full process breakdown to ignored `preview/memory-idle.json`.

A separate [native-renderer comparison](renderer-benchmark/RESULTS.md) measures
the same frozen Spoltify pages through WebView2 and the custom renderer branch.
It includes reproduction scripts and both working-set and private-byte figures.

New installations store data in `%LOCALAPPDATA%\Spoltify`. Existing installations
reuse `%LOCALAPPDATA%\Cadence` in place when no Spoltify profile exists, preserving
sign-in and player pairing. `SPOLTIFY_DATA` overrides the location; the older
`CADENCE_DATA` override is also accepted. Files in the selected profile:

- `credentials.bin`: Web API tokens and the Soloist key, encrypted with Windows
  DPAPI for the current Windows account. No tokens enter persisted OL state.
- `ui/`: OL state and WebView2 profile. Track/playlist metadata may be persisted.
- `player/`: Soloist's own device/session storage.
- `soloist-runtime/`: downloaded player builds and their license notices.
- `cache/`: Soloist's playback disk cache, capped at 100 MB (a disk limit, not RAM).
- `processes.json`: live process IDs and startup status, removed on normal exit.

**Sign out of library** clears Web API credentials but preserves the separately
paired Soloist session. To reset everything, close Spoltify and remove its data
folder yourself. The Soloist key is passed to its required CLI argument and can
be inspected by sufficiently privileged local processes. The unauthenticated
Soloist WebSocket is bound only to `127.0.0.1:18742`, not the network; do not expose
that port. See the [local API documentation](https://developer.spotify.com/documentation/soloist/reference/websocket-api).

## Build

Run from the repository root with the native Windows OCaml/opam toolchain,
project dependencies, MinGW and Python available:

```powershell
./examples/spotify/build.ps1
# Or select another existing opam switch:
./examples/spotify/build.ps1 -SwitchPrefix C:\path\to\opam\switch
```

The default switch is `%LOCALAPPDATA%\opam\ol`. The script builds in
`runtime/_build_cadence`, verifies/compiles the OL program, packages `dist/Spoltify.exe`,
and copies its DLL dependencies. It generates `runtime_config.ol` with absolute
Python/adapter paths. Rebuild after moving the project or Python installation.
`-SkipRuntime` reuses previously built native compiler/host binaries.

The generated logo source is `assets/spoltify-logo.png`; the authored control
icons are SVG paths in `assets/ui-icons.json`. Run
`python examples/spotify/assets/make_icon.py` (requires Pillow) to package the
256px PNG, nine Windows ICO sizes and embedded sidebar/control assets, then
rebuild. The full-size logo is source artwork, not a runtime dependency. Normal
builds use the checked-in assets and create `dist/Spoltify.lnk` with the app icon.

## Verification without desktop control

From the repository root:

```powershell
python -m unittest discover -s examples/spotify -p 'test_*.py' -v
node --test examples/spotify/transport.test.cjs runtime/test/desktop_dom.test.cjs

# Use the same opam/MinGW PATH as build.ps1 for these native executables.
$env:OL_CADENCE_TEST = '1'
$env:OL_DESKTOP = '1'
dune build --root runtime --profile release --build-dir _build_cadence -j2 test/cadence_checks.exe
./runtime/_build_cadence/default/test/cadence_checks.exe examples/spotify/spoltify.ol
./runtime/_build_cadence/default/bin/ol.exe check examples/spotify/spoltify.ol --strict

# Opens an isolated test instance, checks native bridge initialization, then
# closes only that instance. It sends no mouse/keyboard input and uses no account.
./examples/spotify/smoke_test.ps1 -MeasureMemory
```

The OL integration executable runs real application rules with native-host tick
fuel. It checks page bounds, stale replies, navigation, selection, command intent,
queue replacement, malformed input and logout. An optional second argument names
an existing directory for settings/library/queue/devices JSON snapshots.
Python tests cover DPAPI, PKCE callback rejection, refresh, errors, rate limits and
API request contracts with a fake Spotify service. JavaScript tests cover protocol
encoding and the native renderer's `about:blank` startup regression.

Open `examples/spotify/range.browser.html` in Chromium to check the real volume
and seek widgets through the production DOM event bridge. It covers commit values,
keyboard/mute changes and a drag surviving cached pages and progress updates.
The fixture makes no network connections and does not change live playback.

After generating native snapshots in `preview/spoltify-snapshots`, run
`python examples/spotify/make_screen_preview.py` and open `preview/screens.html`.
It checks retained screen elements, draft preservation, theme changes, accessible
icon controls and the song/playlist actions,
and reports DOM-update timings. The native integration check also exercises LRU
eviction, expiry, empty pages, explicit refresh, mutation/sign-out invalidation,
picker reuse and failed/successful playlist additions, and times 100 warm switches.

For completely windowless inspection through the native renderer path:

```powershell
./runtime/_build_cadence/default/desktop/ol_desktop.exe examples/spotify/dist/Spoltify.olapp --data examples/spotify/preview/headless-data --render-json examples/spotify/preview/native-render.json
```

Create `preview` first if it does not exist. This exports current page facts
without launching a window, running adapter commands, or committing a state tick.
Account-free tests cannot verify real Spotify permissions, audio output, pairing
or streaming resource usage; those require the setup above.

Verified on 2026-11-09: 28 Python tests, 9 JavaScript tests, the OL state-transition
and page-cache checks, strict OL verifier and isolated native startup test passed.
Browser fixtures cover DOM caching, slider events and theme changes; visual
inspection includes dark and light palettes at desktop and compact widths. No
full desktop control is required for this verification workflow.
