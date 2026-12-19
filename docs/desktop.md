# Desktop Applications (`ol-desktop`)

Outcome Lang can compile and package verified native desktop applications that run natively on **Windows (WebView2)**, **macOS (WKWebView)**, and **Linux (WebKitGTK)** with zero Electron overhead.

An OL desktop app is built from the exact same declarative model as an OL web app:
- State, invariants, keys, provenance rules, and page rendering live in `.ol` files and are proved at compile time by `ol build`.
- `ol-desktop` executes ticks on the extracted core (or precompiled Wasm when linked with Wasmtime), diffs the DOM via `ol-dom.js`, persists verified state locally, and bridges native OS features declaratively through [`std/desktop.ol`](../std/desktop.ol).

## Quick Start

### 1. Build a `.olapp` bundle

```sh
ol build examples/spotify/spoltify.ol spoltify.olapp --strict
```

A `.olapp` file is portable across operating systems — it contains the compiled program, its proved metadata, HTML shell, optional app icon, and optional terminal model.

### 2. Run the app natively

```sh
ol-desktop spoltify.olapp
```

Useful development flags:
- `--watch` — reload the `.olapp` automatically whenever you rebuild it, preserving state across reloads.
- `--data DIR` — store state, scrollback, and logs in a custom directory.
- `--fresh` — start from initial facts instead of loading saved state.
- `--debug` — enable WebView developer tools.
- `--render-json FILE` — render the initial page facts to JSON without opening a GUI window (useful for automated UI tests).

### 3. Package as a standalone application

```sh
# Windows standalone executable (stamps app icon + GUI subsystem, copies required DLLs)
ol-desktop myapp.olapp --package MyApp.exe

# macOS .app bundle (Info.plist, .icns icon, copies dylibs beside executable)
ol-desktop myapp.olapp --package MyApp.app \
  --bundle-id com.example.myapp \
  --app-version 1.0.0 \
  --min-macos 13.0

# Linux standalone binary
ol-desktop myapp.olapp --package myapp
```

Add `--wasm` to pre-export WebAssembly modules alongside the packaged app (used automatically when `ol-desktop` is built with Wasmtime), or `--host PATH` to cross-package with a host binary built for another OS.

## Authoring a Desktop App

Declare the desktop header and import [`std/desktop.ol`](../std/desktop.ol):

```ol
desktop "My App" page "shell.html" icon "icon.png".
use "std/desktop.ol".
```

For frameless windows (custom titlebar drawn by your OL page), include in `shell.html`:

```html
<meta name="ol-window" content="frameless">
```

### Declarative OS Capabilities

Your OL rules interact with the operating system strictly through typed relations in `std/desktop.ol`:

| Capability | Output / State Relation | Input Event Relation | Notes |
| --- | --- | --- | --- |
| **Windows** | `window(id, title)` | `window_closed(id)`, `viewer(id)` | Multi-window support; each window renders from `viewer(id)`. |
| **Pseudo-terminals (PTY)** | `pty(id, cmd, cwd)` | `pty_exit(id, code)`, `pty_title(id, title)`, `pty_output(id)` | Spawns on fact insertion, terminates on fact removal; terminal byte stream goes directly to the page widget without a tick per byte. |
| **Commands / Processes** | `cmd(id, prog, args, cwd)` | `cmd_done(id, code, stdout, stderr)` | Runs one-shot OS commands and returns structured output. |
| **Native Folder Picker** | `pick_folder(req_id, title)` | `picked_folder(req_id, path)` | Uses native `IFileOpenDialog` (Windows), `NSOpenPanel` (macOS), and `GtkFileChooserDialog` (Linux). |
| **OS Notifications** | `notify(id, title, body, key)` | `notify_click(id, key)` | Native notifications on Windows/macOS, and `notify-send --action=default=Open --wait` with click callback on Linux. |
| **External Links & Reveal** | `open_url(url)`, `reveal(path)` | — | Opens URLs in default browser or reveals files in Explorer/Finder/file manager. |
| **Clipboard** | `clipboard_get(req_id)` | `clipboard(req_id, text)` | Reads OS clipboard text on demand. |
| **CLI Bridge** | Declare `input cli(args)` | `cli_reply(...)` | Lets running GUI apps respond to `MyApp <subcommand>` invocations from a terminal. |

## Persistence & Safety

- State is persisted automatically to the app's data directory after every state-changing tick.
- On startup, saved state is checked against the app's proved invariants and keys. If a corrupted or incompatible state file cannot satisfy the current contracts, `ol-desktop` sets it aside cleanly and starts from `init` facts rather than violating an invariant.
- When the last window closes, `ol-desktop` flushes terminal buffers, saves state, and terminates all child PTY processes cleanly.

## Self-Testing Without a Display

Verify the native host shims (PTYs, child commands, event queue, environment, CLI bridge, icon stamping) headlessly in CI:

```sh
ol-desktop --selftest
```
