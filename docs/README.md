# Documentation app

The app contains the language reference, a standalone tour, syntax and invariant guides, the standard library API and editable examples. The examples use the OL compiler and verified evaluator compiled to WebAssembly, with JavaScript as a fallback.

## Run locally

Use Node.js 20 or later. From the repository root:

```sh
npm ci --prefix docs
npm run dev --prefix docs
```

Open http://localhost:8000. `PORT` changes the port. The server binds to the local machine. It serves files without caching; rebuild the content after editing Markdown or demo definitions:

```sh
npm run build --prefix docs
```

The generated reference and compiler files are ignored by Git. A fresh checkout needs the compiler build before examples can run.

## Build the browser compiler

With Docker running, build the toolchain image, then compile the assets:

```sh
docker build -t ol-dev:wasm -f docker/wasm/Dockerfile .
npm run build:runtime --prefix docs
```

`build-runtime.mjs` compiles the current checkout with `OL_PLAYGROUND=1`. It copies the Wasm and JavaScript compiler, renderer and standard modules into `docs/play/`. A failed compile stops the build. `node docs/build-runtime.mjs --copy-only` copies assets already built in `runtime/_build_play/default/play`.

`bash docs/build.sh` builds both the runtime and reference after dependencies and the image are installed.

## Edit the content

- `build-app.mjs` maps every section of `LANGUAGE.md` to a page and examples. Adding a reference section requires updating that map.
- `content/syntax.md` and `content/invariants.md` explain syntax and guarantees.
- `content/tour-copy.mjs` contains the standalone tour explanations. `tour.html` retains the original example sources and legacy tour.
- `content/copyedit.mjs` edits prose from the repository references for the app. It excludes fenced code from prose replacements.
- `content/code-style.mjs` formats relation matches with named columns and `..`. Runnable demos use the same formatting and are checked by the demo tests.
- `content/demos.mjs` defines examples, input ticks, expected results and host limitations. Standard library declarations are extracted from `std/*.ol`.
- `assets/app.js`, `app.css` and `runner.js` implement navigation, search and the editor. The shared page renderer adds the AI-generated notice to every route.

The coverage page records the source commit and links each reference section to its demos. Host operations such as persistence, deployment and distributed scheduling have command builders; the browser does not execute those commands. The calculus page is labeled as a historical design document.

## Verify

```sh
npm test --prefix docs
npm run test:browser --prefix docs
```

The content tests check coverage and links. The demo tests compile every example and check expected outputs, proof failures and rollbacks. The legacy tests include program mutations that should break proofs.

The browser suite uses installed Chrome, starts the local server when needed and checks editing, proofs, live pages, search, sharing, themes, mobile layout and compiler recovery. Set `OL_BROWSER=chromium` to use Playwright’s Chromium instead; install it with `npx playwright install chromium` from `docs/`. Screenshots and failure artifacts go in `.artifacts/`.

## Package for hosting

```sh
npm run package --prefix docs
```

Upload the contents of `docs/dist/` to a static HTTP host. Serve `.wasm` as `application/wasm`. Routes use URL fragments, so no server-side route rewriting is required. Relative asset URLs support hosting under a subdirectory. Packaging requires the compiler assets and includes no Node dependencies or repository source files.
