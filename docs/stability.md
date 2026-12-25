# Versioning & Stability Policy

Outcome Lang follows [Semantic Versioning 2.0.0](https://semver.org/): `MAJOR.MINOR.PATCH`.

## Pre-1.0 Guarantees (`0.x.y`)

During the `0.x` series (starting with **`0.1.0`**):

- **Patch releases (`0.1.z`)** contain only backwards-compatible bug fixes, security patches, proof improvements, and documentation updates. They do not break existing `.ol` programs, CLI flags, or SQLite state schemas.
- **Minor releases (`0.y.0`)** may introduce new language features, standard library modules, certificate profiles, or carefully documented syntax/wire adjustments. Any breaking change is called out explicitly in [CHANGELOG.md](../CHANGELOG.md) with migration instructions.
- **Canonical version**: `VERSION` at the repository root is the single source of truth, checked in CI against `runtime/dune-project`, `runtime/artifact/version.ml` (`ol --version`), and `editors/vscode/package.json`.

## Component Stability Matrix (v0.1.0)

| Component | Status | Notes |
| --- | --- | --- |
| Core declarative language (`input`, `state`, `view`, `output`, `next`, `keep`, `add`/`update`/`delete`, `route`, `refine`, `always`, `always next`, `key`, `answers`, `eventually`, `use`) | **Stable (0.x)** | Mechanized in Rocq; changes preserve proved semantics. |
| Standard library (`std/*.ol`) | **Stable (0.x)** | Additions are backwards-compatible; monomorphic `lists.ol` may gain generic equivalents post-v0.1 (see [ROADMAP.md](../ROADMAP.md)). |
| CLI commands (`ol check`, `ol run`, `ol gen wasm`, `ol gen ts`, `ol verify`, `olverify`, `ol instances`) | **Stable (0.x)** | Core flags are stable; new flags are additive. |
| Production HTTP/WebSocket/TLS/SQLite host & `from stored` migrations | **Stable (0.x)** | SQLite schema metadata supports multi-version migrations across upgrades. |
| Artifact certificates (`ol-carried-proved-v1`) | **Versioned** | Every `.olcert` pins its verifier identity hash (`Artifact_identity.value`) and profile name (`ol-carried-proved-v1`). Verifiers reject mismatched identities fail-closed. Re-issue artifacts when upgrading `ol` / `olverify`. |
| Experimental Wasm flags (`OL_WASM_SKIP`, `OL_WASM_DELTA`, `OL_WASM_EXTREMA`, `OL_WASM_SYMBOLS`, `OL_WASM_LIB=bench`) | **Experimental** | Intended for performance research and benchmarking; never accepted by `ol gen wasm` / `olverify`. |

Satellite hosts (`desktop`, `coordinator`, `headless`, `web`/Cloudflare) are maintained in separate repositories under the `outcome-lang` GitHub organization.

## Toward 1.0.0

Starting at `1.0.0`:
- Language syntax, core CLI flags, and documented `std/` signatures will remain backwards-compatible across the entire `1.x` series.
- Artifact certificate envelope formats will maintain documented cross-version verification compatibility guarantees.
