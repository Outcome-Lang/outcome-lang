# Egress contracts: follow-up status

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../language.md).

2026-11-08 follow-up: the client feedback check also covers ordinary HTTP inputs,
including query parameters, form bodies, path segments, headers and cookies, plus
the presence of HTTP random facts and WebSocket connection events. Previously only
WebSocket messages triggered it. `runtime/test/http_feedback.ml` reproduces a local
redirect that returns a secret through `form` and checks rejection unless the contract
also allows the client-visible sources.

Updated 2026-10-30 on `codex/future-work-20261030`. Both implementation gaps
below are closed. The net port checks secret grants before reading the environment,
and sandboxed client feedback must cover all client-visible sources, checked by
the verified flow checker as well as the compiler's dependency diagnostics.

Regression coverage: `net_port_checks.py`, `egress_checks.ml` and
`sandbox_platform.ml` cover grant denial, ports, malformed URLs, redirects,
client feedback, DNS headers, WebSocket Origin and exact SQLite integers.
The runtime suite and all five HTTP acceptance references pass. LANGUAGE.md
documents the policies. Browser-engine policy enforcement has not been rerun
interactively, and this worktree has not been merged into main.

The original task descriptions follow for context.

## 1. Net port: check secret grants itself

`runtime/ports/olnet.py` (implemented in `secret()` and `parse_grants()`).

In a sandbox the runtime already passes the operator's grants (`--secret NAME=HOST`) to
the port as JSON in `argv[2]` (see `net_command` in `runtime/src/server.ml`). The port
should read a secret only if it is granted, and only for a request whose URL host
matches the grant; otherwise reply with status 0. The compiler already refuses
ungranted secrets (`net_contract` in `runtime/lang/elab.ml`), so this is a second,
independent check.

## 2. Data that comes back through the program's own client

A sandboxed server serves its own client program, which runs automatically in the
browser. A contract can list a `from client` message as a source, but the client could
just repeat something the server sent it, so the source would not really be "user
input".

Simple fix, in `net_contract` (`runtime/lang/elab.ml`): in sandbox mode, a source that
is a message from the client counts as depending on everything the server sends that
client (its `to client` messages and shared relations). Contracts that need such a
source then have to list those too.

More precise alternative: check the client program's flow as well (which client inputs
each message it sends can depend on), and only treat page inputs (clicks, fields) as
user input.

## Also

- Add tests for the newest sandbox changes (DNS prefetch header, WebSocket `Origin`
  check, large integers in storage), and run the end-to-end and browser checks again.
- Update `LANGUAGE.md` for the WebSocket `Origin` check and the prefetch header.
- Commit, then merge into `main` (expect conflicts: `main` kept changing).
