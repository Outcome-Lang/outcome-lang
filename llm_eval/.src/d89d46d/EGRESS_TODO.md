# Egress contracts: what is left

Work on branch `egress-contracts` (uncommitted). Done: `to net` contracts proved by
`theories/Flow.v`, per-element sources, `--sandbox`, and six of the seven review
findings. Two items remain.

## 1. Net port: check secret grants itself

`runtime/ports/olnet.py`, marked `#SECURITY_BLOCKED` above `secret()`.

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
