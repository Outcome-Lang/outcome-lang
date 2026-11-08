# Task: a ticket tracker API

Write `app.ol`, an outcome-lang program that serves a small ticket tracker over HTTP. Every
response has content type `text/plain; charset=utf-8`.

## Data

A ticket has an integer id, a title and a status: `open`, `doing` or `done`. The app starts
with no tickets. A ticket's status moves only like this:

- `open` → `doing` (start)
- `doing` → `done` (finish)
- `done` → `open` (reopen)

## Endpoints

- `POST /tickets` with field `title`:
  - valid when the title is 1 to 100 characters: creates an `open` ticket, status 201, and
    the body is the new ticket's id (in decimal, e.g. `1793003950997`);
  - otherwise status 400, body `invalid ticket`.
- `POST /tickets/ID/start`, `POST /tickets/ID/finish`, `POST /tickets/ID/reopen`:
  - status 404 if there is no ticket with that id;
  - if the ticket's status allows the move: makes it, status 200, the body is the new
    status (`doing`, `done` or `open`);
  - otherwise status 409 and the body `cannot start`, `cannot finish` or `cannot reopen`.
- `GET /tickets`: status 200; one line per ticket, `ID STATUS TITLE`, ordered by id; every
  line ends with a newline; empty body when there are none. With the query string
  `?status=S` (one of the three statuses), only the tickets with that status.
- `GET /tickets/ID`: status 200, body `ID STATUS TITLE` (no newline); 404 if there is no
  such ticket.
- Any other GET or POST path: status 404. Any other method: status 405.

## Proved properties

The program must pass `ol check --strict` (every key, property and `answers` proved),
and must state and prove at least:

- every ticket's status is `open`, `doing` or `done`, and its title is 1 to 100 characters;
- at most one ticket per id;
- a ticket's title never changes once it is created (an `always next` property);
- every request is answered.

## How you work

You have tools to write files, run `ol check`, start the server, and send it HTTP
requests. Check, run and test your program yourself. Call `done` when it meets the
task, or when you cannot make further progress.
