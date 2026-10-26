# Task: a polls server

Write `app.ol`, an outcome-lang program that serves a small polling web app over HTTP.

## Data

A poll has an integer id and a question. A poll has options; each option has an integer
id, belongs to one poll, and has a label and a vote count. The app starts with no polls.

## Endpoints

- `GET /` returns status 200, content type `text/html; charset=utf-8`, an HTML page listing
  every poll (ordered by id) as a link `<a href="/poll/ID">QUESTION</a>` (question
  HTML-escaped), and a form posting field `question` to `/polls`.
- `POST /polls` with field `question`:
  - valid when the question is non-empty and at most 200 characters: creates a poll with
    no options and redirects (303) to `/poll/ID`, where ID is the new poll's id;
  - invalid or missing: status 400, content type `text/plain; charset=utf-8`, body
    `invalid poll`.
- `GET /poll/ID` returns status 200 and an HTML page with the question (HTML-escaped) in an
  `<h1>`, then each of the poll's options (ordered by option id) as
  `<li>LABEL: N votes <form method="post" action="/poll/ID/vote/OID"><button>vote</button></form></li>`
  (label HTML-escaped, N the vote count, OID the option id), and a form posting field
  `label` to `/poll/ID/options`. Status 404 if there is no such poll.
- `POST /poll/ID/options` with field `label`:
  - valid when the label is non-empty and at most 50 characters: adds an option with
    0 votes to the poll and redirects to `/poll/ID`;
  - invalid or missing: status 400, `text/plain; charset=utf-8`, body `invalid option`;
  - no such poll: status 404.
- `POST /poll/ID/vote/OID` adds one vote to the option and redirects to `/poll/ID`.
  Status 404 if the poll does not exist or the option is not one of that poll's options.
- Any other GET or POST path: status 404. Any other method: status 405.

## Proved properties

The program must pass `ol check --strict` (every key, property and `answers` proved),
and must state and prove at least:

- every question is non-empty and at most 200 characters;
- every option label is non-empty and at most 50 characters;
- every vote count is at least 0;
- at most one poll per poll id, and at most one option per option id;
- every request is answered.

## How you work

You have tools to write files, run `ol check`, start the server, and send it HTTP
requests. Check, run and test your program yourself. Call `done` when it meets the
task, or when you cannot make further progress.
