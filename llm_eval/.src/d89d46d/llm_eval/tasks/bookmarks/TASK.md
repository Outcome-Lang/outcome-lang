# Task: a bookmarks server

Write `app.ol`, an outcome-lang program that serves a bookmarks web app over HTTP.

## Data

Each bookmark has an integer id, a title, a url, and a starred flag. The app starts
with no bookmarks.

## Endpoints

- `GET /` returns status 200, content type `text/html; charset=utf-8`, an HTML page that:
  - lists every bookmark (ordered by id), showing its title (HTML-escaped) as a link
    (`<a href="...">`) to its url (also HTML-escaped);
  - for each bookmark has a form `<form method="post" action="/star/ID">` with a button
    labelled `star` (or `unstar` if it is starred) and a form
    `<form method="post" action="/delete/ID">` with a button labelled `delete`,
    where ID is the bookmark's id;
  - shows the total as text, e.g. `3 bookmarks`;
  - has a form posting fields `title` and `url` to `/add`.
- `GET /starred` returns status 200 and an HTML page listing only the starred bookmarks
  (same row format).
- `POST /add` with fields `title` and `url`:
  - valid when the title is non-empty and at most 100 characters, and the url starts with
    `http://` or `https://` and is at most 500 characters;
  - valid: adds a new, unstarred bookmark and redirects (303) to `/`;
  - invalid (or a field missing): status 400, content type `text/plain; charset=utf-8`,
    body `invalid bookmark`, and nothing is added.
- `POST /star/ID` toggles the bookmark's starred flag and redirects to `/`.
- `POST /delete/ID` removes the bookmark and redirects to `/`.
- `POST /star/ID` or `POST /delete/ID` for an ID with no bookmark: status 404.
- Any other GET or POST path: status 404. Any other method: status 405.

## Proved properties

The program must pass `ol check --strict` (every key, property and `answers` proved),
and must state and prove at least:

- every bookmark's title is non-empty and at most 100 characters;
- every bookmark's url starts with `http://` or `https://`;
- at most one bookmark per id;
- every request is answered.

## How you work

You have tools to write files, run `ol check`, start the server, and send it HTTP
requests. Check, run and test your program yourself. Call `done` when it meets the
task, or when you cannot make further progress.
