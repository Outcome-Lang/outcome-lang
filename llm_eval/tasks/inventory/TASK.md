# Task: an inventory API

Write `app.ol`, an outcome-lang program that serves a stock-keeping API over HTTP. Every
response has content type `text/plain; charset=utf-8`.

## Data

An item has a name (a string, unique) and a quantity (an integer). The app starts with no
items. A quantity is always between 0 and 1000000.

An *amount* in a request is written in plain decimal digits (like `0`, `25`, `1000000`;
not `-3`, `+3`, `07`, `3x` or the empty string).

## Endpoints

- `GET /items`: status 200; one line per item, `NAME QTY` followed by a newline, ordered
  by name. Empty body when there are no items.
- `GET /items/NAME`: status 200, body `NAME QTY`; status 404 if there is no such item.
- `POST /items` with fields `name` and `qty`:
  - the name must be non-empty and at most 40 characters, and `qty` an amount of at most
    1000000; otherwise status 400, body `invalid item`;
  - if an item with that name exists: status 409, body `exists`;
  - otherwise creates the item: status 201, body `created`.
- `POST /items/NAME/add/N`: adds amount N (at least 1) to the item's quantity.
  - status 404 if there is no such item; status 400, body `invalid amount`, if N is not
    an amount or is 0;
  - status 409, body `too many`, if the quantity would go above 1000000 (nothing changes);
  - otherwise status 200 and the new quantity as the body (e.g. `12`).
- `POST /items/NAME/take/N`: takes amount N (at least 1) away.
  - 404 and 400 as for add;
  - status 409, body `not enough`, if N is more than the quantity (nothing changes);
  - otherwise status 200 and the new quantity as the body.
- `POST /items/NAME/delete`: removes the item, status 200, body `deleted`; 404 if there is
  no such item.
- Any other GET or POST path: status 404. Any other method: status 405.

Names in paths are percent-decoded by the platform (`/items/red%20apple` names `red apple`).

## Proved properties

The program must pass `ol check --strict` (every key, property and `answers` proved),
and must state and prove at least:

- every item's quantity is between 0 and 1000000;
- every item's name is non-empty and at most 40 characters;
- at most one item per name;
- every request is answered.

## How you work

You have tools to write files, run `ol check`, start the server, and send it HTTP
requests. Check, run and test your program yourself. Call `done` when it meets the
task, or when you cannot make further progress.
