# Task: a room reservations API

Write `app.ol`, an outcome-lang program that serves a room-booking API over HTTP. Every
response has content type `text/plain; charset=utf-8`.

## Data

A room has a name (unique), a capacity, and a count of bookings. A booking is a person's
name in a room; a person books a room at most once. The app starts with no rooms.

A *number* in a request is written in plain decimal digits (like `3` or `100`; not `-3`,
`+3`, `03` or the empty string).

## Endpoints

- `POST /rooms` with fields `name` and `capacity`:
  - the name must be 1 to 30 characters and the capacity a number from 1 to 100; otherwise
    status 400, body `invalid room`;
  - if a room with that name exists: status 409, body `exists`;
  - otherwise creates the room with no bookings: status 201, body `created`.
- `POST /rooms/NAME/book` with field `who`:
  - status 404 if there is no such room;
  - status 400, body `invalid name`, if `who` is missing, empty or longer than 30 characters;
  - status 409, body `already booked`, if `who` already has a booking in that room;
  - status 409, body `full`, if the room's bookings have reached its capacity;
  - otherwise adds the booking: status 200, body `booked N/C`, where N is the new count of
    bookings and C the capacity (e.g. `booked 2/3`).
- `POST /rooms/NAME/cancel` with field `who`: removes that booking, status 200, body
  `cancelled N/C` (N the new count). Status 404 if there is no such room or no such booking.
- `GET /rooms`: status 200; one line per room, `NAME N/C`, ordered by name. Every line ends
  with a newline. Empty body when there are no rooms.
- `GET /rooms/NAME`: status 200; the line `NAME N/C`, then one line per person booked in
  that room, ordered by name; every line ends with a newline. Status 404 if there is no
  such room.
- Any other GET or POST path: status 404. Any other method: status 405.

Names in paths are percent-decoded by the platform (`/rooms/big%20hall` names `big hall`).

## Proved properties

The program must pass `ol check --strict` (every key, property and `answers` proved),
and must state and prove at least:

- every room's capacity is between 1 and 100, and its count of bookings is between 0 and
  its capacity;
- at most one room per name, and at most one booking per room and person;
- every request is answered.

## How you work

You have tools to write files, run `ol check`, start the server, and send it HTTP
requests. Check, run and test your program yourself. Call `done` when it meets the
task, or when you cannot make further progress.
