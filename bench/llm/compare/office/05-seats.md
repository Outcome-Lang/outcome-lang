# Change: move an event to another room

- `POST /events/NAME/seats/N`: the event now has N seats (an amount of at most 1000).
  Status 200, body `sold S/T` with the new numbers.
