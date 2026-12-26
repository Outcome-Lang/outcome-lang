# Change: refunds

- `POST /events/NAME/refund` with field `who`, an account: the account gives its ticket
  back and gets the price back. Status 200, body `sold S/T` with the new numbers. If the
  account has no ticket to the event: 409.
