# Change: send credits

- `POST /accounts/NAME/send/N` with field `to`, an account: moves amount N from NAME's
  balance to the other account's. Status 200, body NAME's new balance. Sending to yourself
  is a 400.
