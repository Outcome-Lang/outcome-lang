# Task: a ticket office API

Write `{APP}`, {LANG} that serves a ticket office over HTTP. Every response has content
type `text/plain; charset=utf-8`.

## Data

An account has a name (unique) and a balance in whole credits. An event has a name
(unique), a number of seats and a price. A ticket is an account's seat at an event. The
app starts empty.

A name is 1 to 30 characters. An *amount* is a whole number from 1 to 1000000 written in
plain decimal digits (like `3` or `100`; not `0`, `-3`, `+3`, `03` or the empty string).
Names in paths are percent-encoded (`/accounts/ann%20lee` names `ann lee`).

## Rules

These hold at all times, whatever requests arrive:

1. A balance is between 0 and 1000000.
2. The number of tickets sold for an event is between 0 and its number of seats.
3. An account has at most one ticket to an event.
4. The number of tickets an event shows as sold is the number of ticket holders it lists.
5. Every request gets exactly one reply.

## Refusals

A request is checked in this order. The body of a refusal can be anything, and a refused
request changes nothing.

- 405: the method is not GET or POST.
- 404: the path is none of the app's, or names an account or event that does not exist.
- 400: a field is missing or malformed, or an amount in the path or a field is not an
  amount. A field that should name an account and does not is also a 400.
- 409: carrying the request out would break a rule.

## Endpoints

- `POST /accounts` with field `name`: a new account with balance 0. Status 201, body
  `created`. If the name is taken: 409.
- `POST /accounts/NAME/deposit/N`: adds amount N to the balance. Status 200, body the new
  balance.
- `GET /accounts/NAME`: status 200, body `NAME BALANCE` (like `ann lee 250`).
- `POST /events` with fields `name`, `seats` (an amount of at most 1000) and `price` (an
  amount): a new event. Status 201, body `created`. If the name is taken: 409.
- `POST /events/NAME/buy` with field `who`, an account: the account pays the price and gets
  a ticket. Status 200, body `sold S/T` (S tickets sold now, T seats).
- `GET /events/NAME`: status 200; the line `NAME S/T PRICE`, then one line per ticket
  holder's name, ordered by name. Every line ends with a newline.
