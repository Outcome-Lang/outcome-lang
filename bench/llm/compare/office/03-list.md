# Change: list the accounts

- `GET /accounts`: status 200, one line `NAME BALANCE` per account, ordered by name, every
  line ending with a newline. An empty body when there are none.
- `GET /accounts?min=N`: only the accounts with a balance of at least amount N. If N is
  not an amount: 400.
