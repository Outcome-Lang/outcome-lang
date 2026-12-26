# Change: prices can change

- `POST /events/NAME/price/N`: the event's price is now amount N. Status 200, body N.

Tickets already sold keep the price they were sold at: a refund gives back what was paid
for that ticket.
