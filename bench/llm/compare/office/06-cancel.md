# Change: call an event off

- `POST /events/NAME/cancel`: every ticket holder gets back what they paid, and the event
  and its tickets are gone. Status 200, body `cancelled`. The name is then free for a new
  event.
