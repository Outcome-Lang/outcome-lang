state poll(id: int, question: str)
state option(id: int, poll_id: int, label: str, votes: int)

view polls(rid: int, rows: list<(int, str)>)
polls(rid, collect((id, question))) :- request(rid, "GET", "/"), poll(id, question).

view poll_items(rid: int, id: int, rows: list<(int, str, int)>)
poll_items(rid, pid, collect((oid, label, votes))) :- request(rid, "GET", "/poll/" ++ show(pid)), poll(pid, _), option(oid, pid, label, votes), oid < 1000.

view new_poll(q: str)
new_poll(s) :- request(rid, "POST", "/polls"), form(rid, "question", s), s != "" && len(s) <= 200.

view new_option(p: int, l: str)
new_option(p, s) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/options"), form(rid, "label", s), s != "" && len(s) <= 50.

view vote(p: int, o: int)
vote(p, o) :- request(rid, "POST", "/poll/" ++ show(p) ++ "/vote/" ++ show(o)), poll(p, _), option(o, p, _, _).

next poll(id, q) :- poll(id, q), not new_poll(_, _).
next poll(rid, q) :- new_poll(q), not poll(rid, _).

next option(oid, pid, l, v) :- option(oid, pid, l, v), not new_option(pid, _), not vote(pid, oid).
next option(oid, pid, l, v + 1) :- vote(pid, oid), option(oid, pid, l, v), not new_option(pid, _).
next option(rid, pid, l, 0) :- new_option(l), not option(rid, pid, _, _).

page {
  <html>
    <head><meta charset="utf-8"><title>Polls</title></head>
    <body>
      <h1>Polls</h1>
      {for polls(rid, rows)}<a href="/poll/{rows.0}">{if true then escape(rows.1)}</a>{/for}
      {for not polls(rid, _)}<p>No polls yet.</p>{/for}
      <form action="/polls" method="post">
        <input name="question" placeholder="Enter a question..." maxlength="200">
        <button type="submit">Add Poll</button>
      </form>
    </body>
  </html>
}

page {
  <html>
    <head><meta charset="utf-8"><title>Poll</title></head>
    <body>
      <h1>{if true then escape(question)}</h1>
      {for poll_items(rid, pid, rows)}
        <li>{if true then escape(rows.1)}: {show(rows.2)} votes
          <form action="/poll/{pid}/vote/{rows.0}" method="post">
            <button type="submit">vote</button>
          </form>
        </li>
      {/for}
      {for not poll_items(rid, _, _)}<p>No options yet.</p>{/for}
      <form action="/poll/{pid}/options" method="post">
        <input name="label" placeholder="Enter an option..." maxlength="50">
        <button type="submit">Add Option</button>
      </form>
    </body>
  </html>
}

key poll(id).
key option(id).
always poll(id, q) => q != "" && len(q) <= 200.
always option(id, _, l, v) => l != "" && len(l) <= 50 && v >= 0.
answers request(rid) by response(rid), redirect(rid).
