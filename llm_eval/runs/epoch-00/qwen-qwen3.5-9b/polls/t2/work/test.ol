page {
  <html>
    <head><title>Polls</title></head>
    <body>
      <h1>Polls</h1>
      {for polls(rid, rows)}<a href="/poll/{rows.0}">{escape(rows.1)}</a>{/for}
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
    <head><title>Poll</title></head>
    <body>
      <h1>{escape(question)}</h1>
      {for poll_items(rid, pid, rows)}
        <li>{escape(rows.1)}: {show(rows.2)} votes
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