// A page with a web page in it: <Web> is the system's web view, placed by
// the native host in the element's box.
//   olui examples/kit/web_client.ol

to server seen(n: int).
seen(rid, n) :- click(rid, "go", n).

state shown(on: bool) { key (). }
init shown(true).
view flips(n: int)
flips(max(n)) :- click(_, "go", n).
next shown(!s) :- shown(s), flips(_).
next shown(s) :- shown(s), not flips(_).

page {
  <Column #shell height=fill pad=16 gap=10>
    <Row #bar gap=10 align=center>
      <Label #t size=16 weight=650 grow=1>A web page inside the window</Label>
      <Button #go[0]>Show or hide it</Button>
    </Row>
    {with shown(true)}<Web #web src="https://example.com/" grow=1 min-height=0/>{/with}
  </Column>
}
