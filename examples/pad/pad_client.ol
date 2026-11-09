// The pad's page: the strokes go to the canvas widget as one attribute, and
// what the user draws comes back as a widget event, sent to the server.

widget "pad.js".

to server stroke(points: str).
to server wipe().

shared line(id: int, points: str)
key line(id).

input widget(rid: int, kind: str, key: int, name: str, value: str)

// Only real strokes, of a size the server keeps, are sent.
always stroke(rid, p) => p != "" && len(p) <= 4000.

// all strokes, oldest first, separated by "|"
type Stroke = (id: int, points: str).
view all(ps: list<Stroke>) {
  key ().
}
all(collect((id: id, points: p))) :- line(id, p).
fn joined(ps: list<Stroke>) =
  fold ps from "" with (x, acc) => if acc == "" then x.points else x.points ++ "|" ++ acc.
view strokes(s: str) {
  key ().
}
strokes(joined(ps)) :- all(ps).
strokes("") :- not all(_).

page {
  <main>
    <h1>pad</h1>
    {for strokes(s)}<ol-pad #pad[0] strokes={s}></ol-pad>{/for}
    <button #wipe>Wipe</button>
  </main>
}

stroke(rid, p) :- widget(rid, "pad", 0, "stroke", p), p != "", len(p) <= 4000.
wipe(rid) :- click(rid, "wipe", 0).
