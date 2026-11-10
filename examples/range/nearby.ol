// Integer coordinates. The bounding box uses the automatic grid access path;
// the final guard refines the box to an exact circular neighborhood.
// The default incremental evaluator uses grids after its first, cold tick.
// Input contracts reject a malformed batch before any rules run. Unlike a
// body guard, this does not silently drop just its invalid rows.
input search(q: int, cx: int, cy: int, radius: int) {
  checked key q.
  checked radius >= 0.
}
input move(q: int, id: int, x: int, y: int) { checked key id. }
input erase(q: int, id: int)
state point(id: int, x: int, y: int) {
  key id.
  keep.
  // A simultaneous move and erase keeps the moved position.
  prefer update.
  init (1, -32, 0).
  init (2, 0, 0).
  init (3, 32, 32).
}
output nearby(q: int, id: int)

nearby(q, id) :- search(q, cx, cy, radius), point(id, x, y),
  x >= cx - radius, x <= cx + radius,
  y >= cy - radius, y <= cy + radius,
  (x - cx) * (x - cx) + (y - cy) * (y - cy) <= radius * radius.

upsert point(id, x, y) :- move(_, id, x, y).
delete point(id: id, ..) :- erase(_, id).
