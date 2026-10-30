// Integer coordinates. The bounding box uses the automatic grid access path;
// the final guard refines the box to an exact circular neighborhood.
// The default incremental evaluator uses grids after its first, cold tick.
input search(q: int, cx: int, cy: int, radius: int)
input move(q: int, id: int, x: int, y: int)
input erase(q: int, id: int)
state point(id: int, x: int, y: int)
output nearby(q: int, id: int)

nearby(q, id) :- search(q, cx, cy, radius), point(id, x, y),
  x >= cx - radius, x <= cx + radius,
  y >= cy - radius, y <= cy + radius,
  (x - cx) * (x - cx) + (y - cy) * (y - cy) <= radius * radius.

next point(id, x, y) :- point(id, x, y), not move(_, id, _, _), not erase(_, id).
next point(id, x, y) :- move(_, id, x, y).

init point(1, -32, 0).
init point(2, 0, 0).
init point(3, 32, 32).
