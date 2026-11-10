// A shipping quote uses nominal ids, enum payloads, results and exhaustive match.
// GET /quote/42?grams=750 -> order 42: 350 cents; grams=0 reports a domain error.
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html) { key rid. }

newtype OrderId = int.
enum Parcel = Letter | Box(grams: int).

fn parcel(grams: int) = if grams <= 100 then Letter else Box(grams).
fn price(p: Parcel) = match p with Letter => 100 | Box(g) => 200 + g / 5.
fn quote(grams: int) =
  if grams <= 0 || grams > 20000 then err<int>("weight must be 1 to 20000 grams")
  else ok<str>(price(parcel(grams))).
fn describe(order: OrderId, grams: int) =
  "order " ++ show(order.value) ++ ": " ++
  (match quote(grams) with ok(cents) => show(cents) ++ " cents" | err(message) => message) ++ "\n".

route GET "/quote/{order: int}" form(grams: int) {
  response(rid, 200, "text/plain; charset=utf-8", text(describe(OrderId(order), grams))).
  bad: response(rid, 400, "text/plain; charset=utf-8", "order and grams must be integers\n").
}
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found\n").
}
