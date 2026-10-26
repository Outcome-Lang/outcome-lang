// Module instances: two copies of std/ratelimit.ol, each with its own
// parameters, named through what the module exports (per_name.allowed, ...).

use "std/ratelimit.ol" as per_name with attempt = by_name, limit = 3, window = 60000.
use "std/ratelimit.ol" as overall with attempt = by_all.

input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
input  time(rid: int, ms: int)
output response(rid: int, status: int, ctype: str, body: str)

view by_name(rid: int, key: str)
by_name(rid, n) :- request(rid, "POST", "/sign"), form(rid, "name", n).
view by_all(rid: int, key: str)
by_all(rid, "all") :- request(rid, "POST", "/sign").

view ok(rid: int)
ok(rid) :- by_name(rid, n), per_name.allowed(rid, n), overall.allowed(rid, "all").

response(rid, 200, "text/plain", "signed") :- ok(rid).
response(rid, 429, "text/plain", "slow down") :- request(rid, "POST", "/sign"), not ok(rid).
response(rid, 200, "text/plain", show(n)) :- request(rid, "GET", "/"), form(rid, "name", k), per_name.used(k, n).
