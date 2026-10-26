// std/ratelimit.ol: at most `limit` attempts per key in any `window`
// milliseconds. A module: a program uses an instance of it, as many as it
// needs, each with its own relation of attempts and its own numbers.
//
//   use "std/ratelimit.ol" as signin with attempt = signin_try, limit = 5, window = 60000.
//
// attempt(rid, key) is the program's relation of attempts: one fact per
// attempt, the tick and what is limited (a name, a session, "all").
// signin.allowed(rid, key) holds for an attempt within the limit and
// signin.refused(rid, key) for one beyond it; an attempt is one or the
// other. Only allowed attempts count, and each counts for `window`
// milliseconds after its tick's time.
//
// What the instance keeps is its own (signin.hit); the program names only
// what the module exports.

param attempt(rid: int, key: str).
param limit: int = 5.
param window: int = 60000.
export allowed, refused, used.

input time(rid: int, ms: int)

// the allowed attempts of the last window: the tick, the key, when
state hit(rid: int, key: str, at: int)
key hit(rid, key).

view now(t: int)
now(t) :- time(_, t).
key now().

// how many attempts each key used in the window
view used(key: str, n: int)
used(k, count()) :- hit(_, k, _).

view full(key: str)
full(k) :- used(k, n), n >= limit().

view allowed(rid: int, key: str)
allowed(rid, k) :- attempt(rid, k), not full(k).
view refused(rid: int, key: str)
refused(rid, k) :- attempt(rid, k), full(k).

add hit(rid, k, t) :- allowed(rid, k), time(rid, t).
delete hit(r, k, _) :- hit(r, k, at), now(t), at <= t - window().
keep hit.
