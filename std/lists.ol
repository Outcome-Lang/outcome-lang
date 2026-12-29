// std/lists.ol: generic list functions and integer list helpers.
//
//   use "std/lists.ol".

fn size<T>(xs: list<T>) = fold xs from 0 with (x, n) => n + 1.
fn is_empty<T>(xs: list<T>) = size(xs) == 0.
fn has<T>(xs: list<T>, y: T) = fold xs from false with (x, b) => b || x == y.
fn append<T>(a: list<T>, b: list<T>) = fold a from b with (x, acc) => x :: acc.
fn concat<T>(xss: list<list<T>>) = fold xss from nil<T> with (xs, acc) => append(xs, acc).

// First / last element as option<T>.
fn head_opt<T>(xs: list<T>) = fold xs from none<T> with (x, _) => some(x).
fn last_opt<T>(xs: list<T>) = foldl xs from none<T> with (x, _) => some(x).

// Pair projections (collect((key, value)) sorts by key; seconds keeps the values).
fn firsts<A, B>(ps: list<(A, B)>) = fold ps from nil<A> with (p, acc) => p.0 :: acc.
fn seconds<A, B>(ps: list<(A, B)>) = fold ps from nil<B> with (p, acc) => p.1 :: acc.

// The k-th element counted from the front (0-based), as option<T>.
fn nth_opt<T>(xs: list<T>, k: int) =
  (fold xs from (size(xs) - 1, none<T>) with (x, acc) =>
    (acc.0 - 1, if acc.0 == k then some(x) else acc.1)).1.

// The position of y counted from the front (0-based), or -1.
fn index_of<T>(xs: list<T>, y: T) =
  (fold xs from (size(xs) - 1, -1) with (x, acc) =>
    (acc.0 - 1, if x == y then acc.0 else acc.1)).1.

// First n elements / elements after the first n.
fn take<T>(xs: list<T>, n: int) =
  (fold xs from (size(xs) - 1, nil<T>) with (x, acc) =>
    (acc.0 - 1, if acc.0 < n then x :: acc.1 else acc.1)).1.

fn drop<T>(xs: list<T>, n: int) =
  (fold xs from (size(xs) - 1, nil<T>) with (x, acc) =>
    (acc.0 - 1, if acc.0 >= n then x :: acc.1 else acc.1)).1.

// Integer-specialized helpers.
fn abs(n: int) = if n < 0 then -n else n.
fn imin(a: int, b: int) = if a < b then a else b.
fn imax(a: int, b: int) = if a > b then a else b.
fn clamp(n: int, lo: int, hi: int) = if n < lo then lo else if n > hi then hi else n.
fn range(start: int, stop: int) =
  if stop <= start then nil<int>
  else
    (fold chars(repeat(" ", stop - start)) from (stop - 1, nil<int>) with (_, acc) =>
      (acc.0 - 1, acc.0 :: acc.1)).1.
fn sum(xs: list<int>) = fold xs from 0 with (x, n) => n + x.
fn max_of(xs: list<int>, start: int) = fold xs from start with (x, m) => if x > m then x else m.
fn min_of(xs: list<int>, start: int) = fold xs from start with (x, m) => if x < m then x else m.
fn nth(xs: list<int>, k: int) = match nth_opt(xs, k) with none => -1 | some(x) => x.
