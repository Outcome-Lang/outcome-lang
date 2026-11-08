// std/lists.ol: functions on lists of ints.
//
//   use "std/lists.ol".

fn size(xs: list<int>) = fold xs from 0 with (x, n) => n + 1.
fn has(xs: list<int>, y: int) = fold xs from false with (x, b) => b || x == y.
fn append(a: list<int>, b: list<int>) = fold a from b with (x, acc) => x :: acc.
fn sum(xs: list<int>) = fold xs from 0 with (x, n) => n + x.
fn max_of(xs: list<int>, start: int) = fold xs from start with (x, m) => if x > m then x else m.
fn min_of(xs: list<int>, start: int) = fold xs from start with (x, m) => if x < m then x else m.

// The second parts of pairs (collect((key, value)) sorts by key; this keeps the values).
fn seconds(ps: list<(int, int)>) = fold ps from nil<int> with (p, acc) => p.1 :: acc.

// The k-th element counted from the front (0-based), or -1.
fn nth(xs: list<int>, k: int) =
  (fold xs from (size(xs) - 1, -1) with (x, acc) => (acc.0 - 1, if acc.0 == k then x else acc.1)).1.

// The position of y counted from the front, or -1.
fn index_of(xs: list<int>, y: int) =
  (fold xs from (size(xs) - 1, -1) with (x, acc) => (acc.0 - 1, if x == y then acc.0 else acc.1)).1.
