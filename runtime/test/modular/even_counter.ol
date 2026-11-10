state count(n: int) {
  key ().
  init (0).
  keep.
  always n >= 0.
  always n%2==0.
}

on click(_, "up", _) {
  update count(n + 2) :- count(n).
}

on click(_, "down", _) {
  update count(n - 2) :- count(n), n - 2 > 0.
}

on click(_, "x2", _) {
  update count(n * 2) :- count(n).
}

page {
  <main>
    <h1>{with count(n)}{show(n)}{/with}</h1>
    <button #down>-1</button>
    <button #up>+1</button>
    <button #x2>x 2</button>
  </main>
}
