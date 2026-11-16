# Idiomatic Python versions of the suite benchmarks (same outputs as
# bench/rust/src/bin/suite.rs and bench/jsref/suite.mjs: checked by FNV-1a).
# Timed with the suite's method: adaptive batch, 11 samples, median.
# Run: python3 bench/pyref/suite.py [NAME]
import sys
from collections import deque
from html import escape
from time import perf_counter


def fnv(data):
    h = 14695981039346656037
    for b in data:
        h ^= b
        h = (h * 1099511628211) & 0xFFFFFFFFFFFFFFFF
    return f"{h:016x}"


def measure(name, op, expect):
    out = op().encode()
    got = fnv(out)
    ok = "EQUAL" if got == expect else "DIFFERENT"
    print(f"py-suite {name} hash bytes={len(out)} fnv={got} {ok}")
    reps = 1
    while True:
        t0 = perf_counter()
        for _ in range(reps):
            op()
        if perf_counter() - t0 > 0.002 or reps > 1 << 30:
            break
        reps *= 2
    s = []
    for _ in range(11):
        t0 = perf_counter()
        for _ in range(reps):
            op()
        s.append((perf_counter() - t0) / reps * 1e6)
    s.sort()
    print(f"py-suite {name} median_us={s[5]:.3f} min_us={s[0]:.3f}")


# --- todo: render a list of todos as HTML with escaping ---
class Todo:
    __slots__ = ("id", "title", "done")

    def __init__(self, id, title, done):
        self.id, self.title, self.done = id, title, done


def todos(n):
    return [Todo(i, f'Task {i} <x> & "q"', i % 3 == 0) for i in range(1, n + 1)]


def render(ts):
    parts = ["<ul>"]
    for t in ts:
        cls = "done" if t.done else "open"
        parts.append(f'<li id="t{t.id}" class="{cls}">{escape(t.title)}</li>')
    parts.append("</ul>")
    return "".join(parts)


# --- reach: nodes reachable from node 1 by one or more edges ---
def adjacency(n):
    adj = [[] for _ in range(n + 1)]
    for i in range(1, n + 1):
        if i < n:
            adj[i].append(i + 1)
        adj[i].append(i * 7 % n + 1)
    return adj


def reach(adj):
    seen = set()
    queue = deque()
    for y in adj[1]:
        if y not in seen:
            seen.add(y)
            queue.append(y)
    while queue:
        for y in adj[queue.popleft()]:
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return f"reachable={len(seen)} sum={sum(seen)}"


# --- report: totals per customer, lines in customer order ---
def report_data(c, m):
    customers = {k: f"cust{k}" for k in range(1, c + 1)}
    orders = [(o, o * 13 % c + 1, o * 37 % 100 + 1) for o in range(1, m + 1)]
    return customers, orders


def report(customers, orders):
    totals = {}
    for _, cid, amount in orders:
        totals[cid] = totals.get(cid, 0) + amount
    lines = []
    for cid in sorted(totals):
        name = customers.get(cid)
        if name is not None:
            lines.append(f"{name} {totals[cid]}\n")
    return "".join(lines)


EXPECT = {
    "todo-get-10": "81b48c5489d81138",
    "todo-get-100": "1b2c615d5c494172",
    "todo-get-1000": "01519b348c895290",
    "todo-post-1000": "3a16827d2bbad5e4",
    "reach-200": "6ff19184838e4cdc",
    "report-300x1500": "c19a650576cd9a77",
}


def main():
    only = sys.argv[1] if len(sys.argv) > 1 else None

    def want(n):
        return only is None or only == n

    for n in (10, 100, 1000):
        name = f"todo-get-{n}"
        if want(name):
            t = todos(n)
            measure(name, lambda: render(t), EXPECT[name])
    if want("todo-post-1000"):
        t = todos(1000)

        def post():
            t.append(Todo(2000000000, "New item", False))
            t.pop()
            return "redirect /"

        measure("todo-post-1000", post, EXPECT["todo-post-1000"])
    if want("reach-200"):
        adj = adjacency(200)
        measure("reach-200", lambda: reach(adj), EXPECT["reach-200"])
    if want("report-300x1500"):
        customers, orders = report_data(300, 1500)
        measure("report-300x1500", lambda: report(customers, orders), EXPECT["report-300x1500"])


main()
