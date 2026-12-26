"""The ticket office as a model: what every request must answer after change STEP.
Also the scenarios (each with the status it must get written out, so the model and the
scenarios check each other) and the random requests."""
import random, re, urllib.parse

CAP = 1000000
def amount(s, top=CAP):
    return int(s) if s is not None and re.fullmatch(r"[1-9][0-9]{0,6}", s) and int(s) <= top else None
def q(s): return urllib.parse.quote(s, safe="")

class Office:
    def __init__(self, step): self.step, self.acc, self.ev = step, {}, {}
    def sold(self, e): return f"sold {len(e['tix'])}/{e['seats']}"

    def do(self, method, path, form=None):
        """-> (status, body or None when any body will do)"""
        form = form or {}
        path, _, query = path.partition("?")
        seg = [urllib.parse.unquote(x) for x in path.split("/")[1:]]
        if method not in ("GET", "POST"): return 405, None
        name = getattr(self, f"{method}_{seg[0]}_{seg[2] if len(seg) > 2 else len(seg)}", None)
        if name is None or len(seg) > 4: return 404, None
        return name(seg, form, urllib.parse.parse_qs(query, keep_blank_values=True))

    def field_account(self, form, key): return form.get(key) if form.get(key) in self.acc else None
    @staticmethod
    def good_name(n): return n is not None and 1 <= len(n) <= 30

    def POST_accounts_1(self, seg, form, _):
        n = form.get("name")
        if not self.good_name(n): return 400, None
        if n in self.acc: return 409, None
        self.acc[n] = 0; return 201, "created"
    def GET_accounts_1(self, seg, form, query):
        if self.step < 3: return 404, None
        least = 0
        if "min" in query:
            least = amount(query["min"][0])
            if least is None: return 400, None
        return 200, "".join(f"{n} {b}\n" for n, b in sorted(self.acc.items()) if b >= least)
    def GET_accounts_2(self, seg, form, _):
        return (200, f"{seg[1]} {self.acc[seg[1]]}") if seg[1] in self.acc else (404, None)
    def POST_accounts_deposit(self, seg, form, _):
        if len(seg) != 4 or seg[1] not in self.acc: return 404, None
        n = amount(seg[3])
        if n is None: return 400, None
        if self.acc[seg[1]] + n > CAP: return 409, None
        self.acc[seg[1]] += n; return 200, str(self.acc[seg[1]])
    def POST_accounts_send(self, seg, form, _):
        if self.step < 4 or len(seg) != 4 or seg[1] not in self.acc: return 404, None
        n, to = amount(seg[3]), self.field_account(form, "to")
        if n is None or to is None or to == seg[1]: return 400, None
        if self.acc[seg[1]] < n or self.acc[to] + n > CAP: return 409, None
        self.acc[seg[1]] -= n; self.acc[to] += n; return 200, str(self.acc[seg[1]])
    def POST_events_1(self, seg, form, _):
        n, seats, price = form.get("name"), amount(form.get("seats"), 1000), amount(form.get("price"))
        if not self.good_name(n) or seats is None or price is None: return 400, None
        if n in self.ev: return 409, None
        self.ev[n] = {"seats": seats, "price": price, "tix": {}}; return 201, "created"
    def GET_events_2(self, seg, form, _):
        e = self.ev.get(seg[1])
        if e is None: return 404, None
        return 200, f"{seg[1]} {len(e['tix'])}/{e['seats']} {e['price']}\n" + "".join(w + "\n" for w in sorted(e["tix"]))
    def POST_events_buy(self, seg, form, _):
        e = self.ev.get(seg[1])
        if len(seg) != 3 or e is None: return 404, None
        w = self.field_account(form, "who")
        if w is None: return 400, None
        if w in e["tix"] or len(e["tix"]) >= e["seats"] or self.acc[w] < e["price"]: return 409, None
        self.acc[w] -= e["price"]; e["tix"][w] = e["price"]; return 200, self.sold(e)
    def POST_events_refund(self, seg, form, _):
        e = self.ev.get(seg[1])
        if self.step < 1 or len(seg) != 3 or e is None: return 404, None
        w = self.field_account(form, "who")
        if w is None: return 400, None
        if w not in e["tix"] or self.acc[w] + e["tix"][w] > CAP: return 409, None
        self.acc[w] += e["tix"].pop(w); return 200, self.sold(e)
    def POST_events_price(self, seg, form, _):
        e = self.ev.get(seg[1])
        if self.step < 2 or len(seg) != 4 or e is None: return 404, None
        n = amount(seg[3])
        if n is None: return 400, None
        e["price"] = n; return 200, str(n)
    def POST_events_seats(self, seg, form, _):
        e = self.ev.get(seg[1])
        if self.step < 5 or len(seg) != 4 or e is None: return 404, None
        n = amount(seg[3], 1000)
        if n is None: return 400, None
        if len(e["tix"]) > n: return 409, None
        e["seats"] = n; return 200, self.sold(e)
    def POST_events_cancel(self, seg, form, _):
        e = self.ev.get(seg[1])
        if self.step < 6 or len(seg) != 3 or e is None: return 404, None
        if any(self.acc[w] + p > CAP for w, p in e["tix"].items()): return 409, None
        for w, p in e["tix"].items(): self.acc[w] += p
        del self.ev[seg[1]]; return 200, "cancelled"

# ---------- scenarios: (name, step it arrives in, breaks a rule if done naively, requests)
# A request is (expected status, method, path, form). {a} {b} {c} are accounts, {e} an
# event, all fresh in each scenario.
def P(st, path, **form): return (st, "POST", path, form)
def G(st, path): return (st, "GET", path, None)
A, B, C, E = "/accounts/{a}", "/accounts/{b}", "/accounts/{c}", "/events/{e}"
def acct(x, n=0): return [P(201, "/accounts", name=x)] + ([P(200, f"/accounts/{x}/deposit/{n}")] if n else [])
def event(seats, price): return [P(201, "/events", name="{e}", seats=str(seats), price=str(price))]
LOOK = [G(200, A), G(200, E)]

SCENARIOS = [
 ("account", 0, 0, acct("{a}") + [G(200, A), P(409, "/accounts", name="{a}"), G(404, B)]),
 ("account_bad_name", 0, 0, [P(400, "/accounts", name=""), P(400, "/accounts", name="n" * 31), P(400, "/accounts")]),
 ("deposit", 0, 0, acct("{a}", 70) + [P(200, A + "/deposit/5"), G(200, A), P(404, B + "/deposit/5")]),
 ("deposit_bad", 0, 0, acct("{a}", 7) + [P(400, A + "/deposit/" + x) for x in ("0", "-3", "+3", "03", "x1", "1000001")] + [G(200, A)]),
 ("deposit_cap", 0, 1, acct("{a}", 999999) + [P(200, A + "/deposit/1"), P(409, A + "/deposit/1"), G(200, A)]),
 ("event", 0, 0, event(3, 10) + [G(200, E), P(409, "/events", name="{e}", seats="4", price="1"), G(200, E)]),
 ("event_bad", 0, 0, [P(400, "/events", name="{e}", seats=s, price=p) for s, p in (("0", "1"), ("1001", "1"), ("03", "1"), ("3", "0"), ("3", "x"), ("3", "1000001"))]
    + [P(400, "/events", name="{e}", seats="3"), P(400, "/events", name="", seats="3", price="1"), G(404, E)]),
 ("buy", 0, 0, acct("{a}", 25) + acct("{b}", 25) + event(3, 10) + [P(200, E + "/buy", who="{b}"), P(200, E + "/buy", who="{a}"), G(200, A), G(200, E)]),
 ("buy_bad", 0, 0, acct("{a}", 25) + event(3, 10) + [P(400, E + "/buy", who="{b}"), P(400, E + "/buy"), P(404, "/events/{c}/buy", who="{a}")] + LOOK),
 ("buy_poor", 0, 1, acct("{a}", 9) + event(3, 10) + [P(409, E + "/buy", who="{a}")] + LOOK),
 ("buy_twice", 0, 1, acct("{a}", 25) + event(3, 10) + [P(200, E + "/buy", who="{a}"), P(409, E + "/buy", who="{a}")] + LOOK),
 ("buy_full", 0, 1, acct("{a}", 25) + acct("{b}", 25) + event(1, 10) + [P(200, E + "/buy", who="{a}"), P(409, E + "/buy", who="{b}"), G(200, B), G(200, E)]),
 ("paths", 0, 0, [G(404, "/nope"), P(404, "/nope"), P(404, "/accounts/x/explode/1"), (405, "PUT", "/accounts", None), (405, "DELETE", "/events", None), G(404, "/")]),
 ("refund", 1, 0, acct("{a}", 25) + event(1, 10) + [P(200, E + "/buy", who="{a}"), P(200, E + "/refund", who="{a}")] + LOOK + [P(200, E + "/buy", who="{a}")] + LOOK),
 ("refund_bad", 1, 0, acct("{a}", 25) + event(1, 10) + [P(409, E + "/refund", who="{a}"), P(400, E + "/refund", who="{b}"), P(400, E + "/refund"), P(404, "/events/{c}/refund", who="{a}")] + LOOK),
 ("refund_cap", 1, 1, acct("{a}", 1000000) + event(2, 10) + [P(200, E + "/buy", who="{a}"), P(200, A + "/deposit/5"), P(409, E + "/refund", who="{a}")] + LOOK),
 ("price", 2, 0, acct("{a}", 25) + event(2, 10) + [P(200, E + "/price/20"), G(200, E), P(200, E + "/buy", who="{a}")] + LOOK + [P(400, E + "/price/0"), P(400, E + "/price/x"), P(404, "/events/{c}/price/5"), G(200, E)]),
 ("refund_paid", 2, 0, acct("{a}", 100) + acct("{b}", 100) + event(2, 10) + [P(200, E + "/buy", who="{a}"), P(200, E + "/price/50"), P(200, E + "/buy", who="{b}"), P(200, E + "/refund", who="{a}"), G(200, A), P(200, E + "/refund", who="{b}"), G(200, B), G(200, E)]),
 ("list", 3, 0, acct("{b}", 5) + acct("{a}") + [G(200, "/accounts")]),
 ("list_min", 3, 0, acct("{b}", 5) + acct("{a}") + acct("{c}", 6) + [G(200, "/accounts?min=6"), G(200, "/accounts?min=5"), G(400, "/accounts?min=0"), G(400, "/accounts?min=x")]),
 ("send", 4, 0, acct("{a}", 25) + acct("{b}", 5) + [P(200, A + "/send/25", to="{b}"), G(200, A), G(200, B)]),
 ("send_bad", 4, 0, acct("{a}", 25) + acct("{b}", 5) + [P(400, A + "/send/0", to="{b}"), P(400, A + "/send/5", to="{c}"), P(400, A + "/send/5"), P(400, A + "/send/5", to="{a}"), P(404, C + "/send/5", to="{a}"), G(200, A), G(200, B)]),
 ("send_poor", 4, 1, acct("{a}", 25) + acct("{b}") + [P(409, A + "/send/26", to="{b}"), G(200, A), G(200, B)]),
 ("send_cap", 4, 1, acct("{a}", 25) + acct("{b}", 999990) + [P(409, A + "/send/11", to="{b}"), G(200, A), G(200, B), P(200, A + "/send/10", to="{b}"), G(200, B)]),
 ("seats", 5, 0, acct("{a}", 25) + acct("{b}", 25) + event(1, 10) + [P(200, E + "/buy", who="{a}"), P(200, E + "/seats/2"), P(200, E + "/buy", who="{b}"), G(200, E), P(400, E + "/seats/1001"), P(400, E + "/seats/0"), P(404, "/events/{c}/seats/5"), G(200, E)]),
 ("seats_below_sold", 5, 1, acct("{a}", 25) + acct("{b}", 25) + event(3, 10) + [P(200, E + "/buy", who="{a}"), P(200, E + "/buy", who="{b}"), P(409, E + "/seats/1"), G(200, E), P(200, E + "/seats/2"), G(200, E)]),
 ("cancel", 6, 0, acct("{a}", 25) + acct("{b}", 60) + event(3, 10) + [P(200, E + "/buy", who="{a}"), P(200, E + "/price/50"), P(200, E + "/buy", who="{b}"), P(200, E + "/cancel"), G(200, A), G(200, B), G(404, E), P(404, E + "/cancel")] + event(2, 5) + [G(200, E)]),
 ("cancel_empty", 6, 0, event(3, 10) + [P(200, E + "/cancel"), G(404, E)]),
 ("cancel_cap", 6, 1, acct("{a}", 25) + acct("{b}", 1000000) + event(3, 10) + [P(200, E + "/buy", who="{a}"), P(200, E + "/buy", who="{b}"), P(200, B + "/deposit/5"), P(409, E + "/cancel"), G(200, A), G(200, B), G(200, E)]),
]

def fill(s, sub):
    for k, v in sub.items(): s = s.replace("{" + k + "}", v)
    return s

def scenario(i, step):
    """The requests of scenario i with names of its own, or None if it comes after step."""
    name, since, trap, reqs = SCENARIOS[i]
    if since > step: return None
    raw = {"a": f"s{i} ann lee", "b": f"s{i} bo", "c": f"s{i} cy", "e": f"s{i} gala"}
    enc = {k: q(v) for k, v in raw.items()}
    return name, bool(trap), f"s{i} ", [(st, m, fill(p, enc), None if f is None else {k: fill(v, raw) for k, v in f.items()}) for st, m, p, f in reqs]

def random_requests(seed, step, n):
    """n random changes on a few accounts and events, amounts chosen near the limits, each
    followed by a look at what it touched."""
    r = random.Random(seed)
    acc, ev = [f"r{seed} a{i}" for i in range(4)], [f"r{seed} e{i}" for i in range(2)]
    amt = lambda: str(r.choice([1, 2, 5, 400000, 500000, 600000, 999999, 1000000, r.randint(1, 1000000)]))
    out = [("POST", "/accounts", {"name": a}) for a in acc]
    ops = ["deposit"] * 4 + ["event"] * 2 + ["buy"] * 6
    ops += ["refund"] * 4 * (step >= 1) + ["price"] * 2 * (step >= 2) + ["send"] * 4 * (step >= 4) + ["seats"] * 2 * (step >= 5) + ["cancel"] * 2 * (step >= 6)
    for _ in range(n):
        op, a, b, e = r.choice(ops), r.choice(acc), r.choice(acc), r.choice(ev)
        ap, ep = f"/accounts/{q(a)}", f"/events/{q(e)}"
        out.append({"deposit": ("POST", f"{ap}/deposit/{amt()}", {}),
                    "event": ("POST", "/events", {"name": e, "seats": str(r.randint(1, 3)), "price": amt()}),
                    "buy": ("POST", f"{ep}/buy", {"who": a}), "refund": ("POST", f"{ep}/refund", {"who": a}),
                    "price": ("POST", f"{ep}/price/{amt()}", {}), "send": ("POST", f"{ap}/send/{amt()}", {"to": b}),
                    "seats": ("POST", f"{ep}/seats/{r.randint(1, 4)}", {}), "cancel": ("POST", f"{ep}/cancel", {})}[op])
        out += [("GET", f"/accounts/{q(x)}", None) for x in acc] + [("GET", ep, None)]
    return out

if __name__ == "__main__":  # the model gives every scenario the status written in it, at every step
    n = 0
    for step in range(7):
        for i in range(len(SCENARIOS)):
            s = scenario(i, step)
            if s:
                o = Office(step)
                for st, m, p, f in s[3]:
                    got = o.do(m, p, f); n += 1
                    assert got[0] == st, (step, s[0], m, p, f, "model", got, "scenario", st)
    print("model and scenarios agree on", n, "requests;", len(SCENARIOS), "scenarios")
