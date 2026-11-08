"""crawl.py APP.ol PORT [N]: drives a running `ol run APP.ol` with N HTTP
requests (default 40), like a user clicking through it: GET /, then the
links and forms of each page (forms filled with sample values that vary
from round to round), the literal paths of the program's source (each
method), paths ending in '/' with small ids appended, and a few requests
that should be refused (an unknown path, a wrong method). Deterministic
(seeded). Prints one line per request: method path status bytes.
For bench/corpus.sh: the server records the traffic (--record) and the
recording is then replayed through each kind of ticks."""
import html, random, re, sys, urllib.error, urllib.parse, urllib.request

app, port = sys.argv[1], int(sys.argv[2])
n = int(sys.argv[3]) if len(sys.argv) > 3 else 40
src = open(app, encoding="utf-8").read()
rnd = random.Random(7)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None


opener = urllib.request.build_opener(NoRedirect)


def req(method, path, form=None):
    data = urllib.parse.urlencode(form).encode() if form is not None else None
    q = urllib.request.Request(f"http://127.0.0.1:{port}{path}", data=data, method=method)
    if data is not None:
        q.add_header("Content-Type", "application/x-www-form-urlencoded")
    try:
        r = opener.open(q, timeout=60)
        s, b = r.status, r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        s, b = e.code, e.read().decode("utf-8", "replace")
    except Exception as e:
        s, b = -1, str(e)
    print(method, path, s, len(b), flush=True)
    return s, b


# form field names and literal paths in the source
fields = sorted(set(re.findall(r'form\(\s*\w+\s*,\s*"([^"]+)"', src)) | set(re.findall(r'name=\\?"?([\w-]+)', src)))
paths = sorted(set(p for p in re.findall(r'"(/[\w/.\-]*)"', src)))
values = ["alice", "Buy milk", "", "42", "<b>x</b> & 'q'", "z" * 120, "bob", "7", "https://example.org/a?b=1", "été"]


def fill(names, k):
    return {f: values[(k + i) % len(values)] for i, f in enumerate(names)}


# an attribute's value, quoted or not
def attr(name, text):
    return [next(g for g in m if g) for m in re.findall(name + r"""=(?:"([^"]*)"|'([^']*)'|([^\s>"']+))""", text, re.I)]


def links_and_forms(page):
    links = [html.unescape(h) for h in attr("href", page) if h.startswith("/")]
    forms = []
    for m in re.finditer(r'<form([^>]*)>(.*?)</form>', page, re.S | re.I):
        a, body = m.group(1), m.group(2)
        act, meth, names = attr("action", a), attr("method", a), attr("name", body)
        if act and act[0].startswith("/"):
            forms.append(((meth[0].upper() if meth else "GET"), html.unescape(act[0]), names))
    return links, forms


k = 0
frontier_links, frontier_forms = [], []
s, b = req("GET", "/")
k += 1
l, f = links_and_forms(b)
frontier_links += l
frontier_forms += f
extra = []
for p in paths:
    extra.append(("GET", p, None))
    extra.append(("POST", p, fill(fields, len(extra))))
    if p.endswith("/") and len(p) > 1:
        for i in (1, 2):
            extra.append(("POST", p + str(i), {}))
            extra.append(("GET", p + str(i), None))
rnd.shuffle(extra)
base_extra = list(extra)
odd = [("GET", "/no/such/page", None), ("PUT", "/", None), ("DELETE", "/", None)]
while k < n:
    choice = rnd.random()
    if frontier_forms and choice < 0.45:
        meth, act, names = rnd.choice(frontier_forms)
        form = fill(names or fields, k)
        if meth == "GET":
            s, b = req("GET", act + ("?" + urllib.parse.urlencode(form) if form else ""))
        else:
            s, b = req(meth, act, form)
    elif frontier_links and choice < 0.65:
        s, b = req("GET", rnd.choice(frontier_links))
    elif extra and choice < 0.92:
        meth, p, form = extra.pop()
        s, b = req(meth, p, form)
    elif odd:
        meth, p, form = odd.pop()
        s, b = req(meth, p, form)
    else:
        # literal paths again, with other values
        extra = [(m, p, fill(fields, k + i) if f is not None else None) for i, (m, p, f) in enumerate(base_extra)]
        rnd.shuffle(extra)
        s, b = req("GET", "/")
    k += 1
    if s == 200 and b:
        l, f = links_and_forms(b)
        frontier_links = (frontier_links + l)[-60:]
        frontier_forms = (frontier_forms + f)[-60:]
    if k % 10 == 0:
        s, b = req("GET", "/")
        k += 1
        l, f = links_and_forms(b)
        frontier_links = (frontier_links + l)[-60:]
        frontier_forms = (frontier_forms + f)[-60:]
