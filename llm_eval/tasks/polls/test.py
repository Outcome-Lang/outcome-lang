"""Hidden acceptance test for the polls task. Usage: test.py APP.ol OUTDIR"""
import re, sys
sys.path.insert(0, "/eval/harness")
from testlib import main

def poll_id(h):
    m = re.fullmatch(r"/poll/(\d+)", h.get("Location", ""))
    return int(m.group(1)) if m else None

def votes(html):
    # (option id, label text, votes) for each option row
    out = []
    for li in re.findall(r"<li>(.*?)</li>", html, re.S):
        m = re.search(r'action="/poll/\d+/vote/(\d+)"', li)
        n = re.search(r"(\d+) votes", li)
        if m and n: out.append((int(m.group(1)), li.split(":")[0].strip(), int(n.group(1))))
    return out

def run(t):
    src = t.src
    t.rec("states_keys", len(re.findall(r"^\s*key\s+\w+\s*\(", src, re.M)) >= 2)  # poll and option; the task does not ask for key response
    t.rec("states_answers", "answers request" in src or re.search(r"^\s*route\s", src, re.M) is not None)  # routes declare (and prove) their answers
    t.rec("states_votes_prop", re.search(r"always(?:(?!\.\s).)*>=\s*0", src, re.S) is not None)

    s, h, b = t.req("GET", "/")
    t.rec("home_200", s == 200 and "text/html" in h.get("Content-Type", ""), f"{s} {b[:200]}")
    t.rec("home_form", 'action="/polls"' in b and 'name="question"' in b, b[:300])

    s, h, b = t.req("POST", "/polls", {"question": "Best <prover> & why?"})
    p1 = poll_id(h)
    t.rec("create_redirects", s == 303 and p1 is not None, f"{s} {h.get('Location')} {b[:200]}")
    s, h, b = t.req("POST", "/polls", {"question": "Tabs or spaces"})
    p2 = poll_id(h)
    t.rec("create2", s == 303 and p2 is not None and p2 != p1, f"{s} {h.get('Location')}")
    for name, form in [("poll_empty", {"question": ""}), ("poll_long", {"question": "q" * 201}),
                       ("poll_missing", {})]:
        s, h, b = t.req("POST", "/polls", form)
        t.rec(name, s == 400 and b.strip() == "invalid poll", f"{s} {b[:200]}")
    p1 = p1 if p1 is not None else 1
    p2 = p2 if p2 is not None else 2

    s, h, b = t.req("GET", "/")
    t.rec("home_lists", f'href="/poll/{p1}"' in b and f'href="/poll/{p2}"' in b and "Tabs or spaces" in b, b[:400])
    t.rec("home_escapes", "Best &lt;prover&gt; &amp; why?" in b and "<prover>" not in b, b[:400])
    t.rec("home_sorted", b.find(f'href="/poll/{p1}"') < b.find(f'href="/poll/{p2}"'), "")

    s, h, b = t.req("GET", f"/poll/{p1}")
    t.rec("poll_page", s == 200 and re.search(r"<h1>\s*Best &lt;prover&gt; &amp; why\?\s*</h1>", b) is not None, f"{s} {b[:300]}")
    t.rec("poll_option_form", f'action="/poll/{p1}/options"' in b and 'name="label"' in b, b[:400])
    s, h, b = t.req("GET", "/poll/987654")
    t.rec("poll_missing_404", s == 404, f"{s}")

    s, h, b = t.req("POST", f"/poll/{p1}/options", {"label": "Rocq"})
    t.rec("add_option_redirects", s == 303 and h.get("Location") == f"/poll/{p1}", f"{s} {h.get('Location')} {b[:200]}")
    t.req("POST", f"/poll/{p1}/options", {"label": "<Lean>"})
    t.req("POST", f"/poll/{p2}/options", {"label": "Tabs"})
    for name, form in [("option_empty", {"label": ""}), ("option_long", {"label": "l" * 51}), ("option_missing", {})]:
        s, h, b = t.req("POST", f"/poll/{p1}/options", form)
        t.rec(name, s == 400 and b.strip() == "invalid option", f"{s} {b[:200]}")
    s, h, b = t.req("POST", "/poll/987654/options", {"label": "x"})
    t.rec("option_no_poll_404", s == 404, f"{s}")

    s, h, b = t.req("GET", f"/poll/{p1}")
    opts = votes(b)
    t.rec("options_listed", len(opts) == 2 and all(v == 0 for _, _, v in opts), f"{opts} {b[:500]}")
    t.rec("options_sorted", [o for o, _, _ in opts] == sorted(o for o, _, _ in opts), str(opts))
    t.rec("option_escaped", "&lt;Lean&gt;" in b and "<Lean>" not in b, b[:500])
    s, h, b2 = t.req("GET", f"/poll/{p2}")
    other = votes(b2)
    t.rec("options_per_poll", len(other) == 1, str(other))

    if opts:
        o1 = opts[0][0]
        s, h, b = t.req("POST", f"/poll/{p1}/vote/{o1}")
        t.rec("vote_redirects", s == 303 and h.get("Location") == f"/poll/{p1}", f"{s} {h.get('Location')}")
        t.req("POST", f"/poll/{p1}/vote/{o1}")
        if len(opts) > 1: t.req("POST", f"/poll/{p1}/vote/{opts[1][0]}")
        s, h, b = t.req("GET", f"/poll/{p1}")
        got = {o: v for o, _, v in votes(b)}
        t.rec("votes_counted", got.get(o1) == 2 and (len(opts) < 2 or got.get(opts[1][0]) == 1), f"{got}")
    else:
        t.rec("vote_redirects", False, "no options"); t.rec("votes_counted", False, "no options")
    if other:
        s, h, b = t.req("POST", f"/poll/{p1}/vote/{other[0][0]}")
        t.rec("vote_wrong_poll_404", s == 404, f"{s}")
    else:
        t.rec("vote_wrong_poll_404", False, "no options on poll 2")
    s, h, b = t.req("POST", f"/poll/{p1}/vote/987654")
    t.rec("vote_missing_404", s == 404, f"{s}")

    s, h, b = t.req("GET", "/nope"); t.rec("get_404", s == 404, f"{s}")
    s, h, b = t.req("POST", "/nope", {}); t.rec("post_404", s == 404, f"{s}")
    s, h, b = t.req("PATCH", "/"); t.rec("patch_405", s == 405, f"{s}")

if __name__ == "__main__":
    main(run, total=34)
