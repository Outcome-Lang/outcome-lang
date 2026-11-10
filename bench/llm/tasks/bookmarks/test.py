"""Hidden acceptance test for the bookmarks task. Usage: test.py APP.ol OUTDIR"""
import re, sys
sys.path.insert(0, "/eval/harness")
from testlib import main

def ids(html, kind):
    return [int(x) for x in re.findall(rf'action="/{kind}/(\d+)"', html)]

def run(t):
    src = t.src
    t.rec("states_key", re.search(r"^\s*key\s+\w+\s*\(", src, re.M) is not None)
    t.rec("states_answers", "answers request" in src or re.search(r"^\s*route\s", src, re.M) is not None)  # routes declare (and prove) their answers
    t.rec("states_title_prop", re.search(r"(always|refine)(?:(?!\.\s).)*(len|length)\(", src, re.S) is not None)
    t.rec("states_url_prop", re.search(r"(always|refine)(?:(?!\.\s).)*starts_with\(", src, re.S) is not None)

    s, h, b = t.req("GET", "/")
    t.rec("get_root_empty", s == 200 and "text/html" in h.get("Content-Type", ""), f"{s} {b[:200]}")
    t.rec("count_zero", re.search(r"\b0 bookmarks\b", b) is not None, b[:300])
    t.rec("add_form", 'action="/add"' in b and 'name="title"' in b and 'name="url"' in b, b[:300])

    s, h, b = t.req("POST", "/add", {"title": "Rocq", "url": "https://rocq-prover.org"})
    t.rec("add_valid_redirects", s == 303 and h.get("Location") == "/", f"{s} {h.get('Location')} {b[:200]}")
    s, h, b = t.req("POST", "/add", {"title": "<b>Bold</b> & co", "url": "http://example.com/?a=1&b=2"})
    t.rec("add_valid2", s == 303, f"{s} {b[:200]}")

    for name, form in [("add_empty_title", {"title": "", "url": "https://x.org"}),
                       ("add_long_title", {"title": "t" * 101, "url": "https://x.org"}),
                       ("add_bad_url", {"title": "ftp", "url": "ftp://x.org"}),
                       ("add_missing_url", {"title": "nourl"}),
                       ("add_long_url", {"title": "long", "url": "https://" + "a" * 495})]:
        s, h, b = t.req("POST", "/add", form)
        t.rec(name, s == 400 and b.strip() == "invalid bookmark", f"{s} {b[:200]}")
    s, h, b = t.req("POST", "/add", {"title": "t" * 100, "url": "https://" + "a" * 492})
    t.rec("add_boundary_ok", s == 303, f"{s} {b[:200]}")

    s, h, b = t.req("GET", "/")
    stars, dels = ids(b, "star"), ids(b, "delete")
    t.rec("lists_three", len(stars) == 3 and len(dels) == 3 and re.search(r"\b3 bookmarks\b", b) is not None,
          f"stars={stars} dels={dels} {b[:300]}")
    t.rec("sorted_by_id", stars == sorted(stars) and len(stars) > 0, str(stars))
    t.rec("shows_link", 'href="https://rocq-prover.org"' in b and "Rocq" in b, b[:300])
    t.rec("escapes_title", "&lt;b&gt;Bold&lt;/b&gt;" in b and "<b>Bold</b>" not in b, b[:500])
    t.rec("escapes_url", "http://example.com/?a=1&amp;b=2" in b, b[:500])
    t.rec("no_invalid_added", "nourl" not in b and "ftp://" not in b, "")

    rid = stars[0] if stars else 1
    s, h, b = t.req("POST", f"/star/{rid}")
    t.rec("star_redirects", s == 303 and h.get("Location") == "/", f"{s} {b[:200]}")
    s, h, b = t.req("GET", "/starred")
    t.rec("starred_lists_one", s == 200 and ids(b, "star") == [rid], f"{s} {ids(b, 'star')} {b[:300]}")
    t.rec("unstar_label", re.search(r">\s*unstar\s*<", b) is not None, b[:500])
    t.req("POST", f"/star/{rid}")
    s, h, b = t.req("GET", "/starred")
    t.rec("unstar_toggles", s == 200 and ids(b, "star") == [], f"{s} {b[:300]}")
    s, h, b = t.req("POST", f"/delete/{rid}")
    t.rec("delete_redirects", s == 303, f"{s} {b[:200]}")
    s, h, b = t.req("GET", "/")
    t.rec("delete_removes", rid not in ids(b, "star") and len(ids(b, "star")) == 2
          and re.search(r"\b2 bookmarks\b", b) is not None, f"{ids(b, 'star')} {b[:300]}")
    s, h, b = t.req("POST", f"/star/{rid}")
    t.rec("star_missing_404", s == 404, f"{s} {b[:200]}")
    s, h, b = t.req("POST", "/delete/99999")
    t.rec("delete_missing_404", s == 404, f"{s} {b[:200]}")

    s, h, b = t.req("GET", "/nope"); t.rec("get_404", s == 404, f"{s}")
    s, h, b = t.req("POST", "/nope", {}); t.rec("post_404", s == 404, f"{s}")
    s, h, b = t.req("PUT", "/"); t.rec("put_405", s == 405, f"{s}")
    s, h, b = t.req("DELETE", "/starred"); t.rec("delete_405", s == 405, f"{s}")

if __name__ == "__main__":
    main(run, total=35)
