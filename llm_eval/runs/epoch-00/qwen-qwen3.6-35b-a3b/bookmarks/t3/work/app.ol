state bookmark(id: int, title: str, url: str, starred: bool)

input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

key bookmark(id).
key response(rid).
answers request(rid) by response(rid), redirect(rid).

always bookmark(id, title, url, starred) =>
  title != "" && len(title) <= 100 && (starts_with(url, "http://") || starts_with(url, "https://")) && len(url) <= 500.

view all_bookmarks(id: int, title: str, url: str, starred: bool)
all_bookmarks(id, title, url, starred) :- bookmark(id, title, url, starred).

view new_bookmark(id: int, title: str, url: str)
new_bookmark(id, title, url) :-
  request(rid, "POST", "/add"),
  form(rid, "title", title),
  form(rid, "url", url),
  title != "",
  len(title) <= 100,
  (starts_with(url, "http://") || starts_with(url, "https://")),
  len(url) <= 500.

view star_id(rid: int, id: int)
star_id(rid, id) :-
  request(rid, "POST", _),
  segment(rid, 0, "star"),
  segment(rid, 1, s),
  id = int(s).

view delete_id(rid: int, id: int)
delete_id(rid, id) :-
  request(rid, "POST", _),
  segment(rid, 0, "delete"),
  segment(rid, 1, s),
  id = int(s).

next bookmark(id, title, url, starred) :-
  bookmark(id, title, url, starred),
  not star_id(_, id),
  not delete_id(_, id).

next bookmark(id, title, url, !starred) :-
  bookmark(id, title, url, starred),
  star_id(_, id).

next bookmark(id, title, url, false) :-
  new_bookmark(id, title, url).

page {
  <main>
    <h1>Bookmarks</h1>
    <form method="post" action="/add">
      <input name="title" placeholder="Title" maxlength="100">
      <input name="url" placeholder="URL" maxlength="500">
      <button>Add</button>
    </form>
    <ul>
      {for all_bookmarks(id, title, url, starred)}
        <li #item[i={id}]>
          <a href={url}>{title}</a>
          <form method="post" action={"/star/" ++ show(id)}>
            <button>{if starred then "unstar" else "star"}</button>
          </form>
          <form method="post" action={"/delete/" ++ show(id)}>
            <button>delete</button>
          </form>
        </li>
      {/for}
    </ul>
    {for not all_bookmarks(_, _, _, _)}
      <p>0 bookmarks</p>
    {/for}
    {for all_bookmarks(_, _, _, _)}
      <p>{show(count(all_bookmarks(_, _, _, _)))} bookmarks</p>
    {/for}
  </main>
}