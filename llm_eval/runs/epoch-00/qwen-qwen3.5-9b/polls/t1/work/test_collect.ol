view items(rid: int, rows: list<(int, str)>)
items(rid, collect((id, title))) :- todo(id, title).
state todo(id: int, title: str)

init todo(1, "hello")