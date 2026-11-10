// A content fingerprint. SHA-256 is a digest, not proof of the sender's identity.
// POST /digest text=...; the response is a hexadecimal digest of UTF-8 bytes.
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html) { key rid. }
refine Content = str where len(value) <= 4096.

route POST "/digest" form(text: Content) {
  response(rid, 200, "text/plain; charset=utf-8", text(sha256(text.value)) ++ "\n").
  bad: response(rid, 400, "text/plain; charset=utf-8", "text is required, up to 4096 bytes\n").
}
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found\n").
}
