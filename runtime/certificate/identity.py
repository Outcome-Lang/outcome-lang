"""Stable identity for the certificate verifier's semantics, not its location."""
import hashlib
import pathlib
import sys

h = hashlib.sha256(b"outcome-artifact-verifier-v1\0")
for arg in sys.argv[1:]:
    # Git checkouts on different platforms must identify the same source.
    data = pathlib.Path(arg).read_bytes().replace(b"\r\n", b"\n")
    h.update(len(data).to_bytes(8, "big"))
    h.update(data)
print(f'let value = "{h.hexdigest()}"')
