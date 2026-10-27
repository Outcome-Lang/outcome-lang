"""olport: write an outcome-lang port handler in Python.

An ol program declares a port and what crosses it:

    extern media = "python3 media.py".
    output upload(rid: int, id: str, data: str) to media.
    input  uploaded(rid: int, id: str, url: str) from media.

The platform runs the handler and writes it each `upload` fact (without the
rid); every message the handler sends back becomes an event (a tick) of the
program, with the fact `uploaded(rid, id, url)`. A handler is a loop:

    import olport
    for name, fields in olport.messages():
        if name == "upload":
            id, data = fields
            olport.send("uploaded", id, save(data))

Messages use ol's wire format ("name field field ...": ints, t/f, strings as
<bytes>:<text>), each framed as its length in bytes, a newline, the message.
"""

import sys


def _enc(v):
    if isinstance(v, bool):
        return "t" if v else "f"
    if isinstance(v, int):
        return str(v)
    b = str(v).encode("utf-8")
    return "%d:%s" % (len(b), str(v))


def encode(name, *fields):
    return name + "".join(" " + _enc(f) for f in fields)


def decode(text):
    """(name, [fields]) of a message; strings are str, numbers int, t/f bool."""
    data = text.encode("utf-8")
    i = data.find(b" ")
    if i < 0:
        return data.decode("utf-8"), []
    name, i = data[:i].decode("utf-8"), i + 1
    fields = []
    while i <= len(data):
        j = i
        if data[j:j + 1] in (b"t", b"f") and (j + 1 == len(data) or data[j + 1:j + 2] == b" "):
            fields.append(data[j:j + 1] == b"t")
            i = j + 2
            continue
        k = j
        if data[k:k + 1] == b"-":
            k += 1
        while k < len(data) and 48 <= data[k] <= 57:
            k += 1
        if k < len(data) and data[k:k + 1] == b":":
            n = int(data[j:k])
            fields.append(data[k + 1:k + 1 + n].decode("utf-8"))
            i = k + 1 + n + 1
        else:
            fields.append(int(data[j:k]))
            i = k + 1
        if i > len(data):
            break
    return name, fields


def send(name, *fields):
    """Sends a message to the program (an event: one tick)."""
    msg = encode(name, *fields).encode("utf-8")
    out = sys.stdout.buffer
    out.write(str(len(msg)).encode() + b"\n" + msg)
    out.flush()


def messages():
    """The facts the program sends this port, as (name, fields), until it stops."""
    inp = sys.stdin.buffer
    while True:
        head = inp.readline()
        if not head:
            return
        n = int(head.strip() or 0)
        body = inp.read(n)
        yield decode(body.decode("utf-8"))
