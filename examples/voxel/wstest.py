"""End-to-end check of the voxel server's typed WebSocket protocol (stdlib only).

usage: python examples/voxel/wstest.py [port]   (server must be running)
"""
import base64, os, socket, struct, sys

PORT = int(sys.argv[1]) if len(sys.argv) > 1 else 8790

# The wire format of theories/Protocol.v.
def encode(name, *fields):
    out = name
    for f in fields:
        if isinstance(f, bool):
            out += " " + ("t" if f else "f")
        elif isinstance(f, int):
            out += " " + str(f)
        else:
            b = f.encode()
            out += " %d:%s" % (len(b), f)
    return out

FROM_SERVER = {"you": "i", "here": "is", "arrived": "is", "left": "i",
               "moved": "iiiiii", "said": "ss", "+cell": "iiii", "-cell": "iiii"}

def decode(msg):
    b = msg.encode()
    j = b.find(b" ")
    name = (b if j < 0 else b[:j]).decode()
    i = len(b) if j < 0 else j
    out = []
    for t in FROM_SERVER[name]:
        assert b[i:i + 1] == b" ", msg
        i += 1
        if t == "i":
            j = i + 1 if b[i:i + 1] == b"-" else i
            while j < len(b) and b[j:j + 1].isdigit():
                j += 1
            out.append(int(b[i:j]))
            i = j
        else:
            j = i
            while b[j:j + 1].isdigit():
                j += 1
            n = int(b[i:j])
            out.append(b[j + 1:j + 1 + n].decode())
            i = j + 1 + n
    assert i == len(b), msg
    return name, out


class Client:
    def __init__(self):
        self.s = socket.create_connection(("localhost", PORT))
        key = base64.b64encode(os.urandom(16)).decode()
        self.s.sendall(("GET /ws HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                        f"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n\r\n").encode())
        head = b""
        while b"\r\n\r\n" not in head:
            head += self.s.recv(1)
        assert b" 101 " in head, head
        self.buf = b""
        self.s.settimeout(3)

    def raw(self, text):
        data, mask = text.encode(), os.urandom(4)
        n = len(data)
        hdr = bytes([0x81, 0x80 | n]) if n < 126 else bytes([0x81, 0x80 | 126]) + struct.pack(">H", n)
        self.s.sendall(hdr + mask + bytes(b ^ mask[i % 4] for i, b in enumerate(data)))

    def send(self, name, *fields):
        self.raw(encode(name, *fields))

    def recv(self):
        while True:
            if len(self.buf) >= 2:
                n, h = self.buf[1] & 0x7F, 2
                if n == 126:
                    n, h = struct.unpack(">H", self.buf[2:4])[0], 4
                elif n == 127:
                    n, h = struct.unpack(">Q", self.buf[2:10])[0], 10
                if len(self.buf) >= h + n:
                    msg, self.buf = self.buf[h:h + n].decode(), self.buf[h + n:]
                    return decode(msg)
            self.buf += self.s.recv(65536)

    def until(self, name):
        while True:
            m = self.recv()
            if m[0] == name:
                return m

    def quiet(self):
        """True if nothing arrives within a short while."""
        self.s.settimeout(0.4)
        try:
            self.recv()
            return False
        except socket.timeout:
            return True
        finally:
            self.s.settimeout(3)


def main():
    a = Client()
    # the copy of the server's cell facts arrives first, then the replies
    world = set()
    a.send("hello", "alice")
    while True:
        name, fields = a.recv()
        if name == "+cell":
            world.add(tuple(fields))
        elif name == "you":
            me_a = fields[0]
            break
    assert (-3, 20, 12, 7) in world, "the sign over spawn is missing from the copy"
    print("alice is", me_a, "and holds", len(world), "cells")

    b = Client()
    b.send("hello", "bob 🙂")          # names are strings: spaces and any UTF-8 are fine
    me_b = b.until("you")[1][0]
    print("alice sees:", a.until("arrived"))

    b.send("move", 150, 1200, -250, 3141, -100)
    print("alice sees:", a.until("moved"))

    old = [k for (x, y, z, k) in world if (x, y, z) == (5, 14, 5)]
    new = 3 if old != [3] else 7
    b.send("set", 5, 14, 5, new)
    change = [a.recv() for _ in range(len(old) + 1)]
    print("alice's copy changes:", change)
    assert ("+cell", [5, 14, 5, new]) in change

    # Not messages: wrong field types, non-canonical numbers, missing or extra
    # fields, unknown names. None of them reach the program.
    for bad in ["set 5 14 5 x", "set 05 14 5 7", "set -0 14 5 7", "set 5 14 5", "set 5 14 5 7 1",
                "set 5  14 5 7", "teleport 1 2 3", "chat 99:short", "hello"]:
        b.raw(bad)
    b.send("set", 5, 0, 5, 0)          # bedrock: a message, but not an allowed edit
    assert a.quiet(), "a malformed or refused message was relayed"
    print("malformed and refused messages: nothing happened")

    b.send("chat", "hello there, everyone: «ok»")
    print("alice sees:", a.until("said"))

    b.s.close()
    print("alice sees:", a.until("left"))
    a.s.close()
    print("ok")


if __name__ == "__main__":
    main()
