"""Stress check of shared state (theories/Replica.v) against the running server.

Alice keeps a copy of the server's cell facts from the messages she receives
while Bob makes 300 random edits (some outside the world, some of a bad
kind, some repeats). Then Carol connects: the snapshot she gets is the
server's state, and it must equal Alice's copy.

usage: python examples/voxel/synctest.py PORT

It changes the world, so run it against a scratch server, e.g.
  OL_DOCKER_FLAGS="-p 8799:8799" bash ol.sh run examples/voxel/voxel.ol --port 8799 --db scratch.sqlite
"""
import random, socket, sys
if len(sys.argv) < 2:
    sys.exit(__doc__)
from wstest import Client, encode  # noqa: E402  (the same client and codec)

def drain_copy(c, copy, until=None):
    """Apply +cell/-cell messages to copy; stop at a message named [until]."""
    while True:
        try:
            name, fields = c.recv()
        except socket.timeout:
            return None
        if name == "+cell":
            copy.add(tuple(fields))
        elif name == "-cell":
            copy.discard(tuple(fields))
        elif name == until:
            return fields

alice, bob = Client(), Client()
copy_a = set()
alice.send("hello", "alice")
drain_copy(alice, copy_a, until="you")
bob.send("hello", "bob")
drain_copy(bob, set(), until="you")

random.seed(11)
for _ in range(300):
    x, z = random.randint(-52, 51), random.randint(-52, 51)
    y, k = random.randint(-1, 41), random.randint(-1, 9)
    bob.send("set", x, y, z, k)
alice.s.settimeout(1.5)
drain_copy(alice, copy_a)          # until quiet

carol = Client()
copy_c = set()
carol.send("hello", "carol")
drain_copy(carol, copy_c, until="you")

print("alice's copy:", len(copy_a), "cells; carol's fresh snapshot:", len(copy_c), "cells")
assert copy_a == copy_c, (copy_a ^ copy_c)
assert all(-48 <= x < 48 and -48 <= z < 48 and 1 <= y < 40 and 0 <= k <= 8 for x, y, z, k in copy_a)
print("the copies are identical, and every cell is inside the world: ok")
