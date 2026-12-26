"""A net port that ends when it is told to: a request whose text is "die" ends
it, "hold" is never answered, and any other is answered with status 200."""
import os
import sys

sys.path.insert(0, os.environ["PYTHONPATH"].split(os.pathsep)[0])
import olport

for name, fields in olport.messages():
    if name == "%ack":
        continue
    ident, text = fields
    if text == "die":
        sys.exit(3)
    if text != "hold":
        olport.send("ask_reply", ident, text, 200, "KEY=%s OTHER=%s" % (os.environ.get("NET_KEY"), os.environ.get("NET_OTHER")))
