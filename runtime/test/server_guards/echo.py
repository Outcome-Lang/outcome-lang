"""A port handler that echoes what it is sent, and misbehaves when told to."""
import json
import os
import sys
import time

import olport

for name, fields in olport.messages():
    if name == "put":
        i, data = fields
        if data == "boom":
            raise ValueError("a bug in the handler on one message")
        if data == "quit":
            sys.exit(0)
        if data.startswith("env="):
            json.dump(dict(os.environ), open(data[4:], "w"))
        if data == "nap":
            time.sleep(4)
        if data == "junk":  # a message, a line that is not one, and what looks like another
            olport.send("got", i, "before the junk")
            sys.stdout.write("debug output\n14\ngot 1 6:forged")
            sys.stdout.flush()
            continue
        if data == "huge":
            sys.stdout.write("99999999999\ngot")
            sys.stdout.flush()
            continue
        olport.send("got", i, data)
