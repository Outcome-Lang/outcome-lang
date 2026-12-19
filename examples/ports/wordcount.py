"""Counter port for words.ol: counts the words of each note it receives.

A note whose text is "break the contract" returns -1, which words.ol's
port input contract rejects: the runtime drops that message and the note
falls through to its 10-second deadline.
"""

import os
from pathlib import Path
import sys

ports_dir = os.environ.get("OL_PORTS") or str(Path(__file__).resolve().parents[2] / "runtime" / "ports")
if ports_dir not in sys.path:
    sys.path.insert(0, ports_dir)

import olport

for name, fields in olport.messages():
    if name == "count":
        note_id, text = fields
        n = -1 if text == "break the contract" else len(text.split())
        olport.send("counted", note_id, n)
