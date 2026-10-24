"""The counter port of words.ol: counts the words of each note it is sent.

A note whose text is "break the contract" gets a count of -1, which the
program's contract rejects: the platform drops that message (and says so),
and the note simply stays uncounted.
"""

import olport

for name, fields in olport.messages():
    if name == "count":
        note_id, text = fields
        n = -1 if text == "break the contract" else len(text.split())
        olport.send("counted", note_id, n)
