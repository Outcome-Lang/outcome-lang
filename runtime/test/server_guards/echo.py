import olport
for name, fields in olport.messages():
    if name == "put":
        i, data = fields
        if data == "boom":
            raise ValueError("a bug in the handler on one message")
        olport.send("got", i, data)
