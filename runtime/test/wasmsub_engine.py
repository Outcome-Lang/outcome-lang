#!/usr/bin/env python3
"""Batch runner for runtime/test/wasmsub_agrees.ml: runs WasmSub test modules
in wasmtime (the `wasmtime` Python package, the same engine as the backend's
runtime) and reports results, traps, globals and the final memory.

Usage: wasmsub_engine.py DIR
DIR/manifest has one case per line: `ID FILE NARGS (TYPE VALUE)*` with TYPE
i32 or i64 and VALUE a signed decimal. For each case the module FILE (in DIR)
is instantiated without imports and its export `run` called; the answer line
in DIR/results is one of
  ID ok NRES V... NGLOB G...   (values as signed decimals; memory in DIR/ID.mem)
  ID trap
  ID error MESSAGE             (compile/instantiate failure: a bad module)
Globals are read from the exports g0, g1, ... in order; the memory from `mem`.
"""
import os
import sys

import wasmtime


def main():
    d = sys.argv[1]
    engine = wasmtime.Engine()
    out = []
    with open(os.path.join(d, "manifest")) as f:
        lines = [l.split() for l in f if l.strip()]
    for parts in lines:
        cid, fname, nargs = parts[0], parts[1], int(parts[2])
        args = [int(parts[4 + 2 * i]) for i in range(nargs)]
        try:
            with open(os.path.join(d, fname), "rb") as w:
                module = wasmtime.Module(engine, w.read())
            store = wasmtime.Store(engine)
            inst = wasmtime.Instance(store, module, [])
        except Exception as e:  # noqa: BLE001 - any failure here is a bad module
            out.append("%s error %s" % (cid, str(e).splitlines()[0] if str(e) else type(e).__name__))
            continue
        ex = inst.exports(store)
        try:
            r = ex["run"](store, *args)
        except wasmtime.Trap:
            out.append("%s trap" % cid)
            continue
        except wasmtime.WasmtimeError as e:
            out.append("%s trap" % cid)
            continue
        if r is None:
            rs = []
        elif isinstance(r, (list, tuple)):
            rs = list(r)
        else:
            rs = [r]
        gs = []
        i = 0
        while True:
            try:
                g = ex["g%d" % i]
            except KeyError:
                break
            gs.append(g.value(store))
            i += 1
        mem = ex["mem"]
        data = mem.read(store, 0, mem.data_len(store))
        with open(os.path.join(d, cid + ".mem"), "wb") as m:
            m.write(bytes(data))
        out.append("%s ok %d %s %d %s" % (cid, len(rs), " ".join(str(v) for v in rs), len(gs), " ".join(str(v) for v in gs)))
    with open(os.path.join(d, "results"), "w") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
