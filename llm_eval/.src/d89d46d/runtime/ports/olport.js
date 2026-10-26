// olport: write an outcome-lang port handler in Node.
//
// An ol program declares a port and what crosses it:
//
//   extern media = "node media.js".
//   output upload(rid: int, id: str, data: str) to media.
//   input  uploaded(rid: int, id: str, url: str) from media.
//
// The platform runs the handler and writes it each `upload` fact (without the
// rid); every message the handler sends back becomes an event (a tick) of the
// program, with the fact `uploaded(rid, id, url)`:
//
//   const olport = require("./olport");
//   olport.onMessage(async (name, fields) => {
//     if (name === "upload") {
//       const [id, data] = fields;
//       olport.send("uploaded", id, await save(data));
//     }
//   });
//
// Messages use ol's wire format ("name field field ...": ints, t/f, strings as
// <bytes>:<text>), each framed as its length in bytes, a newline, the message.
"use strict";

function enc(v) {
  if (typeof v === "boolean") return v ? "t" : "f";
  if (typeof v === "number" || typeof v === "bigint") return String(v);
  const s = String(v);
  return Buffer.byteLength(s, "utf8") + ":" + s;
}

function encode(name, ...fields) {
  return name + fields.map(f => " " + enc(f)).join("");
}

function decode(text) {
  const data = Buffer.from(text, "utf8");
  let i = data.indexOf(32);
  if (i < 0) return [text, []];
  const name = data.subarray(0, i).toString("utf8");
  const fields = [];
  i += 1;
  while (i <= data.length) {
    const j = i;
    const c = data[j];
    if ((c === 116 || c === 102) && (j + 1 === data.length || data[j + 1] === 32)) { fields.push(c === 116); i = j + 2; continue; }
    let k = j;
    if (data[k] === 45) k++;
    while (k < data.length && data[k] >= 48 && data[k] <= 57) k++;
    if (k < data.length && data[k] === 58) {
      const n = Number(data.subarray(j, k).toString());
      fields.push(data.subarray(k + 1, k + 1 + n).toString("utf8"));
      i = k + 1 + n + 1;
    } else {
      fields.push(Number(data.subarray(j, k).toString()));
      i = k + 1;
    }
    if (i > data.length) break;
  }
  return [name, fields];
}

function send(name, ...fields) {
  const msg = Buffer.from(encode(name, ...fields), "utf8");
  process.stdout.write(Buffer.concat([Buffer.from(msg.length + "\n"), msg]));
}

function onMessage(handler) {
  let buf = Buffer.alloc(0);
  process.stdin.on("data", chunk => {
    buf = Buffer.concat([buf, chunk]);
    for (;;) {
      const nl = buf.indexOf(10);
      if (nl < 0) return;
      const n = Number(buf.subarray(0, nl).toString());
      if (buf.length < nl + 1 + n) return;
      const text = buf.subarray(nl + 1, nl + 1 + n).toString("utf8");
      buf = buf.subarray(nl + 1 + n);
      const [name, fields] = decode(text);
      Promise.resolve(handler(name, fields)).catch(e => console.error("olport:", e));
    }
  });
}

module.exports = { encode, decode, send, onMessage };
