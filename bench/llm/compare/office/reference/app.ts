// A reference for the ticket office, used to check the scorer. STEP: the last change it
// has. BUG: one planted mistake, to see that the scorer notices it.
import { createServer } from "node:http";
const STEP = Number(process.env.STEP ?? 6), BUG = process.env.BUG ?? "";
const CAP = 1_000_000;
type Event = { seats: number; price: number; tix: Map<string, number> };
const accounts = new Map<string, number>(), events = new Map<string, Event>();
type Reply = [number, string];
const no = (s: number): Reply => [s, "refused"];
const amount = (s: string | null | undefined, top = CAP): number | null =>
  s != null && /^[1-9][0-9]{0,6}$/.test(s) && Number(s) <= top ? Number(s) : null;
const okName = (s: string | null): s is string => s !== null && s.length >= 1 && s.length <= 30;
const sold = (e: Event) => `sold ${e.tix.size}/${e.seats}`;
const byName = (a: string, b: string) => (a < b ? -1 : a > b ? 1 : 0);

function handle(method: string, url: URL, form: URLSearchParams): Reply {
  if (method !== "GET" && method !== "POST") return no(405);
  const seg = url.pathname.split("/").slice(1).map(decodeURIComponent);
  const [kind, name, act, arg] = seg, key = `${method} ${kind} ${seg.length} ${act ?? ""}`.trim();
  if (key === "POST accounts 1") {
    const n = form.get("name");
    if (!okName(n)) return no(400);
    if (accounts.has(n)) return no(409);
    accounts.set(n, 0); return [201, "created"];
  }
  if (key === "GET accounts 1" && STEP >= 3) {
    let least = 0;
    if (url.searchParams.has("min")) { const m = amount(url.searchParams.get("min")); if (m === null) return no(400); least = m; }
    return [200, [...accounts].filter(([, b]) => b >= least).sort((x, y) => byName(x[0], y[0])).map(([n, b]) => `${n} ${b}\n`).join("")];
  }
  if (kind === "accounts" && name !== undefined) {
    const bal = accounts.get(name);
    if (bal === undefined) return no(404);
    if (key === "GET accounts 2") return [200, `${name} ${bal}`];
    if (key === "POST accounts 4 deposit") {
      const n = amount(arg); if (n === null) return no(400);
      if (bal + n > CAP) return no(409);
      accounts.set(name, bal + n); return [200, String(bal + n)];
    }
    if (key === "POST accounts 4 send" && STEP >= 4) {
      const n = amount(arg), to = form.get("to"), other = to === null ? undefined : accounts.get(to);
      if (n === null || to === null || other === undefined || to === name) return no(400);
      if (bal < n || (other + n > CAP && BUG !== "send_cap")) return no(409);
      accounts.set(name, bal - n); accounts.set(to, other + n); return [200, String(bal - n)];
    }
    return no(404);
  }
  if (key === "POST events 1") {
    const n = form.get("name"), seats = amount(form.get("seats"), 1000), price = amount(form.get("price"));
    if (!okName(n) || seats === null || price === null) return no(400);
    if (events.has(n)) return no(409);
    events.set(n, { seats, price, tix: new Map() }); return [201, "created"];
  }
  const e = kind === "events" && name !== undefined ? events.get(name) : undefined;
  if (e === undefined || name === undefined) return no(404);
  if (key === "GET events 2") return [200, `${name} ${e.tix.size}/${e.seats} ${e.price}\n` + [...e.tix.keys()].sort(byName).map(w => w + "\n").join("")];
  if (key === "POST events 4 price" && STEP >= 2) { const n = amount(arg); if (n === null) return no(400); e.price = n; return [200, String(n)]; }
  if (key === "POST events 4 seats" && STEP >= 5) {
    const n = amount(arg, 1000); if (n === null) return no(400);
    if (e.tix.size > n && BUG !== "seats") return no(409);
    e.seats = n; return [200, sold(e)];
  }
  if (key === "POST events 3 cancel" && STEP >= 6) {
    if (BUG !== "cancel_cap" && [...e.tix].some(([w, p]) => accounts.get(w)! + p > CAP)) return no(409);
    for (const [w, p] of e.tix) accounts.set(w, accounts.get(w)! + p);
    events.delete(name); return [200, "cancelled"];
  }
  if (key !== "POST events 3 buy" && !(key === "POST events 3 refund" && STEP >= 1)) return no(404);
  const who = form.get("who"), bal = who === null ? undefined : accounts.get(who);
  if (who === null || bal === undefined) return no(400);
  if (act === "buy") {
    if (e.tix.has(who) || e.tix.size >= e.seats || bal < e.price) return no(409);
    accounts.set(who, bal - e.price); e.tix.set(who, e.price); return [200, sold(e)];
  }
  const paid = BUG === "refund_paid" ? (e.tix.has(who) ? e.price : undefined) : e.tix.get(who);
  if (paid === undefined || (bal + paid > CAP && BUG !== "refund_cap")) return no(409);
  accounts.set(who, bal + paid); e.tix.delete(who); return [200, sold(e)];
}

createServer((req, res) => {
  let body = "";
  req.on("data", c => (body += c)).on("end", () => {
    let r: Reply;
    try { r = handle(req.method ?? "", new URL(req.url ?? "/", "http://x"), new URLSearchParams(body)); } catch { r = no(400); }
    res.writeHead(r[0], { "Content-Type": "text/plain; charset=utf-8" }).end(r[1]);
  });
}).listen(Number(process.env.PORT), "127.0.0.1");
