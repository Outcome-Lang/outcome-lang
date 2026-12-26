// [partition R, S by l.]: a port of the compiler's partition check (elab.ml's
// [partitioning], with Partition.v's [body_var], [rule_local], [live] and
// [proj_head]), so its errors show while typing.
//
// The compiler checks core rules: an atom's arguments are variables, _ or
// constants, and every other expression is bound to a fresh variable first
// (shown as "an expression"). The rules here are made the same way.

import { BodyLit, alternatives } from "./formulas";
import { Decl, Expr, RuleDecl, Span, showTy } from "./ast";
import type { RelInfo } from "./check";

export interface PartError {
  pos: number;
  span: Span;
  message: string;
}

type Pat = { k: "var"; x: string } | { k: "wild" } | { k: "const"; shown: string };

interface Atom {
  rel: string;
  pats: Pat[];
  neg: boolean;
}

interface CoreRule {
  head: string;
  /** The variable each head argument is, when it is one. */
  headVars: (string | undefined)[];
  next: boolean;
  agg: boolean;
  body: Atom[];
  decl: RuleDecl;
}

/** OCaml's %S, after show_value's cut at 40 bytes. */
function ocamlString(s: string): string {
  let b = new TextEncoder().encode(s);
  if (b.length > 40) b = new Uint8Array([...b.subarray(0, 37), 46, 46, 46]);
  let out = '"';
  for (const c of b) {
    if (c === 0x22) out += '\\"';
    else if (c === 0x5c) out += "\\\\";
    else if (c === 0x0a) out += "\\n";
    else if (c === 0x09) out += "\\t";
    else if (c === 0x0d) out += "\\r";
    else if (c === 0x08) out += "\\b";
    else if (c >= 0x20 && c <= 0x7e) out += String.fromCharCode(c);
    else out += "\\" + String(c).padStart(3, "0");
  }
  return out + '"';
}

function coreRules(rules: RuleDecl[], rels: Map<string, RelInfo>): CoreRule[] {
  let fresh = 0;
  const out: CoreRule[] = [];
  for (const d of rules) {
    if (!rels.has(d.head.name.name)) continue;
    // a body with || is one rule per alternative, as the compiler makes them (formulas.ts);
    // a not of a group is read here as its facts, negated
    const isRel = (f: string) => rels.has(f);
    let alts: BodyLit[][];
    try {
      alts = alternatives(d.body, isRel, () => { throw new Error("not a formula the compiler accepts"); });
    } catch {
      alts = [d.body];
    }
    for (const alt of alts) {
    const body: Atom[] = [];
    const atom = (rel: string, args: Expr[], neg: boolean) => {
      const pats = args.map((a): Pat => {
        switch (a.k) {
          case "wild": return { k: "wild" };
          case "var": return { k: "var", x: a.name };
          case "int": return { k: "const", shown: a.text ?? String(a.n) };
          case "bool": return { k: "const", shown: String(a.b) };
          case "unit": return { k: "const", shown: "()" };
          case "str": return { k: "const", shown: ocamlString(a.s) };
          default: return { k: "var", x: `%arg${++fresh}` };
        }
      });
      body.push({ rel, pats, neg });
    };
    const walk = (lits: BodyLit[], neg: boolean): void => {
      for (const l of lits) {
        if (l.l === "notall") l.alts.forEach((a) => walk(a, true));
        else if (l.l === "not") atom(l.rel.name, l.args, true);
        else if (l.l === "expr" && l.e.k === "call" && isRel(l.e.f.name)) atom(l.e.f.name, l.e.args, neg);
      }
    };
    walk(alt, false);
    out.push({
      head: d.head.name.name,
      headVars: d.head.args.map((a) => (a.k === "var" ? a.name : undefined)),
      next: d.next,
      agg: !!d.head.agg,
      body,
      decl: d,
    });
    }
  }
  return out;
}

type Spec = Map<string, number>;

/** The partition variable every partitioned atom shares: null when there are none, false when they do not share one. */
function bodyVar(spec: Spec, body: Atom[]): string | null | false {
  let v: string | null = null;
  for (const a of body) {
    const i = spec.get(a.rel);
    if (i === undefined) continue;
    const p = a.pats[i];
    if (!p || p.k !== "var") return false;
    if (v === null) v = p.x;
    else if (v !== p.x) return false;
  }
  return v;
}

function ruleLocal(spec: Spec, r: CoreRule): boolean {
  const v = bodyVar(spec, r.body);
  if (v === false) return false;
  if (v === null) return true;
  const i = spec.get(r.head);
  return i !== undefined && r.headVars[i] === v;
}

const blocked = (live: Set<string>, r: CoreRule) => r.body.some((a) => !a.neg && !live.has(a.rel));

const showPat = (p: Pat) => (p.k === "wild" ? "_" : p.k === "const" ? p.shown : p.x.startsWith("%") ? "(an expression)" : p.x);
const showAtom = (a: Atom) => `${a.rel}(${a.pats.map(showPat).join(", ")})`;
const showVar = (x: string) => (x.startsWith("%") ? "an expression" : x);
const byteOrder = (a: string, b: string) => {
  const x = new TextEncoder().encode(a), y = new TextEncoder().encode(b);
  for (let i = 0; i < Math.min(x.length, y.length); i++) if (x[i] !== y[i]) return x[i] - y[i];
  return x.length - y.length;
};

/** Why a rule is not local, for the message. */
function crossReason(spec: Spec, rels: Map<string, RelInfo>, r: CoreRule): string {
  const colName = (rel: string, i: number) => rels.get(rel)?.cols[i]?.name.name ?? String(i);
  const atoms = r.body.filter((a) => spec.has(a.rel)).map((a) => ({ a, i: spec.get(a.rel)!, neg: a.neg ? "not " : "" }));
  const bad = atoms.find(({ a, i }) => a.pats[i]?.k !== "var");
  if (bad) {
    const p = bad.a.pats[bad.i];
    return `it reads ${bad.neg}${showAtom(bad.a)} without naming one partition: its partition column ${colName(bad.a.rel, bad.i)} is ${
      p?.k === "wild" ? "_" : p?.k === "const" ? "a constant" : "missing"} there`;
  }
  const varOf = ({ a, i }: (typeof atoms)[number]) => (a.pats[i] as Pat & { k: "var" }).x;
  const vars = [...new Set(atoms.map(varOf))].sort(byteOrder);
  if (vars.length >= 2) {
    const [x, y] = vars;
    const ax = atoms.find((t) => varOf(t) === x)!;
    const ay = atoms.find((t) => varOf(t) === y)!;
    return `it reads ${ax.neg}${showAtom(ax.a)} and ${ay.neg}${showAtom(ay.a)}, which are in two partitions (${showVar(x)} and ${showVar(y)})`;
  }
  if (vars.length === 1) {
    const x = vars[0];
    const i = spec.get(r.head);
    if (i === undefined)
      return `it makes ${r.head} facts from facts of one partition (${showAtom(atoms[0].a)}, partition ${showVar(x)}), but ${r.head} has no column for the partition: give ${r.head} one that holds ${showVar(x)}`;
    return `its head does not put the partition variable ${showVar(x)} in ${r.head}'s partition column ${colName(r.head, i)}`;
  }
  return "it reads across partitions";
}

/** The first error the compiler's partition check reports, if any. */
export function partitionError(decls: Decl[], rules: RuleDecl[], rels: Map<string, RelInfo>, src: string): PartError | undefined {
  const parts = decls.filter((d): d is Decl & { d: "partition" } => d.d === "partition");
  if (parts.length === 0) return undefined;
  // Several declarations partition independent groups of relations (lobbies by
  // lobby, players by player); they share one spec.
  const allNames = parts.flatMap((p) => p.rels);
  const spec: Spec = new Map();
  for (const { rels: names, col } of parts) {
    let first: { rel: string; ty: RelInfo["cols"][number]["ty"] } | undefined;
    for (const q of names) {
      const n = q.name;
      const err = (message: string): PartError => ({ pos: q.start, span: q, message });
      if (allNames.filter((m) => m.name === n).length > 1) return err(`${n} is named twice (in partition declarations)`);
      const ri = rels.get(n);
      if (!ri) return err(`unknown relation ${n}: declare it first, e.g. view ${n}(rid: int, x: str)`);
      if (ri.role !== "state") return err(`only state relations are partitioned; ${n} is not state (views and outputs follow from their rules)`);
      const i = ri.cols.findIndex((c) => c.name.name === col.name);
      if (i < 0) return err(`${n} has no column ${col.name} to partition it by`);
      const t = ri.cols[i].ty;
      if (!first) first = { rel: n, ty: t };
      else if (showTy(t) !== showTy(first.ty))
        return err(`${n}'s column ${col.name} is ${showTy(t)}, but ${first.rel}'s is ${showTy(first.ty)}: the relations of one partition declaration have one partition type`);
      spec.set(n, i);
    }
  }
  const col = { name: parts.map((p) => p.col.name).join(" / ") };
  const core = coreRules(rules, rels);
  // views and outputs that follow the partitioned relations
  const derived = [...rels.values()].filter((ri) => ri.role === "view" || ri.role === "output").map((ri) => ri.name.name);
  for (let changed = true; changed; ) {
    changed = false;
    for (const n of derived) {
      if (spec.has(n)) continue;
      const cols: number[] = [];
      for (const r of core) {
        if (r.head !== n) continue;
        const v = bodyVar(spec, r.body);
        if (typeof v === "string") cols.push(r.headVars.indexOf(v));
      }
      if (cols.length > 0 && cols[0] >= 0 && cols.every((j) => j === cols[0])) {
        spec.set(n, cols[0]);
        changed = true;
      }
    }
  }
  // which relations can have facts in a tick with no event (Partition.live): every
  // tick has its id and the time
  const live = new Set<string>([...["tick", "time"].filter((n) => rels.has(n)), ...[...rels.values()].filter((ri) => ri.role === "state").map((ri) => ri.name.name)]);
  for (let grew = true; grew; ) {
    grew = false;
    for (const r of core)
      if (!blocked(live, r) && !live.has(r.head)) {
        live.add(r.head);
        grew = true;
      }
  }
  // an output made from one partition without naming it (Partition.proj_head)
  const projHead = (h: string) =>
    rels.get(h)?.role === "output" &&
    !spec.has(h) &&
    core.every((r) => !r.body.some((a) => a.rel === h)) &&
    core.every((r) => r.head !== h || (!r.next && !r.agg));
  for (const r of core) {
    if (ruleLocal(spec, r) || (projHead(r.head) && bodyVar(spec, r.body) !== false) || blocked(live, r)) continue;
    const d = r.decl;
    const text = src.slice(d.start, d.end);
    return {
      pos: d.head.pos,
      span: d.head.name,
      message:
        `this rule reads more than one partition (partition by ${col.name}), and it can fire in every tick:\n    ${text}\n  ${crossReason(spec, rels, r)}.\n` +
        "  Give it one partition variable, or make it react to an event (an input fact only some ticks have, such as a message): those ticks run alone, the others in parallel.",
    };
  }
  return undefined;
}

