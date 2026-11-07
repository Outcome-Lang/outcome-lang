// Same-process A/B: hand-written Rust (copied from outcome-lang bench/rust/src/bin/suite.rs)
// against hand-written Wasm run in wasmtime (Cranelift). Both are timed by the suite's
// adaptive-batch, 11-sample median method. Output bytes are checked equal before timing.
//
// usage: wasmhost <dir with todo.wasm reach.wasm report.wasm> [NAME]   (build the .wasm with ../build.sh)
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::hint::black_box;
use std::time::Instant;
use wasmtime::{Engine, Instance, Module, Store, TypedFunc};

fn fnv(s: &[u8]) -> u64 {
    let mut h: u64 = 14695981039346656037;
    for &b in s {
        h ^= b as u64;
        h = h.wrapping_mul(1099511628211);
    }
    h
}

fn time_op(mut op: impl FnMut()) -> (f64, f64) {
    let mut reps: u64 = 1;
    loop {
        let t0 = Instant::now();
        for _ in 0..reps {
            op();
        }
        if t0.elapsed().as_secs_f64() > 0.002 || reps > (1 << 30) {
            break;
        }
        reps *= 2;
    }
    let mut s: Vec<f64> = (0..11)
        .map(|_| {
            let t0 = Instant::now();
            for _ in 0..reps {
                op();
            }
            t0.elapsed().as_secs_f64() / reps as f64
        })
        .collect();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    (s[5] * 1e6, s[0] * 1e6)
}

// ---- Rust reference (verbatim from suite.rs) ----

struct Todo {
    id: i64,
    title: String,
    done: bool,
}

fn todos(n: i64) -> Vec<Todo> {
    (1..=n).map(|i| Todo { id: i, title: format!("Task {} <x> & \"q\"", i), done: i % 3 == 0 }).collect()
}

fn render(todos: &[Todo]) -> String {
    let mut out = String::from("<ul>");
    for t in todos {
        out.push_str("<li id=\"t");
        out.push_str(&t.id.to_string());
        out.push_str(if t.done { "\" class=\"done\">" } else { "\" class=\"open\">" });
        for c in t.title.chars() {
            match c {
                '<' => out.push_str("&lt;"),
                '>' => out.push_str("&gt;"),
                '&' => out.push_str("&amp;"),
                '"' => out.push_str("&quot;"),
                '\'' => out.push_str("&#39;"),
                c => out.push(c),
            }
        }
        out.push_str("</li>");
    }
    out.push_str("</ul>");
    out
}

fn reach_adj(n: usize) -> Vec<Vec<usize>> {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
    for i in 1..=n {
        if i < n {
            adj[i].push(i + 1);
        }
        adj[i].push((i * 7 % n) + 1);
    }
    adj
}

fn reach(adj: &[Vec<usize>]) -> String {
    let mut seen: HashSet<usize> = HashSet::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    for &y in &adj[1] {
        if seen.insert(y) {
            queue.push_back(y);
        }
    }
    while let Some(x) = queue.pop_front() {
        for &y in &adj[x] {
            if seen.insert(y) {
                queue.push_back(y);
            }
        }
    }
    let sum: usize = seen.iter().sum();
    format!("reachable={} sum={}", seen.len(), sum)
}

fn report_data(c: i64, m: i64) -> (Vec<(i64, String)>, Vec<(i64, i64, i64)>) {
    let customers: Vec<(i64, String)> = (1..=c).map(|k| (k, format!("cust{}", k))).collect();
    let orders: Vec<(i64, i64, i64)> = (1..=m).map(|o| (o, (o * 13 % c) + 1, (o * 37 % 100) + 1)).collect();
    (customers, orders)
}

fn report(customers: &[(i64, String)], orders: &[(i64, i64, i64)]) -> String {
    let mut totals: BTreeMap<i64, i64> = BTreeMap::new();
    for &(_, cid, amount) in black_box(orders) {
        *totals.entry(cid).or_insert(0) += amount;
    }
    let names: std::collections::HashMap<i64, &str> = customers.iter().map(|(k, n)| (*k, n.as_str())).collect();
    let mut out = String::new();
    for (cid, total) in &totals {
        if let Some(name) = names.get(cid) {
            out.push_str(name);
            out.push(' ');
            out.push_str(&total.to_string());
            out.push('\n');
        }
    }
    out
}


// ---- Rust written like the Wasm: flat tables, reused byte buffer, no String/HashMap ----

struct FlatTodos { rows: Vec<(i64, bool, u32, u32)>, titles: Vec<u8> }

fn flat_todos(n: i64) -> FlatTodos {
    let mut f = FlatTodos { rows: Vec::new(), titles: Vec::new() };
    for i in 1..=n {
        let t = format!("Task {} <x> & \"q\"", i);
        let off = f.titles.len() as u32;
        f.titles.extend_from_slice(t.as_bytes());
        f.rows.push((i, i % 3 == 0, off, t.len() as u32));
    }
    f
}

#[inline]
fn put_int(out: &mut Vec<u8>, mut v: i64) {
    let mut buf = [0u8; 20];
    let mut i = 20;
    if v == 0 { out.push(b'0'); return; }
    let neg = v < 0;
    if neg { v = -v; }
    while v > 0 { i -= 1; buf[i] = b'0' + (v % 10) as u8; v /= 10; }
    if neg { out.push(b'-'); }
    out.extend_from_slice(&buf[i..]);
}

static CLASS: [u8; 256] = {
    let mut t = [0u8; 256];
    t[b'<' as usize] = 1; t[b'>' as usize] = 2; t[b'&' as usize] = 3; t[b'"' as usize] = 4; t[b'\'' as usize] = 5;
    t
};

#[inline]
fn esc_into(out: &mut Vec<u8>, s: &[u8]) {
    for &b in s {
        match CLASS[b as usize] {
            0 => out.push(b),
            1 => out.extend_from_slice(b"&lt;"),
            2 => out.extend_from_slice(b"&gt;"),
            3 => out.extend_from_slice(b"&amp;"),
            4 => out.extend_from_slice(b"&quot;"),
            _ => out.extend_from_slice(b"&#39;"),
        }
    }
}

fn render_flat(f: &FlatTodos, out: &mut Vec<u8>) {
    out.clear();
    out.extend_from_slice(b"<ul>");
    for &(id, done, off, len) in &f.rows {
        out.extend_from_slice(b"<li id=\"t");
        put_int(out, id);
        out.extend_from_slice(if done { b"\" class=\"done\">" } else { b"\" class=\"open\">" });
        esc_into(out, &f.titles[off as usize..(off + len) as usize]);
        out.extend_from_slice(b"</li>");
    }
    out.extend_from_slice(b"</ul>");
}

struct Csr { off: Vec<u32>, tgt: Vec<u32> }

fn csr(n: usize) -> Csr {
    let adj = reach_adj(n);
    let mut off = vec![0u32; n + 2];
    let mut tgt = Vec::new();
    for i in 1..=n { off[i] = tgt.len() as u32; for &y in &adj[i] { tgt.push(y as u32); } }
    off[n + 1] = tgt.len() as u32;
    Csr { off, tgt }
}

struct ReachScratch { seen: Vec<u8>, queue: Vec<u32> }

fn reach_flat(g: &Csr, sc: &mut ReachScratch, out: &mut Vec<u8>) {
    sc.seen.iter_mut().for_each(|b| *b = 0);
    sc.queue.clear();
    let mut count: i64 = 0;
    let mut sum: i64 = 0;
    for &y in &g.tgt[g.off[1] as usize..g.off[2] as usize] {
        if sc.seen[y as usize] == 0 { sc.seen[y as usize] = 1; sc.queue.push(y); count += 1; sum += y as i64; }
    }
    let mut head = 0;
    while head < sc.queue.len() {
        let x = sc.queue[head] as usize; head += 1;
        for &y in &g.tgt[g.off[x] as usize..g.off[x + 1] as usize] {
            if sc.seen[y as usize] == 0 { sc.seen[y as usize] = 1; sc.queue.push(y); count += 1; sum += y as i64; }
        }
    }
    out.clear();
    out.extend_from_slice(b"reachable=");
    put_int(out, count);
    out.extend_from_slice(b" sum=");
    put_int(out, sum);
}

struct FlatReport { cust: Vec<(i64, u32, u32)>, names: Vec<u8>, orders: Vec<(i64, i64, i64)> }

fn flat_report(c: i64, m: i64) -> FlatReport {
    let (customers, orders) = report_data(c, m);
    let mut names = Vec::new();
    let cust = customers.iter().map(|(k, n)| { let o = names.len() as u32; names.extend_from_slice(n.as_bytes()); (*k, o, n.len() as u32) }).collect();
    FlatReport { cust, names, orders }
}

struct ReportScratch { slots: Vec<(i64, i64, u8)>, used: Vec<u32>, mask: usize }

fn report_scratch(m: usize) -> ReportScratch {
    let cap = (2 * m).next_power_of_two();
    ReportScratch { slots: vec![(0, 0, 0); cap], used: Vec::new(), mask: cap - 1 }
}

#[inline]
fn fib_hash(k: i64) -> usize { (k as u64).wrapping_mul(0x9E3779B97F4A7C15).rotate_right(20) as usize }

fn report_flat(r: &FlatReport, sc: &mut ReportScratch, out: &mut Vec<u8>) {
    for &u in &sc.used { sc.slots[u as usize] = (0, 0, 0); }
    sc.used.clear();
    for &(_, cid, amount) in &r.orders {
        let mut i = fib_hash(cid) & sc.mask;
        loop {
            let s = &mut sc.slots[i];
            if s.2 == 0 { *s = (cid, amount, 1); sc.used.push(i as u32); break; }
            if s.0 == cid { s.1 += amount; break; }
            i = (i + 1) & sc.mask;
        }
    }
    let slots = &sc.slots;
    sc.used.sort_unstable_by_key(|&u| slots[u as usize].0);
    out.clear();
    for &u in &sc.used {
        let (cid, total, _) = sc.slots[u as usize];
        if let Ok(ix) = r.cust.binary_search_by_key(&cid, |c| c.0) {
            let (_, off, len) = r.cust[ix];
            out.extend_from_slice(&r.names[off as usize..(off + len) as usize]);
            out.push(b' ');
            put_int(out, total);
            out.push(b'\n');
        }
    }
}

// ---- Wasm side ----

struct W {
    store: Store<()>,
    mem: wasmtime::Memory,
    tick: TypedFunc<(), i32>,
    tick_len: TypedFunc<(), i32>,
}

impl W {
    fn load(engine: &Engine, path: &str, setup_n: i32, entry: &str) -> W {
        let module = Module::from_file(engine, path).expect("compile");
        let mut store = Store::new(engine, ());
        let inst = Instance::new(&mut store, &module, &[]).expect("instantiate");
        let mem = inst.get_memory(&mut store, "memory").expect("memory");
        let setup: TypedFunc<i32, ()> = inst.get_typed_func(&mut store, "setup").expect("setup");
        setup.call(&mut store, setup_n).expect("setup call");
        let tick: TypedFunc<(), i32> = inst.get_typed_func(&mut store, entry).expect("entry");
        let tick_len: TypedFunc<(), i32> = inst.get_typed_func(&mut store, "tick_len").expect("tick_len");
        W { store, mem, tick, tick_len }
    }
    fn run(&mut self) -> i32 {
        self.tick.call(&mut self.store, ()).expect("tick")
    }
    fn output(&mut self) -> Vec<u8> {
        let p = self.run() as usize;
        let l = self.tick_len.call(&mut self.store, ()).expect("len") as usize;
        self.mem.data(&self.store)[p..p + l].to_vec()
    }
}

fn row(name: &str, rust_out: &[u8], mut rust_op: impl FnMut() -> usize, mut flat_op: impl FnMut() -> usize, w: &mut W) {
    let wasm_out = w.output();
    let ok = wasm_out == rust_out;
    println!(
        "{name}: bytes={} fnv={:016x} wasm_bytes={} wasm_fnv={:016x} {}",
        rust_out.len(),
        fnv(rust_out),
        wasm_out.len(),
        fnv(&wasm_out),
        if ok { "EQUAL" } else { "DIFFERENT" }
    );
    if !ok {
        println!("  rust: {}", String::from_utf8_lossy(&rust_out[..rust_out.len().min(200)]));
        println!("  wasm: {}", String::from_utf8_lossy(&wasm_out[..wasm_out.len().min(200)]));
        return;
    }
    // Alternate Rust and Wasm samples so load on the machine hits both alike.
    let mut r = Vec::new();
    let mut f = Vec::new();
    let mut m = Vec::new();
    for _ in 0..3 {
        r.push(time_op(|| {
            black_box(rust_op());
        }));
        f.push(time_op(|| {
            black_box(flat_op());
        }));
        m.push(time_op(|| {
            black_box(w.run());
        }));
    }
    let med = |v: &mut Vec<(f64, f64)>| {
        v.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
        v[1]
    };
    let (rm, rmin) = med(&mut r);
    let (fm, fmin) = med(&mut f);
    let (wm, wmin) = med(&mut m);
    // a bare call (tick_len only reads a global): the host-to-Wasm call cost,
    // compared with runtime/bench/wasmbench.ml's OCaml host
    let mut c = Vec::new();
    for _ in 0..3 {
        c.push(time_op(|| {
            black_box(w.tick_len.call(&mut w.store, ()).expect("len"));
        }));
    }
    let (cm, cmin) = med(&mut c);
    println!("{name}: bare call {cm:.4} ({cmin:.4}) us median (min)");
    println!(
        "{name}: suite-rust {rm:.3} ({rmin:.3}) | flat-rust {fm:.3} ({fmin:.3}) | wasmtime {wm:.3} ({wmin:.3}) us median (min) | wasm/suite={:.2}x wasm/flat={:.2}x",
        wm / rm, wm / fm
    );
}

fn main() {
    let dir = std::env::args().nth(1).expect("dir");
    let only = std::env::args().nth(2);
    let want = |n: &str| only.as_deref().map_or(true, |o| o == n);
    let mut cfg = wasmtime::Config::new();
    cfg.cranelift_opt_level(wasmtime::OptLevel::Speed);
    let engine = Engine::new(&cfg).expect("engine");
    let todo_wasm = format!("{dir}/todo.wasm");

    for n in [10i64, 100, 1000] {
        let name = format!("todo-get-{n}");
        if !want(&name) {
            continue;
        }
        let t = todos(n);
        let out = render(&t).into_bytes();
        let ft = flat_todos(n);
        let mut fb: Vec<u8> = Vec::with_capacity(1 << 20);
        render_flat(&ft, &mut fb);
        assert_eq!(fb, out, "flat todo differs");
        let mut w = W::load(&engine, &todo_wasm, n as i32, "tick");
        row(&name, &out, || render(black_box(&t)).len(), || { render_flat(black_box(&ft), &mut fb); fb.len() }, &mut w);
    }
    if want("todo-post-1000") {
        let mut t = todos(1000);
        let mut ft = flat_todos(1000);
        let mut fb: Vec<u8> = Vec::with_capacity(64);
        let mut w = W::load(&engine, &todo_wasm, 1000, "post");
        row(
            "todo-post-1000",
            b"redirect /",
            || {
                t.push(Todo { id: 2_000_000_000, title: "New item".to_string(), done: false });
                black_box(t.len());
                t.pop();
                "redirect /".to_string().len()
            },
            || {
                let off = ft.titles.len() as u32;
                ft.titles.extend_from_slice(b"New item");
                ft.rows.push((2_000_000_000, false, off, 8));
                black_box(ft.rows.len());
                ft.rows.pop();
                ft.titles.truncate(off as usize);
                fb.clear();
                fb.extend_from_slice(b"redirect /");
                fb.len()
            },
            &mut w,
        );
    }
    if want("reach-200") {
        let adj = reach_adj(200);
        let out = reach(&adj).into_bytes();
        let g = csr(200);
        let mut sc = ReachScratch { seen: vec![0u8; 201], queue: Vec::with_capacity(256) };
        let mut fb: Vec<u8> = Vec::with_capacity(64);
        reach_flat(&g, &mut sc, &mut fb);
        assert_eq!(fb, out, "flat reach differs");
        let mut w = W::load(&engine, &format!("{dir}/reach.wasm"), 200, "tick");
        row("reach-200", &out, || reach(black_box(&adj)).len(), || { reach_flat(black_box(&g), &mut sc, &mut fb); fb.len() }, &mut w);
    }
    if want("report-300x1500") {
        let (c, o) = report_data(300, 1500);
        let out = report(&c, &o).into_bytes();
        let fr = flat_report(300, 1500);
        let mut sc = report_scratch(1500);
        let mut fb: Vec<u8> = Vec::with_capacity(1 << 16);
        report_flat(&fr, &mut sc, &mut fb);
        assert_eq!(fb, out, "flat report differs");
        let mut w = W::load(&engine, &format!("{dir}/report.wasm"), 0, "tick");
        row("report-300x1500", &out, || report(&c, &o).len(), || { report_flat(black_box(&fr), &mut sc, &mut fb); fb.len() }, &mut w);
    }
}
