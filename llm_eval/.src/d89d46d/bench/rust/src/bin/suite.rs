// Hand-written Rust versions of the suite benchmarks (same output as the .ol apps).
// usage: suite [NAME]  -> "rust-suite NAME hash bytes=... fnv=..." and timings
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::hint::black_box;
use std::time::Instant;

fn fnv(s: &[u8]) -> u64 {
    let mut h: u64 = 14695981039346656037;
    for &b in s {
        h ^= b as u64;
        h = h.wrapping_mul(1099511628211);
    }
    h
}

fn measure(name: &str, mut op: impl FnMut() -> String) {
    let out = op();
    println!("rust-suite {} hash bytes={} fnv={:016x}", name, out.len(), fnv(out.as_bytes()));
    let mut reps: u64 = 1;
    loop {
        let t0 = Instant::now();
        for _ in 0..reps {
            black_box(op());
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
                black_box(op());
            }
            t0.elapsed().as_secs_f64() / reps as f64
        })
        .collect();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!("rust-suite {} median_us={:.3} min_us={:.3}", name, s[5] * 1e6, s[0] * 1e6);
}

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

fn main() {
    let only = std::env::args().nth(1);
    let want = |n: &str| only.as_deref().map_or(true, |o| o == n);

    if want("todo-get-10") {
        let t = todos(10);
        measure("todo-get-10", || render(black_box(&t)));
    }
    if want("todo-get-100") {
        let t = todos(100);
        measure("todo-get-100", || render(black_box(&t)));
    }
    if want("todo-get-1000") {
        let t = todos(1000);
        measure("todo-get-1000", || render(black_box(&t)));
    }
    if want("todo-post-1000") {
        let mut t = todos(1000);
        measure("todo-post-1000", || {
            t.push(Todo { id: 2_000_000_000, title: "New item".to_string(), done: false });
            black_box(t.len());
            t.pop();
            "redirect /".to_string()
        });
    }
    if want("reach-200") {
        let n: usize = 200;
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
        for i in 1..=n {
            if i < n {
                adj[i].push(i + 1);
            }
            adj[i].push((i * 7 % n) + 1);
        }
        measure("reach-200", || {
            // Nodes reachable from node 1 by a path of one or more edges.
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
        });
    }
    if want("report-300x1500") {
        let c: i64 = 300;
        let m: i64 = 1500;
        let customers: Vec<(i64, String)> = (1..=c).map(|k| (k, format!("cust{}", k))).collect();
        let orders: Vec<(i64, i64, i64)> = (1..=m).map(|o| (o, (o * 13 % c) + 1, (o * 37 % 100) + 1)).collect();
        measure("report-300x1500", || {
            let mut totals: BTreeMap<i64, i64> = BTreeMap::new();
            for &(_, cid, amount) in black_box(&orders) {
                *totals.entry(cid).or_insert(0) += amount;
            }
            let names: std::collections::HashMap<i64, &str> =
                customers.iter().map(|(k, n)| (*k, n.as_str())).collect();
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
        });
    }
}
