// Hand-written Rust version of bench/app.ol: same state, same HTML, same add.
// usage: bench N   -> prints GET/POST timings and a hash of the GET body
use std::fmt::Write;
use std::hint::black_box;
use std::time::Instant;

struct Todo {
    id: i64,
    title: String,
    done: bool,
}

fn escape_into(out: &mut String, s: &str) {
    for c in s.chars() {
        match c {
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '&' => out.push_str("&amp;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
}

// Todos are kept sorted by id (ids only grow), matching collect's order.
fn render(todos: &[Todo], out: &mut String) {
    out.clear();
    out.push_str("<ul>");
    for t in todos {
        out.push_str("<li id=\"t");
        write!(out, "{}", t.id).unwrap();
        out.push_str(if t.done { "\" class=\"done\">" } else { "\" class=\"open\">" });
        escape_into(out, &t.title);
        out.push_str("</li>");
    }
    out.push_str("</ul>");
}

fn fnv(s: &[u8]) -> u64 {
    let mut h: u64 = 14695981039346656037;
    for &b in s {
        h ^= b as u64;
        h = h.wrapping_mul(1099511628211);
    }
    h
}

// Median and min time per operation, over 11 samples of an adaptive batch.
fn measure(name: &str, n: usize, mut op: impl FnMut()) {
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
    println!("rust {} N={} median_us={:.3} min_us={:.3}", name, n, s[5] * 1e6, s[0] * 1e6);
}

fn main() {
    let n: usize = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(100);
    let mut todos: Vec<Todo> = (1..=n as i64)
        .map(|i| Todo { id: i, title: format!("Task {} <x> & \"q\"", i), done: i % 3 == 0 })
        .collect();
    let mut out = String::new();
    render(&todos, &mut out);
    println!("rust hash N={} bytes={} fnv={:016x}", n, out.len(), fnv(out.as_bytes()));
    measure("GET", n, || {
        render(black_box(&todos), &mut out);
        black_box(out.len());
    });
    measure("POST", n, || {
        todos.push(Todo { id: 1_000_000_000, title: "New item".to_string(), done: false });
        black_box(todos.len());
        todos.pop(); // undo, so every sample starts from the same state
    });
}
