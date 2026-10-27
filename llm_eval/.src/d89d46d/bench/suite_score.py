"""Scores a suite run: checks ol and Rust outputs match, prints per-benchmark
slowdowns (median over repeated runs) and their geometric mean."""
import math
import re
import statistics

ol = open('scratch/suite-ol.txt').read()
rs = open('scratch/suite-rust.txt').read()
out, logs, ok = [], [], True
names = list(dict.fromkeys(re.findall(r'^rust-suite (\S+) hash', rs, re.M)))
for n in names:
    hr = set(re.findall(r'^rust-suite %s hash (.*)$' % re.escape(n), rs, re.M))
    ho = set(re.findall(r'^suite %s hash (.*)$' % re.escape(n), ol, re.M))
    if len(hr) != 1 or ho != hr:
        ok = False
        out.append('MISMATCH %s ol=%s rust=%s' % (n, ho, hr))
        continue
    r = statistics.median(float(x) for x in re.findall(r'^rust-suite %s median_us=([\d.]+)' % re.escape(n), rs, re.M))
    o = statistics.median(float(x) for x in re.findall(r'^suite %s N=0 median_us=([\d.]+)' % re.escape(n), ol, re.M))
    logs.append(math.log(o / r))
    out.append('%s ol_ns=%d rust_ns=%d ratio=%.1f' % (n, round(o * 1000), round(r * 1000), o / r))
geo = math.exp(sum(logs) / len(logs)) if logs else 0
out.append('geomean_ratio=%.2f outputs_match=%s' % (geo, ok))
open('scratch/suite-latest.txt', 'w').write('\n'.join(out) + '\n')
print('\n'.join(out))
