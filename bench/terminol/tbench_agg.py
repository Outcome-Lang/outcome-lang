import sys, glob, statistics, re, collections
name = sys.argv[1]; d = sys.argv[2]
files = sorted(glob.glob(f"{d}/{name}.*.txt"))
rows = collections.OrderedDict(); gc = collections.OrderedDict()
for f in files:
    sect = None
    for line in open(f, encoding='utf-8', errors='replace'):
        p = line.split()
        if line.startswith('phase '): sect='m'; continue
        if line.startswith('gc phase'): sect='g'; continue
        if line.startswith('state facts') or line.startswith('strata') or line.startswith('benchq'): sect=None
        if sect=='m' and len(p)==7:
            rows.setdefault((p[0],p[1]), []).append([float(x) for x in p[2:]])
        elif sect=='g' and len(p)==9:
            gc.setdefault(p[0], []).append([float(x) for x in p[1:]])
print(f"{name}: {len(files)} runs; per-run median/p90/max, then median over runs")
print(f"{'phase':12} {'metric':28} {'n':>5} {'median':>9} {'p90':>9} {'max':>9}  (runs' medians)")
for (ph,m),v in rows.items():
    med = statistics.median(x[1] for x in v); p90 = statistics.median(x[2] for x in v); mx = statistics.median(x[4] for x in v)
    meds = " ".join(f"{x[1]:.2f}" for x in v)
    print(f"{ph:12} {m:28} {int(v[0][0]):5d} {med:9.3f} {p90:9.3f} {mx:9.3f}  ({meds})")
print(f"{'gc phase':12} {'minor Mw':>9} {'promo Mw':>9} {'majdir Mw':>9} {'minGC':>6} {'majGC':>6} {'wall ms':>9} {'live MB':>8} {'top MB':>8}")
for ph,v in gc.items():
    m = [statistics.median(x[i] for x in v) for i in range(8)]
    print(f"{ph:12} {m[0]/1e6:9.1f} {m[1]/1e6:9.1f} {m[2]/1e6:9.1f} {m[3]:6.0f} {m[4]:6.0f} {m[5]:9.1f} {m[6]:8.1f} {m[7]:8.1f}")
