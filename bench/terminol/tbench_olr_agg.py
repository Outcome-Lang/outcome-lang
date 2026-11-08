import sys, glob, re, statistics, collections
d=sys.argv[1]; names=sys.argv[2:]
pat=re.compile(r'bench step (\d+) (\S+): page ([\d.]+) olr ([\d.]+) terms ([\d.]+) dlist ([\d.]+) ms; page facts (\d+), olr outputs (\d+), display ops (\d+)')
for name in names:
    files=sorted(glob.glob(f"{d}/{name}.*.txt"))
    groups=collections.OrderedDict()
    extra=collections.defaultdict(list)
    for f in files:
        per=collections.defaultdict(list)
        for line in open(f,encoding='utf-8',errors='replace'):
            m=pat.search(line)
            if m:
                lab=m.group(2); kind=lab.split('_')[0]
                if lab.endswith('_up'): kind+='(up)'
                if lab.endswith('_after_app'): kind+='(after app)'
                per[kind].append([float(m.group(i)) for i in range(3,10)])
            elif line.startswith('bench feed') or line.startswith('bench app tick') or line.startswith('bench terms first'):
                k=' '.join(line.split()[:3]); extra[k].append(float(re.search(r'([\d.]+) ms',line).group(1)))
        for k,v in per.items(): groups.setdefault(k,[]).append(v)
    print(f"== {name}: {len(files)} runs (median over steps, then over runs): page/olr/terms/dlist ms; facts, olr outputs, display ops")
    for k,runs in groups.items():
        cols=[statistics.median(statistics.median(x[i] for x in r) for r in runs) for i in range(7)]
        mx=statistics.median(max(x[1] for x in r) for r in runs)
        n=len(runs[0])
        print(f"  {k:18} n={n:3d} page {cols[0]:7.2f} olr {cols[1]:8.2f} (max {mx:8.2f}) terms {cols[2]:7.2f} dlist {cols[3]:6.2f} | facts {cols[4]:6.0f} outs {cols[5]:6.0f} ops {cols[6]:5.0f}")
    for k,v in extra.items(): print(f"  {k:30} median {statistics.median(v):8.2f} ms over {len(v)}")
