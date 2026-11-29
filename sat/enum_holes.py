# Enumerate the occupied-state sets ("hole patterns") of all solutions of a fbound3 instance dumped with DUMP=...
# Adds A_s <-> OR_q X(q,s) and, after each solution, a blocking clause excluding exactly that occupied set.
# usage: python enum_holes.py base.cnf out.txt max_iter timeout_s
import sys, json, subprocess, time
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
base, out, MAXIT, TO = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
txt = open(base).read(); hdr, body = txt.split('\n', 1); nv, nc = map(int, hdr.split()[2:4]); del txt
xq = json.load(open(base + '.xq.json')); ST = [tuple(x) for x in xq['ST']]
X = {}
for q, s_, v in xq['XQ']: X.setdefault(tuple(s_), []).append(v)
extra = []; A = {}
for s_ in ST:
    nv += 1; A[s_] = nv; lits = X.get(s_, [])
    if 0 in lits: extra.append([nv]); continue
    extra.append([-nv] + lits)
    for l in lits: extra.append([-l, nv])
block = []
f = base + '.enum.cnf'
for it in range(MAXIT):
    cls = extra + block
    with open(f, 'w') as fh:
        fh.write(f'p cnf {nv} {nc + len(cls)}\n'); fh.write(body); fh.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
    t0 = time.time()
    try: r = subprocess.run([CAD, '-q', f], capture_output=True, text=True, timeout=TO)
    except subprocess.TimeoutExpired:
        open(out, 'a').write(f'it {it}: TIMEOUT after {time.time() - t0:.0f}s\n'); break
    if r.returncode == 20:
        open(out, 'a').write(f'it {it}: UNSAT -> all {it} occupied-state sets found ({time.time() - t0:.0f}s)\n'); break
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith('v '): val.update(int(x) for x in line[2:].split() if int(x) > 0)
    occ = [s_ for s_ in ST if A[s_] in val]
    holes = [s_ for s_ in ST if A[s_] not in val]
    open(out, 'a').write(f'it {it} ({time.time() - t0:.0f}s) occ={len(occ)} holes=' + ' '.join(''.join(map(str, h)) for h in holes) + '\n')
    block.append([-A[s_] for s_ in occ])
