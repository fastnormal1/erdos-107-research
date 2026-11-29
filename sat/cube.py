# Cube-and-conquer over signotope prefixes.
# The base CNF (from fbound3.py with DUMP=path) is split on the orientations of all triples among the first m points:
# every prefix signotope on m points (4-point rule: (abc,abd,acd,bcd) has at most one sign change), with no b-cap and no
# a-cup inside the prefix, becomes one cube (unit clauses). A cube that times out is split on the next point.
# All cubes UNSAT  =>  base CNF UNSAT (the cubes cover every assignment of the prefix variables).
# usage: python cube.py base.cnf a b m0 workers timeout_s logfile
import sys, os, json, itertools, subprocess, time, threading, queue
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
base, A_, B_, M0, W, TO, LOG = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
omap = {tuple(map(int, k.split(','))): v for k, v in json.load(open(base + '.omap.json')).items()}
N = max(k[2] for k in omap) + 1
txt = open(base).read()
hdr, body = txt.split('\n', 1); _, _, nv, nc = hdr.split(); nv, nc = int(nv), int(nc)
del txt

def chains_ok(o, m):                               # longest cup/cap inside the prefix of m points
    cup = {}; cap = {}
    for j in range(m):
        for i in range(j):
            cu = ca = 2
            for h in range(i):
                if o[h, i, j] == 0: cu = max(cu, cup[h, i] + 1)
                else: ca = max(ca, cap[h, i] + 1)
            cup[i, j], cap[i, j] = cu, ca
            if cu >= A_ or ca >= B_: return False
    return True

def extend(o, m):                                  # all orientations of triples (i,j,m) consistent with the 4-point rule
    pairs = list(itertools.combinations(range(m), 2)); out = []
    def rec(t, cur):
        if t == len(pairs):
            if chains_ok(cur, m + 1): out.append(dict(cur))
            return
        i, j = pairs[t]
        for val in (0, 1):
            cur[i, j, m] = val; ok = True
            for h in range(i):                     # quadruple (h,i,j,m): o(hij), o(him), o(hjm), o(ijm) -- complete now
                s = (cur[h, i, j], cur[h, i, m], cur[h, j, m], val)
                if sum(s[k] != s[k + 1] for k in range(3)) > 1: ok = False; break
            if ok: rec(t + 1, cur)
            del cur[i, j, m]
    rec(0, dict(o)); return out

def full_check(o, m):                              # verify every quadruple of the m-point prefix (safety net)
    for a, b, c, d in itertools.combinations(range(m), 4):
        s = (o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d])
        if sum(s[k] != s[k + 1] for k in range(3)) > 1: return False
    return True

def prefixes(m):
    level = [dict()]
    for p in range(2, m):
        level = [e for o in level for e in extend(o, p)]
    return [o for o in level if full_check(o, m)]

lock = threading.Lock(); q = queue.Queue(); stats = {'UNSAT': 0, 'SAT': 0, 'TIMEOUT': 0, 'split': 0, 'pending': 0}
stop = threading.Event()
def log(line):
    with lock:
        open(LOG, 'a').write(time.strftime('%H:%M:%S ') + line + '\n')
def push(o, m):
    with lock: stats['pending'] += 1
    q.put((o, m))
def worker(wid):
    while not stop.is_set():
        try: o, m = q.get(timeout=5)
        except queue.Empty:
            with lock:
                if stats['pending'] == 0: return
            continue
        units = [(omap[t] if v else -omap[t]) for t, v in o.items()]
        f = f'{base}.w{wid}.cnf'
        with open(f, 'w') as fh:
            fh.write(f'p cnf {nv} {nc + len(units)}\n'); fh.write(body)
            fh.write(''.join(f'{u} 0\n' for u in units))
        t0 = time.time()
        try:
            r = subprocess.run([CAD, '-q', f], capture_output=True, text=True, timeout=TO).returncode
            res = {10: 'SAT', 20: 'UNSAT'}.get(r, str(r))
        except subprocess.TimeoutExpired: res = 'TIMEOUT'
        key = ''.join(str(o[t]) for t in sorted(o))
        with lock: stats[res] = stats.get(res, 0) + 1
        if res == 'SAT':
            log(f'SAT cube m={m} {key}'); stop.set()
        elif res == 'TIMEOUT' and m < N:
            kids = [e for e in extend(o, m) if full_check(e, m + 1)]
            with lock: stats['split'] += 1
            for e in kids: push(e, m + 1)
        elif res not in ('UNSAT',):
            log(f'?? {res} cube m={m} {key}')
        with lock:
            stats['pending'] -= 1
            s = dict(stats)
        log(f'w{wid} m={m} {res} {time.time() - t0:.0f}s | {s}')
cubes = prefixes(M0)
log(f'start {base} N={N} a={A_} b={B_} m0={M0}: {len(cubes)} cubes, {W} workers, timeout {TO}s')
for o in cubes: push(o, M0)
ths = [threading.Thread(target=worker, args=(i,)) for i in range(W)]
for t in ths: t.start()
for t in ths: t.join()
for i in range(W):
    try: os.remove(f'{base}.w{i}.cnf')
    except OSError: pass
log(f'DONE {"SAT FOUND" if stats["SAT"] else ("ALL UNSAT" if stats["TIMEOUT"] == stats["split"] and stats["pending"] == 0 else "INCOMPLETE")} {stats}')
