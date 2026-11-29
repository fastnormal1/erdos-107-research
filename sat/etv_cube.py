# Cube-and-conquer for the signotope ETV case (6,5;7) at M points (M=26: does a 26-point signotope with no 6-cup, no 5-cap,
# no 7-gon exist?).  Cubes = all signotopes on the K leftmost points (no 6-cup / 5-cap / 7-gon among them).
# A cube is UNSAT => no M-point solution starts with that configuration.  All cubes UNSAT => ETV(6,5;7) holds abstractly.
# usage: python etv_cube.py M K workers timeout [S seed]   (S, seed = random sample of S cubes)     results appended to ../gdpart/etvcube_M_K/res.txt
import sys, itertools, subprocess, os, random, time
from multiprocessing import Pool
sys.argv_saved = list(sys.argv)
M, K, W = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
TO = int(sys.argv[4]) if len(sys.argv) > 4 else 3600; SAMPLE = len(sys.argv) > 6
WD = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'gdpart', f'etvcube_{M}_{K}'); os.makedirs(WD, exist_ok=True)
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
def cubes():
    T = list(itertools.combinations(range(K), 3)); Q = list(itertools.combinations(range(K), 4)); out = []
    idx = {t: i for i, t in enumerate(T)}
    def rec(i, o):                      # assign triples in lexicographic order, prune by 4-tuples whose triples are all set
        if i == len(T):
            out.append(''.join(map(str, o))); return
        for v in (0, 1):
            o.append(v); t = T[i]; ok = True
            for q in Q:                 # 4-tuples whose last (lexicographically largest) triple is t
                if max(itertools.combinations(q, 3), key=lambda x: idx[x]) == t:
                    a, b, c, d = q
                    if (o[idx[a, b, c]], o[idx[a, b, d]], o[idx[a, c, d]], o[idx[b, c, d]]) not in ALLOWED: ok = False; break
            if ok: rec(i + 1, o)
            o.pop()
    rec(0, [])
    good = []
    for s in out:
        o = dict(zip(T, map(int, s)))
        if any(all(o[x] == 0 for x in itertools.combinations(C, 3)) for C in itertools.combinations(range(K), 6)): continue
        if any(all(o[x] == 1 for x in itertools.combinations(C, 3)) for C in itertools.combinations(range(K), 5)): continue
        good.append(s)
    return good
def encode():
    src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'etv.py'), encoding='utf8').read()
    g = {}; exec(src[:src.index('def solve')], g); return g['encode'](M)
def work(args):
    ci, s = args
    V, nv, cls = ENC
    units = [V[t] if b == '1' else -V[t] for t, b in zip(itertools.combinations(range(K), 3), s)]
    f = os.path.join(WD, f'c{ci}.cnf'); t0 = time.time()
    with open(f, 'w') as fo:
        fo.write(f'p cnf {nv} {len(cls) + len(units)}\n'); fo.write(CLS_TXT); fo.write(''.join(f'{u} 0\n' for u in units))
    try: r = subprocess.run([CAD, '-q', f], capture_output=True, text=True, timeout=TO).stdout
    except subprocess.TimeoutExpired: r = 'TIMEOUT'
    os.remove(f)
    res = 'U' if 'UNSATISFIABLE' in r else 'T' if r == 'TIMEOUT' else 'S'
    if res == 'S':
        val = set()
        for line in r.splitlines():
            if line.startswith('v'): val.update(int(x) for x in line.split()[1:] if int(x) > 0)
        open(os.path.join(WD, f'FOUND_{ci}.txt'), 'w').write(''.join('1' if V[t] in val else '0' for t in sorted(V)))
    return ci, res, time.time() - t0
def init():
    global ENC, CLS_TXT
    ENC = encode(); CLS_TXT = ''.join(' '.join(map(str, c)) + ' 0\n' for c in ENC[2])
if __name__ == '__main__':
    C = cubes(); print(f'{len(C)} cubes on {K} leftmost points', flush=True)
    done = set()
    RF = os.path.join(WD, 'res.txt')
    if os.path.exists(RF):
        for l in open(RF):
            p = l.split()
            if len(p) >= 2 and p[1] == 'U': done.add(int(p[0]))
    todo = [(i, s) for i, s in enumerate(C) if i not in done]
    if SAMPLE:
        S, seed = int(sys.argv[5]), int(sys.argv[6]); random.seed(seed); todo = random.sample(todo, min(S, len(todo)))
    print(f'{len(done)} already UNSAT, running {len(todo)} with {W} workers, timeout {TO}s', flush=True)
    st = {'U': 0, 'S': 0, 'T': 0}; t0 = time.time()
    with Pool(W, initializer=init) as P, open(RF, 'a') as fo:
        for ci, res, dt in P.imap_unordered(work, todo):
            st[res] += 1; fo.write(f'{ci} {res} {dt:.1f}\n'); fo.flush()
            if res == 'S': print(f'!!! cube {ci} SAT -> {WD}/FOUND_{ci}.txt', flush=True)
            n = sum(st.values())
            if n % 10 == 0 or res != 'U': print(f'{n}/{len(todo)} {st} last {dt:.0f}s total {time.time()-t0:.0f}s', flush=True)
    print(f'done: {st} ({time.time()-t0:.0f}s)', flush=True)
