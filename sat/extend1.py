# Can an N-point signotope with no convex n-gon be extended by ONE more point (any x-position) without creating an
# n-gon?  If yes for N = 2^(n-2), the Erdos-Szekeres bound fails in the signotope model (n=7: a 33-point signotope
# without a 7-gon would be new).  Only the triples through the new point are unknowns (C(N,2) vars); new n-gons must
# use the new point + an old (n-1)-gon, so one clause per old convex (n-1)-subset.
# usage: python extend1.py n bits1 [bits2 ...]     (N read from the file length)
import sys, itertools, subprocess, os, time, math
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
ALLOWED = {(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
n = int(sys.argv[1])
def load(F):
    s = open(F).read().strip(); N = 3
    while math.comb(N, 3) < len(s): N += 1
    assert math.comb(N, 3) == len(s), F
    return N, dict(zip(itertools.combinations(range(N), 3), map(int, s)))
def gons(o, N, k):                      # all convex k-subsets of the old set
    conv = {}
    for q in itertools.combinations(range(N), 4):
        a, b, c, d = q; conv[q] = o[a, b, c] == o[a, b, d] and o[a, c, d] == o[b, c, d]
    out = []
    def ext(S):
        if len(S) == k: out.append(S); return
        for q in range(S[-1] + 1, N):
            if all(conv[Q + (q,)] for Q in itertools.combinations(S, 3)): ext(S + (q,))
    for t in itertools.combinations(range(N), 3):
        if t == tuple(sorted(t)): ext(t)
    return out, conv
for F in sys.argv[2:]:
    t0 = time.time(); N, o = load(F); G, conv = gons(o, N, n - 1)
    res = []
    for p in range(N + 1):
        lab = [i if i < p else i + 1 for i in range(N)]            # old index -> new label
        M = N + 1; nv = 0; V = {}; lit = {}
        def new():
            global nv; nv += 1; return nv
        for t in itertools.combinations(range(M), 3):
            if p in t: V[t] = new()
        inv = {lab[i]: i for i in range(N)}
        def val(t):                       # literal (var or True/False constant) for "triple t is 1"
            if t in V: return V[t]
            return bool(o[tuple(inv[x] for x in t)])
        cls = []
        def add(c):                       # c = list of (lit, sign) with lit var or bool; sign True = positive
            out = []
            for l, s in c:
                if isinstance(l, bool):
                    if l == s: return
                else: out.append(l if s else -l)
            assert out, 'empty clause from fixed part'
            cls.append(out)
        K = {}
        for q in itertools.combinations(range(M), 4):
            if p not in q: continue
            a, b, c, d = q; x, y, z, w = val((a, b, c)), val((a, b, d)), val((a, c, d)), val((b, c, d))
            for pt in itertools.product((0, 1), repeat=4):
                if pt not in ALLOWED: add([(v, not s) for v, s in zip((x, y, z, w), pt)])
            k = K[q] = new()                # convex(q) -> k
            for s1, s2 in itertools.product((0, 1), repeat=2):
                add([(x, not s1), (y, not s1), (z, not s2), (w, not s2), (k, True)])
        for S in G:
            Sn = sorted([lab[i] for i in S] + [p])
            cls.append([-K[q] for q in itertools.combinations(Sn, 4) if p in q])
        cnf = f'ext_{os.getpid()}.cnf'
        open(cnf, 'w').write(f'p cnf {nv} {len(cls)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cls))
        r = subprocess.run([CAD, '-q', cnf], capture_output=True, text=True); os.remove(cnf)
        if 'UNSATISFIABLE' in r.stdout: res.append('U'); continue
        valv = set()
        for line in r.stdout.splitlines():
            if line.startswith('v'): valv.update(int(x) for x in line.split()[1:] if int(x) > 0)
        bits = ''.join(str(int(V[t] in valv)) if t in V else str(int(val(t))) for t in itertools.combinations(range(M), 3))
        out = F + f'.ext{p}.txt'; open(out, 'w').write(bits); res.append('S')
        print(f'!!! {F}: EXTENSION at position {p} -> {out}', flush=True)
    print(f'{F}: N={N}, {len(G)} convex {n-1}-subsets, positions {"".join(res)} ({time.time()-t0:.0f}s)', flush=True)
