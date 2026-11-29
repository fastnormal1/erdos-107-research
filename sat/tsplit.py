# Top-split lemma TS(a,b;m): S with no a-cup, no b-cap, no convex m-gon (a+b >= m+3).  A = right endpoints of
# (a-1)-cups.  Claim: A has no (m+2-a)-cap.  Then |A| <= C(m-2, a-2) (cup-cap theorem), S\A has no (a-1)-cup, and
#   F(a,b;m) <= F(a-1,b;m) + C(m-2,a-2)  ->  F(a,b;m) = sum_{j=m-b}^{a-2} C(m-2,j)  by induction on a.
# variant 'left': A = LEFT endpoints of (a-1)-cups.   SAT = lemma fails (example saved), UNSAT = lemma holds for N.
# usage: python tsplit.py m a b N [right|left]
import sys, os, itertools, subprocess
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
m, a, b, N = map(int, sys.argv[1:5]); SIDE = sys.argv[5] if len(sys.argv) > 5 else 'right'
WD = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tsplit'); os.makedirs(WD, exist_ok=True)
src = open(__file__.replace('tsplit.py', 'dpart.py'), encoding='utf8').read().split('CC = {}')[0]
ARGS = (m, a, b, N); sys.argv = [sys.argv[0], str(m), str(N), WD]; exec(src)   # signotope + no convex m-gon
m, a, b, N = ARGS                        # the exec'd loop rebinds a, b
def chains(cap, kmax):                   # E[j][q,p] <-> some j-chain (cap or cup) has last two points q<p
    E = {2: {qp: None for qp in itertools.combinations(range(N), 2)}}
    for j in range(3, kmax + 1):
        E[j] = {}
        for q, p in itertools.combinations(range(N), 2):
            v = new(); E[j][q, p] = v; ors = []
            for r in range(q):
                prev, t = E[j - 1][r, q], (O[r, q, p] if cap else -O[r, q, p])
                w = new(); ors.append(w)
                if prev is None: base.extend([[-w, t], [w, -t]])
                else: base.extend([[-w, prev], [-w, t], [w, -prev, -t]])
            base.append([-v] + ors); base.extend([[v, -w] for w in ors])
    return E
CU, CA = chains(False, a), chains(True, b)
base.extend([[-CU[a][qp]] for qp in CU[a]]); base.extend([[-CA[b][qp]] for qp in CA[b]])
inA = {}
for p in range(N if SIDE == 'right' else 0):   # p is the right end of some (a-1)-cup
    ends = [CU[a - 1][q, p] for q in range(p)]
    if True:
        if a - 1 == 2: inA[p] = None if p > 0 else False
        elif not ends: inA[p] = False
        else:
            v = new(); inA[p] = v; base.append([-v] + ends); base.extend([[v, -x] for x in ends])
if SIDE == 'left':                       # left ends via starting-chains: D[j][p,q] <-> j-cup starting with p<q
    D = {2: {pq: None for pq in itertools.combinations(range(N), 2)}}
    for j in range(3, a):
        D[j] = {}
        for p, q in itertools.combinations(range(N), 2):
            v = new(); D[j][p, q] = v; ors = []
            for r in range(q + 1, N):
                prev, t = D[j - 1][q, r], -O[p, q, r]
                w = new(); ors.append(w)
                if prev is None: base.extend([[-w, t], [w, -t]])
                else: base.extend([[-w, prev], [-w, t], [w, -prev, -t]])
            base.append([-v] + ors); base.extend([[v, -w] for w in ors])
    for p in range(N):
        st = [D[a - 1][p, q] for q in range(p + 1, N)]
        if a - 1 == 2: inA[p] = None if p < N - 1 else False
        elif not st: inA[p] = False
        else:
            v = new(); inA[p] = v; base.append([-v] + st); base.extend([[v, -x] for x in st])
L = m + 2 - a; viol = []
for S in itertools.combinations(range(N), L):
    if any(inA[p] is False for p in S): continue
    conj = [O[t] for t in itertools.combinations(S, 3)] + [inA[p] for p in S if inA[p] is not None]
    v = new(); viol.append(v); base.extend([[-v, l] for l in conj])
base.append(viol)
f = os.path.join(WD, f'ts_{m}_{a}_{b}_{N}_{SIDE}.cnf')
with open(f, 'w') as fo: fo.write(f'p cnf {nv} {len(base)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in base))
r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
if 'UNSATISFIABLE' in r.stdout: print(f'TS({a},{b};{m}) {SIDE} N={N}: HOLDS')
else:
    val = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
    bits = ''.join('1' if O[t] in val else '0' for t in sorted(O))
    open(os.path.join(WD, f'tsce_{m}_{a}_{b}_{N}_{SIDE}.txt'), 'w').write(bits)
    print(f'TS({a},{b};{m}) {SIDE} N={N}: FAILS (example saved)')
