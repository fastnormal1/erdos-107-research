# Independent check of a Lemma J instance: python jcheck.py N bitsfile R(comma list)
# bits = orientation of every triple i<j<k in lexicographic order (1 = cup).  Checks: signotope axioms,
# no convex 7-gon, (Z) no x in R ends a 5-cup in R and starts a 4-cap in R, (B) every x in R starts a 6-cup,
# and counts the points of R that end a 6-cup inside R.  Reports whether B also holds with the other 5 points outside R.
import sys, itertools
N = int(sys.argv[1]); bits = open(sys.argv[2]).read().split(); R = sorted(int(x) for x in sys.argv[3].split(','))
T = list(itertools.combinations(range(N), 3)); assert len(bits) == len(T)
C = {t: b == '1' for t, b in zip(T, bits)}
ok = True
for a, b, c, d in itertools.combinations(range(N), 4):   # signotope: the sequence (abc, abd, acd, bcd) changes sign at most once
    s = [C[a, b, c], C[a, b, d], C[a, c, d], C[b, c, d]]
    if sum(s[i] != s[i + 1] for i in range(3)) > 1: ok = False; print('signotope violated', a, b, c, d); break
def maxchain_from(pts, col):
    # F[p, m, q]: longest chain starting at p ending with (m, q)
    F = {}
    for p in pts:
        for q in [z for z in pts if z > p]: F[p, p, q] = 2
    for q in pts:
        for m in [z for z in pts if z < q]:
            for p in [z for z in pts if z < m]:
                best = 0
                for l in [z for z in pts if p <= z < m]:
                    if (p, l, m) in F and F[p, l, m] and C[l, m, q] == bool(col): best = max(best, F[p, l, m] + 1)
                F[p, m, q] = best
    G = {}
    for (p, m, q), v in F.items():
        if v: G[p, q] = max(G.get((p, q), 0), v)
    return G
ALL = list(range(N))
CU, CA = maxchain_from(ALL, 1), maxchain_from(ALL, 0)
gon = max(CU[p, q] + CA[p, q] - 2 for p, q in itertools.combinations(ALL, 2))
print('largest convex polygon (cup+cap on common ends):', gon, '| longest cup', max(CU.values()), '| longest cap', max(CA.values()))
if gon >= 7: ok = False
CUR, CAR = maxchain_from(R, 1), maxchain_from(R, 0)
for x in R:
    e5 = any(CUR.get((p, x), 0) >= 5 for p in R if p < x); s4 = any(CAR.get((x, q), 0) >= 4 for q in R if q > x)
    if e5 and s4: ok = False; print('Z violated at', x)
E = [x for x in R if any(CUR.get((p, x), 0) >= 6 for p in R if p < x)]
nonR = [z for z in ALL if z not in R]
for x in R:
    anyc = any(CU.get((x, q), 0) >= 6 for q in ALL if q > x)
    outc = max([v for (p, q), v in maxchain_from([x] + [z for z in nonR if z > x], 1).items() if p == x] or [0]) >= 6
    print(f'  x={x}: starts 6-cup in S: {anyc}; with other points outside R: {outc}')
    if not anyc: ok = False
print('R =', R, ' endpoints E =', E, ' |E| =', len(E))
print('VALID counterexample to Lemma J (any out-cups)' if ok and len(E) >= 5 else 'not a counterexample')
