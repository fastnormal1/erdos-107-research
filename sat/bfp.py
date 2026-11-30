# Non-realizability proof via biquadratic final polynomials (Bokowski-Richter):
# rank-3 Grassmann-Pluecker  [xab][xcd] - [xac][xbd] + [xad][xbc] = 0  with the chirotope's signs forces
# |T_k| = |T_i| + |T_j| for the odd-signed term, so log|T_k| > log|T_i|, log|T_j|.  If these inequalities on the
# variables u_T = log|[T]| are infeasible, the configuration is NOT realizable by points.  The Farkas multipliers
# are rounded to integers and the certificate  sum lambda_r * row_r = 0  is checked exactly.
# usage: python bfp.py N bitsfile      (bits over sorted triples; needs scipy)
import sys, itertools
import numpy as np
from scipy.optimize import linprog
def chi_of(N, bits):
    T = list(itertools.combinations(range(N), 3))
    return {t: (1 if bits[i] == '1' else -1) for i, t in enumerate(T)}
def sgn(chi, a, b, c):
    s = tuple(sorted((a, b, c))); p = sum(1 for i, j in ((0, 1), (0, 2), (1, 2)) if (a, b, c)[i] > (a, b, c)[j])
    return chi[s] * (-1) ** p
def rows(N, chi, pts=None):
    pts = list(range(N)) if pts is None else list(pts)
    idx = {t: i for i, t in enumerate(itertools.combinations(pts, 3))}; key = lambda *v: idx[tuple(sorted(v))]
    R = []
    for S in itertools.combinations(pts, 5):
        for x in S:
            a, b, c, d = [y for y in S if y != x]
            terms = [(sgn(chi, x, a, b) * sgn(chi, x, c, d), (key(x, a, b), key(x, c, d))),
                     (-sgn(chi, x, a, c) * sgn(chi, x, b, d), (key(x, a, c), key(x, b, d))),
                     (sgn(chi, x, a, d) * sgn(chi, x, b, c), (key(x, a, d), key(x, b, c)))]
            sg = [t[0] for t in terms]
            if abs(sum(sg)) == 3: return None, idx, S           # all three terms same sign: not even a chirotope
            k = [i for i in range(3) if sg.count(sg[i]) == 1][0]
            for i in range(3):
                if i != k: R.append((terms[k][1], terms[i][1], S))
    return R, idx, None
def bfp(N, chi, pts=None):
    R, idx, bad = rows(N, chi, pts)
    if R is None: return True, set(bad), 'GP sign contradiction'
    nv, m = len(idx), len(R)
    M = np.zeros((m, nv))
    for r, (pos, neg, _) in enumerate(R):
        for v in pos: M[r, v] += 1
        for v in neg: M[r, v] -= 1
    # dual: lambda >= 0, M^T lambda = 0, sum lambda = 1   (feasible <=> primal M u >= 1 infeasible)
    A = np.vstack([M.T, np.ones((1, m))]); b = np.zeros(nv + 1); b[-1] = 1
    res = linprog(np.ones(m), A_eq=A, b_eq=b, bounds=(0, None), method='highs')
    if res.status != 0: return False, None, 'LP feasible (no biquadratic final polynomial)'
    lam = res.x; sup = [r for r in range(m) if lam[r] > 1e-9]
    from fractions import Fraction as F
    L = {r: F(lam[r]).limit_denominator(10 ** 6) for r in sup}
    tot = [F(0)] * nv
    for r in sup:
        for v in R[r][0]: tot[v] += L[r]
        for v in R[r][1]: tot[v] -= L[r]
    ok = all(t == 0 for t in tot) and all(L[r] > 0 for r in sup)
    pts_used = set().union(*(set(R[r][2]) for r in sup))
    return ok, pts_used, f'certificate: {len(sup)} relations, exact check {"ok" if ok else "FAILED"}'
if __name__ == '__main__':
    N = int(sys.argv[1]); chi = chi_of(N, ''.join(open(sys.argv[2]).read().split()))
    nonreal, used, msg = bfp(N, chi)
    print('NON-REALIZABLE' if nonreal else 'inconclusive', '|', msg, '| points involved:', sorted(used) if used else '-')
