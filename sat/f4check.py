# F4 check: in a signotope with no 7-cup, no 6-cap and no convex 7-gon made of a 6-cup and a 3-cap,
# a 6-cup (a1..a5, e1) and a 6-cup (a5, o1..o5) force o5 < e1.  All hypotheses are hereditary, so it is
# enough to look at these 11 points: a1..a5 = 0..4, then o1..o5 and e1 in every order with e1 before o5.
import itertools, subprocess, os, sys
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
N = 11
def run(pos):                                    # pos = index of e1 among 5..10 (0..4 means before o_{pos+1})
    V = {}; cl = []
    c = lambda i, j, k: V.setdefault((i, j, k), len(V) + 1)
    for t in itertools.combinations(range(N), 3): c(*t)
    for a, b, cc, d in itertools.combinations(range(N), 4):
        s = [c(b, cc, d), c(a, cc, d), c(a, b, d), c(a, b, cc)]
        for p, q, r in itertools.combinations(range(4), 3): cl.append([-s[p], s[q], -s[r]]); cl.append([s[p], -s[q], s[r]])
    for S in itertools.combinations(range(N), 7):  # no 7-cup  (c = True means cup)
        cl.append([-c(S[i], S[i + 1], S[i + 2]) for i in range(5)])
    for S in itertools.combinations(range(N), 6):  # no 6-cap
        cl.append([c(S[i], S[i + 1], S[i + 2]) for i in range(4)])
    for S in itertools.combinations(range(N), 7):  # no 6-cup + 3-cap gon
        p, q = S[0], S[-1]
        for m in S[1:-1]:
            cu = [p] + [x for x in S[1:-1] if x != m] + [q]
            cl.append([-c(cu[i], cu[i + 1], cu[i + 2]) for i in range(4)] + [c(p, m, q)])
    rest = list(range(5, N)); e1 = rest[pos]; o = [x for x in rest if x != e1]
    for ch in ([0, 1, 2, 3, 4, e1], [4] + o):
        for i in range(4): cl.append([c(ch[i], ch[i + 1], ch[i + 2])])
    fn = os.path.join(os.environ.get('TMPDIR', '.'), f'f4_{pos}.cnf')
    with open(fn, 'w') as f:
        f.write(f'p cnf {len(V)} {len(cl)}\n' + ''.join(' '.join(map(str, x)) + ' 0\n' for x in cl))
    rc = subprocess.run([CAD, '-q', fn], capture_output=True).returncode; os.remove(fn)
    return {10: 'SAT', 20: 'UNSAT'}.get(rc, rc)
for pos in range(5):
    print(f'e1 between o{pos} and o{pos + 1}:', run(pos), flush=True)
