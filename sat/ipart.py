# INTERVAL decomposition conjecture ID(n): every x-sorted n-gon-free point set splits into at most n-1 consecutive
# x-intervals carrying distinct classes i in 0..n-2, the interval of class i having no (n-i)-cup and no (i+2)-cap.
# (Verified exhaustively for n=5, N<=8 by intervals.py.)  ID(n) => D(n) => |S| <= 2^(n-2).
# Single SAT call: signotope + no convex n-gon + "no interval partition" encoded by least-fixpoint reachability
#   R[s,U] (prefix 0..s-1 covered using class set U):  R[0,{}],  R[s,U] & valid[s,k,c] -> R[k+1,U+c],  not R[N,*],
#   valid[s,k,c] forced true unless the interval s..k contains a forbidden cup/cap.
# UNSAT => ID(n) holds for all N-point signotopes.   usage: python ipart.py n N
import sys, os, itertools, time
n, N = int(sys.argv[1]), int(sys.argv[2]); CL = int(sys.argv[3]) if len(sys.argv) > 3 else n - 1; ARGS = (n, N)
WD = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ipart'); os.makedirs(WD, exist_ok=True)
src = open(__file__.replace('ipart.py', 'dpart.py'), encoding='utf8').read().split('def forbidden')[0]
sys.argv = [sys.argv[0], str(n), str(N), WD]; exec(src)
n, N = ARGS; C = CL; t0 = time.time()
R = {(s, U): new() for s in range(N + 1) for U in range(1 << C)}
base.append([R[0, 0]]); base.extend([[-R[N, U]] for U in range(1 << C)])
for s in range(N):
    for k in range(s, N):
        I = range(s, k + 1)
        for c in range(C):
            v = new()
            cl = [v] + [chainvar(K, False) for K in itertools.combinations(I, n - c)] + \
                       [chainvar(K, True) for K in itertools.combinations(I, c + 2)]
            base.append(cl)
            for U in range(1 << C):
                if not U >> c & 1: base.append([-R[s, U], -v, R[k + 1, U | 1 << c]])
f = os.path.join(WD, f'ip_{n}_{N}.cnf')
with open(f, 'w') as fo: fo.write(f'p cnf {nv} {len(base)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in base))
print(f'ID({n}) N={N}: {nv} vars, {len(base)} clauses, solving...', flush=True)
r = subprocess.run([CAD, '-q', f], capture_output=True, text=True)
if 'UNSATISFIABLE' in r.stdout: print(f'ID({n}) N={N}: HOLDS ({time.time()-t0:.0f}s)', flush=True)
else:
    val = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
    open(os.path.join(WD, f'ipce_{n}_{N}.txt'), 'w').write(''.join('1' if O[t] in val else '0' for t in sorted(O)))
    print(f'ID({n}) N={N}: FAILS - counterexample saved ({time.time()-t0:.0f}s)', flush=True)
