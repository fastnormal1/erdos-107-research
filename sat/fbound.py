# Upper bounds for F(a,b) = max N of an x-sorted signotope with no a-cup, no b-cap and no convex 7-gon
# (= no i-cup and j-cap with common endpoints, i+j >= 9), via SAT: UNSAT at N  =>  F(a,b) <= N-1.
# Recursion (classical Erdos-Szekeres split, valid for signotopes): E = right endpoints of (a-1)-cups;
#   S \ E has no (a-1)-cup, E has no (b-1)-cap  =>  F(a,b) <= F(a-1,b) + F(a,b-1);  F(a,b) = F(b,a) (mirror y).
# Apex at infinity (Toth-Valtr): f(7) <= F(7,6) + 2.
# usage: python fbound.py workers timeout a,b,N [a,b,N ...]        -> appends to ../fbound/results.txt
import sys, os, subprocess, time
from concurrent.futures import ThreadPoolExecutor
os.environ['SYM'] = '2'
W, TO = int(sys.argv[1]), int(sys.argv[2]); JOBS = [tuple(map(int, x.split(','))) for x in sys.argv[3:]]
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fmax.py'), encoding='utf8').read()
sys.argv = sys.argv[:1]; exec(src.split("if len(sys.argv)>1 and sys.argv[1]=='--dump'")[0])
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'fbound')
def job(j):
    a, b, N = j; V, cl = cnf(N, a, b, 9); f = os.path.join(OUT, f'fb_{a}_{b}_{N}.cnf')
    open(f, 'w').write(f'p cnf {len(V)} {len(cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    t = time.time()
    try:
        r = subprocess.run([CAD, '-q', f], capture_output=True, text=True, timeout=TO).returncode
        res = {10: 'SAT', 20: 'UNSAT'}.get(r, str(r))
    except subprocess.TimeoutExpired: res = 'TIMEOUT'
    os.remove(f); line = f'F({a},{b}) at N={N}: {res} ({time.time() - t:.0f}s, {len(V)} vars {len(cl)} cls)'
    print(line, flush=True); open(os.path.join(OUT, 'results.txt'), 'a').write(line + '\n'); return line
with ThreadPoolExecutor(W) as ex: list(ex.map(job, JOBS))
