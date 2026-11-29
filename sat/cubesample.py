# Estimate the SAT cost of an Erdős–Szekeres instance (fmax.py CNF with the apex at infinity, no a-cup, no b-cap,
# no (i-cup, j-cap) pair with i+j >= s, SYM=2 lex) by cube sampling: fix k bits s_i = o(i, i+1, i+2) at spread
# positions, solve a random sample of the 2^k cubes with a time limit, extrapolate.
# usage: python cubesample.py N a,b,s k nsample timeout_s parallel seed
import sys, os, random, subprocess, time, itertools
from concurrent.futures import ThreadPoolExecutor
N = int(sys.argv[1]); a, b, s = map(int, sys.argv[2].split(',')); K = int(sys.argv[3]); NS = int(sys.argv[4])
TO = int(sys.argv[5]); PAR = int(sys.argv[6]); random.seed(int(sys.argv[7]))
os.environ['SYM'] = '2'; sys.argv = sys.argv[:1]
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fmax.py'), encoding='utf8').read()
exec(src.split("if len(sys.argv)>1 and sys.argv[1]=='--dump'")[0])
V, cl = cnf(N, a, b, s)
pos = [round(1 + j * (N - 4) / (K - 1)) for j in range(K)]          # spread s-indices in 1..N-3
svar = [V[('o', i, i + 1, i + 2)] for i in pos]
head = f'p cnf {len(V)} {len(cl) + K}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)
cubes = random.sample(range(1 << K), NS)
def run(c):
    f = f'cube_{N}_{c}.cnf'
    open(f, 'w').write(head + ''.join(f'{v if c >> j & 1 else -v} 0\n' for j, v in enumerate(svar)))
    t = time.time()
    try:
        r = subprocess.run([CAD, '-q', f], capture_output=True, text=True, timeout=TO).returncode
        res = {10: 'SAT', 20: 'UNSAT'}.get(r, str(r))
    except subprocess.TimeoutExpired: res = 'TIMEOUT'
    os.remove(f); dt = time.time() - t
    print(f'cube {c:0{K}b}: {res} {dt:.0f}s', flush=True); return res, dt
print(f'N={N} cup<{a} cap<{b} pair<{s}: {len(V)} vars {len(cl)} clauses, cube bits at s-index {pos}', flush=True)
with ThreadPoolExecutor(PAR) as ex: R = list(ex.map(run, cubes))
done = [dt for r, dt in R if r != 'TIMEOUT']; to = sum(r == 'TIMEOUT' for r, _ in R)
lo = (sum(done) + to * TO) / NS * (1 << K)
print(f'{len(done)}/{NS} cubes finished, {to} timeouts; SAT {sum(r == "SAT" for r, _ in R)}')
print(f'LOWER-BOUND estimate of total: {lo:.0f} CPU-s = {lo / 86400:.1f} CPU-days (timeouts counted as {TO}s)')
