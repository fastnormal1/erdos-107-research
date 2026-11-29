# Split a CNF into 2^k cubes on the given variables, solve each with LRAT, trim, report per-cube sizes.
# usage: python cubes.py base.cnf v1,v2,... [parallel]
import sys, os, subprocess, itertools
from concurrent.futures import ThreadPoolExecutor
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
TRIM = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lrat_trim.py')
base, vs = sys.argv[1], [int(x) for x in sys.argv[2].split(',')]
par = int(sys.argv[3]) if len(sys.argv) > 3 else 4
lines = open(base).read().split('\n', 1)
nv, nc = map(int, lines[0].split()[2:4])
def job(bits):
    tag = ''.join(map(str, bits)); f = f'cube_{tag}.cnf'
    units = ''.join(f'{v if b else -v} 0\n' for v, b in zip(vs, bits))
    open(f, 'w').write(f'p cnf {nv} {nc + len(vs)}\n' + lines[1] + units)
    r = subprocess.run([CAD, '-q', f, '--lrat=true', '--binary=false', f + '.lrat'], capture_output=True, text=True)
    if r.returncode != 20: return tag, f'rc={r.returncode}', 0
    t = subprocess.run([sys.executable, '-X', 'utf8', '-I', TRIM, f + '.lrat'], capture_output=True, text=True).stdout.strip()
    os.remove(f + '.lrat'); os.remove(f)
    return tag, t, int(t.split('hints ')[1].split(',')[0])
with ThreadPoolExecutor(par) as ex:
    res = list(ex.map(job, itertools.product((0, 1), repeat=len(vs))))
for tag, t, h in res: print(tag, t)
H = [h for _, _, h in res]
print(f'total hints {sum(H)}, max cube {max(H)}, cubes {len(H)}')
