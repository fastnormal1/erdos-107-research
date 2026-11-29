# Probe: solve one prefix cube of the D7@30 base with given extra CaDiCaL options; prints result and time.
# usage: python cube_probe.py base.cnf a b m index timeout [cadical options...]
import sys, subprocess, time, os
base, a, b, m, idx, PTO = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
opts = sys.argv[7:]
sys.argv = ['x', base, a, b, str(m), '1', '1', os.devnull]
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cube.py')).read().split('lock = threading')[0])
o = prefixes(m)[idx]
units = [(omap[t] if v else -omap[t]) for t, v in o.items()]
f = f'{base}.probe{os.getpid()}.cnf'
with open(f, 'w') as fh:
    fh.write(f'p cnf {nv} {nc + len(units)}\n'); fh.write(body); fh.write(''.join(f'{u} 0\n' for u in units))
t0 = time.time()
try:
    r = subprocess.run([CAD, '-q'] + opts + [f], capture_output=True, text=True, timeout=PTO).returncode
    res = {10: 'SAT', 20: 'UNSAT'}.get(r, str(r))
except subprocess.TimeoutExpired: res = 'TIMEOUT'
os.remove(f)
print(f'probe m={m} idx={idx} opts={opts}: {res} {time.time() - t0:.0f}s', flush=True)
