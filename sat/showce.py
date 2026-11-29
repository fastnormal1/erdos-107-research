# show all D(n) partitions of a saved signotope (bits in sorted-triple order); usage: python showce.py n N bitsfile [max]
import sys, itertools, subprocess, os
n, N, F = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; MX = int(sys.argv[4]) if len(sys.argv) > 4 else 50
bits = open(F).read().strip(); T = list(itertools.combinations(range(N), 3)); o = {t: int(c) for t, c in zip(T, bits)}
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dpart.py'), encoding='utf8').read()
src = src.split('t0 = time.time()')[0]; WDIR = os.path.join(os.path.dirname(os.path.abspath(F)), 'show')
sys.argv = [sys.argv[0], str(n), str(N), WDIR, '1', str(MX)]; exec(src)
val = {O[t] for t in T if o[t]}
ps = partition(val) or []
print(f'{len(ps)} partitions (cap {MX})')
for phi in ps[:MX]: print(''.join(map(str, phi)))
