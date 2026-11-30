# BFP non-realizability test on many subsets of a signotope (bits over sorted triples of range(N)).
# usage: python bfpsub.py N bitsfile size count seconds [core points comma separated]
import sys, random, time, itertools
from bfp import chi_of, bfp
N, f, k, cnt, lim = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
core = [int(x) for x in sys.argv[6].split(',')] if len(sys.argv) > 6 else []
chi = chi_of(N, ''.join(open(f).read().split()))
rng = random.Random(1); t0 = time.time(); seen = set(); n = 0
while n < cnt and time.time() - t0 < lim:
    rest = [p for p in range(N) if p not in core]
    S = tuple(sorted(set(core) | set(rng.sample(rest, max(0, k - len(core))))))
    if S in seen: continue
    seen.add(S); n += 1
    nonreal, used, msg = bfp(N, chi, S)
    if nonreal: print('NON-REALIZABLE subset', S, '|', msg, '| used', sorted(used)); break
else: print(f'no certificate in {n} subsets of size {k} ({time.time()-t0:.0f}s)')
