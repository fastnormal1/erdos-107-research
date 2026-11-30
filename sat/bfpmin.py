# Greedy minimization of a BFP-certified non-realizable subset: drop points while the certificate survives.
# usage: python bfpmin.py N bitsfile p1,p2,...
import sys, time
from bfp import chi_of, bfp
N, f = int(sys.argv[1]), sys.argv[2]
S = [int(x) for x in sys.argv[3].split(',')]
chi = chi_of(N, ''.join(open(f).read().split()))
t0 = time.time()
for p in list(S):
    T = [q for q in S if q != p]
    nonreal, used, msg = bfp(N, chi, T)
    if nonreal: S = sorted(used & set(T)) if used else T
print('minimal core', S, f'({len(S)} points, {time.time()-t0:.0f}s)', '|', bfp(N, chi, S)[2])
