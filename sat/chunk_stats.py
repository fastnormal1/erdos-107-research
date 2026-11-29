# Estimate per-chunk mask recomputation: distinct clauses referenced per chunk, random vs rank-contiguous chunks.
# usage: python chunk_stats.py formula.cnf proof.lrat C
import sys, random
m = sum(1 for l in open(sys.argv[1]) if l[0] not in 'pc'); C = int(sys.argv[3])
hints, empty = {}, None
for line in open(sys.argv[2]):
    t = line.split()
    if t[1] == 'd': continue
    i = int(t[0]); z = t.index('0', 1); hints[i] = [abs(int(h)) for h in t[z + 1:-1]]
    if z == 1: empty = i
need, st = set(), [empty]
while st:
    i = st.pop()
    if i in need or i not in hints: continue
    need.add(i); st.extend(hints[i])
order = sorted(need); H = sum(len(hints[i]) for i in order)
def cost(groups):
    d = [len({h for i in g for h in hints[i]}) for g in groups]
    return sum(d), max(d)
contig = [order[k * len(order) // C:(k + 1) * len(order) // C] for k in range(C)]
sh = order[:]; random.seed(1); random.shuffle(sh)
rnd = [sh[k::C] for k in range(C)]
for name, g in (('random', rnd), ('contiguous', contig)):
    s, mx = cost(g)
    print(f'{name:10s} C={C}: distinct-per-chunk sum {s} ({s / H * 100:.1f} % of {H} hints), max {mx}')
