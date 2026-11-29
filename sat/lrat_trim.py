# Backward trim of a text LRAT proof: keep only lemmas reachable from the empty clause via hints.
# usage: python lrat_trim.py proof.lrat [out.lrat]
import sys
lits, hints, empty = {}, {}, None
with open(sys.argv[1]) as f:
    for line in f:
        t = line.split()
        if len(t) > 1 and t[1] == 'd':
            continue
        i = int(t[0]); z = t.index('0', 1)
        lits[i] = t[1:z]; hints[i] = [abs(int(h)) for h in t[z + 1:-1]]
        if z == 1: empty = i
need, st = set(), [empty]
while st:
    i = st.pop()
    if i in need or i not in hints: continue      # original clauses have no entry
    need.add(i); st.extend(hints[i])
L = sum(len(lits[i]) for i in need); H = sum(len(hints[i]) for i in need)
print(f'lemmas {len(lits)} -> used {len(need)} ({100*len(need)/len(lits):.1f} %), lits {L}, hints {H}, '
      f'avg lits {L/len(need):.1f}, avg hints {H/len(need):.1f}')
if len(sys.argv) > 2:
    with open(sys.argv[2], 'w') as g:
        for i in sorted(need):
            g.write(f"{i} {' '.join(lits[i])} 0 {' '.join(map(str, hints[i]))} 0\n")
