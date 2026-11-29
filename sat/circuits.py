# Minimal sets of states that can never be occupied together ("circuits") in an own2 dump (sound: own2 is a relaxation).
# If the dump contains d disjoint circuits, every configuration misses >= d states, i.e. |S| <= K - d.
# Goal: find K - g disjoint circuits, each hopefully small enough for a hand proof.
# usage: python circuits.py base.cnf tries seed
import sys, json, subprocess, random, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
base, T, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
J = json.load(open(base + '.own.json')); ST = [tuple(s) for s in J['ST']]; Av = J['A']; K = len(ST)
txt = open(base).read(); hdr, body = txt.split('\n', 1); nv, nc = map(int, hdr.split()[2:4]); del txt
TMP = base + '.circ.cnf'
def occ(G):
    with open(TMP, 'w') as f:
        f.write(f'p cnf {nv} {nc + len(G)}\n'); f.write(body); f.write(''.join(f'{Av[s]} 0\n' for s in G))
    return subprocess.run([CAD, '-q', TMP], capture_output=True).returncode == 10
name = lambda s: ''.join(map(str, ST[s]))
rnd = random.Random(seed); circ = set()
assert not occ(range(K))
for t in range(T):
    G = list(range(K)); rnd.shuffle(G)
    if t % 2: G.sort(key=lambda s: -sum(ST[s]) + rnd.random())      # try removing big states first
    i = 0
    while i < len(G):
        H = G[:i] + G[i + 1:]
        if not occ(H): G = H
        else: i += 1
    c = tuple(sorted(G))
    if c not in circ:
        circ.add(c); print(len(c), [name(s) for s in c], flush=True)
json.dump([[name(s) for s in c] for c in circ], open(base + '.circ.json', 'w'))
os.remove(TMP)
