# Forbidden PAIRS of states in an own2 dump (DUMP=base.cnf, small N, PK=0 = arbitrary colourings):
# for every pair (hook state h, non-hook state t) test whether both can be occupied (A_h = A_t = 1).
# UNSAT => h and t never occur together in ANY configuration (sound: own2 is a relaxation).
# If the bipartite graph of forbidden pairs has a matching saturating all hooks, then |S| <= #states - #hooks.
# hook = state containing cell (a-2, 1) and (1, b-2): the point ends a maximal cup AND a maximal cap.
# usage: python pairtest.py base.cnf b workers timeout out.json [all]
import sys, json, subprocess, threading, queue, itertools, os
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
base, bb, W, TO, OUT = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
ALL = len(sys.argv) > 6
J = json.load(open(base + '.own.json')); ST = [tuple(s) for s in J['ST']]; Av = J['A']; K = len(ST)
txt = open(base).read(); hdr, body = txt.split('\n', 1); nv, nc = map(int, hdr.split()[2:4]); del txt
hook = [s[-1] >= 1 and s[0] == bb - 2 for s in ST]
pairs = list(itertools.combinations(range(K), 2)) if ALL else [(h, t) for h in range(K) if hook[h] for t in range(K) if not hook[t]]
q = queue.Queue(); [q.put(p) for p in pairs]; res = {}; lock = threading.Lock()
def work(w):
    f = f'{base}.p{w}.cnf'
    while True:
        try: h, t = q.get_nowait()
        except queue.Empty: break
        with open(f, 'w') as fh: fh.write(f'p cnf {nv} {nc + 2}\n'); fh.write(body); fh.write(f'{Av[h]} 0\n{Av[t]} 0\n')
        try: r = {10: 'SAT', 20: 'UNSAT'}.get(subprocess.run([CAD, '-q', f], capture_output=True, timeout=TO).returncode, '?')
        except subprocess.TimeoutExpired: r = 'TO'
        with lock: res[h, t] = r
    try: os.remove(f)
    except OSError: pass
ths = [threading.Thread(target=work, args=(w,)) for w in range(W)]; [t.start() for t in ths]; [t.join() for t in ths]
name = lambda s: ''.join(map(str, ST[s]))
json.dump({'ST': [name(s) for s in range(K)], 'hook': hook, 'res': [[name(h), name(t), r] for (h, t), r in sorted(res.items())]}, open(OUT, 'w'))
forb = {(h, t) for (h, t), r in res.items() if r == 'UNSAT'}
print('pairs', len(res), {r: list(res.values()).count(r) for r in set(res.values())})
# bipartite matching hooks -> non-hooks over forbidden pairs (Kuhn)
H = [h for h in range(K) if hook[h]]; adj = {h: [t for t in range(K) if (h, t) in forb or (t, h) in forb] for h in H}
match = {}
def aug(h, seen):
    for t in adj[h]:
        if t in seen: continue
        seen.add(t)
        if t not in match or aug(match[t], seen): match[t] = h; return True
    return False
m = sum(aug(h, set()) for h in H)
print('hooks', len(H), 'matched', m)
for h in H: print(' ', name(h), 'forbids', [name(t) for t in adj[h]])
