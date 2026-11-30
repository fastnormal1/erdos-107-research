# Plans the binary split tree of the J2 leaf below the level-1 parts (genred2.py paths).  A node whose trimmed proof
# has at most T hints is a leaf; otherwise it is split on the one value (of the K most frequent variables in its own
# proof) that gives the smallest larger part, and both parts are planned in turn.
# usage: python plan.py [-T 45000] [-K 10] [-j 4] PATH [PATH ...]     e.g.  python plan.py 1 2 3 4
# Writes leaf/plan.json ({path: {"hints": n, "split": value or null}}) and prints the tree.
import sys, json, os, collections, concurrent.futures as cf
from leafx import parse, measure, VAR
from leafenc import proof
import genred2

NAME = {v: k for k, v in VAR.items()}
D = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(D, 'leaf', 'plan.json')

def pre_of(path):
    cl = []
    for kind, cube in genred2.node(path)[3]:
        if kind == '+': cl += [genred2.tok(l) for l in cube]
        else: cl.append('|'.join(genred2.tok((a, b, c, not s)) for a, b, c, s in cube))
    return ','.join(cl)

def child(path, x, i): return f'{path}/{x}:{i}'

def candidates(pre, K):
    cl, steps, order = proof(parse(pre), 'pl')
    used = {abs(l) for c in parse(pre) for l in c}
    cnt = collections.Counter(abs(l) for c in order for l in steps[c][0])
    return ['.'.join(map(str, NAME[v])) for v, _ in cnt.most_common() if v not in used][:K]

def plan(paths, T, K, J):
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    ex = cf.ThreadPoolExecutor(J)
    todo = list(paths)
    while todo:
        p = todo.pop(0)
        if p not in res or res[p].get('hints') is None:
            res[p] = {'hints': measure(parse(pre_of(p)), 'pl', timeout=900)[1], 'split': None}
        h = res[p]['hints']
        if not isinstance(h, int) or h <= T:
            json.dump(res, open(OUT, 'w'), indent=0); continue
        if res[p]['split'] is None:
            pre = pre_of(p); cand = candidates(pre, K)
            jobs = [(x, s) for x in cand for s in (x, '-' + x)]
            hs = dict(zip(jobs, ex.map(lambda j: measure(parse(pre + ',' + j[1]), 'pl', timeout=900)[1], jobs)))
            best = min((max(hs[(x, x)], hs[(x, '-' + x)]), x) for x in cand
                       if isinstance(hs[(x, x)], int) and isinstance(hs[(x, '-' + x)], int))[1]
            res[p]['split'] = best
            res[child(p, best, 1)] = {'hints': hs[(best, best)], 'split': None}
            res[child(p, best, 2)] = {'hints': hs[(best, '-' + best)], 'split': None}
            print(f'{p}: {h} -> {best}: {hs[(best, best)]} + {hs[(best, "-" + best)]}', flush=True)
        json.dump(res, open(OUT, 'w'), indent=0)
        todo += [child(p, res[p]['split'], 1), child(p, res[p]['split'], 2)]
    return res

def show(res, roots, T):
    leaves = 0; tot = 0
    def rec(p, d):
        nonlocal leaves, tot
        r = res[p]; s = r['split'] if not (isinstance(r['hints'], int) and r['hints'] <= T) else None
        print('  ' * d + f'{p.split("/")[-1]}  {r["hints"]}' + (f'  split {s}' if s else '  LEAF'))
        if s: rec(child(p, s, 1), d + 1); rec(child(p, s, 2), d + 1)
        else: leaves += 1; tot += r['hints'] if isinstance(r['hints'], int) else 0
    for p in roots: rec(p, 0)
    print(f'leaves {leaves}, hints in leaves {tot}')

if __name__ == '__main__':
    a = sys.argv[1:]; T, K, J = 45000, 10, 4
    while a and a[0] in ('-T', '-K', '-j'):
        v = int(a[1]); T, K, J = (v, K, J) if a[0] == '-T' else (T, v, J) if a[0] == '-K' else (T, K, v); a = a[2:]
    res = plan(a, T, K, J)
    show(res, a, T)
