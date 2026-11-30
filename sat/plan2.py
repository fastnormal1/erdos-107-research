# Split plan of the J2 leaf below the level-1 parts, measured with the exact CNF of gen8 (the leaf file's own
# certificate), then grouped two binary levels per reduction (a decision list of up to 3 cubes = 4 parts).
# A binary node is 'K|l1,l2,...' (level-1 part K plus literals).  A node with at most T hints is a leaf; otherwise it
# is split on the literal (of the K most frequent variables in its own proof) with the smallest larger part.
# usage: python plan2.py [-T 12000] [-K 8] [-j 6] K [K ...]       writes leaf/plan2.json, prints reductions and leaves
import sys, json, os, collections, concurrent.futures as cf, itertools
import gen8, tail8, genred2
from leafx import parse, VAR
from leafenc import proof
from plan import pre_of

NAME = {v: k for k, v in VAR.items()}
D = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(D, 'leaf', 'plan2.json')
FIX = gen8.premises([])
gen8.print = lambda *a, **k: None
gen8.premises = lambda pins: [(16 * k + 15, g) for k, g in enumerate(pins)] + FIX
_n = itertools.count()

def lits(key): k, r = key.split('|'); return int(k), [x for x in r.split(',') if x]
def spec(key): k, ls = lits(key); return genred2.spec(genred2.node(str(k))[3]) + ''.join(';+' + l for l in ls)

def hints(key):
    pins = [cl for cl, _ in tail8.pins(tail8.parse(spec(key)))]
    _, steps, order = gen8.solve(pins, f'p2_{next(_n)}')
    return sum(len(steps[c]) for c in order)

def neg(x): return x[1:] if x.startswith('-') else '-' + x
def kid(key, x): return key + (',' if key.split('|')[1] else '') + x

def candidates(key, K):
    k, ls = lits(key)
    pre = ','.join([pre_of(str(k))] + ls)
    cl, steps, order = proof(parse(pre), 'p2c')
    used = {abs(l) for c in parse(pre) for l in c}
    cnt = collections.Counter(abs(l) for c in order for l in steps[c][0])
    return ['.'.join(map(str, NAME[v])) for v, _ in cnt.most_common() if v not in used][:K]

def plan(roots, T, K, J):
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    ex = cf.ThreadPoolExecutor(J)
    todo = [f'{k}|' for k in roots]
    while todo:
        p = todo.pop(0)
        if p not in res: res[p] = {'hints': hints(p), 'split': None}
        if res[p]['hints'] <= T: continue
        if res[p]['split'] is None:
            cand = candidates(p, K)
            jobs = [kid(p, s) for x in cand for s in (x, neg(x))]
            hs = dict(zip(jobs, ex.map(hints, jobs)))
            best = min(cand, key=lambda x: (max(hs[kid(p, x)], hs[kid(p, neg(x))]), hs[kid(p, x)] + hs[kid(p, neg(x))]))
            res[p]['split'] = best
            for s in (best, neg(best)): res[kid(p, s)] = {'hints': hs[kid(p, s)], 'split': None}
            print(f'{p}: {res[p]["hints"]} -> {best}: {hs[kid(p, best)]} + {hs[kid(p, neg(best))]}', flush=True)
            json.dump(res, open(OUT, 'w'), indent=0)
        x = res[p]['split']; todo += [kid(p, x), kid(p, neg(x))]
    json.dump(res, open(OUT, 'w'), indent=0)
    return res

def group(res, T, key, path, reds, leaves):
    """Reductions (genred2 path, items) and leaves (genred2 path, binary key, hints) below binary node key."""
    sp = lambda q: res[q]['split'] if res[q]['hints'] > T else None
    x = sp(key)
    if x is None: leaves.append((path, key, res[key]['hints'])); return
    c1, c2 = kid(key, x), kid(key, neg(x)); y, z = sp(c1), sp(c2)
    items = ([f'{x}&{y}'] if y else []) + [x] + ([z] if z else [])
    parts = ([kid(c1, y), kid(c1, neg(y))] if y else [c1]) + ([kid(c2, z), kid(c2, neg(z))] if z else [c2])
    reds.append((path, items))
    for i, q in enumerate(parts, 1): group(res, T, q, f'{path}/{",".join(items)}:{i}', reds, leaves)

if __name__ == '__main__':
    a = sys.argv[1:]; T, K, J = 12000, 8, 6
    while a and a[0] in ('-T', '-K', '-j'):
        v = int(a[1]); T, K, J = (v, K, J) if a[0] == '-T' else (T, v, J) if a[0] == '-K' else (T, K, v); a = a[2:]
    res = plan(a, T, K, J)
    reds, leaves = [], []
    for k in a: group(res, T, f'{k}|', k, reds, leaves)
    for p, it in reds: print('RED ', p, ' '.join(it))
    for p, key, h in leaves: print('LEAF', p, h)
    depth = max(p.count('/') for p, _, _ in leaves)
    print(f'reductions {len(reds)}, leaves {len(leaves)}, hints {sum(h for _, _, h in leaves)}, max {max(h for _, _, h in leaves)}, depth {depth}')
