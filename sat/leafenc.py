# Size estimate of a compact certificate for a J2 sub-case.
# Lemma clauses are NOT stored: each lemma is the linear resolvent of its hint chain (reverse LRAT order),
# computed by the checker.  Originals come from a bitmap over the canonical premise list.  Only the hint
# references are stored, as variable-length codes.  Prints the reference statistics and the bytes of a few codes.
# usage: python leafenc.py SPEC        (SPEC as in leafx.py, 'base' = whole J2)
import sys, os, subprocess, math, collections
from leafx import base, parse, CAD, VAR

def proof(extra, tag='e'):
    cl = base() + extra
    d = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'leaf')
    f = os.path.join(d, f'enc_{os.getpid()}_{tag}.cnf')
    with open(f, 'w') as o: o.write(f'p cnf {len(VAR)} {len(cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    r = subprocess.run([CAD, '-q', '--lrat=true', '--binary=false', f, f[:-4] + '.lrat'], capture_output=True,
                       text=True, creationflags=0x40)
    assert r.returncode == 20, r.returncode
    steps = {}; empty = None
    for line in open(f[:-4] + '.lrat'):
        p = line.split()
        if len(p) > 1 and p[1] == 'd': continue
        cid = int(p[0]); z = p.index('0', 1)
        steps[cid] = ([int(x) for x in p[1:z]], [int(h) for h in p[z + 1:-1]])
        if z == 1: empty = cid; break
    os.remove(f); os.remove(f[:-4] + '.lrat')
    need = set(); st = [empty]
    while st:
        c = st.pop()
        if c in need or c not in steps: continue
        need.add(c); st += steps[c][1]
    return cl, steps, sorted(need)

def norm(c): return tuple(sorted(set(c), key=abs))
def resolve(a, b):
    bs = set(b)
    p = next((l for l in a if -l in bs), None)
    if p is None: return a
    return norm([l for l in a if l != p] + [l for l in b if l != -p])

def varint_bits(v, k):                          # nibble-style code: k payload bits + 1 continuation bit
    n = 1
    while v >= (1 << (k * n)): n += 1
    return n * (k + 1)

def reorder_stats(steps, order, ncl, k=5):
    # DFS post-order from the empty clause: every lemma right before its first user where possible
    seen = set(); out = []
    st = [(order[-1], False)]
    while st:
        c, done = st.pop()
        if done: out.append(c); continue
        if c in seen: continue
        seen.add(c); st.append((c, True))
        for h in steps[c][1]:                          # chain order is reversed(hints); visit last-used first
            if h > ncl and h not in seen: st.append((h, False))
    pos = {c: i for i, c in enumerate(out)}
    uses = collections.Counter(h for c in out for h in steps[c][1] if h > ncl)
    lem_d = []; org_d = []; omap = {}; bits = 0
    for i, c in enumerate(out):
        for h in reversed(steps[c][1]):
            if h > ncl:
                d = i - pos[h]; lem_d.append(d); bits += varint_bits(2 * d, k)
            else:
                if h not in omap: omap[h] = len(omap); bits += varint_bits(1, k) + 24
                else: bits += varint_bits(2 * (len(omap) - omap[h]) + 1, k)
        bits += varint_bits(0, k)
    q = collections.Counter(min(d.bit_length(), 20) for d in lem_d)
    print('reordered lemma delta bit-lengths:', ' '.join(f'{b}:{q[b]}' for b in sorted(q)))
    print(f'lemmas used once {sum(1 for c in out if uses[c] == 1)} of {len(out)}')
    H = sum(len(steps[c][1]) for c in out)
    print(f'reordered, originals by recency, new originals inline 24 bits, k={k}: {bits / 8e3:.0f} kB binary'
          f' -> {bits / 4e3:.0f} kB hex ({bits / H:.2f} bits/ref)')

if __name__ == '__main__':
    spec = sys.argv[1] if len(sys.argv) > 1 else 'base'
    cl, steps, order = proof(parse(spec))
    ncl = len(cl)
    lid = {c: i for i, c in enumerate(order)}
    used = sorted({h for c in order for h in steps[c][1] if h <= ncl})
    oid = {h: i for i, h in enumerate(used)}
    # linear resolution check (clauses computed, not stored)
    comp = {}
    bad = 0
    for c in order:
        lits, hints = steps[c]
        cur = None
        for h in reversed(hints):
            cc = norm(cl[h - 1]) if h <= ncl else comp[h]
            cur = cc if cur is None else resolve(cur, cc)
        if not set(cur) <= set(lits): bad += 1
        comp[c] = cur
    print(f'{spec}: lemmas {len(order)}  hints {sum(len(steps[c][1]) for c in order)}  originals used {len(used)}'
          f' of {ncl}  chain-not-subset {bad}  final {comp[order[-1]]}')
    # reference streams
    lem_d = []; org = []; first = set(); newo = 0
    for i, c in enumerate(order):
        for h in reversed(steps[c][1]):
            if h > ncl: lem_d.append(i - lid[h])
            else:
                org.append(oid[h])
                if h not in first: first.add(h); newo += 1
    H = len(lem_d) + len(org)
    print(f'refs {H}: lemma refs {len(lem_d)}, original refs {len(org)} (first uses {newo})')
    q = collections.Counter(min(d.bit_length(), 20) for d in lem_d)
    print('lemma delta bit-lengths:', ' '.join(f'{b}:{q[b]}' for b in sorted(q)))
    # codes: unified delta over DB (originals first) vs tagged
    B = len(used)
    best = None
    for k in (3, 4, 5, 6, 7):
        tagged = 0
        for d in lem_d: tagged += varint_bits(2 * d, k)
        for o in org: tagged += varint_bits(2 * o + 1, k)
        ends = len(order) * varint_bits(0, k)
        tot = (tagged + ends) / 8
        print(f'  k={k}: tagged varint {tot / 1e3:.0f} kB binary -> {2 * tot / 1e3:.0f} kB hex  ({8 * tot / H:.2f} bits/ref)')
    # entropy lower bounds
    def ent(xs):
        c = collections.Counter(xs); n = len(xs)
        return -sum(v * math.log2(v / n) for v in c.values())
    e = ent([('l', d) for d in lem_d] + [('o', o) for o in org])
    reorder_stats(steps, order, ncl)
    print(f'  zero-order entropy of refs: {e / 8e3:.0f} kB ({e / H:.2f} bits/ref); bitmap of originals {ncl / 8e3:.1f} kB')
