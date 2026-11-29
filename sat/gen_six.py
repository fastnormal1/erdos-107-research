# Finite "middle rule" lemmas for 6 points 0<1<..<5 with a cup (orientation false) and a cap (true) sharing the
# endpoints 0 and 5: packet on all 15 quadruples + consecutive cup/cap triples  =>  o(a,b,c) = cap(b) for all a<b<c.
# Emits one Lean theorem per interior pattern; triples are Bool variables, ordered so `decide` prunes early.
# usage: python gen_six.py out.lean
import itertools, sys
P = list(itertools.combinations(range(6), 3)); name = {t: 'x%d%d%d' % t for t in P}
def lemma(capset, tag):
    cup = [0] + [i for i in range(1, 5) if i not in capset] + [5]
    cap = [0] + [i for i in range(1, 5) if i in capset] + [5]
    known = {}
    for ch, v in ((cup, 'false'), (cap, 'true')):
        for a, b, c in zip(ch, ch[1:], ch[2:]): known[(a, b, c)] = v
    order, hyps, seen = [], [], set(known)
    quads = list(itertools.combinations(range(6), 4))
    quads.sort(key=lambda q: -sum(t in known for t in itertools.combinations(q, 3)))
    body = []
    for q in quads:
        a, b, c, d = q
        for t in itertools.combinations(q, 3):
            if t not in seen: seen.add(t); body.append(f'∀ {name[t]} : Bool,')
        v = {t: known.get(t, name[t]) for t in itertools.combinations(q, 3)}
        abc, abd, acd, bcd = v[(a, b, c)], v[(a, b, d)], v[(a, c, d)], v[(b, c, d)]
        body.append(f'(({abc} = {abd} ∧ {abd} = {acd}) ∨ ({abc} = {abd} ∧ {acd} = {bcd}) ∨ ({abd} = {acd} ∧ {acd} = {bcd})) →')
    concl = ' ∧ '.join(f'{known.get(t, name[t])} = {"true" if t[1] in capset else "false"}' for t in P
                       if t not in known)
    return f'theorem six_{tag} : {" ".join(body)} {concl} := by decide\n'
out = open(sys.argv[1], 'w', encoding='utf8')
for capset in itertools.combinations(range(1, 5), 2):
    out.write(lemma(set(capset), 'c' + ''.join(map(str, capset))))
for k in range(1, 5):
    out.write(lemma({k}, 'k%d' % k))
