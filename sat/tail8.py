# Case conditions of a J2 sub-case and the closing proof of `OMA.solution` for a v8 leaf.
# A condition spec is ';'-separated items: +a.b.c&-d.e.f (all these values hold) or
# !a.b.c&-d.e.f (not all of them hold), xa.b.c&d.e.f (h a b c ≠ h d e f), ea.b.c&d.e.f (h a b c = h d e f).  Literal a.b.c means h a b c = true, -a.b.c means = false.
turn = lambda a, b, c: 256 * a + 16 * b + c

def lit(t):
    a, b, c = map(int, t.lstrip('-').split('.'))
    return (a, b, c, not t.startswith('-'))

def parse(spec):
    out = []
    for it in filter(None, spec.split(';')):
        out.append((it[0], [lit(t) for t in it[1:].split('&')]))
    return out

BASE = [('+', [(6, 7, 8, True)]), ('+', [(7, 8, 9, True)]),
        ('!', [(0, 1, 2, False), (1, 2, 3, False), (2, 3, 4, False)]),
        ('!', [(11, 12, 13, False), (12, 13, 14, False), (13, 14, 15, False)])]

def pins(conds):
    """(clause, hypothesis index) for every pin; a clause is a list of (code, sign)."""
    out = []
    for k, (kind, ls) in enumerate(BASE + conds):
        if kind == '+':
            for a, b, c, s in ls: out.append(([(turn(a, b, c), s)], k))
        elif kind in 'xe':                        # x: h p ≠ h q,  e: h p = h q  (two clauses each)
            x, y = (turn(a, b, c) for a, b, c, _ in ls); e = kind == 'e'
            out += [([(x, True), (y, not e)], k), ([(x, False), (y, e)], k)]
        else:
            out.append(([(turn(a, b, c), not s) for a, b, c, s in ls], k))
    return out

def tail(target, conds, NB):
    hs = ['h678', 'h789', 'hl', 'hr'] + [f'c{i}' for i in range(len(conds))]
    allc = BASE + conds
    P = pins(conds)
    L = [f'theorem OMA.solution : {target} := by',
         f'  dsimp only [{target}]',
         f'  intro h hp {" ".join(hs)}',
         '  refine Classical.byContradiction fun hc => ?_',
         f'  refine CC8.refute (g := h) ?_ CC8.blk {NB} 700 {NB + 1} CC8.ok',
         '  apply CC8.premise_sat (g := h) hp',
         '  · intro r hr']
    codes = sorted({(a, b, c) for _, ls in allc for a, b, c, _ in ls})
    for a, b, c in codes:
        L.append(f'    have v{turn(a, b, c)} : CC8.value h {turn(a, b, c)} = h {a} {b} {c} := CC8.value_turn h {a} {b} {c}')
    L.append('    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr')
    L.append('    rcases hr with ' + '|'.join(['rfl'] * len(P)))
    for cl, k in P:
        ls = allc[k][1]
        vs = ', '.join(f'v{x}' for x, _ in cl)
        L.append(f'    · revert {hs[k]}')
        L.append(f'      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,')
        L.append(f'        exists_eq_left, {vs}]')
        L.append('      ' + ' <;> '.join(f'cases h {a} {b} {c}' for a, b, c, _ in ls) + ' <;> decide')
    L.append('''  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))''')
    return '\n'.join(L) + '\n'
