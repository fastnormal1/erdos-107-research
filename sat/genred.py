# Writes the symmetric decision-list reduction of the J2 leaf
#   Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2 (= parent ...R1.H2.R1.H2.R1.H2.R1, hypothesis H2).
# usage: python genred.py OUT.lean ITEM [ITEM ...]      ITEM = cube of literals a.b.c / -a.b.c joined by &
# Part k: the J2 assumptions, not C1, not C1', ..., not C(k-1), not C(k-1)', and Ck (the last part: no Ck).
# The mirror case Ck' goes to part k for the reflected table q a b c = g (15-c) (15-b) (15-a).
import sys
PAR = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1'
NS = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1'
IMP = 'OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1'

def lit(t):
    a, b, c = map(int, t.lstrip('-').split('.'))
    return (a, b, c, not t.startswith('-'))
def mir(l): a, b, c, s = l; return (15 - c, 15 - b, 15 - a, s)
def eq(v, l): a, b, c, s = l; return f'{v} {a} {b} {c} = {"true" if s else "false"}'
def conj(v, cube): return ' ∧ '.join(eq(v, l) for l in cube)

HEAD = '''  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →'''

def build(items, doc):
    cubes = [[lit(t) for t in it.split('&')] for it in items]
    selfm = [sorted(map(mir, c)) == sorted(c) for c in cubes]
    K = len(cubes) + 1
    out = [f'import {IMP}', '', doc, '', f'namespace {NS}', '']
    for k in range(K):
        conds = []
        for i in range(k):
            conds.append(f'¬ ({conj("h", cubes[i])})')
            if not selfm[i]: conds.append(f'¬ ({conj("h", [mir(l) for l in cubes[i]])})')
        if k < len(cubes): conds.append(conj('h', cubes[k]))
        out.append(f'/-- Part {k + 1} of the decision list. -/')
        out.append(f'def H{k + 1} : Prop :=')
        out.append(HEAD)
        out.append('  ' + ' →\n  '.join(conds + ['cupCap6 h']))
        out.append('')
    ps = ' '.join(f'p{k + 1}' for k in range(K))
    out.append(f'theorem main :\n    {" → ".join(f"H{k + 1}" for k in range(K))} → {PAR}.H2 := by')
    out.append(f'  intro {ps} g')
    out.append('  dsimp only')
    out.append('  intro hp h67 h78 hl hr')
    out.append('''  let r (a : Fin 16) := Fin.rev a
  have rl {a b : Fin 16} (h : a < b) : r b < r a := Fin.rev_lt_rev.mpr h
  let q (a b c : Fin 16) := g (r c) (r b) (r a)
  have hq : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (q a b c = q a b d ∧ q a b d = q a c d) ∨
      (q a b c = q a b d ∧ q a c d = q b c d) ∨
      (q a b d = q a c d ∧ q a c d = q b c d) := by
    intro a b c d ab bc cd
    rcases hp (r d) (r c) (r b) (r a) (rl cd) (rl bc) (rl ab) with h | h | h
    · exact Or.inr (Or.inr ⟨h.2.symm, h.1.symm⟩)
    · exact Or.inr (Or.inl ⟨h.2.symm, h.1.symm⟩)
    · exact Or.inl ⟨h.2.symm, h.1.symm⟩
  have hl' : ¬ (q 0 1 2 = false ∧ q 1 2 3 = false ∧ q 2 3 4 = false) :=
    fun t => hr ⟨t.2.2, t.2.1, t.1⟩
  have hr' : ¬ (q 11 12 13 = false ∧ q 12 13 14 = false ∧ q 13 14 15 = false) :=
    fun t => hl ⟨t.2.2, t.2.1, t.1⟩''')
    back = '''    rcases {APP} with
      ⟨a,b,c,d,e,ab,bc,cd,de,t1,t2,t3⟩ |
      ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,t1,t2,t3,t4⟩ |
      ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,t1,t2,t3,t4⟩ |
      ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,t1,t2,t3,t4⟩
    · exact Or.inl ⟨r e,r d,r c,r b,r a,rl de,rl cd,rl bc,rl ab,t3,t2,t1⟩
    · exact Or.inr (Or.inl ⟨r f,r e,r d,r c,r b,r a,rl ef,rl de,rl cd,rl bc,rl ab,t4,t3,t2,t1⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨r b,r a,r y,r x,r v,r u,rl yb,rl xy,rl ax,rl vb,rl uv,rl au,t2,t1,t4,t3⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨r b,r a,r x,r w,r v,r u,rl xb,rl ax,rl wb,rl vw,rl uv,rl au,t1,t4,t3,t2⟩))'''
    gneg = []; qneg = []          # negation proofs, in the order the parts expect, for g and for q
    for k, c in enumerate(cubes):
        out.append(f'  by_cases c{k} : {conj("g", c)}')
        out.append(f'  · exact p{k + 1} g hp h67 h78 hl hr {" ".join(gneg)} c{k}'.replace('  ', ' ').replace('· exact', '  · exact', 1) if False else
                   f'  · exact p{k + 1} g hp h67 h78 hl hr ' + ' '.join(gneg + [f'c{k}']))
        if selfm[k]:
            # the mirrored cube is a permutation of the cube: reorder the conjunction for q
            m = len(c)
            comp = lambda j: 't' + '.2' * j + ('.1' if j < m - 1 else '')
            perm = [next(j for j in range(m) if mir(c[j]) == c[i]) for i in range(m)]
            gneg = gneg + [f'c{k}']
            qneg = qneg + [f'(fun t => c{k} ⟨{", ".join(comp(j) for j in perm)}⟩)']
            continue
        out.append(f'  by_cases m{k} : {conj("q", c)}')
        out.append('  · ' + back.replace('{APP}', f'p{k + 1} q hq h78 h67 hl\' hr\' ' + ' '.join(qneg + [f'm{k}'])).lstrip())
        gneg = gneg + [f'c{k}', f'm{k}']; qneg = qneg + [f'm{k}', f'c{k}']
    out.append(f'  exact p{K} g hp h67 h78 hl hr ' + ' '.join(gneg))
    out.append('')
    out.append(f'end {NS}')
    return '\n'.join(out) + '\n'

if __name__ == '__main__':
    o = sys.argv[1]; items = sys.argv[2:]
    doc = ('/-! Split the case by a decision list of fixed values. Each case is closed under the\n'
           'reflection `a ↦ 15 - a`, which keeps the case assumptions and swaps the two outer chains,\n'
           'so the mirror image of each listed value goes to the same part. -/')
    open(o, 'w', encoding='utf-8', newline='\n').write(build(items, doc))
