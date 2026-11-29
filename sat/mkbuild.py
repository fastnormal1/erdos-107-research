# Lays out the local multi-module build of the full 17-point theorem (core Lean, no Mathlib):
#   HXCore.lean  = Checker + Base + Geo + Sem + Sym
#   L<cube>.lean = one certificate leaf per cube (sat/leaf.py --mod)
#   All.lean     = cube case split + mirror symmetry:  HX.all16 : ∀ g, packet g → M6 g ∨ A5 g
# usage: python mkbuild.py cubesdir builddir      (cubesdir from allcubes.py, with cubes.txt)
import sys, os, math, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); LEAN = os.path.join(HERE, '..', 'lean')
cdir, bdir = sys.argv[1], sys.argv[2]; os.makedirs(bdir, exist_ok=True)
OPTS = ('set_option maxRecDepth 100000\nset_option synthInstance.maxSize 1000000\n'
        'set_option synthInstance.maxHeartbeats 0\nset_option maxHeartbeats 0\n')
with open(os.path.join(bdir, 'HXCore.lean'), 'w', encoding='utf8') as g:
    g.write(OPTS)
    for f in ('Checker.lean', 'Base.lean', 'Geo.lean', 'Sem.lean', 'Sym.lean'):
        g.write(open(os.path.join(LEAN, f), encoding='utf8').read() + '\n')
cubes = []
for line in open(os.path.join(cdir, 'cubes.txt')):
    name, spec, _, h = line.split(); cubes.append((name, spec, int(h.split('=')[1])))
for name, spec, h in cubes:
    D = 0 if h < 40000 else math.ceil(math.log2(h / 20000))
    subprocess.run([sys.executable, '-X', 'utf8', os.path.join(HERE, 'leaf.py'), os.path.join(cdir, f'c{name}.cnf'),
                    os.path.join(cdir, f'c{name}.t.lrat'), os.path.join(bdir, f'L{name}.lean'), spec, str(D),
                    f'--mod={name}'], check=True)
B = lambda v: 'true' if v == '1' else 'false'
out = ['import HXCore'] + [f'import L{n}' for n, _, _ in cubes] + ['', 'namespace HX', '']
out.append('''theorem cube4 {g : C} {a b c d : Bool} (h5 : sv g 5 = a) (h6 : sv g 6 = b) (h7 : sv g 7 = c)
    (h8 : sv g 8 = d) : ∀ t ∈ [(5, a), (6, b), (7, c), (8, d)], sv g t.1 = t.2 := by
  intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption

theorem cube6 {g : C} {a b c d e f : Bool} (h5 : sv g 5 = a) (h6 : sv g 6 = b) (h7 : sv g 7 = c)
    (h8 : sv g 8 = d) (h4 : sv g 4 = e) (h9 : sv g 9 = f) :
    ∀ t ∈ [(5, a), (6, b), (7, c), (8, d), (4, e), (9, f)], sv g t.1 = t.2 := by
  intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem lexcase (g : C) (hp : packet g) (hl : LEX g) : M6 g ∨ A5 g := by
  cases h5 : sv g 5 <;> cases h6 : sv g 6 <;> cases h7 : sv g 7 <;> cases h8 : sv g 8''')
names = {n for n, _, _ in cubes}
for i in range(16):
    p = format(i, '04b')
    if p in names:
        out.append(f'  · exact Leaf_{p}.leaf_core g hp hl (cube4 h5 h6 h7 h8)')
    else:
        out.append('  · cases h4 : sv g 4 <;> cases h9 : sv g 9')
        for q in ('00', '01', '10', '11'):
            assert f'{p}_{q}' in names
            out.append(f'    · exact Leaf_{p}_{q}.leaf_core g hp hl (cube6 h5 h6 h7 h8 h4 h9)')
out.append('''
/-- every 16-point signotope (CNF points 0..15 = Fin 17 points 1..16) has a cup/cap hexagon or a 5-cap -/
theorem all16 (g : C) (hp : packet g) : M6 g ∨ A5 g := by
  rcases lex_or g with hl | hl
  · exact lexcase g hp hl
  · rcases lexcase (rf g) (packet_rf g hp) hl with h | h
    · exact Or.inl (m6_rf g h)
    · exact Or.inr (a5_rf g h)

end HX
''')
open(os.path.join(bdir, 'All.lean'), 'w', encoding='utf8').write('\n'.join(out))
with open(os.path.join(bdir, 'modules.txt'), 'w') as fo:
    fo.write('\n'.join(['HXCore'] + [f'L{n}' for n, _, h in sorted(cubes, key=lambda c: -c[2])] + ['All']) + '\n')
print('ok', len(cubes), 'leaves ->', bdir)
