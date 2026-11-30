# One standalone file that checks a leaf of the J2 tree together with every reduction above it, against the merged
# J2 parent (for `lake env lean` in the formal-conjectures checkout): the level-1 reduction keeps its import, the
# deeper reductions and the leaf are appended without theirs.
# usage: python mkfull.py OUT.lean LEAFPATH [J2R1.lean] [TREE]
import sys, os
import genred2

D = os.path.dirname(os.path.abspath(__file__))
out, path = sys.argv[1], sys.argv[2]
j2r1 = sys.argv[3] if len(sys.argv) > 3 else 'D:/lean/wt-j2red/reductions/' + genred2.J2R1 + '.lean'
tree = sys.argv[4] if len(sys.argv) > 4 else os.path.join(D, '..', 'tree')
body = lambda f: open(f, encoding='utf-8').read().split('\n', 1)[1]
a = path.split('/')
txt = open(j2r1, encoding='utf-8').read()
for d in range(1, len(a)):
    txt += body(os.path.join(tree, 'reductions', genred2.node('/'.join(a[:d]))[0] + '.R1.lean'))
step = genred2.node(path)[0]
txt += body(os.path.join(tree, 'proofs', step + '.lean')) + '\n#print axioms OMA.solution\n'
open(out, 'w', encoding='utf-8', newline='\n').write(txt)
print(out, len(txt.encode()), 'bytes, reductions', len(a) - 1, 'step', step)
