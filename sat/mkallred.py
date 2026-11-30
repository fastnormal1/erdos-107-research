# One file with the level-1 reduction J2R1 (keeps its import) and the bodies of every deeper reduction of the J2 tree,
# parents first, each followed by #print axioms of its main: one lake env lean run checks all of them.
# usage: python mkallred.py OUT.lean [TREE] [J2R1.lean]
import sys, os
import genred2
D = os.path.dirname(os.path.abspath(__file__))
out = sys.argv[1]
tree = sys.argv[2] if len(sys.argv) > 2 else os.path.join(D, '..', 'tree')
j2r1 = sys.argv[3] if len(sys.argv) > 3 else 'D:/lean/wt-j2red/reductions/' + genred2.J2R1 + '.lean'
rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(tree, 'manifest.tsv'))]
reds = sorted((int(r[0]), r[2]) for r in rows if r[1] == 'red')
ns = lambda rid: 'OMA.R_' + ''.join(ch if ch.isalnum() else '_' for ch in rid)
txt = open(j2r1, encoding='utf-8').read() + f'\n#print axioms {ns(genred2.J2R1)}.main\n'
for _, rid in reds:
    txt += open(os.path.join(tree, 'reductions', rid + '.lean'), encoding='utf-8').read().split('\n', 1)[1]
    txt += f'\n#print axioms {ns(rid)}.main\n'
open(out, 'w', encoding='utf-8', newline='\n').write(txt)
print(out, len(txt.encode()), 'bytes,', len(reds) + 1, 'reductions')
