# All pilot reductions in one file: R_A (keeps its import) + every reduction of tree_pilot, tree_pilot2, tree_pilot3,
# parents first, each followed by #print axioms of its main.   usage: python mkallred_pilot.py OUT.lean
import sys, os
D = os.path.dirname(os.path.abspath(__file__))
RA = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1'
ns = lambda rid: 'OMA.R_' + ''.join(ch if ch.isalnum() else '_' for ch in rid)
txt = open(f'D:/lean/open-math-agents/reductions/{RA}.lean', encoding='utf-8').read() + f'\n#print axioms {ns(RA)}.main\n'
reds = []
for t in ('tree_pilot', 'tree_pilot2', 'tree_pilot3'):
    for r in (l.rstrip('\n').split('\t') for l in open(os.path.join(D, '..', t, 'manifest.tsv'))):
        if r[1] == 'red': reds.append((int(r[0]), r[2], t))
for _, rid, t in sorted(reds):
    txt += open(os.path.join(D, '..', t, 'reductions', rid + '.lean'), encoding='utf-8').read().split('\n', 1)[1]
    txt += f'\n#print axioms {ns(rid)}.main\n'
open(sys.argv[1], 'w', encoding='utf-8', newline='\n').write(txt)
print(sys.argv[1], len(txt.encode()), 'bytes,', len(reds) + 1, 'reductions')
