# Retargets the J2 tree tools (plan2, genred2, mktree, gen8 tails) at a step of the pilot reduction
#   R_A = Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1 (PR 113147).  PILOT=K (environment, default 1) picks R_A.HK:
#   H1: h678 = false, h789 = false, h567 = true, h8910 = true
#   H2: h678 = false, h789 = false, h567 ≠ h8910, h456 = true, h91011 = true
#   H3: h678 = false, h789 = false, h567 ≠ h8910, h456 = h8910, h91011 = h567
#   The first four hypotheses are the fixed BASE of the tails, a fifth one is the root condition of the node.
#   Paths keep the genred2 syntax with root 'K' = R_A.HK itself (no level-1 list).
# usage: PILOT=K python pilotcfg.py plan [-T 12000] [-K 8] [-j 8]     plan -> leaf/plan2_pilot[K].json
#        PILOT=K python pilotcfg.py tree OUTDIR [--round R] [--test]   files as mktree.py
import sys, os
import genred, genred2, tail8, plan2, mktree, leafx, leafenc

RA = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1'
K = os.environ.get('PILOT', '1')
F, T = False, True
CFG = {
    '1': ([('+', [(6, 7, 8, F)]), ('+', [(7, 8, 9, F)]), ('+', [(5, 6, 7, T)]), ('+', [(8, 9, 10, T)])], []),
    '2': ([('+', [(6, 7, 8, F)]), ('+', [(7, 8, 9, F)]), ('x', [(5, 6, 7, T), (8, 9, 10, T)]), ('+', [(4, 5, 6, T)])],
          [('+', [(9, 10, 11, T)])]),
    '3': ([('+', [(6, 7, 8, F)]), ('+', [(7, 8, 9, F)]), ('x', [(5, 6, 7, T), (8, 9, 10, T)]),
           ('e', [(4, 5, 6, T), (8, 9, 10, T)])], [('e', [(9, 10, 11, T), (5, 6, 7, T)])]),
}
BASE, ROOT = CFG[K]
tail8.BASE = BASE
genred.NS = 'OMA.R_' + genred2.san(RA)
genred2.J2R1 = RA
genred2.conds1 = lambda k: list(ROOT)
genred2.HEAD = genred.HEAD[:genred.HEAD.find('  ∀ h : C')] + (
    '  ∀ h : C, packet h → ' + ' → '.join(genred2.lean(*b) for b in BASE) + ' →')
_node = genred2.node
def node(path):
    step, stmt, mod, conds = _node(path)
    if '/' not in path: mod = 'OMAReductions.R_' + genred2.san(RA)
    return step, stmt, mod, conds
genred2.node = node

def clauses(kind, cube):
    tk = genred2.tok
    if kind == '+': return [tk(l) for l in cube]
    if kind == '!': return ['|'.join(tk((a, b, c, not s)) for a, b, c, s in cube)]
    p, q = (tk((a, b, c, True)) for a, b, c, _ in cube)
    return [f'{p}|{q}', f'-{p}|-{q}'] if kind == 'x' else [f'{p}|-{q}', f'-{p}|{q}']
plan2.pre_of = lambda path: ','.join(x for kind, c in BASE + genred2.node(path)[3] for x in clauses(kind, c))
plan2.OUT = os.path.join(plan2.D, 'leaf', 'plan2_pilot' + ('' if K == '1' else K) + '.json')
mktree.ROOTS = K
mktree.BASE_ARG = ['--base', genred2.spec(BASE)]
_base = leafx.base
leafx.base = leafenc.base = lambda: _base()[:-4]      # drop the J2 units/clauses; the pilot ones come from pre_of

if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'plan':
        a = a[1:]; T_, K_, J = 12000, 8, 8
        while a and a[0] in ('-T', '-K', '-j'):
            v = int(a[1]); T_, K_, J = (v, K_, J) if a[0] == '-T' else (T_, v, J) if a[0] == '-K' else (T_, K_, v); a = a[2:]
        res = plan2.plan([K], T_, K_, J)
        reds, leaves = [], []
        plan2.group(res, T_, f'{K}|', K, reds, leaves)
        for p, it in reds: print('RED ', p, ' '.join(it))
        for p, key, h in leaves: print('LEAF', p, h)
        print(f'reductions {len(reds)}, leaves {len(leaves)}, hints {sum(h for _, _, h in leaves)}, '
              f'max {max(h for _, _, h in leaves)}, depth {max(p.count("/") for p, _, _ in leaves)}')
    else:
        mktree.main(a[1:])
