# Writes the reduction and leaf files of the J2 tree planned by plan2.py (leaf/plan2.json).
# usage: python mktree.py OUTDIR [-T 12000] [--round R] [--test]
#   OUTDIR/reductions/<id>.lean and OUTDIR/proofs/<id>.lean as in the repository, OUTDIR/manifest.tsv
#   (round, kind, id, genred2 path, hints).  Round 1 is the level-1 reduction J2R1; a reduction or leaf whose path
#   has d '/' goes in round d + 2 (its parent reduction must be merged first).
#   --round R writes only the files of round R; --test writes core-only leaf copies (no tail, no import) instead.
import sys, os, json, subprocess
import genred2, plan2

D = os.path.dirname(os.path.abspath(__file__))
ROOTS = '1234'
BASE_ARG = []          # ['--base', SPEC] when the subtree's fixed hypotheses differ from J2 (pilotcfg)

def tree(T):
    res = json.load(open(plan2.OUT))
    reds, leaves = [], []
    for k in ROOTS: plan2.group(res, T, f'{k}|', k, reds, leaves)
    return reds, leaves

def main(a):
    out = a[0]; T = 12000; R = None; test = '--test' in a
    if '-T' in a: T = int(a[a.index('-T') + 1])
    if '--round' in a: R = int(a[a.index('--round') + 1])
    reds, leaves = tree(T)
    os.makedirs(os.path.join(out, 'reductions'), exist_ok=True); os.makedirs(os.path.join(out, 'proofs'), exist_ok=True)
    man = []
    for path, items in reds:
        r = path.count('/') + 2; rid = genred2.node(path)[0] + '.R1'
        man.append((r, 'red', rid, path + ' ' + ','.join(items), 0))
        if R in (None, r) and not test:
            txt, _ = genred2.build(path, items)
            open(os.path.join(out, 'reductions', rid + '.lean'), 'w', encoding='utf-8', newline='\n').write(txt)
    for path, key, h in leaves:
        r = path.count('/') + 2; step, stmt, mod, conds = genred2.node(path)
        man.append((r, 'leaf', step, path, h))
        if R in (None, r):
            f = os.path.join(out, 'proofs', step + ('.test' if test else '') + '.lean')
            cmd = [sys.executable, os.path.join(D, 'gen8.py'), f, '--conds', genred2.spec(conds)] + BASE_ARG
            cmd += ['--test'] if test else ['--target', stmt, '--import', mod]
            p = subprocess.run(cmd, capture_output=True, text=True)
            print(step, p.stdout.strip().replace('\n', ' | '), p.stderr[-300:], flush=True)
    man.sort()
    with open(os.path.join(out, 'manifest.tsv'), 'w') as o:
        for row in man: o.write('\t'.join(map(str, row)) + '\n')
    for r in sorted({m[0] for m in man}):
        print(f'round {r}: {sum(1 for m in man if m[0] == r and m[1] == "red")} reductions, '
              f'{sum(1 for m in man if m[0] == r and m[1] == "leaf")} leaves')

if __name__ == '__main__': main(sys.argv[1:])
