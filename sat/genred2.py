# Deeper reductions of the J2 leaf.  Level 1 is the symmetric decision list of genred.py (items L1); every deeper
# level is a plain decision list: part i assumes that the first i - 1 listed cubes fail and the i-th holds (the last
# part: all of them fail).
# A node of the tree is a PATH:  K  or  K/ITEMS:I/ITEMS:I...   (K = level-1 part, ITEMS = cubes joined by ',',
# I = part of that list, 1-based), e.g.  2/12.13.14:2  = part 2 of the split of level-1 part H2 by 12.13.14.
# usage: python genred2.py OUT.lean PATH ITEM [ITEM ...] [--test]   reduction of node PATH (--test: core-only copy)
#        python genred2.py --spec PATH                              tail8 condition spec of node PATH
#        python genred2.py --names PATH                             step id, Lean name of its statement, module
import sys, genred
from genred import lit, mir, conj, HEAD

L1 = ['-4.5.6&-9.10.11', '-4.5.6', '5.7.8']
J2R1 = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1'

def cubes_of(items): return [[lit(t) for t in it.split('&')] for it in items]
def selfm(c): return sorted(map(mir, c)) == sorted(c)
def san(rid): return rid.replace('.', '_').replace('-', '_')

def conds1(k):
    """Level-1 part k (1-based): list of (kind, cube) in hypothesis order; kind '+' holds, '!' negated."""
    cs = cubes_of(L1); out = []
    for i in range(k - 1):
        out.append(('!', cs[i]))
        if not selfm(cs[i]): out.append(('!', [mir(l) for l in cs[i]]))
    if k - 1 < len(cs): out.append(('+', cs[k - 1]))
    return out

def conds2(items, i):
    cs = cubes_of(items)
    return [('!', c) for c in cs[:i - 1]] + ([('+', cs[i - 1])] if i - 1 < len(cs) else [])

def parse_path(p):
    a = p.split('/')
    return int(a[0]), [(x.split(':')[0].split(','), int(x.split(':')[1])) for x in a[1:]]

def node(path):
    """(step id, statement name, module of the reduction that declares it, conditions) of a node."""
    k, rest = parse_path(path)
    rid = J2R1; stmt = f'{genred.NS}.H{k}'; step = f'{J2R1}.H{k}'; conds = conds1(k)
    for items, i in rest:
        rid = f'{step}.R1'; step = f'{rid}.H{i}'; stmt = f'OMA.R_{san(rid)}.H{i}'; conds = conds + conds2(items, i)
    return step, stmt, f'OMAReductions.R_{san(rid)}', conds

def lean(kind, c):
    if kind in 'xe': (a, b, d, _), (e, f, g, _) = c; return f'h {a} {b} {d} {"≠" if kind == "x" else "="} h {e} {f} {g}'
    return conj('h', c) if kind == '+' else f'¬ ({conj("h", c)})'
def tok(l): a, b, c, s = l; return f'{"" if s else "-"}{a}.{b}.{c}'
def spec(conds): return ';'.join(kind + '&'.join(tok(l) for l in c) for kind, c in conds)

def build(path, items):
    step, target, imp, c0 = node(path)
    rid = f'{step}.R1'; ns = f'OMA.R_{san(rid)}'
    cs = cubes_of(items); K = len(cs) + 1
    out = [f'import {imp}', '',
           '/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed\n'
           'conditions fail and the i-th holds; the last part assumes that all of them fail. -/', '',
           f'namespace {ns}', '']
    for i in range(1, K + 1):
        out.append(f'/-- Part {i} of the decision list. -/')
        out.append(f'def H{i} : Prop :=')
        out.append(HEAD)
        out.append('  ' + ' →\n  '.join([lean(*x) for x in c0 + conds2(items, i)] + ['cupCap6 h']))
        out.append('')
    ds = ' '.join(f'd{j + 1}' for j in range(len(c0)))
    out.append(f'theorem main :\n    {" → ".join(f"H{i}" for i in range(1, K + 1))} → {target} := by')
    out.append(f'  intro {" ".join(f"p{i}" for i in range(1, K + 1))} g')
    out.append('  dsimp only')
    out.append(f'  intro hp h67 h78 hl hr {ds}')
    prev = []
    for j, c in enumerate(cs):
        out.append(f'  by_cases c{j} : {conj("g", c)}')
        out.append(f'  · exact p{j + 1} g hp h67 h78 hl hr {ds} ' + ' '.join(prev + [f'c{j}']))
        prev.append(f'c{j}')
    out.append(f'  exact p{K} g hp h67 h78 hl hr {ds} ' + ' '.join(prev))
    out.append('')
    out.append(f'end {ns}')
    return '\n'.join(out) + '\n', ns

def test_copy(path, items):
    """Core-only copy: the J2 parent is stubbed, the level-1 reduction and every ancestor reduction are inlined."""
    stub = 'namespace ' + genred.PAR + '\ndef H2 : Prop :=\n' + HEAD + '\n  cupCap6 h\nend ' + genred.PAR + '\n'
    txt = genred.build(L1, '/-! level 1 -/').replace('import ' + genred.IMP + '\n', stub)
    k, rest = parse_path(path)
    p = str(k)
    for it, i in rest:
        txt += build(p, it)[0].split('\n', 1)[1]
        p += '/' + ','.join(it) + f':{i}'
    body, ns = build(path, items)
    return txt + body.split('\n', 1)[1] + f'\n#print axioms {ns}.main\n', ns

if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == '--spec': print(spec(node(a[1])[3])); sys.exit()
    if a[0] == '--names': print(*node(a[1])[:3]); sys.exit()
    test = '--test' in a; a = [x for x in a if x != '--test']
    o, path, items = a[0], a[1], a[2:]
    txt, ns = test_copy(path, items) if test else build(path, items)
    open(o, 'w', encoding='utf-8', newline='\n').write(txt)
    print(f'{o}: {len(txt.encode())} bytes, parts {len(items) + 1}, quotes {txt.count(chr(34))}')
