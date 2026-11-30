# Plain (non-symmetric) one-literal split of a J2 sub-case.  The candidates are the variables that occur most often in
# the lemmas of the sub-case's own trimmed proof.  For each candidate x it measures pre+x and pre+-x and prints the
# trimmed hints of both parts, sorted by the larger part.
# usage: python leafsplit.py [-j N] [-k K] PRE        PRE as in leafx.py (',' between clauses, '|' inside one)
import sys, collections, concurrent.futures as cf
from leafx import parse, measure, VAR
from leafenc import proof

NAME = {v: k for k, v in VAR.items()}

def lit_name(v):
    t = NAME[v]
    if isinstance(t, int): t = (t >> 8, (t >> 4) & 15, t & 15)
    return '.'.join(map(str, t))

if __name__ == '__main__':
    a = sys.argv[1:]; J = 2; K = 16
    while a[0] in ('-j', '-k'):
        if a[0] == '-j': J = int(a[1])
        else: K = int(a[1])
        a = a[2:]
    pre = a[0]
    cl, steps, order = proof(parse(pre), 'sp')
    used = {abs(int(l)) for l in parse(pre) for l in l} if parse(pre) else set()
    cnt = collections.Counter(abs(l) for c in order for l in steps[c][0])
    cand = [lit_name(v) for v, _ in cnt.most_common() if v not in used][:K]
    print(f'pre {pre}: hints {sum(len(steps[c][1]) for c in order)}  candidates {" ".join(cand)}', flush=True)
    jobs = [(x, s) for x in cand for s in (x, '-' + x)]
    with cf.ThreadPoolExecutor(J) as ex:
        res = dict(zip(jobs, ex.map(lambda j: measure(parse(pre + ',' + j[1]), f'sp{j[1]}', timeout=600)[1], jobs)))
    rows = []
    for x in cand:
        h1, h2 = res[(x, x)], res[(x, '-' + x)]
        if isinstance(h1, int) and isinstance(h2, int): rows.append((max(h1, h2), h1 + h2, x, h1, h2))
    for m, s, x, h1, h2 in sorted(rows):
        print(f'  {x:>9}  +{h1:>7}  -{h2:>7}  sum {s:>7}  max {m:>7}', flush=True)
