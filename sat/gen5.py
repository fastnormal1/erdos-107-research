# Angular-cap formulation. Each convex hexagon has a leftmost vertex v;
# in the angular signotope around v (order <_v given by o(v,.,.)). Chains in <_v order.
import itertools, sys
N=17; V={}
def var(*k):
    if k not in V: V[k]=len(V)+1
    return V[k]
def o(a,b,c): return var('o',a,b,c)
def e(*t): return var('e',*sorted(t))
for t in itertools.combinations(range(N),3): o(*t)
cl=[]
for b,c in itertools.combinations(range(1,N),2): cl.append([o(0,b,c)])
allowed={(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
for a,b,c,d in itertools.combinations(range(N),4):
    xs=[o(a,b,c),o(a,b,d),o(a,c,d),o(b,c,d)]
    for p in itertools.product((0,1),repeat=4):
        lits=[(-x if bit else x) for x,bit in zip(xs,p)]
        if p not in allowed: cl.append(lits)
        cl.append(lits+[e(a,b,c,d) if sum(p)%2==0 else -e(a,b,c,d)])
def prec(v,a,b): return o(v,a,b) if a<b else -o(v,b,a)
for v in range(N):
    W=range(v+1,N)
    for a,b,c in itertools.permutations(W,3):
        r=e(v,a,b,c)
        cl.append([-prec(v,a,b),-prec(v,b,c),-r, var('L',v,3,b,c)])
        cl.append([-var('L',v,3,a,b),-prec(v,b,c),-r, var('L',v,4,b,c)])
        cl.append([-var('L',v,4,a,b),-prec(v,b,c),-r])
out=open(sys.argv[1],'w'); out.write(f'p cnf {len(V)} {len(cl)}\n')
for c in cl: out.write(' '.join(map(str,c))+' 0\n')
print(len(cl),'clauses',len(V),'vars')
