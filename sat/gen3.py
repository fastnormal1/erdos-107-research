# Sound cup/cap encoding. Chains have ALL-triples semantics (cup: all o=false, cap: all o=true).
import itertools, sys
N=17
V={}
def var(*k):
    if k not in V: V[k]=len(V)+1
    return V[k]
def o(a,b,c): return var('o',a,b,c)
for a,b,c in itertools.combinations(range(N),3): o(a,b,c)
cl=[]
for b,c in itertools.combinations(range(1,N),2): cl.append([o(0,b,c)])
allowed={(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
for a,b,c,d in itertools.combinations(range(N),4):
    xs=[o(a,b,c),o(a,b,d),o(a,c,d),o(b,c,d)]
    for p in itertools.product((0,1),repeat=4):
        if p not in allowed: cl.append([(-x if bit else x) for x,bit in zip(xs,p)])
for s,sg in (('U',-1),('K',1)):     # U=cup (o false), K=cap (o true); lit sg*o(a,b,c) is 'o has chain sign'
    for p,b,c in itertools.combinations(range(N),3):
        cl.append([-sg*o(p,b,c), var(s,3,p,b,c)])
    for p,a,b,c in itertools.combinations(range(N),4):
        for k in (3,4,5):
            cl.append([-var(s,k,p,a,b), -sg*o(a,b,c), var(s,k+1,p,b,c)])
    for p,a,q in itertools.combinations(range(N),3):
        for k in (3,4,5,6):
            cl.append([-var(s,k,p,a,q), var(s+'E',k,p,q)])
for p,q in itertools.combinations(range(N),2):
    for i in range(2,7):
        j=8-i; c=[]
        if i>2: c.append(-var('UE',i,p,q))
        if j>2: c.append(-var('KE',j,p,q))
        cl.append(c)
out=open(sys.argv[1],'w'); out.write(f'p cnf {len(V)} {len(cl)}\n')
for c in cl: out.write(' '.join(map(str,c))+' 0\n')
print(len(cl),'clauses',len(V),'vars')
