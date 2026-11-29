import itertools, sys
N=17
def ov(a,b,c): return 1+a*289+b*17+c
def ev(a,b,c,d): return 5000+a*4913+b*289+c*17+d
cl=[]
for b,c in itertools.combinations(range(1,N),2): cl.append([ov(0,b,c)])
allowed={(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
for a,b,c,d in itertools.combinations(range(N),4):
    xs=[ov(a,b,c),ov(a,b,d),ov(a,c,d),ov(b,c,d)]
    for p in itertools.product((0,1),repeat=4):
        lits=[(-x if bit else x) for x,bit in zip(xs,p)]   # clause forbidding pattern p
        if p not in allowed: cl.append(lits)
        if sum(p)%2==0: cl.append(lits+[ev(a,b,c,d)])
for S in itertools.combinations(range(N),6):
    v=S[0]; cl.append([-ev(v,a,b,c) for a,b,c in itertools.combinations(S[1:],3)])
mv=max(abs(l) for c in cl for l in c)
out=open(sys.argv[1],'w'); out.write(f'p cnf {mv} {len(cl)}\n')
for c in cl: out.write(' '.join(map(str,c))+' 0\n')
print(len(cl),'clauses, maxvar',mv)
