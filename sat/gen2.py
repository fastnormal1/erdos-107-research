import itertools, sys
N=17
def ov(a,b,c): return 1+a*289+b*17+c
def ev(a,b,c,d): return 5000+a*4913+b*289+c*17+d
def lv(v,k,a,b): return 90000+((v*6+k)*17+a)*17+b
cl=[]
for b,c in itertools.combinations(range(1,N),2): cl.append([ov(0,b,c)])
allowed={(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
for a,b,c,d in itertools.combinations(range(N),4):
    xs=[ov(a,b,c),ov(a,b,d),ov(a,c,d),ov(b,c,d)]
    for p in itertools.product((0,1),repeat=4):
        lits=[(-x if bit else x) for x,bit in zip(xs,p)]
        if p not in allowed: cl.append(lits)
        cl.append(lits+[ev(a,b,c,d) if sum(p)%2==0 else -ev(a,b,c,d)])
# chains in r_v: L(v,k,a,b): exists chain of length k (k=3,4) above v ending a<b with consecutive r_v true
for v in range(N):
  for a,b,c in itertools.combinations(range(v+1,N),3):
    cl.append([-ev(v,a,b,c), lv(v,3,b,c)])
    cl.append([-lv(v,3,a,b),-ev(v,a,b,c), lv(v,4,b,c)])
    cl.append([-lv(v,4,a,b),-ev(v,a,b,c)])
mv=max(abs(l) for c in cl for l in c)
out=open(sys.argv[1],'w'); out.write(f'p cnf {mv} {len(cl)}\n')
for c in cl: out.write(' '.join(map(str,c))+' 0\n')
print(len(cl),'clauses, maxvar',mv)
