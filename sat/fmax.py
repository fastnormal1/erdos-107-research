# Max N of x-sorted signotopes with no a-cup, no b-cap, and no (i-cup, j-cap) with common ends, i+j>=s.
import itertools, subprocess, sys, time, os
SYM=int(os.environ.get('SYM','0'))
CAD='D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
allowed={(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
def cnf(N,a,b,s):
    V={}
    def var(*k):
        if k not in V: V[k]=len(V)+1
        return V[k]
    o=lambda x,y,z: var('o',x,y,z)
    cl=[]
    for p,q,r,t in itertools.combinations(range(N),4):
        xs=[o(p,q,r),o(p,q,t),o(p,r,t),o(q,r,t)]
        for pt in itertools.product((0,1),repeat=4):
            if pt not in allowed: cl.append([(-x if bit else x) for x,bit in zip(xs,pt)])
    for nm,sg,lim in (('U',-1,a),('K',1,b)):
        for p,q,r in itertools.combinations(range(N),3): cl.append([-sg*o(p,q,r), var(nm,3,p,q,r)])
        for p,x,q,r in itertools.combinations(range(N),4):
            for k in range(3,lim): cl.append([-var(nm,k,p,x,q),-sg*o(x,q,r),var(nm,k+1,p,q,r)])
        for p,x,q in itertools.combinations(range(N),3):
            if lim>=3: cl.append([-var(nm,lim,p,x,q)])          # no lim-chain
            for k in range(3,lim): cl.append([-var(nm,k,p,x,q),var(nm+'E',k,p,q)])
    for p,q in itertools.combinations(range(N),2):
        for i in range(2,a):
            for j in range(2,b):
                if i+j>=s and not(i==2 and j==2):
                    c=[]
                    if i>2: c.append(-var('UE',i,p,q))
                    if j>2: c.append(-var('KE',j,p,q))
                    cl.append(c)
    if SYM:   # reflection i -> N-1-i maps o(a,b,c) to o(N-1-c,N-1-b,N-1-a) and keeps cups/caps; lex-leader on s_i=o(i,i+1,i+2)
        K=N-2; s=[o(i,i+1,i+2) for i in range(K)]; pos=list(range(K//2)) if SYM==1 else list(range((K-1)//2,-1,-1))
        prev=None
        for idx,i in enumerate(pos):
            x,y=s[i],s[K-1-i]                       # require x <= y while all earlier pairs equal
            pre=[] if prev is None else [-prev]
            cl.append(pre+[-x,y])
            if idx<len(pos)-1:
                e=var('eq',idx); cl.append(pre+[-x,e]); cl.append(pre+[y,e])  # prev & (x==y or x<y handled) -> e when x==y
                prev=e if prev is None else e
        pass
    return V,cl
def sat(N,a,b,s):
    V,cl=cnf(N,a,b,s); f='fm.cnf'
    open(f,'w').write(f'p cnf {len(V)} {len(cl)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
    return subprocess.run([CAD,'-q',f],capture_output=True,text=True).returncode==10
if len(sys.argv)>1 and sys.argv[1]=='--dump':   # --dump N a,b,s file.cnf
    N=int(sys.argv[2]); a,b,s=map(int,sys.argv[3].split(',')); V,cl=cnf(N,a,b,s)
    open(sys.argv[4],'w').write(f'p cnf {len(V)} {len(cl)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
    print(len(V),'vars',len(cl),'clauses'); sys.exit()
for a,b,s in [tuple(map(int,x.split(','))) for x in sys.argv[1:]]:
    N=4; t=time.time()
    while sat(N+1,a,b,s): N+=1
    print(f'F(cup<{a}, cap<{b}, pair-sum<{s}) = {N}   ({time.time()-t:.1f}s)',flush=True)
