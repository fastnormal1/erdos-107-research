# Lemma check: for a signotope o on x-ordered points v<...; order W={w>v} by a <_v b iff o(v,a,b) (a<b) / not o(v,b,a) (b<a).
# Then r(a,b,c)=even(v,sorted) must be monotone (<=1 sign change) on every 4-tuple taken in <_v order.
import itertools, functools
allowed={(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
T=list(itertools.combinations(range(5),3)); tot=bad=0
for bits in itertools.product((0,1),repeat=10):
    o=dict(zip(T,bits))
    if any((o[(a,b,c)],o[(a,b,d)],o[(a,c,d)],o[(b,c,d)]) not in allowed for a,b,c,d in itertools.combinations(range(5),4)): continue
    tot+=1
    prec=lambda a,b: o[(0,a,b)] if a<b else 1-o[(0,b,a)]
    W=sorted([1,2,3,4],key=functools.cmp_to_key(lambda a,b: -1 if prec(a,b) else 1))
    assert all(prec(W[i],W[j]) for i in range(4) for j in range(i+1,4))   # transitive
    def r(*t):
        x,y,z=sorted(t); return 1-(o[(0,x,y)]^o[(0,x,z)]^o[(0,y,z)]^o[(x,y,z)])
    a,b,c,d=W
    if (r(a,b,c),r(a,b,d),r(a,c,d),r(b,c,d)) not in allowed: bad+=1
print('signotopes',tot,'non-monotone in angular order:',bad)
