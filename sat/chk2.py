import itertools, collections
allowed={(0,0,0,0),(0,0,0,1),(1,1,1,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(1,0,0,0),(0,1,1,1)}
T=list(itertools.combinations(range(5),3)); cnt=collections.Counter()
for bits in itertools.product((0,1),repeat=10):
    o=dict(zip(T,bits))
    if any((o[(a,b,c)],o[(a,b,d)],o[(a,c,d)],o[(b,c,d)]) not in allowed for a,b,c,d in itertools.combinations(range(5),4)): continue
    r=lambda x,y,z: 1-((o[(0,x,y)]^o[(0,x,z)]^o[(0,y,z)]^o[(x,y,z)]))
    cnt[(r(1,2,3),r(1,2,4),r(1,3,4),r(2,3,4))]+=1
for p,c in sorted(cnt.items()): print(''.join(map(str,p)), c, '' if p in allowed else 'NON-MONOTONE')
