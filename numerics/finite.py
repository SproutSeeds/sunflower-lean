"""Independent finite checks. Integer lower enclosures, no decimal arithmetic."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from exhaustive import degree, flower, parts, powerset, size, subset

if not __debug__:
    raise RuntimeError("Do not use -O")

b = F(3169,5000)
zl,zh = F(192450089729,10**12),F(192450089730,10**12)
assert 27*zl*zl < 1 < 27*zh*zh
ql,qh = 1-2*zh,1-2*zl
T = (zl+b)/(1+b)
U = (1+b*zl)/(1+b)
assert (2*ql+T)**3 > 27*qh**2*F(4,5)**3
assert U**2*(2*ql+1)**3 > 27*qh**2*F(4,5)**3

# The one outside point example limits improvements that keep this
# score and require the local lower bound separately at each A,S.
Th = (zh+b)/(1+b)
assert F(124993,100000)**3 < 27*ql**2/(2*qh+Th)**3
assert 27*qh**2/(2*ql+T)**3 < F(124994,100000)**3
print("PASS tight scalar tests and one point multiplier in (1.24993, 1.24994)")

D = 10**15
@cache
def price_bound(N,m):
    """Upper integer enclosure of D times the normalization."""
    cube = qh**(2*N)*zh**m*D**3
    lo,hi = 0,D
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3 < cube: lo=mid
        else: hi=mid
    assert lo**3 < cube <= hi**3
    return hi

def charge(edges):
    if not edges: return 0
    hit=edges[0]
    for e in edges: hit &= e
    return 1 if hit else 3

def systems(xs,f=()):
    yield f
    for i,x in enumerate(xs):
        yield from systems([y for y in xs[i+1:] if x&y and not subset(x,y)],f+(x,))

cnt=sharp=0
for n in range(6):
    for f in systems(list(range(1,1<<n))):
        cnt+=1
        s=sum((1<<(n-size(r)))*charge([x for x in f if subset(x,r)]) for r in range(1<<n))
        assert 3*s<=3**n
        sharp+=int(3*s==3**n)
print("Residual counts",cnt,sharp)
assert (cnt,sharp)==(2746,30)
print("PASS 2746 minimal intersecting systems through 5 points, 30 equalities")

@cache
def slot(box,a,l):
    u=degree(tuple(x for x in box if size(x)>=size(a)),a)
    d=degree(tuple(x for x in box if size(x)<=size(a)),a)
    c=charge([x^a for x in box if x!=a and subset(a,x)])
    lower=int(D*ql**l*(zl**u+b*zl**d)/(1+b))
    return u,d,c,lower

groups=Counter()
families=rows=partitions=isolated=0
for n in range(5):
    g=(1<<n)-1
    v=range(1<<n)
    forbidden=[sum(1<<x for x in xyz) for xyz in combinations(v,3) if flower(xyz)]
    for mask in range(1<<(1<<n)):
        if any(subset(e,mask) for e in forbidden): continue
        fam=[x for x in v if mask>>x&1]
        families+=1
        for a in fam:
            for s in powerset(a):
                rows+=1
                m=size(a^s)
                outside=g^a
                N=size(outside)
                slots={r:slot(tuple(x for x in fam if subset(s,x) and subset(x,a|r)),a,N-size(r))
                       for r in powerset(outside)}
                P=price_bound(N,m)
                # Check the original uncorrected average directly too.
                assert 5*sum((1<<(N-size(r)))*y[3] for r,y in slots.items())>=4*3**N*P
                if not outside:
                    partitions+=1
                    isolated+=1
                    assert slots[0][2]==0 and 1000*slots[0][3]>=959*P
                    continue
                bit=outside&-outside
                for fixed in parts(outside^bit):
                    raw=cs=0
                    types=[]
                    for j in range(3):
                        partitions+=1
                        rs=[r|bit if i==j else r for i,r in enumerate(fixed)]
                        u,d,c,w=zip(*(slots[r] for r in rs))
                        e=sum(u)-m
                        assert sum(h>0 for h in c)<=1
                        if sum(c)<=1: assert e<=sum(c)
                        for k in range(3):
                            if sum(c)<=1 or c[k]==3:
                                assert e-u[k]+d[k]<=sum(c)-c[k]
                        types.append('AB'[1-e] if sum(c)==1 and e in (0,1) else 'E')
                        if types[-1]=='E':
                            # At equality an outward enclosure need not prove one.
                            # When all three weights equal the scale, compare
                            # exponents directly before introducing any rounding.
                            equal=all(3*(N-size(r))==2*N and 3*i==3*k==m
                                      for r,i,k in zip(rs,u,d))
                            if equal: assert 1000>=841-159*(sum(c)-1)
                            else: assert 1000*sum(w)>=3*(841-159*(sum(c)-1))*P
                        raw+=sum(w)
                        cs+=sum(c)
                    assert 1000*raw>=(7200-477*(cs-3))*P
                    groups[''.join(sorted(types))]+=1
assert (families,rows,partitions,sum(groups.values()))==(3764,101191,587455,185978)
assert 3*sum(groups.values())+isolated==partitions
print('PASS 65814 candidate families, 3764 eligible through 4 points')
print('PASS',rows,'point and lower endpoint choices,',partitions,'partitions')
print('PASS',sum(groups.values()),'groups and',isolated,'empty complements')
print('Group counts',sorted(groups.items()))
