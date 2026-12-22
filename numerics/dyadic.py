"""Second computation of THRESHOLDS.md by directed binary rounding, no logs."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("assertions required")

unit = 1 << 448


def up(a, b):
    return (a+b-1)//b


def mul(a, b, high=True):
    return up(a*b, unit) if high else a*b//unit


def pair_power(h,b,q,s,high):
    # q^h * sqrt(27)^b. Simultaneous halving avoids huge or tiny partial products.
    if not h and not b:
        return unit
    z = pair_power(h//2,b//2,q,s,high)
    z = mul(z,z,high)
    if h%2:
        z = mul(z,q,high)
    if b%2:
        z = mul(z,s,high)
    return z


def powers(y,k):
    # Upper bounds on y^k and 1+y+...+y^(k-1), including y near one.
    if k==0:
        return unit,0
    z,s = powers(y,k//2)
    w,t = mul(z,z),mul(s,unit+z)
    return (mul(w,y),t+w) if k%2 else (w,t)


def root_lower(a):
    lo,hi=0,unit
    assert 0 < a < unit
    while hi>lo+1:
        mid=(lo+hi)//2
        if mid**3 <= a*unit**2:
            lo=mid
        else:
            hi=mid
    assert lo**3 <= a*unit**2 < hi**3
    return lo


sl = isqrt(27*unit**2)
su = sl+1
ql = unit-up(2*unit**2,sl)
qu = unit-2*unit**2//su
g = isqrt(3*qu*unit)+1
assert ql > 0 and g*g > 3*qu*unit
assert Q(ql,unit) > Q(17,20)**3
assert 3*Q(4,3)**4 < (Q(19,20)*Q(37,20))**4
assert Q(23,20)/Q(37,20)**2 < Q(9,25)
allowance=Q(1,10**10)
assert 2*Q(19,20)**1000 + 6*Q(3,5)**1000 < allowance

for n,h,b,t0,ceiling in [(391200,4,1,6,121000), (12050000,7,2,19,117000),
                         (3944000000,17,5,96,115000), (746*10**29,1018085,300233,1401918,114302)]:
    yl = pair_power(h,b,ql,sl,False)
    yu = pair_power(h,b,qu,su,True)
    assert 0 < yl < yu < unit and n>=1000
    inv = up(unit**2,root_lower(yl))
    results = {}
    for t in range(t0-1,t0+2):
        root = powers(inv,t)[0]
        geom = powers(yu,t+1)[1]
        w = Q(2*t*h+6,3)
        e = (8*w**2+49*w+21)/n
        assert 0 < e < 1 and 200*w<=n and 4*t*h<=n
        assert t*b+Q(7,2)<=Q(3*n,40) and Q(unit,su-2*unit)>Q(3,10)
        results[t*h%3] = Q(g*root*geom,unit**3*(t+1))/(1-e)
    assert len(results)==3 and max(results.values())<2
    bound = sum(results.values())/3+allowance
    dec = (bound*10**12)//1+1
    assert bound<Q(dec,10**12)<Q(ceiling,10**5)
    print(f'PASS n >= {n} using sums of powers, upper {dec}/10^12')
print('PASS independent 448 bit dyadic threshold comparison')
