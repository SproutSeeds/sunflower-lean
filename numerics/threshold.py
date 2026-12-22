"""Exact enclosures for the four sufficient thresholds in THRESHOLDS.md."""
from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("requires Python assertions")


def bracket(y, scale):
    """Round a rational outward, avoiding large powers of long denominators."""
    a = (y*scale)//1
    return Q(a, scale), Q(a+1, scale)


def neglog(y):
    """Bound -log(y) for y in (0,1) by the atanh series with a geometric tail."""
    assert 0 < y < 1
    w = (1-y)/(1+y)
    lo = 2*sum(w**(2*i+1)/(2*i+1) for i in range(100))
    return lo, lo + 2*w**201/(201*(1-w*w))


def ex(x):
    """All terms are positive. From term 36 onward the ratio is at most x/37."""
    assert 0 < x < 4
    a = sum(x**i/factorial(i) for i in range(36))
    return a, a + x**36/factorial(36)/(1-x/37)


# z = 1/sqrt(27), q = 1-2z, G = sqrt(3q).
S = 10**36
zl = Q(isqrt(S*S//27), S)
zu = zl + Q(1, S)
assert 0 < 27*zl*zl < 1 < 27*zu*zu
ql, qu = 1-2*zu, 1-2*zl
gu = Q(isqrt((3*qu*S*S)//1)+1, S)
assert gu > 0 and gu*gu > 3*qu
Lq, Uq = neglog(qu)[0], neglog(ql)[1]
Lz, Uz = neglog(zu)[0], neglog(zl)[1]
tail = Q(1, 10**10)
assert Q(17, 20)**3 < ql and Q(3) * Q(4, 3)**4 < (Q(95, 100)*Q(37, 20))**4
assert 2 * Q(95, 100)**1000 + 6*Q(3, 5)**1000 < tail
assert (2-Q(17,20))/(1+Q(17,20))**2 < Q(3, 5)**2
assert Q(3, 10) < zl/qu < zu/ql < Q(8, 25)

rows = [(391200, 462000, '1.21', 4, 1, 6),
        (12050000, 13100000, '1.17', 7, 2, 19),
        (3944000000, 4000000000, '1.15', 17, 5, 96),
        (746*10**29, 10**32, '1.14302', 1018085, 300233, 1401918)]


def ceiling(x, places=12):
    unit = 10**places
    c = (x*unit)//1+1
    assert x < Q(c, unit)
    return f'{c//unit}.{c%unit:0{places}d}'


for n, plain, target, h, b, t0 in rows:
    assert plain > n >= 1000 and h % 3 and 0 <= b <= h and t0 >= 2
    xl = bracket(h*Lq-b*Uz, 10**24)[0]
    xu = bracket(h*Uq-b*Lz, 10**24)[1]
    assert 0 < xl < xu
    by_residue = {}
    for t in (t0-1, t0, t0+1):
        w = 2 + Q(2*t*h, 3)
        assert 200*w <= n and 4*t*h <= n
        assert t*b+2+Q(3, 2) <= Q(3*n, 40)
        err = (8*w*w+49*w+21)/n
        assert 0 < err < 1
        # Upper numerator and lower denominator of the geometric mean factor.
        num = gu*ex(t*xu/3)[1]*(1-1/ex((t+1)*xu)[1])
        den = (t+1)*(1-1/ex(xl)[0])
        assert num > 0 and den > 0
        bound = num/den/(1-err)
        assert 0 < bound < 2
        direct = num/den/(1-err*n/plain)+tail
        assert direct < Q(target)
        by_residue[t*h % 3] = bound
        print(f'  T={t} residue={t*h % 3} layer={ceiling(bound)} direct_at_{plain}={ceiling(direct)}')
    assert set(by_residue) == {0, 1, 2}
    combined = ceiling(sum(by_residue.values())/3+tail)
    assert Q(combined) < Q(target)
    print(f'PASS n >= {n}, h={h}, b={b}, T0={t0}, multiplier < {combined} < {target}')
print('PASS exact rational comparisons for 12 choices, including residue averaging and both tails')
