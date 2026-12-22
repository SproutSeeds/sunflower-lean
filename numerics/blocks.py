"""Exact integer and rational checks for the block inequality.

The test plan chooses a single feasible block size and number per layer.
Every layer uses exact integer floors. No optimization oracle is needed.
"""
from fractions import Fraction as Q
from math import comb, isqrt, lcm


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def parameters(outsiders):
    """Return (t,h,c,u) or None to request the trivial full layer."""
    if outsiders < 1000:
        t, h, c = (3, 4, 2)[outsiders % 3], 1, 0
    else:
        t, h, c = (6, 7, 5)[outsiders % 3], 4, 1
    d = (isqrt(27 * outsiders**2) + 2 * outsiders) // 23
    u = (d - t * c - 1) // 3
    if u < 0 or outsiders < t * h:
        return None
    return t, h, c, u


def factor(outsiders, t, h, c, u):
    """Multiplier on the complete layer, before taking its integer floor."""
    k, leftover = divmod(outsiders - t * h, 3)
    m = 3 * u + t * c + 2
    require(min(k, t, h, u, c) >= 0 and leftover == 0, 'infeasible split')
    require(m >= 0 and 0 <= u <= m and u + t * c <= m, 'bad thresholds')
    total = Q(0)
    for ell in range(t + 1):
        width, degree = m + k + ell * h, u + ell * c
        total += Q(comb(width, degree), comb(width, m))
    return 3 * total / (t + 1)


def layers(n, start, end):
    """Count all selected layers with the block estimate where feasible."""
    require(0 <= start <= end <= n, 'bad layer range')
    total, used = 0, 0
    size = comb(n, start)
    for j in range(start, end + 1):
        params = parameters(n - j)
        if params is None:
            total += size
        else:
            t, h, c, u = params
            m = 3 * u + t * c + 2
            if m <= j:
                total += min(size, (size * factor(n - j, *params)) // 1)
                used += 1
            else:
                total += size
        size = size * (n - j) // (j + 1)
    return total, used


def ceiling(q, places=8):
    """A displayed decimal upper endpoint, rounded strictly upwards."""
    a = (q.numerator * 10**places) // q.denominator + 1
    return f'{a // 10**places}.{a % 10**places:0{places}d}'


def check_indicator_tables():
    """For each first pair, the least third indicator suffices by monotonicity."""
    pairs = 0
    for t in range(4):
        n = 1 << t
        scale = lcm(*(comb(t, i) for i in range(t + 1)))
        costs = [scale // comb(t, j.bit_count()) for j in range(n)]
        tables = range(1 << n)
        zeros = [[j for j in range(n) if not (table >> j) & 1] for table in tables]
        scores = [sum(costs[j] for j in range(n) if (table >> j) & 1) for table in tables]
        for first in tables:
            for second in tables:
                forced = 0
                for a in zeros[first]:
                    for b in zeros[second]:
                        if not a & b:
                            forced |= 1 << ((n-1) ^ (a | b))
                require(scores[first] + scores[second] + scores[forced] >= (t+1)*scale,
                        'Lubell inequality failed')
                pairs += 1
    require(pairs == 65812, 'indicator table coverage')
    print(f'PASS {pairs} pairs with least admissible third indicator, 0 <= t <= 3')


def check():
    check_indicator_tables()
    lo, hi = Q(85044950643, 10**11), Q(85044950644, 10**11)
    require(0 < lo < hi < 1 and 27*(1-lo**3)**2 > 4 > 27*(1-hi**3)**2,
            'rho enclosure')
    log_lo = 2 * (Q(1,3) + Q(1,81) + Q(1,5*3**5))
    g_hi = Q(1359, 1000)
    require(3 * hi**3 < g_hi**2 and g_hi * 7 / (12 * log_lo) < Q(1144, 1000),
            'asymptotic coefficient')
    print('PASS coefficient 7 sqrt(3q) / (12 log 2) < 1.144')
    for n, cap in [(200, 124655132), (2000, 121850783)]:
        ratio = factor(n, *parameters(n)) / lo**n
        require(ratio < Q(cap, 10**8), 'layer example')
        print(f'PASS layer N={n}, ratio < {ceiling(ratio)}')
    for n, cap in [(1000, 123730376), (3000, 123060526)]:
        total, used = layers(n, 0, n)
        ratio = total / (1 + lo)**n
        require(ratio < Q(cap, 10**8), 'mixed example')
        print(f'PASS mixed n={n}, {used} block estimates, ratio < {ceiling(ratio)}')
    for rank, cap, multiple in [(100, 10419759, 106), (1000, 3273366, 337)]:
        first = (4 * rank + 4) // 5
        total, used = layers(3 * rank, first, rank)
        x, base = hi/2, Q(27, 4) * lo**2
        ratio = total / base**rank + x**(rank - first + 1)/(1-x)
        require(ratio < Q(cap, 10**8) and 1 + lo/8 > Q(multiple, 10)*Q(cap, 10**8),
                'rank example')
        print(f'PASS rank M={rank}, {used} block estimates, ratio < {ceiling(ratio)}')


if __name__ == '__main__':
    check()
