"""Independent integer evaluation of Windows.blockLimit, with padding if needed.
No floating point, no reliance on split decisions in blocks.py.
"""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions are required")


def evaluate(n, max_size):
    fac = [1]
    for j in range(1, n+1):
        fac.append(j * fac[-1])
    total = active = 0
    for j in range(max_size+1):
        N = n-j
        h, c = (1, 0) if N < 1000 else (4, 1)
        t = (2 if N < 1000 else 5)
        while (N-t*h) % 3:
            t += 1
        k = (N-t*h)//3
        d = (isqrt(27*N*N)+2*N)//23
        assert 27*d*d <= (N+2*d)**2 and (N+2*d+2)**2 < 27*(d+1)**2
        u = min((d-t*c-1)//3, (j-t*c-2)//3)
        m = 3*u+t*c+2
        size = fac[n]//(fac[j]*fac[n-j])
        if min(k,u) < 0:
            # A choice m=j+1 always triggers the fallback.
            total += size
            continue
        assert 3*k+t*h == N and u+t*c <= m <= j
        num, den = 0, 1
        for ell in range(t+1):
            r = k+ell*h
            degree = u+ell*c
            a = fac[m]*fac[r]
            b = fac[degree]*fac[m+r-degree]
            num, den = num*b + a*den, den*b
        value = 3*size*num//((t+1)*den)
        total += min(size, value)
        active += value < size
    return total, active


def main():
    rho = Q(85044950643,10**11)
    assert 0 < rho < 1 and 27*(1-rho**3)**2 > 4
    for n, M, cap in [(1000,1000,123730376), (3000,3000,123060526),
                      (300,100,10419759), (3000,1000,3273366)]:
        total, active = evaluate(n,M)
        lower = (1+rho)**n if n == M else (Q(27,4)*rho*rho)**M
        assert total * 10**8 < lower * cap
        print(f'PASS n={n} M={M} all {M+1} layers, {active} strict, ratio < {cap}/10^8')
        print('Integer bound', total)


if __name__ == '__main__':
    main()
