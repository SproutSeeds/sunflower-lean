"""Exact upper estimates for the constants in Theorem B."""
if not __debug__:
    raise RuntimeError("Assertions required")
from fractions import Fraction as Q
from math import factorial
def up(x):
    return (sum(x**i/factorial(i) for i in range(25))
            + x**25/factorial(25)/(1-x/26))
root = Q(1732051,10**6)
assert root**2 > 3
for k,b,target in [(3,Q(43,20),Q(114302,100000)),
                   (4,Q(18,5),Q(115105,100000))]:
    g2 = 3-2/root if k==3 else Q(3)
    assert g2*(up(b/k)*(1-1/up(b))/b)**2 < target**2
g2 = 3-2/root
log2lo = 2*sum(Q(1,(2*i+1)*3**(2*i+1)) for i in range(3))
assert g2*(Q(7,12)/log2lo)**2 < Q(1144,1000)**2
u2 = Q(27,125)
lower = Q(46475,100000)
assert lower**2 < u2
assert up(Q(1))**2*u2*(1-Q(2,5)*lower) < Q(114,100)**2
print("PASS k=3 both choices, k=4, k>=5")
