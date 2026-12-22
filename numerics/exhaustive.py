"""Independent finite tests. Run python3 exhaustive.py. No third-party imports."""
from functools import cache
from itertools import combinations, product
from math import comb, prod
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O")
size = int.bit_count

def subset(a, b):
    return a & b == a

def flower(xs):
    return len({a & b for a, b in combinations(xs, 2)}) == 1

def powerset(mask):
    a = mask
    while True:
        yield a
        if not a:
            break
        a = (a-1) & mask

def parts(mask):
    for a in powerset(mask):
        for b in powerset(mask ^ a):
            yield a, b, mask ^ a ^ b

def reduce_column(v, basis):
    for k, w in basis.items():
        if v[k]:
            v = [w[k]*x - v[k]*y for x, y in zip(v, w)]
    return v

@cache
def degree(u, a):
    """First degree whose monomial columns span delta_a, integer elimination over Q."""
    assert a in u
    basis = {}
    target = [int(x == a) for x in u]
    union = 0
    for x in u:
        union |= x
    for j in sorted(powerset(union), key=size):
        col = reduce_column([int(subset(j, x)) for x in u], basis)
        if any(col):
            basis[next(i for i, v in enumerate(col) if v)] = col
            if not any(reduce_column(target, basis)):
                return size(j)
    raise AssertionError("No separator")

@cache
def slot(u, a):
    reverse = any(subset(a, x) and a != x for x in u)
    v = tuple(x for x in u if (size(x) <= size(a) if reverse else size(x) >= size(a)))
    return v, degree(v, a), (1 if reverse else 2)

@cache
def upper(u, d):
    # This implies the weighted upper bound for every real z in [0,1].
    for sign in (1, -1):
        ds = [degree(tuple(x for x in u if sign*size(x) >= sign*size(a)), a) for a in u]
        for j in range(d+1):
            assert sum(e <= j for e in ds) <= sum(comb(d,i) for i in range(j+1))
    for j in range(d+1):
        assert sum(slot(u,a)[2] for a in u if slot(u,a)[1] <= j) <= 3*sum(comb(d,i) for i in range(j+1))

@cache
def test_partition(a, s, us):
    vs, ds, ws = zip(*(slot(u,a) for u in us))
    assert prod(ws) >= 4
    assert sum(ds) <= size(a ^ s)
    for x,y,w in product(*vs):
        exactly_two = ((x & y) | (y & w) | (x & w)) & ~(x & y & w)
        nonzero = (exactly_two & (a ^ s)) == 0
        assert nonzero == (x == y == w == a)
    return (prod(ws) == 4, sum(ds) == size(a ^ s))

@cache
def lower(m, r, slots):
    # Cubed version of the averaged local bound, all rational at t=1/2.
    t = Q(1,2)
    rho3 = 1 + t**3 - t
    lhs = sum((2*rho3)**outside*w*t**(3*e) for outside,e,w in slots)
    assert lhs**3 >= 4 * (27*rho3**2)**r * t**(3*m)

def audit(n):
    ground = (1<<n)-1
    universe = range(1<<n)
    forbidden = [sum(1 << x for x in xyz) for xyz in combinations(universe,3) if flower(xyz)]
    families = tests = bad = tight = intervals = averages = both = maximum = 0
    for mask in range(1 << len(universe)):
        if any(subset(edge, mask) for edge in forbidden):
            continue
        f = tuple(x for x in universe if (mask>>x)&1)
        families += 1
        maximum = max(maximum, len(f))
        boxes = {}
        for h in universe:
            fh = tuple(x for x in f if subset(x,h))
            for s in powerset(h):
                u = boxes[s,h] = tuple(x for x in fh if subset(s,x))
                intervals += 1
                upper(u,size(h ^ s))
        for a in f:
            r = ground ^ a
            for s in powerset(a):
                for rs in parts(r):
                    us = tuple(boxes[s,a|part] for part in rs)
                    b,q = test_partition(a,s,us)
                    tests += 1
                    bad += b
                    tight += q
                    both += b and q
                profile = tuple(sorted((size(r^part),*slot(boxes[s,a|part],a)[1:])
                                       for part in powerset(r)))
                lower(size(a ^ s),size(r),profile)
                averages += 1
    print(f"{n=} candidates={1<<len(universe)} {families=} {maximum=} {intervals=} {tests=} {bad=} {tight=} {both=} {averages=}", flush=True)
    return families, maximum

def negative_controls():
    # Trying to use the same orientation rule with four petals fails.
    # Ground bits a,c,d,g. Repeated empty set in the two downward slots.
    f = (0,1,3,5,8)
    assert not any(flower(xs) for xs in combinations(f,4))
    a, s, rs, xs = 1, 0, (2,4,0,8), (0,0,1,8)
    selections = [slot(tuple(x for x in f if subset(x, a|r)),a) for r in rs]
    assert all(x in v for x,(v,_,_) in zip(xs,selections))
    assert flower(xs) and len(set(xs)) > 1 and sum(bool(x&a) for x in xs) == 1
    # Omitting the descending cutoff fails already on a two-element chain.
    assert flower((0,0,1))
    print("PASS negative controls: four petals and all ascending")
    # Inequality (8) alone can be sharp. Three equal parts, S=A, trivial family.
    a, s, rs = 1,1,(2,4,8)
    assert len({(size(r), degree((a,),a)) for r in rs}) == 1
    print("PASS equality case for (8): singleton family with three equal slots")

def cross_check(n):
    # Independent backtracking with literal frozensets. A forbidden triple
    # has no coordinate belonging to exactly two members.
    universe = [frozenset(s) for j in range(n+1) for s in combinations(range(n),j)]
    def walk(chosen, start):
        yield tuple(chosen)
        for i in range(start, len(universe)):
            z = universe[i]
            if all(any((a in x)+(a in y)+(a in z)==2 for a in range(n))
                   for x,y in combinations(chosen,2)):
                yield from walk(chosen+[z], i+1)
    all_free = list(walk([],0))
    witness = max(all_free,key=len)
    print(f"second pass {n=} count={len(all_free)} maximum={len(witness)} witness={[sorted(x) for x in witness]}")
    return len(all_free),len(witness)

if __name__ == '__main__':
    counts = [audit(n) for n in range(5)]
    assert counts == [cross_check(n) for n in range(5)]
    negative_controls()
    print("PASS deterministic enumeration n=0 through 4")
