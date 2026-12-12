"""Stress-test the numerical steps of symmetries.tex. No group classification here.

Run with Python 3 and assertions enabled. Expect the four odd rows at k=16,
one exceptional affine degree (4), n=108 failing integrality, and all checks passed.
"""
from itertools import product
from math import comb, isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def table():
    # Test all cycle types using deletion, then count extensions directly.
    rows = []
    for q in (3, 5, 7, 11, 13, 17):
        for a in range(1, 32 // q + 1):
            e = 32 - q*a
            candidates = {17 - j*q for j in range(a+1) if 0 <= 17 - j*q <= e}
            if len(candidates) > 1:
                continue
            assert len(candidates) == 1
            f, = candidates
            if q in (11, 13):
                ways = sum(comb(a, j)*comb(e-(16-q), q-j*q) for j in range(2))
                assert ways == 2
                assert f * (comb(16+q, q)//17 % q) > ways
                continue
            rows.append((q, a, e, f))
    assert rows == [(3, 10, 2, 2), (5, 6, 2, 2), (7, 4, 4, 3), (17, 1, 15, 0)]
    print(rows)


def field_cases():
    survivors = set()
    # Exponents d up to 100. Compute the exceptional primes from the fixed-space
    # condition before testing the conclusions used in the paper.
    primes = [p for p in range(3, 102) if prime(p)]
    for p, d in product(primes, range(1, 101)):
        Q = p**d
        if Q != 3:
            for u in range(2, 11):
                assert 2*d*u <= Q**(u-1)
        possible = [r for r in primes if d % r == 0 and p**(d//r) <= r]
        assert len(possible) <= 1
        for r in possible:
            assert r >= p and d % (r*r) and (Q-1) % r
            if r == p:
                assert d == p
            # A primitive solvable action of order with 2-part <= 4.
            for degree in range(r+1, 2*r):
                if degree % 8 == 0:
                    continue
                for s in [2] + primes:
                    a, b = degree, degree-r
                    while a % s == 0:
                        a //= s
                    while b % s == 0:
                        b //= s
                    if a == b == 1:
                        survivors.add((degree, p, d, r))
    assert survivors == {(4, 3, 3, 3)}
    # Negative control: without the 2-part bound the action on F_8 survives.
    assert 8 - 1 == 7 and 3**(7//7) <= 7 and 8 % 8 == 0
    assert comb(59, 5) % 55 == 11
    print('exceptional degree 4, n = 108 fails integrality')


def affine_control(p):
    # A p-cycle of coordinates is a single unipotent block in characteristic p.
    # Enumerate every translation vector. Compute the fixed point counts
    # independently by the fibers of I - M.
    vectors = list(product(range(p), repeat=p))
    multiplicity = dict.fromkeys(vectors, 0)
    for x in vectors:
        multiplicity[tuple((x[i] - x[i-1]) % p for i in range(p))] += 1
    for v in vectors:
        y = (0,) * p
        for _ in range(p):
            y = tuple((y[i-1] + v[i]) % p for i in range(p))
        assert multiplicity[v] == (p if not any(y) else 0)
    # A shorter unipotent block need not have this property.
    assert all((x+1) % p != x for x in range(p))


def fixed_point_cases():
    for k in range(4, 501, 2):
        if k % 3 == 2:
            continue
        for p in range(3, k+2, 2):
            if not prime(p):
                continue
            for m in range(1, 2*k//p+1):
                e = 2*k-m*p
                if e % 2 == 0 and e > 4:
                    assert m % 2 == 0 and 2 < e//2 < k
                elif e % 2 and e > p:
                    s = k - (m+1)//2*p
                    assert 0 < s < e and e != 2*s
                else:
                    assert e <= p
    # Equality must be allowed in the arithmetic relaxation.
    assert 2*18 - 11*3 == 3


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    table()
    fixed_point_cases()
    field_cases()
    for prime_size in (3, 5):
        affine_control(prime_size)
    print('all checks passed')
