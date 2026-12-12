"""Check the matching argument on S(k-1,k,2k), k=2,4,6.

Run with Python 3, without -O. Expect 3, 105, 10395 matchings and
2, 0, 0 involutions with two fixed points preserving the design.
Also test the arithmetic for descent and the order bound at k=16.
"""
from itertools import combinations, product
from math import comb, factorial
from collections import Counter


def design(k):
    if k == 2:
        return {3, 12}
    if k == 4:
        return {sum(1 << x for x in (a, b, c, d))
                for a, b, c, d in combinations(range(8), 4) if a ^ b ^ c ^ d == 0}
    # Extended ternary Golay code as in odd_graph_involution.py.
    blocks = set()
    for u in product(range(3), repeat=6):
        w = [0] * 11
        for i, t in enumerate(u):
            for j, a in enumerate((-1, 0, 1, -1, 1, 1)):
                w[i + j] += t * a
        w.append(-sum(w))
        b = sum(1 << j for j, a in enumerate(w) if a % 3)
        if b.bit_count() == 6:
            blocks.add(b)
    return blocks


def matchings(points):
    if not points:
        yield ()
        return
    a, *rest = points
    for i, b in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i + 1:]):
            yield (a | b,) + tail


def check(k):
    points = [1 << i for i in range(2*k)]
    blocks = design(k)
    cover = Counter(b ^ x for b in blocks for x in points if x & b)
    assert all(b.bit_count() == k for b in blocks)
    assert len(cover) == comb(2*k, k-1) and set(cover.values()) == {1}
    assert {sum(points) ^ b for b in blocks} == blocks
    assert all((a & b).bit_count() != 1 for a in blocks for b in blocks)
    sign = (-1)**(k//2)
    count = autos = 0
    values = set()
    for pairs in matchings(points):
        count += 1
        singles = {b: sum(bool(b & p) and b & p != p for p in pairs) for b in blocks}
        t, i = list(singles.values()).count(k), list(singles.values()).count(0)
        values.add((t, i))
        assert (k+1)*(t-sign*i) == 2**k-sign*comb(k, k//2)
        if k % 4 == 0:
            assert t > 0
        # Each involution occurs once, by completing its fixed pair.
        for fixed in pairs:
            def move(b):
                for pair in pairs:
                    if pair != fixed and b & pair and b & pair != pair:
                        b ^= pair
                return b
            assert all((b & move(b)).bit_count() == 1
                       for b, s in singles.items() if s == k)
            if all(move(b) in blocks for b in blocks):
                autos += 1
                assert t == 0 and i == comb(k, k//2)
    assert count == factorial(2*k) // (2**k * factorial(k))
    assert autos == (2 if k == 2 else 0)
    if k == 6:
        assert (0, 12) in values  # divisibility by four matters for positivity
    # Negative control: reverse the sign in the matching identity.
    assert any((k+1)*(t+sign*i) != 2**k+sign*comb(k, k//2) for t, i in values)
    print(k, count, autos, sorted(values))


def arithmetic():
    for k in range(4, 202, 2):
        central = comb(k, k//2)
        assert central < 2**k < k*central
        for t in range(1, k+1):
            e = 2*k-2*t
            counts = {k+1-2*j for j in range(t+1) if 0 <= k+1-2*j <= e}
            assert len(counts) != 1 or e == 2
    for q in (2, 3, 5, 7, 11, 13):
        for m in range(1, 101):
            L, rem = divmod(comb(q*(m+1), q-1), q)
            assert rem == 0 and L % q == (m+1) % q
    assert comb(21, 2)//3 == 70 and 70 % 3 == 1
    assert (comb(9, 2)//3) % 3 == 0  # cannot drop the residue test
    for q, f in [(3, 2), (5, 2), (7, 3)]:
        assert (17+(q*q-1)*f) % (q*q)
        assert (17-f) % (q*q)
    assert [d for d in range(1, 106) if 105 % d == 0 and d % 17 == 1] == [1, 35]
    print('arithmetic passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for size in (2, 4, 6):
        check(size)
    arithmetic()
