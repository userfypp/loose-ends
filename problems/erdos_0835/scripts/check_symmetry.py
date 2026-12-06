"""Necessary conditions on symmetries of a hypothetical coloring for Erdős #835.

A symmetry is a point permutation g of [2k] with c(gA) = gamma(c(A)) for some
color permutation gamma. For g of prime order q, write its cycle type as
m q-cycles and e fixed points, and gamma's as a q-cycles and f fixed colors.
Section 5 of ../research_notes.md proves that (q, m, e, a, f) must satisfy:

  (C1) every g-invariant (k+1)-set K has exactly a q-cycles of g;
  (C2) if gamma = 1, no k-set A has |A cap gA| = k-1 (Proposition 2);
  (C3) for every g-invariant s-set T (s < k), the number I(T) of g-invariant
       k-sets containing T satisfies I(T) = f*lambda_s (mod q) and
       I(T) >= f*(lambda_s mod q), where lambda_s = C(2k-s, k-s)/(k+1);
       if f = 0 there is no g-invariant k-set.

The script lists the surviving types for the candidate k, combines them into
the possible element orders for k = 16, and checks the conditions against the
symmetries of the k = 2 coloring and of S(3,4,8). It does not search for
colorings.

Run: python3 check_symmetry.py
Expected: the k = 16 table below, element orders
[1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 17], and 'all checks passed'.
"""
from itertools import combinations, permutations
from math import comb, gcd, isqrt, lcm


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def lam(k, s):
    v = comb(2 * k - s, k - s)
    assert v % (k + 1) == 0
    return v // (k + 1)


def segment_exists(k, q, m, e):
    """A k-set made of full cycles, fixed points and one proper segment."""
    return any(0 <= k - j * q - r <= e for j in range(m) for r in range(1, q))


def admissible(k, q, m, e, a, f, lam_fn=lam):
    if any(0 <= k + 1 - j * q <= e and j != a for j in range(m + 1)):
        return False                                        # (C1)
    if a == 0 and segment_exists(k, q, m, e):
        return False                                        # (C2)
    for jt in range(m + 1):                                 # (C3)
        for t in range(e + 1):
            s = jt * q + t
            if s > k - 1:
                continue
            inv = sum(comb(m - jt, j) * comb(e - t, k - s - j * q)
                      for j in range(m - jt + 1) if 0 <= k - s - j * q <= e - t)
            L = lam_fn(k, s)
            if f == 0:
                if inv:
                    return False
            elif (inv - f * L) % q or inv < f * (L % q):
                return False
    return True


def survivors(k, lam_fn=lam):
    p = k + 1
    out = []
    for q in range(2, 2 * k + 1):
        if not is_prime(q):
            continue
        for m in range(1, 2 * k // q + 1):
            e = 2 * k - m * q
            for a in range(p // q + 1):
                if admissible(k, q, m, e, a, p - a * q, lam_fn):
                    out.append((q, m, e, a, p - a * q))
    return out


def partitions(n, parts):
    parts = sorted(parts, reverse=True)

    def rec(n, i):
        if n == 0:
            yield {}
            return
        if i == len(parts):
            return
        d = parts[i]
        for c in range(n // d, -1, -1):
            for r in rec(n - c * d, i + 1):
                if c:
                    r = dict(r)
                    r[d] = c
                yield r
    yield from rec(n, 0)


def power_type(ctype, power, q):
    """(number of q-cycles, number of fixed points) of g**power."""
    m = e = 0
    for length, count in ctype.items():
        g = gcd(length, power)
        if length // g == 1:
            e += count * length
        else:
            assert length // g == q
            m += count * g
    return m, e


def element_orders(k, max_order):
    """Map n -> point cycle types of elements of order n having a joint
    (point, color) cycle type whose prime-order powers are all admissible;
    the color action is assumed faithful."""
    allowed = set(survivors(k))
    found = {1: {((1, 2 * k),)}}
    for n in range(2, max_order + 1):
        divs = [d for d in range(1, n + 1) if n % d == 0]
        primes = [q for q in divs if is_prime(q)]
        for pt in partitions(2 * k, divs):
            if lcm(*pt) != n:
                continue
            pts = [power_type(pt, n // q, q) for q in primes]
            for ct in partitions(k + 1, divs):
                if lcm(*ct) != n:
                    continue
                if all((q, m, e) + power_type(ct, n // q, q) in allowed
                       for (m, e), q in zip(pts, primes)):
                    found.setdefault(n, set()).add(tuple(sorted(pt.items())))
    return found


def cycle_type(perm):
    seen, t = set(), {}
    for i in range(len(perm)):
        if i not in seen:
            length, j = 0, i
            while j not in seen:
                seen.add(j)
                j = perm[j]
                length += 1
            t[length] = t.get(length, 0) + 1
    return t


def check_k2():
    """Every prime-order symmetry of the k = 2 coloring is admissible."""
    classes = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    col = {frozenset(b): i for i, cl in enumerate(classes) for b in cl}
    allowed = set(survivors(2))
    tested = 0
    for g in permutations(range(4)):
        gamma = {c: col[frozenset(g[x] for x in A)] for A, c in col.items()}
        t = cycle_type(g)
        q = lcm(*t)
        if q > 1 and is_prime(q):
            ct = cycle_type([gamma[i] for i in range(3)])
            assert (q, t.get(q, 0), t.get(1, 0), ct.get(q, 0), ct.get(1, 0)) in allowed
            tested += 1
    return tested


def check_s348(shift=0):
    """(C3) for one invariant design: S(3,4,8) and its automorphisms.
    With shift != 0 (wrong lambda) the check must fail."""
    k, pts = 4, range(8)
    blocks = [frozenset(B) for B in combinations(pts, 4) if B[0] ^ B[1] ^ B[2] ^ B[3] == 0]
    bset = set(blocks)
    tested = 0
    for g in permutations(pts):
        if any(frozenset(g[x] for x in B) not in bset for B in blocks):
            continue
        t = cycle_type(g)
        q = lcm(*t)
        if not is_prime(q):
            continue
        for s in range(k):
            for T in combinations(pts, s):
                T = frozenset(T)
                if frozenset(g[x] for x in T) != T:
                    continue
                inv = sum(1 for B in blocks if T <= B and frozenset(g[x] for x in B) == B)
                L = lam(k, s) + shift
                if (inv - L) % q or inv < L % q:
                    return False
                tested += 1
    return tested


if __name__ == '__main__':
    candidates = [k for k in range(16, 61) if is_prime(k + 1)]
    print('k = 16 admissible (q, m, e, a, f):')
    for row in survivors(16):
        print('  ', row)
    for k in candidates[1:]:
        primes = sorted({row[0] for row in survivors(k)})
        print(f'k = {k}: admissible prime orders {primes}')
    types = element_orders(16, 210)   # 210 = Landau's g(17) bounds orders in S_17
    orders = sorted(types)
    print('k = 16 possible element orders:', orders)
    assert orders == [1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 17]
    assert types[4] == {((4, 8),)}      # order 4: eight 4-cycles, used in Section 6
    print('k = 16 point types of elements of order 4:', types[4])
    assert {row[0] for row in survivors(16)} == {2, 3, 5, 7, 17}
    assert not any(row[3] == 0 for row in survivors(16))   # Proposition 2
    print('k = 2 symmetries checked:', check_k2())
    n = check_s348()
    print('S(3,4,8) (element, invariant set) pairs checked:', n)
    assert n and check_s348(shift=1) is False
    # Negative control: dropping (C3) lets q = 11, 13 through at k = 16.
    loose = survivors(16, lam_fn=lambda k, s: 0 if s else 1)
    assert {row[0] for row in loose} != {2, 3, 5, 7, 17}
    print('all checks passed')
