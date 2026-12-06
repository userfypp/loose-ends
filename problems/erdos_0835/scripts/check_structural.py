"""Check structural identities for Erdős #835, not existence of new colorings.

Run: python3 check_structural.py
Expected: all assertions pass; invalid test variants are rejected.
"""
from itertools import combinations, product
from math import comb, isqrt


def subsets(items, size):
    return [frozenset(s) for s in combinations(items, size)]


def balanced(weights, n, k):
    return all(sum(w for b, w in weights.items() if u <= b) == 0
               for u in subsets(range(n), k - 1))


def check_identity(weights, n, k):
    assert balanced(weights, n, k)
    for a, wa in weights.items():
        if not wa:
            continue
        for size in range(k + 1):
            for t in subsets(sorted(a), size):
                total = sum(w for b, w in weights.items() if a & b == t)
                assert total == (-1) ** (k - size) * wa


def check_coloring():
    k = 2
    classes = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    all_blocks = subsets(range(4), 2)
    colors = {frozenset(b): i for i, cls in enumerate(classes) for b in cls}
    for i in range(3):
        # Multiply centered indicator by 3 to stay in integers.
        check_identity({b: 3 * (colors[b] == i) - 1 for b in all_blocks}, 4, k)
    for i, j in combinations(range(3), 2):
        check_identity({b: (colors[b] == i) - (colors[b] == j)
                        for b in all_blocks}, 4, k)
    bad = {b: 3 * (colors[b] == 0) - 1 for b in all_blocks}
    bad[frozenset((0, 1))] = -1
    assert not balanced(bad, 4, k)


def check_trades():
    for k in range(2, 7):
        weights = {frozenset(2 * i + bit for i, bit in enumerate(bits)):
                   (-1) ** sum(bits) for bits in product((0, 1), repeat=k)}
        check_identity(weights, 2 * k, k)
        bad = dict(weights)
        bad.pop(next(iter(bad)))
        assert not balanced(bad, 2 * k, k)


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def check_cycles():
    tested = 0
    for k in range(2, 101):
        for q in range(2, 2 * k + 1):
            if not prime(q):
                continue
            for m in range(1, 2 * k // q + 1):
                f = 2 * k - m * q
                # Independent enumeration of admissible full cycles and segment sizes.
                witness = any(0 <= k - a * q - r <= f
                              for a in range(m) for r in range(1, q))
                assert witness == (f > 0 or k % q != 0)
                if not witness:
                    assert q * m == 2 * k and k % q == 0
                    # Orbit congruence: if k+1 is prime, lambda is integral;
                    # every hypothetical color has the same number of extensions.
                    if prime(k + 1):
                        total = comb(k + q, q)
                        lam, rem = divmod(total, k + 1)
                        assert rem == 0
                        assert (lam % q == 0) == ((k // q + 1) % q == 0)
                tested += 1
    assert not any(prime(q) and 16 % q == 0 and (16 // q + 1) % q == 0
                   for q in range(2, 17))
    # Deliberately wrong rule q|k alone would allow q=2 at k=16.
    assert 16 % 2 == 0 and (16 // 2 + 1) % 2 != 0
    return tested


if __name__ == '__main__':
    check_coloring()
    check_trades()
    count = check_cycles()
    print(f'Passed balanced identities, negative controls and {count} cycle types.')
