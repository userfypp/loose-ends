"""Checks for Section 14 of ../research_notes.md: fixed points of a symmetry carry a smaller coloring.

Let g be a symmetry of prime order q of a coloring with P(k): m q-cycles, e fixed points, and
on colors a q-cycles and f fixed colors. If s = k - i*q satisfies 1 <= s <= e - 1 for some
0 <= i <= m, Proposition 14.1 shows that i = a, e = 2s, and that the fixed points carry a
coloring with P(s). So s must be 1, 2 or an open candidate (s >= 16 with s+1 prime).

This script:
  1. runs over the types (q, m, e, a, f) that pass (C1)-(C3) of check_symmetry.py for every
     candidate 16 <= k <= 200, checks that i = a and e = 2s whenever 1 <= s <= e - 1 (as the
     proof derives from (C1)), and lists the types with a forbidden s;
  2. asserts that nothing changes at k = 16 and that at k = 18 exactly the type
     (5, 6, 6, 3, 4) goes (s = 3: a coloring with P(3) on the 6 fixed points);
  3. checks the key step on S(3,4,8): for every automorphism of prime order, every 3-set of
     fixed points lies in a block whose fourth point is fixed; as a negative control, the same
     property fails for some non-automorphism.
Run: python3 fixed_points.py   (a few seconds)
Expected: the removed types listed below and 'all checks passed'.
"""
from itertools import combinations, permutations

from check_symmetry import is_prime, survivors


def possible_p(s):
    """Is P(s) still possible? Known: P(1), P(2) hold; P(s) fails for odd s >= 3, for s+1
    composite (Ma-Tang), for 3 <= s <= 9, and for s = 10, 12 (paper.tex, from the
    nonexistence of S(4,5,15) and S(4,5,17)). Open: s >= 16 with s+1 prime."""
    return s in (1, 2) or (s >= 16 and is_prime(s + 1))


def forbidden(k, q, m, e, a, f):
    for i in range(m + 1):
        s = k - i * q
        if 1 <= s <= e - 1:
            assert i == a and e == 2 * s and f == s + 1, (k, q, m, e, a, f, i)
            if not possible_p(s):
                return s
    return None


def s348_control():
    pts = range(8)
    blocks = {frozenset(B) for B in combinations(pts, 4) if B[0] ^ B[1] ^ B[2] ^ B[3] == 0}
    tested = 0
    closed_nonaut = True
    for g in permutations(pts):
        fix = [x for x in pts if g[x] == x]
        closed = all(any(T <= B and all(g[x] == x for x in B) for B in blocks)
                     for T in map(frozenset, combinations(fix, 3)))
        aut = all(frozenset(g[x] for x in B) in blocks for B in blocks)
        if aut:
            assert closed
            tested += 1
        elif not closed:
            closed_nonaut = False
    assert not closed_nonaut                          # negative control
    return tested


if __name__ == '__main__':
    removed = {}
    for k in range(16, 201):
        if not is_prime(k + 1):
            continue
        for ty in survivors(k):
            s = forbidden(k, *ty)
            if s is not None:
                removed.setdefault(k, []).append((ty, s))
    for k, lst in removed.items():
        print(f'k = {k}:', ', '.join(f'{ty} (s = {s})' for ty, s in lst))
    assert 16 not in removed
    assert removed[18] == [((5, 6, 6, 3, 4), 3)]
    n = s348_control()
    print(f'S(3,4,8): fixed points closed under all {n} automorphisms; not for some non-automorphism')
    print('all checks passed')
