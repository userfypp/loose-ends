"""Cyclic large sets LS(t, t+1, v) with Z_P acting on P = v - t points and t fixed points.

If a coloring for Erdős #835 at k = 16 had a symmetry of order 17, then
(research_notes.md, Section 6) deriving it at 16 - r fixed points of that
symmetry gives, for each r, a cyclic large set LS(r-1, r, 16 + r): one Steiner
system S_0 on Z_17 + {r - 1 fixed points} that meets every Z_17-orbit of
r-sets exactly once, whose 17 translates partition all r-sets.

  python3 cyclic_large_set.py verify
      checks the certificate below: a cyclic LS(2,3,19) (r = 3), so the
      r = 3 level gives no obstruction. Expected: 'verified ... 57 blocks'.
      Also checks that a corrupted certificate is rejected.
  python3 cyclic_large_set.py emit t v P > instance.txt
      writes the exact-cover instance read by dlx.c (items: t-sets and
      Z_P-orbits of (t+1)-sets; options: (t+1)-sets). For t = 3, v = 20,
      P = 17 this is the cyclic LSQS(20) needed at r = 4; it is unsolved.
"""
import sys
from itertools import combinations

# Base STS(19) on Z_17 = {0..16} and fixed points 17, 18; found by dlx.c.
LSTS19 = [(0, 1, 2), (0, 3, 15), (0, 4, 12), (0, 5, 6), (0, 7, 8), (0, 10, 16), (0, 9, 11),
          (0, 13, 14), (0, 17, 18), (1, 12, 13), (2, 3, 9), (1, 3, 4), (4, 5, 7), (4, 9, 14),
          (2, 4, 16), (1, 7, 9), (5, 9, 10), (8, 9, 17), (9, 12, 16), (6, 9, 18), (9, 13, 15),
          (15, 16, 18), (3, 11, 12), (3, 5, 13), (6, 7, 14), (3, 6, 16), (3, 7, 17), (7, 12, 15),
          (2, 7, 18), (3, 8, 10), (3, 14, 18), (1, 6, 15), (5, 12, 18), (1, 10, 18), (4, 8, 18),
          (11, 13, 18), (1, 11, 17), (5, 8, 15), (1, 8, 16), (1, 5, 14), (2, 14, 15), (4, 6, 10),
          (4, 11, 15), (2, 8, 12), (2, 6, 11), (2, 5, 17), (2, 10, 13), (4, 13, 17), (5, 11, 16),
          (6, 8, 13), (6, 12, 17), (7, 10, 11), (7, 13, 16), (8, 11, 14), (10, 12, 14),
          (10, 15, 17), (14, 16, 17)]


def shift(S, s, P):
    return tuple(sorted((x + s) % P if x < P else x for x in S))


def is_cyclic_large_set(base, t, v, P):
    cnt = {}
    for B in base:
        for T in combinations(B, t):
            cnt[T] = cnt.get(T, 0) + 1
    if any(cnt.get(T, 0) != 1 for T in combinations(range(v), t)):
        return False                     # base is not an S(t, t+1, v)
    translates = {shift(B, s, P) for s in range(P) for B in base}
    return len(translates) == P * len(base) == sum(1 for _ in combinations(range(v), t + 1))


def emit(t, v, P):
    tsets = list(combinations(range(v), t))
    tid = {T: i for i, T in enumerate(tsets)}
    blocks = list(combinations(range(v), t + 1))
    orbit = {}
    for B in blocks:
        if B not in orbit:
            O = {shift(B, s, P) for s in range(P)}
            assert len(O) == P
            n = len(set(orbit.values()))
            for X in O:
                orbit[X] = n
    norb = len(set(orbit.values()))
    print(len(tsets) + norb, len(blocks))
    for B in blocks:
        items = [tid[T] for T in combinations(B, t)] + [len(tsets) + orbit[B]]
        print(len(items), *items)


if __name__ == '__main__':
    if sys.argv[1:2] == ['emit']:
        emit(*map(int, sys.argv[2:5]))
    else:
        assert is_cyclic_large_set(LSTS19, 2, 19, 17)
        bad = list(LSTS19)
        bad[1] = (0, 3, 14)
        assert not is_cyclic_large_set(bad, 2, 19, 17)
        print('verified cyclic LS(2,3,19) with Z_17 + 2 fixed points: base has',
              len(LSTS19), 'blocks; corrupted copy rejected')
