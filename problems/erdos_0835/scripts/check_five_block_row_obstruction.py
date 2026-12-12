#!/usr/bin/env python3
"""Verify the five-block obstruction for the row containing {16,18,19}.

Expected output: five blocking sets covering the row's 17 options.
The analytic upper bound of four omissions per outside block is separate.
"""
from itertools import combinations


def orbit(block):
    return min(tuple(sorted((x + t) % 17 if x < 17 else x for x in block))
               for t in range(17))


def conflict(a, b):
    return len(a & b) >= 3 or orbit(a) == orbit(b)


def main():
    triple = frozenset((16, 18, 19))
    family = tuple(map(frozenset, (
        (0, 16, 17, 18), (1, 4, 18, 19), (3, 9, 18, 19),
        (6, 14, 18, 19), (11, 12, 18, 19),
    )))
    assert all(not conflict(a, b) for a, b in combinations(family, 2))
    assert all(not triple <= block for block in family)
    extensions = set(range(20)) - triple
    blocked = [{x for x in extensions if conflict(block, triple | {x})}
               for block in family]
    assert blocked == [{0, 17}, {1, 2, 4, 13}, {3, 5, 9, 10},
                       {6, 7, 8, 14}, {0, 11, 12, 15}]
    assert set.union(*blocked) == extensions
    assert extensions - set.union(*blocked[1:]) == {17}
    print(*(sorted(s) for s in blocked))


if __name__ == "__main__":
    main()
