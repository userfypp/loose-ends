#!/usr/bin/env python3
"""Replay the k=16 unconditional and sequential denominator tables.

Expected unconditional bounds: 1, 1, 7, 21, 35, 70, 210.
Expected sequential bounds:    1, 1, 7,  3,  5, 10,   3.
Only uses the Python standard library.
"""
from functools import reduce
from math import comb, gcd, lcm, prod


def upper_bound(h):
    return lcm(*(gcd(comb(a - h, 7 - h), comb(a - h, 8 - h))
                 for a in range(7, 8 + h)))


def stage_bound(h):
    factors = [
        reduce(gcd, (comb(15 - u - t, h - u) for u in range(t, h)),
               comb(7 - t, h - t))
        for t in range(h + 1)
    ]
    return gcd(prod(factors), upper_bound(h))


def main():
    unconditional = [upper_bound(h) for h in range(7)]
    sequential = [stage_bound(h) for h in range(7)]
    assert unconditional == [1, 1, 7, 21, 35, 70, 210]
    assert sequential == [1, 1, 7, 3, 5, 10, 3]
    print("unconditional:", unconditional)
    print("sequential:   ", sequential)


if __name__ == "__main__":
    main()
