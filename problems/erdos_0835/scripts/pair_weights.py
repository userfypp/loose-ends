"""Weights for the double-counting proof of Proposition 12.1 (Section 12 of ../research_notes.md).

For odd m, the weights w1 (on even s <= m-1) and w2 (on odd s <= m-2) are the unique solutions of

    s*w1(s-1) + (m-s)*w1(s+1) = [s = m]          (s odd, s <= m),
    s*w2(s-1) + (m-1-s)*w2(s+1) = w1(s)          (s even, 2 <= s <= m-1),

and c0 = w1(0) - (m-1)*w2(1). The double count then gives (m+2) r(m) = 2^m - c0 (m+1) C(m, h),
h = (m-1)/2. The script computes the weights in exact arithmetic, checks c0 = (-1)^h and that
the double count reproduces the formula for r(m) for odd 3 <= m <= 101, and, with the argument
'lean', prints the tables used in ../lean/pair_count.lean (m = 17, 21, 29, 45). Negative
control: with the opposite sign of c0 the formula for r(m) is not reproduced.

Run: python3 pair_weights.py [lean]
Expected: 'all checks passed'.
"""
import sys
from fractions import Fraction as Fr
from math import comb


def weights(m):
    h = (m - 1) // 2
    w1 = {2 * h: Fr(1, m)}
    for j in range(h - 1, -1, -1):
        w1[2 * j] = -(2 * h - 2 * j) * w1[2 * j + 2] / (2 * j + 1)
    for s in range(1, m + 1, 2):
        assert s * w1[s - 1] + (m - s) * w1.get(s + 1, 0) == (1 if s == m else 0)
    w2 = {m - 2: w1[m - 1] / (m - 1)}
    for s in range(m - 3, 1, -2):
        w2[s - 1] = (w1[s] - (m - 1 - s) * w2[s + 1]) / s
    for s in range(2, m, 2):
        assert s * w2[s - 1] + (m - 1 - s) * w2.get(s + 1, 0) == w1[s]
    return w1, w2, w1[0] - (m - 1) * w2[1]


def r_formula(m):
    h = (m - 1) // 2
    return Fr(2 ** m - (-1) ** h * (m + 1) * comb(m, h), m + 2)


def lean_table(name, w):
    def q(x):
        return f"({x.numerator} : ℚ)" if x.denominator == 1 else \
            f"({x.numerator} / {x.denominator} : ℚ)"
    return "\n".join([f"def {name} : ℕ → ℚ"] + [f"  | {s} => {q(w[s])}" for s in sorted(w)]
                     + ["  | _ => 0"])


if __name__ == '__main__':
    for m in range(3, 102, 2):
        h = (m - 1) // 2
        w1, w2, c0 = weights(m)
        assert c0 == (-1) ** h
        assert (Fr(2 ** m) - c0 * (m + 1) * comb(m, h)) / (m + 2) == r_formula(m)
        assert (Fr(2 ** m) + c0 * (m + 1) * comb(m, h)) / (m + 2) != r_formula(m)  # control
    if sys.argv[1:] == ['lean']:
        for m in (17, 21, 29, 45):
            w1, w2, _ = weights(m)
            print(lean_table(f"w1_{m}", w1) + "\n\n" + lean_table(f"w2_{m}", w2) + "\n")
    print('all checks passed')
