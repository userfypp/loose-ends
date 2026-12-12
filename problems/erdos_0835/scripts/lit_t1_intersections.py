"""T1: divisibility and block-intersection numbers at every level of a coloring with P(k).

A coloring with P(k) gives, for every t = 1..k-1 and every (k+1+t)-subset Y, a large set
LS(t, t+1, k+1+t) on Y (restriction, complemented inside Y; equivalently derivation).
For an S(t, t+1, v) (lambda = 1) and a (t+1)-set B, let n_m = #blocks B' with |B cap B'| = m.
Mendelsohn's equations sum_m C(m,s) n_m = C(t+1,s) lambda_s (s = 0..t) together with
n_{t+1} = eps (eps = 1 if B is a block, 0 if B lies in another class of the large set)
determine n_0..n_t uniquely (Moebius inversion).  We check integrality and nonnegativity.

Controls: k with k+1 composite must fail divisibility (Ma-Tang / Jorgensen Prop 4.5).
Usage: python3 t1_intersections.py
"""
from math import comb
from fractions import Fraction


def lam(v, t, s):
    # number of blocks of S(t,t+1,v) through an s-set
    return Fraction(comb(v - s, t - s), t + 1 - s)


def inter(v, t, eps):
    N = [comb(t + 1, s) * lam(v, t, s) for s in range(t + 1)] + [Fraction(eps)]
    return [sum((-1) ** (s - m) * comb(s, m) * N[s] for s in range(m, t + 2)) for m in range(t + 2)]


def check_k(k):
    p = k + 1
    div_fail = [t for t in range(1, k + 1) if comb(k + t, t - 1) % t]
    bad = []
    for t in range(1, k):
        v = p + t
        if any(lam(v, t, s).denominator != 1 for s in range(t + 1)):
            bad.append((t, 'lambda'))
            continue
        for eps in (1, 0):
            n = inter(v, t, eps)
            if any(x.denominator != 1 or x < 0 for x in n):
                bad.append((t, eps, [str(x) for x in n if x.denominator != 1 or x < 0][:3]))
    return div_fail, bad


if __name__ == '__main__':
    for k in list(range(3, 15)) + [16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60]:
        d, b = check_k(k)
        print(f"k={k:3d} k+1 {'prime' if all((k+1)%q for q in range(2,k+1)) else 'comp '}"
              f" MaTang-fail-t={d[:4]} intersection-failures={len(b)} first={b[:2]}")
