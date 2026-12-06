"""Checks for Proposition 12.1 and Corollary 12.2 of ../research_notes.md.

Proposition 12.1: let S be an S(m-1, m, 2m+1), m odd, on Y = {oo} + P_1 + ... + P_m (pairs),
such that every set {oo} + (union of h = (m-1)/2 pairs) is a block (this holds when S is invariant
under an involution with fixed point oo and transpositions P_i). Then the number of blocks that
meet every pair in exactly one point is
        r(m) = (2^m - (-1)^h (m+1) C(m, h)) / (m+2),
which is negative for m = 1 (mod 4). The proof uses generating polynomials in a, b, c (pairs
missed, met once, contained) and the derivation D = a d/db + 2b d/dc, which removes one point.

This script checks
  1. for odd m <= 41, with sympy: the polynomials Phi, Psi of the proof satisfy D Phi = [L^m]_{m-2}
     and Phi + D Psi = [L^m]_{m-1} (L = a + 2b + c), Phi has coefficient C(m, h) at a^(h+1) c^h,
     and every coefficient agrees with the coefficient-by-coefficient recursion that shows
     uniqueness; the coefficient of b^m in Psi is r(m);
  2. r(m) < 0 exactly for m = 1 (mod 4), for odd 3 <= m <= 401;
  3. on the Fano plane (m = 3) with the pairs cut out by the lines through a point: the block
     counts by number of pairs met once agree with Phi and Psi, and r(3) = 4;
  4. on S(4, 5, 11) (supports of the weight-5 words of the ternary Golay code; m = 5): no point oo
     and pairing of the other 10 points has all ten sets oo + two pairs as blocks, as the
     proposition predicts;
  5. negative control: the formula with the sign of the second term reversed fails on the Fano
     plane and on the recursion.
Proposition 12.3 (any S(k-1, k, 2k), k even, any perfect matching M of the points):
        T - (-1)^(k/2) I = (2^k - (-1)^(k/2) C(k, k/2)) / (k+1),
T = blocks meeting every pair of M once, I = blocks that are unions of pairs of M. Checked
  6. symbolically: D q = 0, and Phi = [L^k]_k/(k+1) + u q^(k/2) solves D Phi = [L^k]_{k-1} for
     even k <= 40, with coefficients equal to the recursion started from an arbitrary value I;
  7. on S(3,4,8) (all 105 perfect matchings) and S(5,6,12) (extended ternary Golay code, all
     10395 perfect matchings); the identity with the sign of I reversed fails on both;
  8. Corollary 12.4: the lower bound (k+1) C(k,k/2) / (2^k + C(k,k/2)) on the number of fixed
     colors of a fixed-point-free involutory symmetry, for k = 2 (mod 4); it is 3 at k = 18.

Run: python3 odd_graph_involution.py   (about 30 seconds; needs sympy)
Expected: 'all checks passed'.
"""
from itertools import combinations, product
from math import comb
from fractions import Fraction

import sympy as sp

a, b, c = sp.symbols('a b c')


def weight_part(poly, w):
    """Part of weight w (b has weight 1, c weight 2) of a polynomial in a, b, c."""
    p = sp.Poly(sp.expand(poly), a, b, c)
    return sum((coef * a**i * b**j * c**l for (i, j, l), coef in p.terms() if j + 2 * l == w),
               sp.Integer(0))


def D(F):
    return sp.expand(a * sp.diff(F, b) + 2 * b * sp.diff(F, c))


def r_formula(m, sign=1):
    h = (m - 1) // 2
    return Fraction(2**m - sign * (-1)**h * (m + 1) * comb(m, h), m + 2)


def recursion(m):
    """Coefficients n_s of Phi and r_s of Psi, solved one coefficient at a time."""
    h, w = (m - 1) // 2, m - 1
    n = {0: Fraction(comb(m, h))}
    for s in range(1, w, 2):
        p = (w - 1 - s) // 2
        n[s + 1] = (comb(m, p) * comb(m - p, s) * 2**s - n[s - 1] * (w - s + 1)) / (s + 1)
    r = {-1: Fraction(0)}
    for s in range(0, m, 2):
        p = (m - 1 - s) // 2
        r[s + 1] = (comb(m, p) * comb(m - p, s) * 2**s - n.get(s, 0) - r[s - 1] * (m - s + 1)) / (s + 1)
    return n, {s: x for s, x in r.items() if s > 0}


def check_polynomials(m):
    h = (m - 1) // 2
    L = sp.expand((a + 2 * b + c)**m)
    t = sp.Rational((-1)**h * (m + 1) * comb(m, h), m + 2)
    q = b**2 - a * c
    Phi = sp.expand(weight_part(L, m - 1) / (m + 2) + t * a * q**h)
    Psi = sp.expand(weight_part(L, m) / (m + 2) - t * b * q**h)
    assert sp.expand(D(Phi) - weight_part(L, m - 2)) == 0
    assert sp.expand(Phi + D(Psi) - weight_part(L, m - 1)) == 0
    assert sp.Poly(Phi, a, b, c).coeff_monomial(a**(h + 1) * c**h) == comb(m, h)
    n, r = recursion(m)
    for s, x in n.items():
        d = (m - 1 - s) // 2
        assert sp.Poly(Phi, a, b, c).coeff_monomial(a**(m - s - d) * b**s * c**d) == sp.Rational(x.numerator, x.denominator)
    for s, x in r.items():
        d = (m - s) // 2
        assert sp.Poly(Psi, a, b, c).coeff_monomial(a**(m - s - d) * b**s * c**d) == sp.Rational(x.numerator, x.denominator)
    rm = sp.Poly(Psi, a, b, c).coeff_monomial(b**m)
    assert rm == sp.Rational(r_formula(m).numerator, r_formula(m).denominator) and r[m] == r_formula(m)


def profile(B, pairs):
    return sum(1 for P in pairs if len(set(P) & set(B)) == 1)


def fano():
    lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    inf, pairs = 0, [(1, 2), (3, 4), (5, 6)]
    n, r = recursion(3)
    phi = [tuple(x for x in B if x != inf) for B in lines if inf in B]
    psi = [B for B in lines if inf not in B]
    assert all(sum(1 for B in phi if profile(B, pairs) == s) == n.get(s, 0) for s in range(3))
    assert all(sum(1 for B in psi if profile(B, pairs) == s) == r.get(s, 0) for s in range(4))
    return sum(1 for B in psi if profile(B, pairs) == 3)


def s4511():
    """Supports of the weight-5 words of the [11, 6, 5] ternary Golay code (generator g(x))."""
    g = [-1, 0, 1, -1, 1, 1]                       # x^5 + x^4 - x^3 + x^2 - 1, low degree first
    rows = [[0] * i + g + [0] * (5 - i) for i in range(6)]
    supp = set()
    for coef in product(range(3), repeat=6):
        w = [sum(x * row[j] for x, row in zip(coef, rows)) % 3 for j in range(11)]
        s = tuple(j for j in range(11) if w[j])
        if len(s) == 5:
            supp.add(s)
    cnt = {}
    for B in supp:
        for T in combinations(B, 4):
            cnt[T] = cnt.get(T, 0) + 1
    assert len(supp) == 66 and len(cnt) == 330 and set(cnt.values()) == {1}   # an S(4,5,11)
    return supp


def s5612():
    """Supports of the weight-6 words of the extended [12, 6, 6] ternary Golay code."""
    g = [-1, 0, 1, -1, 1, 1]
    rows = [[0] * i + g + [0] * (5 - i) for i in range(6)]
    supp = set()
    for coef in product(range(3), repeat=6):
        w = [sum(x * row[j] for x, row in zip(coef, rows)) % 3 for j in range(11)]
        w.append(-sum(w) % 3)
        s = tuple(j for j in range(12) if w[j])
        if len(s) == 6:
            supp.add(s)
    cnt = {}
    for B in supp:
        for T in combinations(B, 5):
            cnt[T] = cnt.get(T, 0) + 1
    assert len(supp) == 132 and len(cnt) == 792 and set(cnt.values()) == {1}   # an S(5,6,12)
    return supp


def s348():
    lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    blocks = {tuple(sorted(l + (7,))) for l in lines} | {tuple(x for x in range(7) if x not in l) for l in lines}
    cnt = {}
    for B in blocks:
        for T in combinations(B, 3):
            cnt[T] = cnt.get(T, 0) + 1
    assert len(blocks) == 14 and len(cnt) == 56 and set(cnt.values()) == {1}    # an S(3,4,8)
    return blocks


def matching_values(blocks, v, sign=1):
    k = v // 2
    vals = set()
    for M in matchings(list(range(v))):
        T = sum(1 for B in blocks if all(len(set(P) & set(B)) == 1 for P in M))
        I = sum(1 for B in blocks if all(len(set(P) & set(B)) in (0, 2) for P in M))
        vals.add(T - sign * (-1)**(k // 2) * I)
    return vals


def identity_rhs(k):
    return Fraction(2**k - (-1)**(k // 2) * comb(k, k // 2), k + 1)


def check_matching_polynomials(k):
    L = sp.expand((a + 2 * b + c)**k)
    q = b**2 - a * c
    u = sp.Symbol('u')
    Phi = sp.expand(weight_part(L, k) / (k + 1) + u * q**(k // 2))
    assert D(q) == 0 and sp.expand(D(Phi) - weight_part(L, k - 1)) == 0
    for I in (0, 7):                     # recursion from an arbitrary number I of pair unions
        x = {0: Fraction(I)}
        for s in range(1, k, 2):
            d = (k - 1 - s) // 2
            x[s + 1] = (comb(k, d) * comb(k - d, s) * 2**s - x[s - 1] * (k - s + 1)) / (s + 1)
        uu = (sp.Rational(I) - sp.Rational(comb(k, k // 2), k + 1)) * (-1)**(k // 2)
        P = sp.Poly(Phi.subs(u, uu), a, b, c)
        for s_, val in x.items():
            d = (k - s_) // 2
            assert P.coeff_monomial(a**d * b**s_ * c**d) == sp.Rational(val.numerator, val.denominator)
        assert x[k] - (-1)**(k // 2) * I == identity_rhs(k)


def matchings(pts):
    if not pts:
        yield []
        return
    x = pts[0]
    for y in pts[1:]:
        rest = [z for z in pts if z not in (x, y)]
        for M in matchings(rest):
            yield [(x, y)] + M


if __name__ == '__main__':
    for m in range(3, 42, 2):
        check_polynomials(m)
    print('Phi, Psi checked for odd m <= 41; r(m) =', [str(r_formula(m)) for m in range(3, 14, 2)], '...')
    for m in range(3, 402, 2):
        assert (r_formula(m) < 0) == (m % 4 == 1)
    print('r(m) < 0 exactly for m = 1 (mod 4), odd m <= 401')
    assert fano() == r_formula(3) == 4
    print('Fano plane: block counts by profile agree; 4 transversal lines')
    S = s4511()
    found = 0
    for inf in range(11):
        blocks = {B for B in S if inf in B}
        for M in matchings([x for x in range(11) if x != inf]):
            if all(tuple(sorted((inf, *P, *Q))) in blocks for P, Q in combinations(M, 2)):
                found += 1
    assert found == 0
    print('S(4,5,11): no point and pairing with all oo + two pairs blocks (m = 5)')
    assert r_formula(3, sign=-1) != fano() and any(r_formula(m, -1) != recursion(m)[1][m] for m in (3, 5, 7))
    print('negative control: the formula with the wrong sign is contradicted')
    for k in range(2, 41, 2):
        check_matching_polynomials(k)
    print('Proposition 12.3: polynomials and recursion checked for even k <= 40')
    for blocks, v in ((s348(), 8), (s5612(), 12)):
        vals = matching_values(blocks, v)
        assert vals == {identity_rhs(v // 2)}
        assert len(matching_values(blocks, v, sign=-1)) > 1                 # negative control
        print(f'S({v//2-1},{v//2},{v}): T - (-1)^(k/2) I = {vals.pop()} for every perfect matching')
    bounds = {k: Fraction((k + 1) * comb(k, k // 2), 2**k + comb(k, k // 2)) for k in (18, 22, 30, 42, 46, 58)}
    fmin = {k: -(-x.numerator // x.denominator) for k, x in bounds.items()}
    assert fmin[18] == 3
    print('Corollary 12.4: fixed colors of a fixed-point-free involution at least', fmin)
    print('all checks passed')
