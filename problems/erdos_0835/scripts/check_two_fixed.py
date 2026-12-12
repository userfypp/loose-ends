"""Checks for note.md (two fixed points + complement => contradiction).

1. k = 2: the P(2) coloring; for every symmetry (g, gamma) with g an involution with exactly two
   fixed points x, y: every transversal of tau = g (x y) has a color moved by gamma, every union of
   k/2 pairs of tau has a fixed color, c((x y)B) = gamma(c(B)) for every transversal B, and
   Proposition 12.3 holds with T = 0, I = C(k, k/2) (k = 2 is the equality case k C = 2^k).
2. Proposition 12.3, T - (-1)^(k/2) I = (2^k - (-1)^(k/2) C(k,k/2))/(k+1), on every perfect
   matching of S(3,4,8) (k = 4) and S(5,6,12) (k = 6), built here from scratch; negative control
   with the wrong sign.
3. Arithmetic: for every even k with 4 <= k <= 1000 the values T = 0, I = C(k,k/2) (summed over
   f >= 1 fixed colors, f = 1 when k/2 is odd) violate Proposition 12.3; at k = 2 they satisfy it.
Usage: python3 check_two_fixed.py     (standard library only, a few seconds)
"""
from itertools import combinations, permutations
from math import comb
from fractions import Fraction

def perfect_matchings(pts):
    pts = list(pts)
    if not pts:
        yield []
        return
    a = pts[0]
    for i in range(1, len(pts)):
        b = pts[i]
        rest = pts[1:i] + pts[i + 1:]
        for m in perfect_matchings(rest):
            yield [(a, b)] + m

def TI(blocks, matching):
    T = I = 0
    for B in blocks:
        s = sum(1 for (a, b) in matching if (a in B) != (b in B))
        if s == len(matching):
            T += 1
        if s == 0:
            I += 1
    return T, I

def rhs(k):
    e = (-1) ** (k // 2)
    return Fraction(2 ** k - e * comb(k, k // 2), k + 1)

# ---------- 1. k = 2 ----------
k = 2
X = range(4)
ksets = [frozenset(s) for s in combinations(X, 2)]
match_classes = [{frozenset({0, 1}), frozenset({2, 3})}, {frozenset({0, 2}), frozenset({1, 3})},
                 {frozenset({0, 3}), frozenset({1, 2})}]
col = {A: i for i, cl in enumerate(match_classes) for A in cl}
for K in combinations(X, 3):  # P(2)
    assert {col[A] for A in ksets if A <= set(K)} == {0, 1, 2}
nsym = n2 = 0
for g in permutations(X):
    gam = {}
    ok = True
    for A in ksets:
        gA = frozenset(g[a] for a in A)
        if gam.setdefault(col[A], col[gA]) != col[gA]:
            ok = False
    if not ok:
        continue
    nsym += 1
    if any(g[g[a]] != a for a in X):
        continue
    fixed = [a for a in X if g[a] == a]
    if len(fixed) != 2:
        continue
    n2 += 1
    x, y = fixed
    tau = {a: (g[a] if a not in (x, y) else (y if a == x else x)) for a in X}
    pairs = sorted({tuple(sorted((a, tau[a]))) for a in X})
    for B in ksets:
        s = sum(1 for (a, b) in pairs if (a in B) != (b in B))
        if s == k:  # transversal
            assert gam[col[B]] != col[B]
            sw = frozenset({x: y, y: x}.get(a, a) for a in B)
            assert col[sw] == gam[col[B]]
        if s == 0:
            assert gam[col[B]] == col[B]
    fixedcols = [i for i in range(3) if gam[i] == i]
    assert len(fixedcols) == 1
    i0 = fixedcols[0]
    T, I = TI([B for B in ksets if col[B] == i0], pairs)
    assert (T, I) == (0, comb(k, k // 2)) and T - (-1) ** (k // 2) * I == rhs(k)
print(f"k=2: {nsym} symmetries, {n2} involutions with two fixed points, all checks pass")

# ---------- 2. Proposition 12.3 on S(3,4,8) and S(5,6,12) ----------
S348 = [frozenset(B) for B in combinations(range(8), 4) if B[0] ^ B[1] ^ B[2] ^ B[3] == 0]
assert len(S348) == 14
for U in combinations(range(8), 3):
    assert sum(1 for B in S348 if set(U) <= B) == 1

INF = 11
def mob(a, b, c, d, x):  # x -> (a x + b)/(c x + d) on PG(1,11)
    if x == INF:
        return INF if c == 0 else a * pow(c, -1, 11) % 11
    num, den = (a * x + b) % 11, (c * x + d) % 11
    return INF if den == 0 else num * pow(den, -1, 11) % 11
squares = {x * x % 11 for x in range(1, 11)}
psl = [(a, b, c, d) for a in range(11) for b in range(11) for c in range(11) for d in range(11)
       if (a * d - b * c) % 11 == 1]
S5612 = None
for base in ({INF, 1, 3, 4, 5, 9}, {0, 1, 3, 4, 5, 9}, {INF, 0, 1, 3, 4, 9}):
    orb = {frozenset(mob(*m, x) for x in base) for m in psl}
    if len(orb) == 132 and all(sum(1 for B in orb if set(U) <= B) == 1
                               for U in combinations(range(12), 5)):
        S5612 = list(orb)
        break
assert S5612 is not None
for kk, S in ((4, S348), (6, S5612)):
    n = bad = 0
    for M in perfect_matchings(range(2 * kk)):
        T, I = TI(S, M)
        n += 1
        assert T - (-1) ** (kk // 2) * I == rhs(kk)
        if T + (-1) ** (kk // 2) * I != rhs(kk):  # wrong sign: must fail somewhere
            bad += 1
    assert bad > 0
    print(f"k={kk}: Proposition 12.3 holds on all {n} perfect matchings; wrong sign fails on {bad}")

# ---------- 3. arithmetic ----------
for kk in range(4, 1001, 2):
    C, e = comb(kk, kk // 2), (-1) ** (kk // 2)
    fs = [1] if e == -1 else range(1, kk + 2)
    for f in fs:  # sum of Prop 12.3 over f fixed colors with sum T = 0, sum I = C
        assert -e * C != f * rhs(kk)
    # control: the value T = (2^k + kC)/(k+1) of Corollary 12.5 (T >= 0 only) is consistent for k = 0 mod 4
    if e == 1:
        assert Fraction(2 ** kk + kk * C, kk + 1) - C == rhs(kk)
C = comb(2, 1)
assert -(-1) * C == 1 * rhs(2)
print("arithmetic: T = 0, I = C(k,k/2) contradicts Proposition 12.3 for every even 4 <= k <= 1000; "
      "consistent at k = 2")
