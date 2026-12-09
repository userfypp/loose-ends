"""Checks for Theorem A of note.md: for k = 0 (mod 4) no involutory symmetry fixes exactly two points.

Argument: sigma has transpositions P_1..P_{k-1} and fixed points x, y; tau = matching {P_i} + {x,y}.
 (i)  every tau-transversal A = T+{x} has c(A^c) = c(A) and sigma A, A^c adjacent, so c(A) is moved;
 (ii) every union of k/2 tau-pairs is sigma-invariant, so its colour is fixed;
 (iii) Prop. 12.3 on a fixed class: T - (-1)^{k/2} I = (2^k - (-1)^{k/2} C(k,k/2))/(k+1), T = 0.
Checks:
 1. k = 2 (the only k with a coloring): all point involutions with 2 fixed points of the
    1-factorization of K_4: (i), (ii), and (iii) per class.
 2. S(3,4,8): T - I = 2 for all 105 perfect matchings (Prop. 12.3, k = 4).
 3. k = 0 mod 4, 4 <= k <= 400: (iii) with T = 0 forces I < 0 (contradiction).
 4. Negative control: k = 2 mod 4 gives I = (2^k + C)/(k+1) > 0 (no contradiction), as at k = 2.
"""
from itertools import combinations, permutations
from math import comb
from fractions import Fraction

# 1. k = 2
X = range(4)
match = [frozenset([frozenset({0, 1}), frozenset({2, 3})]),
         frozenset([frozenset({0, 2}), frozenset({1, 3})]),
         frozenset([frozenset({0, 3}), frozenset({1, 2})])]
col = {e: i for i, m in enumerate(match) for e in m}
for A in combinations(X, 3):
    assert len({col[frozenset(p)] for p in combinations(A, 2)}) == 3
n_checked = 0
for g in permutations(X):
    fixed = [x for x in X if g[x] == x]
    if any(g[g[x]] != x for x in X) or len(fixed) != 2:
        continue
    gam = {}
    for e, i in col.items():
        j = col[frozenset(g[t] for t in e)]
        assert gam.setdefault(i, j) == j
    x, y = fixed
    trans = [frozenset({u, g[u]}) for u in X if g[u] > u]
    tau = trans + [frozenset({x, y})]
    for i in range(3):
        if gam[i] != i:
            continue
        cls = [e for e in col if col[e] == i]
        T = sum(all(len(e & p) == 1 for p in tau) for e in cls)
        I = sum(all(len(e & p) in (0, 2) for p in tau) for e in cls)
        assert T == 0                                   # (i)
        assert T + I == Fraction(2**2 + comb(2, 1), 3)  # (iii), k/2 odd
    for e in col:                                       # (ii)
        if all(len(e & p) in (0, 2) for p in tau):
            assert gam[col[e]] == col[e]
    n_checked += 1
print("k=2: involutions with 2 fixed points checked:", n_checked)

# 2. S(3,4,8): affine geometry AG(3,2) planes
pts = range(8)
blocks = [frozenset(B) for B in combinations(pts, 4) if B[0] ^ B[1] ^ B[2] ^ B[3] == 0]
assert len(blocks) == 14
def matchings(s):
    if not s:
        yield []
        return
    a = s[0]
    for b in s[1:]:
        rest = [t for t in s if t not in (a, b)]
        for m in matchings(rest):
            yield [frozenset({a, b})] + m
cnt = 0
for M in matchings(list(pts)):
    T = sum(all(len(B & p) == 1 for p in M) for B in blocks)
    I = sum(all(len(B & p) in (0, 2) for p in M) for B in blocks)
    assert T - I == 2
    cnt += 1
assert cnt == 105
print("S(3,4,8): T - I = 2 for all", cnt, "matchings")

# 3./4. arithmetic
for k in range(2, 401, 2):
    C = comb(k, k // 2)
    s = (-1) ** (k // 2)
    rhs = Fraction(2**k - s * C, k + 1)
    I_forced = -rhs * s       # from T = 0: -s I = rhs
    if k % 4 == 0:
        assert I_forced < 0, k
    else:
        assert I_forced == Fraction(2**k + C, k + 1) > 0
print("k=0 mod 4, 4<=k<=400: fixed class would need I =", "-(2^k - C)/(k+1) < 0; k=16:",
      -Fraction(2**16 - comb(16, 8), 17))
print("all checks passed")
