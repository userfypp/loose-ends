"""Checks for note2.md.
1. Lemma 1: for a permutation h of 2k points whose cycles all have odd length (fixed points
   included), every k-set A has |A cap hA| >= c(h)/2, c(h) = number of cycles. Brute force over all
   such cycle types for 2k <= 14, with the minimum printed; negative control: cycle types with a
   2-cycle can go below.
2. The type data of frac_lp.build (supersets b(s,t), complement map, |A cap g^j A|) against brute
   force on explicit permutations, for several small (k, q, m, e).
3. Steiner identities by type on real designs: S(3,4,8) = AG(3,2) with an automorphism of order 3,
   S(5,6,12) with automorphisms of order 3 and 5 (PSL(2,11)): every class equation
   sum_t a(s,t) n(t) = |s| and n(t) = n(t^c) hold, and fixed colors... (designs only).
Usage: python3 check_odd.py
"""
from itertools import combinations
from collections import Counter, defaultdict
import odd_frac_lp as frac_lp

def partitions_odd(n, maxpart=None):
    if maxpart is None:
        maxpart = n if n % 2 else n - 1
    if n == 0:
        yield []
        return
    for p in range(min(n, maxpart), 0, -1):
        if p % 2:
            for rest in partitions_odd(n - p, p):
                yield [p] + rest

def perm_from_type(parts):
    h, start = {}, 0
    for p in parts:
        for i in range(p):
            h[start + i] = start + (i + 1) % p
        start += p
    return h

# 1. Lemma 1
for n2 in range(2, 15, 2):
    k = n2 // 2
    for parts in partitions_odd(n2):
        h = perm_from_type(parts)
        c = len(parts)
        mn = min(sum(1 for a in A if h[a] in A) for A in combinations(range(n2), k))
        assert mn >= c / 2, (parts, mn)
    # control: with a 2-cycle the bound fails for some type (e.g. k 2-cycles: transversal gives 0)
    h = perm_from_type([2] * k) if False else {i: i ^ 1 for i in range(n2)}
    assert min(sum(1 for a in A if h[a] in A) for A in combinations(range(n2), k)) == 0 < k / 2
print("Lemma 1: |A cap hA| >= c(h)/2 for every odd cycle type on 2k <= 14 points; control fails as it should")

# 2. type data against brute force
def typer(q, m, e):
    full = (1 << q) - 1
    canon = {mask: min(((mask << r) | (mask >> (q - r))) & full for r in range(q)) for mask in range(1 << q)}
    def ty(A):
        combo = []
        for c in range(m):
            mask = sum(1 << i for i in range(q) if c * q + i in A)
            combo.append(canon[mask])
        return (tuple(sorted(combo)), sum(1 for x in range(m * q, m * q + e) if x in A))
    g = {c * q + i: c * q + (i + 1) % q for c in range(m) for i in range(q)}
    g.update({x: x for x in range(m * q, m * q + e)})
    return ty, g

for (k, q, m, e) in [(4, 3, 2, 2), (6, 5, 2, 2), (6, 3, 4, 0), (8, 7, 2, 2), (8, 5, 3, 1), (8, 3, 4, 4), (7, 3, 4, 2)]:
    n = m * q + e
    assert n == 2 * k
    Tk, Tk1, b, comp, inter, inv = frac_lp.build(k, q, m, e)
    ty, g = typer(q, m, e)
    ik, i1 = {t: i for i, t in enumerate(Tk)}, {t: i for i, t in enumerate(Tk1)}
    seen = set()
    for U in combinations(range(n), k - 1):
        s = i1[ty(set(U))]
        if s in seen:
            continue
        seen.add(s)
        cnt = Counter(ik[ty(set(U) | {x})] for x in range(n) if x not in U)
        assert dict(cnt) == {t: v for (s2, t), v in b.items() if s2 == s}
    assert len(seen) == len(Tk1)
    seenk = set()
    for A in combinations(range(n), k):
        t = ik[ty(set(A))]
        if t in seenk:
            continue
        seenk.add(t)
        Ac = set(range(n)) - set(A)
        assert comp[t] == ik[ty(Ac)]
        gj, vals, B = dict(g), set(), set(A)
        for j in range(1, q):
            B = {g[x] for x in B}
            vals.add(len(B & set(A)))
        assert vals == inter[t]
        assert inv[t] == ({g[x] for x in A} == set(A))
    assert len(seenk) == len(Tk)
print("frac_lp.build: supersets, complements, intersections, invariance agree with brute force on 7 cases")

# 3. real designs
S348 = [frozenset(B) for B in combinations(range(8), 4) if B[0] ^ B[1] ^ B[2] ^ B[3] == 0]
INF = 11
def mob(a, b, c, d, x):
    if x == INF:
        return INF if c == 0 else a * pow(c, -1, 11) % 11
    num, den = (a * x + b) % 11, (c * x + d) % 11
    return INF if den == 0 else num * pow(den, -1, 11) % 11
psl = [(a, b, c, d) for a in range(11) for b in range(11) for c in range(11) for d in range(11) if (a * d - b * c) % 11 == 1]
S5612 = list({frozenset(mob(*mm, x) for x in {INF, 1, 3, 4, 5, 9}) for mm in psl})
assert len(S5612) == 132 and all(sum(1 for B in S5612 if set(U) <= B) == 1 for U in combinations(range(12), 5))

def cycles(perm, pts):
    seen, cyc = set(), []
    for x in pts:
        if x not in seen:
            c, y = [], x
            while y not in seen:
                seen.add(y); c.append(y); y = perm[y]
            cyc.append(c)
    return cyc

def check_design(S, perm, pts, k):
    assert {frozenset(perm[x] for x in B) for B in S} == set(S), "not an automorphism"
    cyc = cycles(perm, pts)
    long = [c for c in cyc if len(c) > 1]
    fixed = [c[0] for c in cyc if len(c) == 1]
    q, m, e = len(long[0]), len(long), len(fixed)
    relabel = {}
    for ci, c in enumerate(long):
        for i, x in enumerate(c):
            relabel[x] = ci * q + i
    for j, x in enumerate(fixed):
        relabel[x] = m * q + j
    Tk, Tk1, b, comp, inter, inv = frac_lp.build(k, q, m, e)
    ty, g = typer(q, m, e)
    ik, i1 = {t: i for i, t in enumerate(Tk)}, {t: i for i, t in enumerate(Tk1)}
    card = Counter(ik[ty(set(A))] for A in combinations(range(2 * k), k))
    card1 = Counter(i1[ty(set(U))] for U in combinations(range(2 * k), k - 1))
    nS = Counter(ik[ty({relabel[x] for x in B})] for B in S)
    for s in range(len(Tk1)):  # sum_t b(s,t) n(t)/|t| = 1
        tot = sum(__import__("fractions").Fraction(v * nS[t], card[t]) for (s2, t), v in b.items() if s2 == s)
        assert tot == 1
    assert all(nS[t] == nS[comp[t]] for t in range(len(Tk)))
    return q, m, e

pts8 = list(range(8))
A3 = {0: 0}
# x -> Mx over F_2^3 with M of order 3 (cyclic shift of coordinates)
for x in range(8):
    A3[x] = ((x << 1) & 7) | (x >> 2)
print("S(3,4,8), order 3:", check_design(S348, A3, pts8, 4))
pts12 = list(range(12))
o5 = {x: (3 * x) % 11 if x != INF else INF for x in pts12}
o3 = {x: mob(0, 10, 1, 1, x) for x in pts12}  # x -> -1/(x+1)
print("S(5,6,12), order 5:", check_design(S5612, o5, pts12, 6))
print("S(5,6,12), order 3:", check_design(S5612, o3, pts12, 6))
print("all checks passed")

# 4. P(2) coloring with a symmetry of order 3 (k = 2: c(g) = 2, the only case where Lemma 1 allows
#    |A cap gA| = 1): such A have colors moved by gamma, as Section 1 of note2.md predicts.
from itertools import permutations
ks = [frozenset(s) for s in combinations(range(4), 2)]
col = {}
for i, cl in enumerate(([{0, 1}, {2, 3}], [{0, 2}, {1, 3}], [{0, 3}, {1, 2}])):
    for s in cl:
        col[frozenset(s)] = i
n3 = 0
for g in permutations(range(4)):
    cyc = cycles(dict(enumerate(g)), range(4))
    if sorted(map(len, cyc)) != [1, 3]:
        continue
    gam = {col[A]: col[frozenset(g[a] for a in A)] for A in ks}
    for A in ks:
        gA = frozenset(g[a] for a in A)
        if len(A & gA) == 1:
            assert gam[col[A]] != col[A]
            n3 += 1
print(f"P(2): {n3} pairs (g of order 3, A with |A cap gA| = 1), all with moved colors")
