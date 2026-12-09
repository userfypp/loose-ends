"""Checks for Theorem C of note.md: at k = 18 no symmetry is a colour-fixing involution, so (with
Corollary 15.4(1)) the symmetry group has odd order.

Argument: sigma fixed-point-free with transpositions P_1..P_18, gamma = id, so every class C_i is
sigma-invariant and Theorem 6.1(3) holds per colour: for a sigma-invariant T (|T| = s <= 17),
#(sigma-invariant blocks of C_i containing T) = lambda_s (mod 2).  Fix J = 7 transpositions,
R = the other 11; edge vw of K_R gets colour c(J + P_v + P_w).  s = 16 (T = J + P_v): every colour
has even degree at v; s = 14 (T = J): every colour has an odd number of edges.  An even graph with
an odd number of edges has >= 3 edges, and 19 * 3 = 57 > 55 = C(11, 2).
Checks:
 1. lambda_14 = 385 (odd), lambda_16 = 10 (even) at k = 18; the counting contradiction.
 2. The per-colour congruence and the window structure on real designs: S(5,6,12) (k = 6) and
    S(3,4,8) (k = 4) with every fixed-point-free involutory automorphism: invariant blocks through
    each invariant T have the parity of lambda_s; window graphs have the predicted degree parities.
 3. Scan of the same window argument (r = 2: graph, r = 3: 3-graph, min weight by MILP) for
    k = 2 (mod 4), k+1 prime, k <= 200: which k it excludes.
"""
import sys, os
from itertools import combinations, product
from math import comb
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

def lam(k, s):
    assert comb(2 * k - s, k - s) % (k + 1) == 0
    return comb(2 * k - s, k - s) // (k + 1)

# 1.
k = 18
assert lam(k, 14) == 385 and lam(k, 16) == 10
assert 19 * 3 > comb(11, 2) == 55
print("k=18: lambda_14 =", lam(k, 14), "lambda_16 =", lam(k, 16), "; 19*3 =", 57, "> C(11,2) = 55")

# 2. real designs
def s5612():
    g = [-1, 0, 1, -1, 1, 1]
    rows = [[0] * i + g + [0] * (5 - i) for i in range(6)]
    supp = set()
    for coef in product(range(3), repeat=6):
        w = [sum(x * row[j] for x, row in zip(coef, rows)) % 3 for j in range(11)]
        w.append(-sum(w) % 3)
        s = tuple(j for j in range(12) if w[j])
        if len(s) == 6:
            supp.add(frozenset(s))
    assert len(supp) == 132
    return supp

def s348():
    return {frozenset(B) for B in combinations(range(8), 4) if B[0] ^ B[1] ^ B[2] ^ B[3] == 0}

def matchings(s):
    if not s:
        yield []; return
    a = s[0]
    for b in s[1:]:
        for m in matchings([t for t in s if t not in (a, b)]):
            yield [(a, b)] + m

def check_design(blocks, kk):
    n_inv = 0
    for M in matchings(list(range(2 * kk))):
        sg = {}
        for a, b in M: sg[a] = b; sg[b] = a
        if any(frozenset(sg[x] for x in B) not in blocks for B in blocks):
            continue
        n_inv += 1
        P = [frozenset(p) for p in M]
        inv = [B for B in blocks if all(len(B & p) in (0, 2) for p in P)]
        # Theorem 6.1(3) for one design: every union T of j pairs, j <= kk/2 - 1
        for j in range(kk // 2):
            for J in combinations(range(kk), j):
                T = frozenset().union(*[P[i] for i in J]) if J else frozenset()
                cnt = sum(T <= B for B in inv)
                assert (cnt - lam(kk, 2 * j)) % 2 == 0
        # window graphs: J of size kk/2 - 2, R the rest
        j0 = kk // 2 - 2
        for J in combinations(range(kk), j0):
            T = frozenset().union(*[P[i] for i in J]) if J else frozenset()
            R = [i for i in range(kk) if i not in J]
            E = [(v, w) for v, w in combinations(R, 2) if (T | P[v] | P[w]) in blocks]
            assert len(E) % 2 == lam(kk, 2 * j0) % 2
            for v in R:
                assert sum(v in e for e in E) % 2 == lam(kk, 2 * j0 + 2) % 2
    return n_inv

print("S(3,4,8): fpf involutory automorphisms checked:", check_design(s348(), 4))
print("S(5,6,12): fpf involutory automorphisms checked:", check_design(s5612(), 6))

# 3. window scan
def min_weight(n, r, res):
    """min |chi|, chi on r-subsets of [n], sum_{U >= S} chi(U) = res[|S|] (mod 2) for |S| < r."""
    U = list(combinations(range(n), r))
    rows = []
    for t in range(r):
        for S in combinations(range(n), t):
            rows.append(([i for i, u in enumerate(U) if set(S) <= set(u)], res[t]))
    nv = len(U) + len(rows)
    A = np.zeros((len(rows), nv))
    for i, (cols, b) in enumerate(rows):
        A[i, cols] = 1; A[i, len(U) + i] = -2
    bvec = np.array([b for _, b in rows], float)
    c = np.concatenate([np.ones(len(U)), np.zeros(len(rows))])
    sol = milp(c, constraints=LinearConstraint(A, bvec, bvec), integrality=np.ones(nv),
               bounds=Bounds([0] * len(U) + [-10**6] * len(rows), [1] * len(U) + [10**6] * len(rows)))
    return round(sol.fun) if sol.status == 0 else None

isprime = lambda n: n > 1 and all(n % d for d in range(2, int(n**0.5) + 1))
excl = []
for kk in range(6, 201, 4):           # k = 2 mod 4
    if not isprime(kk + 1):
        continue
    for r in (1, 2, 3):
        n = kk // 2 + r
        res = [lam(kk, kk - 2 * (r - t)) % 2 for t in range(r)]
        if res[0] == 0:
            continue                  # a colour may avoid the window
        w = min_weight(n, r, res) if r > 1 else 1
        if (kk + 1) * w > comb(n, r):
            excl.append((kk, r, w, comb(n, r)))
print("k = 2 mod 4, k+1 prime, k <= 200, windows r <= 3 that exclude a colour-fixing involution:", excl)
assert any(e[0] == 18 and e[1] == 2 for e in excl)
print("all checks passed")
