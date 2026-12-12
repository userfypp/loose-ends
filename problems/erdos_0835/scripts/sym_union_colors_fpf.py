"""Per-colour congruences for a fixed-point-free symmetry of order q with m = 2k/q cycles.
Invariant k-sets = unions I of h = k/q cycles; their colours lie in the f fixed colours; c(I^c) = c(I).
Theorem 6.1(3) per colour i, T = J (j cycles): #{I >= J : c(I) = i} = lambda_{qj} (mod q).
usage: python3 union_colors_fpf.py q m k f
"""
import sys
from itertools import combinations
from math import comb
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

q, m, k, f = map(int, sys.argv[1:5])
h = k // q
assert h * q == k and 2 * h == m
lam = lambda s: comb(2 * k - s, k - s) // (k + 1)
U = [frozenset(I) for I in combinations(range(m), h)]
idx = {I: i for i, I in enumerate(U)}
n = len(U)
V = n * f                       # x[I, i]
cons_rows, lo, hi = [], [], []
tcount = 0
rows = []
for j in range(h):
    r = lam(q * j) % q
    for J in combinations(range(m), j):
        for i in range(f):
            rows.append((j, J, i, r))
nt = len(rows)
A = np.zeros((nt + n + n * f, V + nt))
b = np.zeros(nt + n + n * f)
row = 0
for t, (j, J, i, r) in enumerate(rows):
    for I in U:
        if set(J) <= I:
            A[row, idx[I] * f + i] = 1
    A[row, V + t] = -q; b[row] = r; row += 1
for I in U:                     # one colour per union
    for i in range(f):
        A[row, idx[I] * f + i] = 1
    b[row] = 1; row += 1
for I in U:                     # complement
    Ic = frozenset(range(m)) - I
    for i in range(f):
        A[row, idx[I] * f + i] += 1; A[row, idx[Ic] * f + i] -= 1
        b[row] = 0; row += 1
print(f"q={q} m={m} k={k} f={f}: {n} unions, residues", [lam(q * j) % q for j in range(h)],
      "superset counts mod q", [comb(m - j, h - j) % q for j in range(h)])
res = milp(np.zeros(V + nt), constraints=LinearConstraint(A, b, b), integrality=np.ones(V + nt),
           bounds=Bounds([0] * V + [-10**4] * nt, [1] * V + [10**4] * nt), options={"time_limit": 900})
print("status", res.status, res.message)
if res.x is not None:
    x = np.round(res.x[:V]).astype(int).reshape(n, f)
    for (j, J, i, r) in rows:
        assert (sum(x[idx[I], i] for I in U if set(J) <= I) - r) % q == 0
    print("verified; colour sizes", x.sum(axis=0))
