"""Per-colour invariant-block congruences on unions of cycles (note.md, Section 3).

Type: q-cycles C_1..C_m, two fixed points x, y, every invariant k-set = (union I of h cycles) + x or y.
chi(I) = [c(I + x) = alpha] (alpha, beta the two fixed colours; c(I+x) != c(I+y), both fixed).
Complement: chi(I^c) = 1 - chi(I).  Theorem 6.1(3) per colour, T = J + x (|J| = j):
   sum_{I >= J} chi(I) = lambda_{qj+1} (mod q).
Solved as a MILP (scipy/HiGHS).  usage: python3 union_colors.py q m k
"""
import sys
from itertools import combinations
from math import comb
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

q, m, k = map(int, sys.argv[1:4])
h = (k - 1) // q
assert h * q + 1 == k and 2 * h == m
lam = lambda s: comb(2 * k - s, k - s) // (k + 1)
U = [frozenset(I) for I in combinations(range(m), h)]
idx = {I: i for i, I in enumerate(U)}
rows, rhs = [], []
nT = 0
cols_t = []
for j in range(0, h):
    r = lam(q * j + 1) % q
    for J in combinations(range(m), j):
        J = set(J)
        row = np.zeros(len(U))
        for I in U:
            if J <= I:
                row[idx[I]] = 1
        rows.append(row); rhs.append(r); nT += 1
print(f"q={q} m={m} k={k}: {len(U)} unions, {nT} congruences;",
      "residues by j:", [lam(q * j + 1) % q for j in range(h)])
n = len(U)
A = np.zeros((nT + n, n + nT))
b = np.zeros(nT + n)
for i, (row, r) in enumerate(zip(rows, rhs)):
    A[i, :n] = row; A[i, n + i] = -q; b[i] = r
for I in U:  # antipodal
    Ic = frozenset(range(m)) - I
    i = nT + idx[I]
    A[i, idx[I]] += 1; A[i, idx[Ic]] += 1; b[i] = 1
res = milp(np.zeros(n + nT), constraints=LinearConstraint(A, b, b),
           integrality=np.ones(n + nT), bounds=Bounds([0] * n + [-1000] * nT, [1] * n + [1000] * nT),
           options={"time_limit": 600})
print("status", res.status, res.message)
if res.x is not None:
    chi = np.round(res.x[:n]).astype(int)
    # independent check
    for j in range(h):
        for J in combinations(range(m), j):
            s = sum(chi[idx[I]] for I in U if set(J) <= I)
            assert (s - lam(q * j + 1)) % q == 0
    for I in U:
        assert chi[idx[I]] + chi[idx[frozenset(range(m)) - I]] == 1
    print("solution verified; alpha-unions:", int(chi.sum()))
