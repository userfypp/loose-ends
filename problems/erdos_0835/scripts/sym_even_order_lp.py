"""Type LP for a symmetry h whose cycles all have the same even length L (m cycles, mL = 2k).

Complement lemma (note.md, Lemma B): if |hA ^ A^c| = 2 then c(A) is moved by gamma_h; if hA = A^c then
c(A) is fixed.  |hA ^ A^c| = sum over cycles of the number of i with [z_{i-1} in A] = [z_i in A].
Types: multisets of per-cycle classes of subsets of Z_L under the dihedral group D_L.
Variables: x = average type vector of a gamma_h-fixed class, y = average of a moved class.
Constraints: A x = R, A y = R (every (k-1)-set in one block, summed over each (k-1)-type),
x_tau = 0 for types with nc = 2, y_tau = 0 for nc = 0, f x + (19-f) y = all k-sets.
usage: python3 even_order_lp.py L m f1 f2 ...
"""
import sys
from itertools import product
from math import comb, factorial
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog

def classes(L):
    def canon(S):
        best = None
        for r in range(L):
            for s in (1, -1):
                img = frozenset((s * x + r) % L for x in S)
                key = tuple(sorted(img))
                if best is None or key < best:
                    best = key
        return best
    cl = {}
    for mask in range(1 << L):
        S = [i for i in range(L) if mask >> i & 1]
        cl.setdefault(canon(S), []).append(S)
    reps = sorted(cl, key=lambda t: (len(t), t))
    idx = {r: i for i, r in enumerate(reps)}
    size = [len(cl[r]) for r in reps]
    wt = [len(r) for r in reps]
    nc = []
    rem = []
    for r in reps:
        Sset = set(r)
        nc.append(sum(((i - 1) % L in Sset) == (i in Sset) for i in range(L)))
        d = defaultdict(int)
        for x in r:
            d[idx[canon([y for y in r if y != x])]] += 1
        rem.append(dict(d))
    return reps, size, wt, nc, rem

def types(ncl, m, wt, w):
    out = []
    def rec(i, left, cur, cw):
        if i == ncl - 1:
            if cw + left * wt[i] == w:
                out.append(tuple(cur + [left]))
            return
        for n in range(left + 1):
            if cw + n * wt[i] > w:
                break
            rec(i + 1, left - n, cur + [n], cw + n * wt[i])
    rec(0, m, [], 0)
    return out

def count(t, size, m):
    r = factorial(m)
    for n, s in zip(t, size):
        r = r // factorial(n) * 1
    # exact multinomial
    r = factorial(m)
    for n in t:
        r //= factorial(n)
    for n, s in zip(t, size):
        r *= s ** n
    return r

def build(L, m):
    k = m * L // 2
    reps, size, wt, nc, rem = classes(L)
    ncl = len(reps)
    K = types(ncl, m, wt, k)
    S = types(ncl, m, wt, k - 1)
    Sidx = {s: i for i, s in enumerate(S)}
    A = np.zeros((len(S), len(K)))
    for j, t in enumerate(K):
        for X in range(ncl):
            if t[X] == 0:
                continue
            for Y, c in rem[X].items():
                s = list(t); s[X] -= 1; s[Y] += 1
                A[Sidx[tuple(s)], j] += t[X] * c
    R = np.array([count(s, size, m) for s in S], dtype=float)
    Tot = np.array([count(t, size, m) for t in K], dtype=float)
    ncK = [sum(n * nc[X] for X, n in enumerate(t)) for t in K]
    return k, reps, K, A, R, Tot, ncK

if __name__ == "__main__":
    L, m = int(sys.argv[1]), int(sys.argv[2])
    k, reps, K, A, R, Tot, ncK = build(L, m)
    print(f"L={L} m={m} k={k}: {len(reps)} cycle classes, {len(K)} k-types, {A.shape[0]} (k-1)-types")
    assert np.allclose(A @ Tot, (k + 1) * R)
    alt = [j for j, v in enumerate(ncK) if v == 0]
    near = [j for j, v in enumerate(ncK) if v == 2]
    print("  #alt sets", sum(Tot[j] for j in alt), " #near sets", sum(Tot[j] for j in near))
    n = len(K)
    for f in map(int, sys.argv[3:]):
        g = k + 1 - f
        Aeq = np.block([[A, np.zeros_like(A)], [np.zeros_like(A), A], [f * np.eye(n), g * np.eye(n)]])
        beq = np.concatenate([R, R, Tot])
        bounds = [(0, 0) if (j in near) else (0, None) for j in range(n)] + \
                 [(0, 0) if (j in alt) else (0, None) for j in range(n)]
        # scale rows for numerics
        sc = np.maximum(np.abs(beq), 1.0)
        res = linprog(np.zeros(2 * n), A_eq=Aeq / sc[:, None], b_eq=beq / sc, bounds=bounds, method="highs")
        print(f"  f={f}: status {res.status} ({res.message[:40]})")
