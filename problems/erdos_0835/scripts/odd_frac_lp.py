"""Fractional symmetric colorings: does complement + forced colors + Steiner identities exclude a
symmetry of prime order q?  (note2.md, Section 2)

Reduction (proved in note2.md): if any H-type fractional solution exists, one exists in which all
f fixed colors have the same density x and all moved colors the same density; the moved-color
equations then hold automatically. So the program is: a function y = f*x on H-orbits ("types") of
k-sets with
   0 <= y <= 1,  y = 1 on g-invariant types,  y = 0 on types with |A cap g^j A| in {1, k-1},
   y(t) = y(t^c),   sum_t b(s,t) y(t) = f for every (k-1)-type s,
where b(s,t) is the number of k-supersets of type t of a (k-1)-set of type s, and H is the
centralizer (Z_q wr S_m) x S_e of g. A feasible y gives the fractional coloring
x_i(A) = y(type A)/f for fixed colors i, (1 - y(type A))/(q a) for moved colors, which satisfies
every pointwise Steiner equation, property P on every (k+1)-set, complement invariance,
g-equivariance and the forced zeros. A feasible point is re-solved and checked in exact rational
arithmetic.
Usage: python3 frac_lp.py k q m e a f [noC] [noF]
"""
import sys
NOEXACT = False
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial
from collections import Counter, defaultdict
import numpy as np
from scipy.optimize import linprog

def build(k, q, m, e):
    full = (1 << q) - 1
    canon = {}
    for mask in range(1 << q):
        canon[mask] = min(((mask << r) | (mask >> (q - r))) & full for r in range(q))
    reps = sorted(set(canon.values()))
    size = Counter(canon.values())
    pc = {r: bin(r).count("1") for r in reps}
    def types_of(n):
        out = []
        for combo in combinations_with_replacement(reps, m):
            ea = n - sum(pc[r] for r in combo)
            if 0 <= ea <= e:
                out.append((combo, ea))
        return out
    def card(t):
        combo, ea = t
        v = factorial(m)
        for r, mult in Counter(combo).items():
            v = v // factorial(mult) * size[r] ** mult
        return v * comb(e, ea)
    Tk, Tk1 = types_of(k), types_of(k - 1)
    i1 = {t: i for i, t in enumerate(Tk1)}
    ik = {t: i for i, t in enumerate(Tk)}
    a = defaultdict(int)
    for j, (combo, ea) in enumerate(Tk):
        if ea:
            a[(i1[(combo, ea - 1)], j)] += ea
        for pos, r in enumerate(combo):
            for bit in range(q):
                if r >> bit & 1:
                    nc = tuple(sorted(combo[:pos] + (canon[r & ~(1 << bit)],) + combo[pos + 1:]))
                    a[(i1[(nc, ea)], j)] += 1
    ck, ck1 = [card(t) for t in Tk], [card(t) for t in Tk1]
    b = {}
    for (s, t), v in a.items():
        num = v * ck[t]
        assert num % ck1[s] == 0
        b[(s, t)] = num // ck1[s]
    tot = defaultdict(int)
    for (s, t), v in b.items():
        tot[s] += v
    assert all(tot[s] == k + 1 for s in range(len(Tk1)))  # every (k-1)-set has k+1 supersets
    comp = [ik[(tuple(sorted(canon[full & ~r] for r in combo)), e - ea)] for combo, ea in Tk]
    inter = [{ea + sum(bin(r & (((r << j) | (r >> (q - j))) & full)).count("1") for r in combo)
              for j in range(1, q)} for combo, ea in Tk]
    inv = [all(r in (0, full) for r in combo) for combo, ea in Tk]
    return Tk, Tk1, b, comp, inter, inv

def solve(k, q, m, e, a, f, useC=True, useF=True):
    Tk, Tk1, b, comp, inter, inv = build(k, q, m, e)
    nt, ns = len(Tk), len(Tk1)
    lo, hi = [0.0] * nt, [1.0] * nt
    forced = {}
    for t in range(nt):
        if inv[t]:
            forced[t] = 1
        elif useF and (1 in inter[t] or (k - 1) in inter[t]):
            forced[t] = 0
    for t, v in forced.items():
        lo[t] = hi[t] = float(v)
    rows, rhs = [], []
    byrow = defaultdict(dict)
    for (s, t), v in b.items():
        byrow[s][t] = v
    for s in range(ns):
        rows.append(byrow[s]); rhs.append(f)
    if useC:
        for t in range(nt):
            if comp[t] > t:
                rows.append({t: 1, comp[t]: -1}); rhs.append(0)
    A = np.zeros((len(rows), nt))
    for i, d in enumerate(rows):
        for t, v in d.items():
            A[i, t] = v
    res = linprog(np.zeros(nt), A_eq=A, b_eq=np.array(rhs, float), bounds=list(zip(lo, hi)),
                  method="highs")
    info = dict(types=nt, forced0=sum(1 for v in forced.values() if v == 0),
                invariant=sum(inv), status=res.status)
    if res.status != 0:
        return info, None
    if NOEXACT:
        info["float_residual"] = float(np.abs(A @ res.x - np.array(rhs, float)).max())
        info["fractional_types"] = int(sum(1 for v in res.x if 1e-9 < v < 1 - 1e-9))
        return info, None
    # exact re-solve: variables at a bound are fixed, the others solved exactly
    y = res.x
    val = {}
    for t in range(nt):
        if t in forced:
            val[t] = Fraction(forced[t])
        elif y[t] < 1e-9:
            val[t] = Fraction(0)
        elif y[t] > 1 - 1e-9:
            val[t] = Fraction(1)
    free = [t for t in range(nt) if t not in val]
    R = []
    for d, r in zip(rows, rhs):
        row = [Fraction(d.get(t, 0)) for t in free]
        r = Fraction(r) - sum(Fraction(v) * val[t] for t, v in d.items() if t in val)
        R.append(row + [r])
    # Gaussian elimination; non-pivot columns get their LP value as a nearby rational
    piv, rr = [], 0
    for c in range(len(free)):
        p = next((i for i in range(rr, len(R)) if R[i][c] != 0), None)
        if p is None:
            continue
        R[rr], R[p] = R[p], R[rr]
        inv_p = 1 / R[rr][c]
        R[rr] = [x * inv_p for x in R[rr]]
        for i in range(len(R)):
            if i != rr and R[i][c] != 0:
                fac = R[i][c]
                R[i] = [x - fac * z for x, z in zip(R[i], R[rr])]
        piv.append(c); rr += 1
    assert all(R[i][-1] == 0 for i in range(rr, len(R))), "inconsistent exact system"
    nonpiv = [c for c in range(len(free)) if c not in piv]
    sol = {}
    for c in nonpiv:
        sol[c] = Fraction(y[free[c]]).limit_denominator(10 ** 6)
    for i, c in enumerate(piv):
        sol[c] = R[i][-1] - sum(R[i][d] * sol[d] for d in nonpiv)
    for c, t in enumerate(free):
        val[t] = sol[c]
    ok = all(0 <= val[t] <= 1 for t in range(nt))
    ok &= all(sum(Fraction(v) * val[t] for t, v in d.items()) == r for d, r in zip(rows, rhs))
    ok &= all(val[t] == forced[t] for t in forced)
    if useC:
        ok &= all(val[t] == val[comp[t]] for t in range(nt))
    info["exact_check"] = ok
    info["fractional_types"] = sum(1 for t in range(nt) if 0 < val[t] < 1)
    info["max_den"] = max(v.denominator for v in val.values())
    return info, val

if __name__ == "__main__":
    k, q, m, e, a, f = map(int, sys.argv[1:7])
    opts = sys.argv[7:]
    NOEXACT = "noexact" in opts
    info, val = solve(k, q, m, e, a, f, "noC" not in opts, "noF" not in opts)
    print(f"k={k} q={q} m={m} e={e} a={a} f={f} {' '.join(opts)}: {info}")
