"""Type-count programs for a symmetry g of prime order q of a coloring with P(k), with complement.

g has m q-cycles and e fixed points; its color permutation has a q-cycles and f fixed colors.
Types = orbits of H = (Z_q wr S_m) x S_e (the centralizer of g) on k-sets. For each color class
the counts n(type) satisfy, for every (k-1)-type s, sum_t a(s,t) n(t) = |s| (every (k-1)-set lies in
exactly one block). Added:
  P  sum over fixed colors + q * sum over color cycles = |t|   (classes of a color cycle are g-images)
  C  n(t) = n(t^c)                                            (complement, k even)
  F  fixed colors avoid types with |A cap g^j A| in {1, k-1}   (adjacent to g^j A or to (g^j A)^c)
  I  g-invariant types only in fixed colors
  M  fixed colors: n(t) = 0 mod q off invariant types, 0 mod 2q if moreover t = t^c;
     moved colors: n(t) even if t = t^c
Switches drop C/F/M to measure what each adds. Usage: python3 type_lp.py k q m e a f [opts]
"""
import sys
from itertools import combinations_with_replacement
from math import comb, factorial
from collections import Counter, defaultdict
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix

def necklaces(q):
    canon = {}
    for mask in range(1 << q):
        rots = [((mask << r) | (mask >> (q - r))) & ((1 << q) - 1) for r in range(q)]
        canon[mask] = min(rots)
    reps = sorted(set(canon.values()))
    size = Counter(canon.values())  # number of subsets in each class
    return canon, reps, size

def build(k, q, m, e):
    canon, reps, size = necklaces(q)
    pc = {r: bin(r).count("1") for r in reps}
    full = (1 << q) - 1
    def types_of(n):
        out = []
        for combo in combinations_with_replacement(reps, m):
            s = sum(pc[r] for r in combo)
            ea = n - s
            if 0 <= ea <= e:
                out.append((combo, ea))
        return out
    def card(t):
        combo, ea = t
        c = Counter(combo)
        v = factorial(m)
        for r, mult in c.items():
            v //= factorial(mult)
            v *= size[r] ** mult
        return v * comb(e, ea)
    Tk, Tk1 = types_of(k), types_of(k - 1)
    idx1 = {t: i for i, t in enumerate(Tk1)}
    A = defaultdict(int)  # (row s, col t) -> a(s,t)
    for j, (combo, ea) in enumerate(Tk):
        if ea > 0:
            A[(idx1[(combo, ea - 1)], j)] += ea
        for pos, r in enumerate(combo):
            for b in range(q):
                if r >> b & 1:
                    nr = canon[r & ~(1 << b)]
                    nc = tuple(sorted(combo[:pos] + (nr,) + combo[pos + 1:]))
                    A[(idx1[(nc, ea)], j)] += 1
    rhs = [card(s) for s in Tk1]
    comp = {}
    idxk = {t: i for i, t in enumerate(Tk)}
    for j, (combo, ea) in enumerate(Tk):
        cc = tuple(sorted(canon[full & ~r] for r in combo))
        comp[j] = idxk[(cc, e - ea)]
    inter = []  # for each type: set of |A cap g^j A|, j = 1..q-1
    for combo, ea in Tk:
        vals = set()
        for jj in range(1, q):
            vals.add(ea + sum(bin(r & (((r << jj) | (r >> (q - jj))) & full)).count("1") for r in combo))
        inter.append(vals)
    invariant = [all(r in (0, full) for r in combo) for combo, ea in Tk]
    return Tk, Tk1, A, rhs, [card(t) for t in Tk], comp, inter, invariant

def model(k, q, m, e, a, f, useC=True, useF=True, useM=True, integer=False):
    Tk, Tk1, A, rhs, cards, comp, inter, inv = build(k, q, m, e)
    nt, ns = len(Tk), len(Tk1)
    ncls = f + a
    nv = ncls * nt
    var = lambda c, t: c * nt + t
    rows, lo, hi = [], [], []
    def add(coefs, l, h):
        rows.append(coefs); lo.append(l); hi.append(h)
    for c in range(ncls):
        for s in range(ns):
            add({}, rhs[s], rhs[s])
        for (s, t), v in A.items():
            rows[len(rows) - ns + s][var(c, t)] = v
    for t in range(nt):
        d = {var(c, t): 1 for c in range(f)}
        d.update({var(c, t): q for c in range(f, ncls)})
        add(d, cards[t], cards[t])
    ub = np.array([float(cards[j % nt]) for j in range(nv)])
    for c in range(ncls):
        for t in range(nt):
            if useC and comp[t] > t:
                add({var(c, t): 1, var(c, comp[t]): -1}, 0, 0)
            if c >= f and inv[t]:
                ub[var(c, t)] = 0
            if c < f and useF and (1 in inter[t] or (k - 1) in inter[t]):
                ub[var(c, t)] = 0
    # integrality / congruences: write n = mod * z with z integer (only for the MILP)
    scale = np.ones(nv)
    if integer and useM:
        for c in range(ncls):
            for t in range(nt):
                selfc = useC and comp[t] == t
                if c < f and not inv[t]:
                    scale[var(c, t)] = 2 * q if selfc else q
                elif c >= f and selfc:
                    scale[var(c, t)] = 2
    M = lil_matrix((len(rows), nv))
    for i, d in enumerate(rows):
        for j, v in d.items():
            M[i, j] = v * scale[j]
    M = csr_matrix(M)
    ubs = ub / scale
    if integer:
        res = milp(np.zeros(nv), constraints=LinearConstraint(M, lo, hi), integrality=np.ones(nv),
                   bounds=Bounds(np.zeros(nv), ubs), options={"time_limit": 900})
        if res.x is None:
            return nt, res.status, res.message
        # exact check in integers of the rounded solution n = scale * z
        n = [int(round(res.x[j])) * int(scale[j]) for j in range(nv)]
        ok = all(0 <= n[j] <= cards[j % nt] for j in range(nv))
        ok &= all(n[j] == 0 for j in range(nv) if ub[j] == 0)
        for i, d in enumerate(rows):
            if sum(v * n[j] for j, v in d.items()) != lo[i]:
                ok = False
        return nt, res.status, f"{res.message}; exact integer check {'PASSED' if ok else 'FAILED'}"
    # LP in densities x = n / |t| (better conditioned): column scaling by |t|, row scaling by rhs
    cs = np.array([cards[j % nt] for j in range(nv)], float)
    D = M.multiply(cs.reshape(1, -1)).tocsr()
    rs = np.array([max(abs(v), 1) for v in lo], float)
    D = csr_matrix(D.multiply((1 / rs).reshape(-1, 1)))
    res = linprog(np.zeros(nv), A_eq=D, b_eq=np.array(lo, float) / rs,
                  bounds=list(zip([0] * nv, np.minimum(ubs, 1.0))), method="highs")
    if res.status == 0:
        x = res.x
        resid = np.abs(D @ x - np.array(lo, float) / rs).max()
        return nt, 0, f"feasible, max residual {resid:.2e}"
    return nt, res.status, res.message

if __name__ == "__main__":
    k, q, m, e, a, f = map(int, sys.argv[1:7])
    opts = sys.argv[7:]
    kw = dict(useC="noC" not in opts, useF="noF" not in opts, useM="noM" not in opts,
              integer="int" in opts)
    nt, st, msg = model(k, q, m, e, a, f, **kw)
    print(f"k={k} q={q} m={m} e={e} a={a} f={f} {kw} types={nt}: status {st} ({msg})")
