"""Exact solution of the fractional program for q = 3, e = 2, f = 2 (one free dimension).
Unknown y on types (y = 2 x, x = density of one fixed color, by the symmetrization of note2.md):
   sum_t b(s,t) y(t) = 2 for every (k-1)-type s,   y(invariant type) = 1.
This has a unique solution (checked: full rank). Prints whether y = 0 on the forced types
(|A cap gA| = k-1), y = y(complement), and min / max of y with the type where they occur.
Usage: python3 exact_q3.py k1 k2 ...   (k = 4 mod 6)"""
import sys
from fractions import Fraction
from collections import defaultdict
import odd_frac_lp as frac_lp

def solve_exact(k, q, m, e, f):
    Tk, Tk1, b, comp, inter, inv = frac_lp.build(k, q, m, e)
    nt = len(Tk)
    rows = defaultdict(dict)
    for (s, t), v in b.items():
        rows[s][t] = Fraction(v)
    eqs = [(rows[s], Fraction(f)) for s in range(len(Tk1))]
    for t in range(nt):
        if inv[t]:
            eqs.append(({t: Fraction(1)}, Fraction(1)))
    # sparse Gauss-Jordan
    pivrow = {}  # column -> (row dict, rhs)
    for d, r in eqs:
        d = dict(d)
        # reduce by existing pivots
        changed = True
        while True:
            cols = [c for c in d if c in pivrow]
            if not cols:
                break
            c = cols[0]
            pd, pr = pivrow[c]
            fac = d[c]
            for cc, vv in pd.items():
                nv = d.get(cc, 0) - fac * vv
                if nv == 0:
                    d.pop(cc, None)
                else:
                    d[cc] = nv
            r -= fac * pr
        if not d:
            assert r == 0, "inconsistent"
            continue
        c = min(d)
        inv_p = 1 / d[c]
        d = {cc: vv * inv_p for cc, vv in d.items()}
        r *= inv_p
        # eliminate c from existing pivot rows
        for c2, (pd, pr) in list(pivrow.items()):
            if c in pd:
                fac = pd[c]
                for cc, vv in d.items():
                    nv = pd.get(cc, 0) - fac * vv
                    if nv == 0:
                        pd.pop(cc, None)
                    else:
                        pd[cc] = nv
                pivrow[c2] = (pd, pr - fac * r)
        pivrow[c] = (d, r)
    assert len(pivrow) == nt, f"rank {len(pivrow)} < {nt}"
    y = [None] * nt
    for c, (d, r) in pivrow.items():
        assert list(d) == [c]
        y[c] = r
    return Tk, y, comp, inter, inv

if __name__ == "__main__":
    for k in map(int, sys.argv[1:]):
        m = (2 * k - 2) // 3
        Tk, y, comp, inter, inv = solve_exact(k, 3, m, 2, 2)
        forced = [t for t in range(len(Tk)) if (k - 1) in inter[t] or 1 in inter[t]]
        lo = min(range(len(Tk)), key=lambda t: y[t]); hi = max(range(len(Tk)), key=lambda t: y[t])
        def show(t):
            combo, ea = Tk[t]
            c = [combo.count(r) for r in (0, 1, 3, 7)]  # sizes 0,1,2,3 (canonical masks)
            return f"(n0,n1,n2,n3)={tuple(c)},e_A={ea}"
        print(f"k={k}: forced types y={[str(y[t]) for t in forced]}, complement-invariant "
              f"{all(y[t] == y[comp[t]] for t in range(len(Tk)))}, min y={float(y[lo]):.6g} at {show(lo)}, "
              f"max y={float(y[hi]):.6g} at {show(hi)}", flush=True)
