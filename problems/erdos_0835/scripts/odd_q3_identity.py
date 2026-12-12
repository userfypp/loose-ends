"""q = 3 with e = 2 fixed points (k = 4 mod 6): the H-invariant balanced space is one-dimensional,
spanned by phi (normalized phi(invariant type) = 1). For one color class, n(t) = |t| (1/(k+1) + u phi(t)).
A g-fixed color avoids the forced types (|A cap gA| = k-1), which fixes u and hence the number I of
g-invariant blocks of the class. Exact (Fractions). Usage: python3 q3_identity.py k ..."""
import sys
from fractions import Fraction
from math import comb
import frac_lp, exact_q3

for k in map(int, sys.argv[1:]):
    m = (2 * k - 2) // 3
    Tk, Tk1, b, comp, inter, inv = frac_lp.build(k, 3, m, 2)
    # phi: solve sum_t b(s,t) z(t) = 0, z(inv) = 1, via the exact solver with f = 0 and rhs 1 on inv
    Tk_, y, *_ = exact_q3.solve_exact(k, 3, m, 2, 0)
    phi = y
    forced = [t for t in range(len(Tk)) if (k - 1) in inter[t]]
    ti = [t for t in range(len(Tk)) if inv[t]][0]
    # |t| for the invariant type: (k-1)/3 of the m cycles and one of the 2 fixed points
    Iall = comb(m, (k - 1) // 3) * 2
    us = {-Fraction(1, k + 1) / phi[t] for t in forced}
    assert len(us) == 1
    u = us.pop()
    # n(inv) = |inv| (1/(k+1) + u)
    I = Iall * (Fraction(1, k + 1) + u)
    print(f"k={k}: phi(forced)={[str(phi[t]) for t in forced]}, invariant k-sets {Iall}, "
          f"forced I per fixed class = {I} (= half: {I * 2 == Iall})")
