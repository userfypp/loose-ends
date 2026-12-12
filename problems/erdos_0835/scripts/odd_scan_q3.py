"""Scan: q = 3, e = 2 fixed points, m = (2k-2)/3 three-cycles, f = 2 fixed colors, for even
k = 1 (mod 3). Prints t_k - t_{k-1} and the feasibility of the fractional program of frac_lp
(with and without complement / forced zeros), floating point (exact check for small k)."""
import sys
import odd_frac_lp as frac_lp
frac_lp.NOEXACT = False
for k in range(4, int(sys.argv[1]) + 1, 6):
    m = (2 * k - 2) // 3
    a = (k - 1) // 3
    Tk, Tk1, *_ = frac_lp.build(k, 3, m, 2)
    frac_lp.NOEXACT = k > 40
    i1, _ = frac_lp.solve(k, 3, m, 2, a, 2)
    print(k, "free dim", len(Tk) - len(Tk1), "full:", i1.get("status"), i1.get("exact_check"),
          "forced0", i1["forced0"], flush=True)
