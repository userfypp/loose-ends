"""Proposition D scan: fixed-point-free prime-order types (q odd, q | k, h = k/q cycles in an invariant
k-set) that pass Theorem 6.1; at J = h-1 cycles the h+1 invariant extensions are shared by the f fixed
colours, each count = lambda_{k-q} (mod q).  Excluded if no such split exists, or if every count is
forced to be 1 (f = h+1: the cycles carry P(h)) and P(h) is known to fail.
Run with python3 -B (imports the repository's check_symmetry.py read-only)."""
import os, sys
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_symmetry import survivors, is_prime

lam = lambda k, s: comb(2 * k - s, k - s) // (k + 1)
def p_false(h):
    return h >= 3 and (h % 2 == 1 or not is_prime(h + 1) or h <= 9 or h in (10, 12))
def splits(f, total, r, q):
    # is there n_1..n_f >= 0, n_i = r mod q, sum = total ?
    base = f * r
    return total >= base and (total - base) % q == 0
for k in range(16, 201, 2):
    if not is_prime(k + 1):
        continue
    for (q, m, e, a, f) in survivors(k):
        if q == 2 or e != 0 or k % q:
            continue
        h = k // q
        r = lam(k, k - q) % q
        if not splits(f, h + 1, r, q):
            print(f"k={k}: type q={q} m={m} f={f}: no split of {h+1} extensions (r={r}) -> excluded")
        elif r == 1 and f == h + 1:
            print(f"k={k}: type q={q} m={m} f={f}: cycles carry P({h}) ->",
                  "excluded (P(%d) fails)" % h if p_false(h) else "P(%d) open" % h)
