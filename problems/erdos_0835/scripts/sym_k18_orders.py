"""Element orders at k = 18 after Theorem C (no involution) and Proposition D (no type (3,12,0,a=4,f=7)).
Reuses survivors/element_orders from the repository scripts (read-only import; run with python3 -B)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from k18_symmetry import types, element_orders
t18 = types(18)
base = t18 - {(2, 18, 0, 9, 1), (5, 6, 6, 3, 4)}           # repo: Corollaries 10.4, 12.4, 14.2
base = {t for t in base if not (t[0] == 2 and t[4] != 19)}  # Theorem 15.2
print("repo types:", sorted(base))
o_repo = element_orders(18, base)
print("repo element orders:", sorted(o_repo))
noinv = {t for t in base if t[0] != 2}
o1 = element_orders(18, noinv)
print("without involutions (Theorem C):", sorted(o1))
noD = noinv - {(3, 12, 0, 4, 7)}
o2 = element_orders(18, noD)
print("and without (3,12,0,4,7) (Proposition D):", sorted(o2))
for n in sorted(o2):
    print(" ", n, o2[n])
