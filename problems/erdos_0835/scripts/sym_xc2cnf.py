"""xc instance -> DIMACS (exactly one per primary item, at most one per secondary, pairwise AMO).
Optional symmetry breaking: force option index given as argv[3] (unit clause)."""
import sys
from itertools import combinations
lines = open(sys.argv[1]).read().split("\n")
npr, ns, no = map(int, lines[0].split())
occ = [[] for _ in range(npr + ns)]
for r in range(no):
    for it in map(int, lines[1 + r].split()[1:]):
        occ[it].append(r + 1)
cl = []
for i, o in enumerate(occ):
    if i < npr:
        cl.append(o)
    cl += [[-a, -b] for a, b in combinations(o, 2)]
for u in sys.argv[3:]:
    cl.append([int(u) + 1])
with open(sys.argv[2], "w") as f:
    f.write(f"p cnf {no} {len(cl)}\n")
    for c in cl:
        f.write(" ".join(map(str, c)) + " 0\n")
print(no, "vars", len(cl), "clauses")
