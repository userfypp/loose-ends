#!/usr/bin/env python3
"""Check or search the cyclic middle seam of Erdős #835 at small primes.

Default: replay three small exact-cover controls with the standard library.
Optional: --prime 11 --conflicts 300000, using python-sat's CaDiCaL.
A conflict-budget timeout is UNKNOWN. A seam witness need not lift integrally.
"""
from argparse import ArgumentParser
from itertools import combinations


def model(p):
    m = (p - 1) // 2

    def subsets(n, k):
        return [sum(1 << x for x in s) for s in combinations(range(n), k)]

    def neighbors(sets, n):
        indices = {s: i for i, s in enumerate(sets)}
        ans = []
        for s in sets:
            missing = ((1 << n) - 1) ^ s
            ans.append([indices[missing ^ (1 << x)]
                        for x in range(n) if (missing >> x) & 1])
        return ans

    def representative(s):
        return min(((s << t) & ((1 << p) - 1)) | (s >> (p - t)) for t in range(p))

    moving, fixed = subsets(p, m), subsets(p - 2, m - 1)
    o, f = neighbors(moving, p), neighbors(fixed, p - 2)
    orbit = {s: i for i, s in enumerate(sorted(set(map(representative, moving))))}
    width, cells = len(fixed), len(moving) * len(fixed)
    columns = [
        [q * width + j for q in o[i]] + [i * width + h for h in f[j]]
        for i in range(len(moving)) for j in range(width)
    ]
    # KG(1,0) contributes its one loop, using disjointness of the empty set.
    columns.extend([] for _ in range(len(orbit) * width))
    for i, s in enumerate(moving):
        for j in range(width):
            columns[cells + orbit[representative(s)] * width + j].append(i * width + j)
    assert len(orbit) * p == len(moving)
    assert all(len(set(c)) == p for c in columns)
    return cells, columns


def enumerate_covers(cells, columns):
    masks = [sum(1 << x for x in c) for c in columns]
    incidence = [0] * cells
    conflicts = [0] * cells
    for j, c in enumerate(columns):
        for x in c:
            incidence[x] |= 1 << j
            conflicts[x] |= masks[j]
    count = nodes = 0

    def rec(options, remaining):
        nonlocal count, nodes
        nodes += 1
        if not remaining:
            count += 1
            return
        best = None
        while remaining:
            bit = remaining & -remaining
            allowed = masks[bit.bit_length() - 1] & options
            if not allowed:
                return
            if best is None or allowed.bit_count() < best.bit_count():
                best = allowed
                if best.bit_count() == 1:
                    break
            remaining ^= bit
        return best

    def search(options, remaining):
        best = rec(options, remaining)
        while best:
            bit = best & -best
            x = bit.bit_length() - 1
            search(options & ~conflicts[x], remaining & ~incidence[x])
            best ^= bit

    search((1 << cells) - 1, (1 << len(columns)) - 1)
    return count, nodes


def solve_sat(p, budget):
    from pysat.solvers import Cadical195
    cells, columns = model(p)
    with Cadical195() as solver:
        for col in columns:
            clause = [x + 1 for x in col]
            solver.add_clause(clause)
            for x, y in combinations(clause, 2):
                solver.add_clause([-x, -y])
        solver.conf_budget(budget)
        result = solver.solve_limited()
        print(p, cells, len(columns), {None: "UNKNOWN", False: "UNSAT", True: "SAT"}[result],
              solver.accum_stats(), flush=True)
        if result is True:
            support = {x - 1 for x in solver.get_model() if x > 0}
            assert all(len(support.intersection(col)) == 1 for col in columns)
            print("Checked seam support:", *sorted(support))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int)
    parser.add_argument("--conflicts", type=int, default=300000)
    args = parser.parse_args()
    if args.prime:
        if args.prime not in (3, 5, 7, 11, 13):
            parser.error("Choose a supported small prime (3, 5, 7, 11, 13).")
        solve_sat(args.prime, args.conflicts)
    else:
        for p, expected in ((3, 3), (5, 0), (7, 0)):
            n, cs = model(p)
            count, nodes = enumerate_covers(n, cs)
            assert count == expected
            print(f"p={p}: {n} cells, {len(cs)} columns, {count} covers, {nodes} nodes")
