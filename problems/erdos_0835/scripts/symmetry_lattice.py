"""Linear obstructions modulo prime powers for derived large sets with a symmetry (Section 14).

A symmetry g of prime order q of a coloring with P(k), with m q-cycles, e fixed points, and
a q-cycles and f fixed colors, induces on the complement of any g-invariant (k-r)-set D a large
set LS(r-1, r, k+r) on which g acts with the same color permutation. We write it as a 0/1 linear
system with right-hand sides 1:
  x[O, c]  the g-orbit O of r-sets lies in the fixed color c;
  y[j, Q]  the r-set Q (in an orbit of size q) has the base color of color cycle j;
  part O   sum_c x[O,c] + sum_j sum_{Q in O} y[j,Q] = 1;
  fix c,T  sum_O x[O,c] #{Q in O : T in Q} = 1          (T a representative (r-1)-set);
  cyc j,T  sum_{Q > T} y[j,Q] = 1                        (every (r-1)-set T).
A coefficient 2 forces 0, and a constraint with one unknown left forces it to 1 (propagation).
Then we test whether the all-ones vector is in the row span over Z/p^a with span_mod.c.
'out' proves that no such large set exists; 'in' proves nothing.

Checks:
  1. span_mod against brute force on 400 random small matrices over Z/2, Z/3, Z/4, Z/8, Z/9;
  2. controls (single STS(v) with an involution fixing one point, Proposition 10.3):
     v = 13, 15 give 'out' mod 4, v = 9, 19 give 'in';
  3. the derived LSTS of every type of Sections 6 and 11 with an invariant set of size k - 3:
     all 'in' mod 2, 4, 8, 3, 9, 5, 7, except k = 18, q = 5 with 6 fixed points (three 5-cycles
     and the 6 fixed points), which is 'out' mod 2: Corollary 14.2.
With the argument 'full' it also runs the quadruple systems (t = 3) listed in FULL, which take
from minutes to hours each; their results, all 'in', are recorded in research_notes.md.
Run: cc -O2 -o span_mod span_mod.c && python3 symmetry_lattice.py   (a few seconds)
Expected: the lines above and 'all checks passed'.
"""
import itertools
import os
import random
import subprocess
import sys
from itertools import combinations

SPAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'span_mod')


def perm_from_type(q, ncyc, nfix_pts):
    g = [c * q + (i + 1) % q for c in range(ncyc) for i in range(q)]
    return g + [ncyc * q + i for i in range(nfix_pts)]


def build(g, t, nfix, ncyc, part=True):
    """Rows: unknowns as {constraint: coefficient}; returns (rows, number of constraints)."""
    v = len(g)
    img = lambda s: tuple(sorted(g[x] for x in s))

    def orbit(s):
        o = [tuple(s)]
        while img(o[-1]) != o[0]:
            o.append(img(o[-1]))
        return o
    orbs, seen = [], set()
    for b in combinations(range(v), t + 1):
        if b not in seen:
            o = orbit(b)
            seen.update(o)
            orbs.append(o)
    tsets = list(combinations(range(v), t))
    reps, seen = set(), set()
    for T in tsets:
        if T not in seen:
            seen.update(orbit(T))
            reps.add(T)
    col = {}
    c = lambda key: col.setdefault(key, len(col))
    if part:
        for oi in range(len(orbs)):
            c(('part', oi))
    for f in range(nfix):
        for T in sorted(reps):
            c(('fix', f, T))
    for j in range(ncyc):
        for T in tsets:
            c(('cyc', j, T))
    rows = []
    for oi, o in enumerate(orbs):
        for f in range(nfix):
            r = {c(('part', oi)): 1} if part else {}
            for Q in o:
                for T in combinations(Q, t):
                    if T in reps:
                        r[c(('fix', f, T))] = r.get(c(('fix', f, T)), 0) + 1
            rows.append(r)
        if len(o) > 1:
            for j in range(ncyc):
                for Q in o:
                    r = {c(('part', oi)): 1} if part else {}
                    for T in combinations(Q, t):
                        r[c(('cyc', j, T))] = 1
                    rows.append(r)
    return rows, len(col)


def propagate(rows, ncols):
    """0/1 propagation with right-hand sides 1. Returns (rows, ncols) reindexed, or None."""
    alive = [all(x == 1 for x in r.values()) for r in rows]
    done = [False] * ncols
    while True:
        cnt, last = [0] * ncols, [-1] * ncols
        for i, r in enumerate(rows):
            if alive[i]:
                for k in r:
                    cnt[k] += 1
                    last[k] = i
        if any(cnt[k] == 0 and not done[k] for k in range(ncols)):
            return None
        k = next((k for k in range(ncols) if not done[k] and cnt[k] == 1), None)
        if k is None:
            break
        i = last[k]
        cs = set(rows[i])
        for i2, r2 in enumerate(rows):
            if alive[i2] and cs & set(r2):
                alive[i2] = False
        for cc in cs:
            done[cc] = True
    keep = {k: n for n, k in enumerate(k for k in range(ncols) if not done[k])}
    return [{keep[k]: x for k, x in r.items()} for i, r in enumerate(rows) if alive[i]], len(keep)


def span(rows, ncols, p, a, target=None):
    target = target if target is not None else {k: 1 for k in range(ncols)}
    lines = [f'{p} {a} {len(rows)} {ncols}']
    lines += [f'{len(r)} ' + ' '.join(f'{k} {x}' for k, x in r.items()) for r in rows]
    lines.append(f'{len(target)} ' + ' '.join(f'{k} {x}' for k, x in target.items()))
    out = subprocess.run([SPAN], input='\n'.join(lines) + '\n', capture_output=True, text=True,
                         check=True).stdout.split()
    return out[2] == 'in'


MOD = {2: (2, 1), 3: (3, 1), 4: (2, 2), 5: (5, 1), 7: (7, 1), 8: (2, 3), 9: (3, 2)}


def test(q, ncyc, nfp, t, nfix, ncc, moduli, part=True):
    rows, ncols = build(perm_from_type(q, ncyc, nfp), t, nfix, ncc, part)
    pr = propagate(rows, ncols)
    if pr is None:
        return 'dead'
    return {m: span(*pr, *MOD[m]) for m in moduli}


# (k, q, points (cycles, fixed), colors (fixed, cycles)) for each type and invariant set of size k-3
LSTS = [
    (16, 2, (9, 1), (1, 8)), (16, 3, (6, 1), (2, 5)),
    (18, 3, (6, 3), (1, 6)), (18, 3, (7, 0), (1, 6)), (18, 3, (7, 0), (7, 4)), (18, 3, (7, 0), (4, 5)),
    (18, 5, (4, 1), (4, 3)), (18, 5, (3, 6), (4, 3)), (18, 5, (4, 1), (14, 1)), (18, 5, (4, 1), (9, 2)),
    (18, 7, (3, 0), (12, 1)), (18, 7, (3, 0), (5, 2)),
]
FULL = [  # quadruple systems: invariant sets of size k-4
    (18, 11, (2, 0), (8, 1)), (16, 5, (4, 0), (2, 3)), (16, 3, (6, 2), (2, 5)),
    (16, 2, (9, 2), (1, 8)), (16, 2, (10, 0), (1, 8)),
] + [(16, 2, (10, 0), (17 - 2 * a, a)) for a in range(4, 9)]


if __name__ == '__main__':
    rng = random.Random(3)
    outside = 0
    for _ in range(400):
        p, a = rng.choice([(2, 1), (3, 1), (2, 2), (2, 3), (3, 2)])
        q = p ** a
        nr, nc = rng.randint(1, 3), rng.randint(1, 4)
        A = [[rng.randrange(q) * rng.randint(0, 1) * p ** rng.randint(0, 1) % q for _ in range(nc)]
             for _ in range(nr)]
        tv = [rng.randrange(q) for _ in range(nc)]
        sp = {tuple(sum(z[i] * A[i][j] for i in range(nr)) % q for j in range(nc))
              for z in itertools.product(range(q), repeat=nr)}
        rows = [{j: A[i][j] for j in range(nc) if A[i][j]} for i in range(nr)]
        assert span(rows, nc, p, a, {j: tv[j] for j in range(nc)}) == (tuple(tv) in sp)
        outside += tuple(tv) not in sp
    assert 0 < outside < 400
    print('span_mod agrees with brute force on 400 random matrices')
    for v, expect in ((9, True), (13, False), (15, False), (19, True)):
        res = test(2, (v - 1) // 2, 1, 2, 1, 0, [2, 4], part=False)
        assert res[4] == expect, (v, res)
    print('controls: STS(13), STS(15) with an involution fixing one point: out; STS(9), STS(19): in')
    for k, q, (c, e), (f, a) in LSTS:
        res = test(q, c, e, 2, f, a, [2, 4, 8, 3, 9, 5, 7])
        bad = [m for m, ok in res.items() if not ok]
        print(f'k = {k}, q = {q}: LSTS({c * q + e}) on {c} cycles and {e} fixed points, '
              f'{f} fixed colors, {a} color cycles:', 'out mod ' + ', '.join(map(str, bad)) if bad else 'in')
        assert bad == ([2, 4, 8] if (k, q, c, e) == (18, 5, 3, 6) else [])
    if sys.argv[1:] == ['full']:
        for k, q, (c, e), (f, a) in FULL:
            res = test(q, c, e, 3, f, a, [2, 4, 8, 3, 9] if q > 2 else [2, 4, 8])
            print(f'k = {k}, q = {q}: LSQS({c * q + e}), {f} fixed colors, {a} color cycles:', res, flush=True)
    print('all checks passed')
