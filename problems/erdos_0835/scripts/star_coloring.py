"""Checks for ../cyclic_star_coloring.md: item 4 of Proposition 13.1 as a (p-3)-coloring of G(M).

For a starter M of Z_p, V(M) is the set of triples of Z_p containing no pair of M, and G(M) joins two
of them when they share a pair or lie in the same translation orbit. This script checks:
  1. for p = 7, 11, 13, 17 and one starter of each multiplier class: every orbit meets V(M) in p-3
     triples, a pair through 0 lies in p-3 triples of V(M), any other pair outside M in p-4;
  2. p = 13: 14 multiplier classes of starters; only 6 of them occur in the 4 starter partitions of
     Section 13, so by the lemma G(M) has no 10-coloring for the other 8; for the 6 classes that occur,
     CaDiCaL refutes a 10-coloring (with DRAT proofs checked by drat-trim when --drat is given);
  3. p = 17: 3857 starters in 242 classes, 241 of them with 16 starters and one (the patterned
     starter {x,-x}) fixed by every multiplier; 2240 starters are disjoint from it, in 140 classes.
Run: cc -O2 -o xc xc.c && python3 star_coloring.py [--drat PATH_TO_DRAT_TRIM]
     (needs cadical on PATH for item 2; about a minute, a few more with --drat)
Expected: the lines above and 'all checks passed'.
"""
import itertools
import os
import shutil
import subprocess
import sys
import tempfile

from starter_factorization import starters, mul, factorizations


def canon(t, p):
    return min(tuple(sorted((x - s) % p for x in t)) for s in range(p))


def graph(p, M):
    """V(M), its translation orbits (lists of indices) and its pair cliques (pair -> indices)."""
    Ms = set(M)
    tri = [t for t in itertools.combinations(range(p), 3)
           if not any(e in Ms for e in itertools.combinations(t, 2))]
    orbs, pairs = {}, {}
    for i, t in enumerate(tri):
        orbs.setdefault(canon(t, p), []).append(i)
        for e in itertools.combinations(t, 2):
            pairs.setdefault(e, []).append(i)
    return tri, [orbs[k] for k in sorted(orbs)], pairs


def classes(p, S):
    seen, reps = set(), []
    for M in S:
        if M not in seen:
            orb = {mul(M, c, p) for c in range(1, p)}
            seen |= orb
            reps.append((M, len(orb)))
    return reps


def check_structure(p, M):
    q = p - 3
    tri, orbs, pairs = graph(p, M)
    assert len(orbs) == (p - 1) * (p - 2) // 6 and all(len(o) == q for o in orbs)
    assert len(tri) == q * len(orbs)
    for e in itertools.combinations(range(p), 2):
        if e in set(M):
            assert e not in pairs
        else:
            assert len(pairs[e]) == (q if 0 in e else q - 1)


def coloring_cnf(p, M):
    """Proper (p-3)-coloring of G(M); the first orbit gets the colors 0..p-4 in order (colors are
    interchangeable); at-least-one clauses on the cliques of size p-3 (implied, they help CDCL)."""
    q = p - 3
    tri, orbs, pairs = graph(p, M)
    var = lambda v, c: v * q + c + 1
    cl = []
    for v in range(len(tri)):
        cl.append([var(v, c) for c in range(q)])
        cl += [[-var(v, c), -var(v, d)] for c, d in itertools.combinations(range(q), 2)]
    for K in list(orbs) + list(pairs.values()):
        for c in range(q):
            cl += [[-var(u, c), -var(w, c)] for u, w in itertools.combinations(K, 2)]
            if len(K) == q:
                cl.append([var(v, c) for v in K])
    cl += [[var(v, c)] for c, v in enumerate(orbs[0])]
    return len(tri) * q, cl


def refute(p, M, drat_trim=None):
    nv, cl = coloring_cnf(p, M)
    with tempfile.TemporaryDirectory() as d:
        f, pf = os.path.join(d, 'g.cnf'), os.path.join(d, 'g.drat')
        with open(f, 'w') as h:
            h.write(f'p cnf {nv} {len(cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
        args = ['cadical', '-q'] + (['--no-binary', f, pf] if drat_trim else [f])
        out = subprocess.run(args, capture_output=True, text=True).stdout
        assert 's UNSATISFIABLE' in out, out[:200]
        if drat_trim:
            v = subprocess.run([drat_trim, f, pf, '-t', '20000'], capture_output=True, text=True).stdout
            assert 's VERIFIED' in v, v[-300:]
            return 'UNSAT, DRAT verified'
    return 'UNSAT'


def main():
    drat_trim = sys.argv[sys.argv.index('--drat') + 1] if '--drat' in sys.argv else None
    for p in (7, 11, 13, 17):
        reps = classes(p, starters(p))
        for M, _ in reps:
            check_structure(p, M)
        print(f'p = {p}: structure of G(M) checked for all {len(reps)} multiplier classes')

    p = 13
    S = starters(p)
    reps = classes(p, S)
    F, count = factorizations(p, S)
    assert count == 4
    used = {M for f in F for M in f}
    cls = [k for k, (M, _) in enumerate(reps) if any(mul(M, c, p) in used for c in range(1, p))]
    assert len(reps) == 14 and len(cls) == 6
    print(f'p = 13: {len(reps)} classes, {len(cls)} occur in the 4 starter partitions')
    if shutil.which('cadical'):
        for k in cls:
            print(f'  class {k}: 10-coloring of G(M):', refute(p, reps[k][0], drat_trim))
    else:
        print('  cadical not found: SAT part skipped')

    p = 17
    S = starters(p)
    reps = classes(p, S)
    sizes = sorted(s for _, s in reps)
    assert len(S) == 3857 and len(reps) == 242 and sizes.count(16) == 241 and sizes.count(1) == 1
    star = tuple(sorted((x, p - x) for x in range(1, (p + 1) // 2)))
    assert [M for M, s in reps if s == 1] == [star]
    D = [N for N in S if not set(N) & set(star)]
    assert len(D) == 2240 and len(classes(p, D)) == 140
    print('p = 17: 3857 starters, 242 classes (241 of size 16, the patterned starter fixed by all'
          ' multipliers); 2240 starters disjoint from it, in 140 classes')
    print('all checks passed')


if __name__ == '__main__':
    main()
