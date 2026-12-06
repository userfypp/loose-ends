"""Checks for Section 13 of ../research_notes.md (symmetries of order p = k+1 and starters).

A coloring with P(k), k+1 = p prime, with a symmetry of order p gives a family of p-2 starters of
Z_p (perfect matchings of Z_p minus 0 that use each difference +-d exactly once) that partition the
pairs of Z_p minus 0 (Proposition 13.1). Every two of them, M and N, must admit a set of triples of
Z_p, one in each Z_p-orbit, covering exactly the pairs of Z_p not in M or N (a cyclic large set of
STS(p+2) with these starters). This script checks:
  1. the numbers of starters of Z_p for p = 5, ..., 19 (1, 3, 25, 133, 3857, 25905), for p <= 17
     also by brute force over all perfect matchings;
  2. starter factorizations: none for p = 5, 7, 11; exactly 4 for p = 13, and in each of them
     31 of the 55 pairs of starters have no cyclic completion; one for p = 17, whose 105 pairs all
     have a completion; 92608 invariant under M -> -M with exactly one invariant starter (the
     D_17 case); one for p = 19 invariant under M -> 7M with exactly two invariant starters (the
     Z_19 x| Z_3 case of Section 11);
  3. negative control: without the difference condition, 1-factorizations of K_10 exist (p = 11).
Run: cc -O2 -o xc xc.c && python3 starter_factorization.py   (about a minute)
Expected: the lines above and 'all checks passed'.
"""
from itertools import combinations

from d17_lsqs20 import xc


def starters(p, diff=True):
    out = []

    def rec(left, used, cur):
        if not left:
            out.append(tuple(sorted(cur)))
            return
        a = min(left)
        for b in left - {a}:
            d = min((b - a) % p, (a - b) % p)
            if diff and d in used:
                continue
            rec(left - {a, b}, used | {d}, cur + [(a, b)])
    rec(frozenset(range(1, p)), frozenset(), [])
    return out


def is_starter(M, p):
    pts = [x for e in M for x in e]
    ds = {min((a - b) % p, (b - a) % p) for a, b in M}
    return sorted(pts) == list(range(1, p)) and len(ds) == (p - 1) // 2


def mul(M, c, p):
    return tuple(sorted(tuple(sorted((a * c % p, b * c % p))) for a, b in M))


def factorizations(p, S, maxsol=0, group=None, nfix=0, dump=True):
    """Exact cover of the pairs of Z_p^* by starters (or by orbits of starters under <group>,
    with exactly nfix invariant starters)."""
    edges = list(combinations(range(1, p), 2))
    if group is None:
        opts = [list(M) for M in S]
        sols, count, _ = xc(edges, [], opts, dump=dump, maxsol=maxsol)
        return [[S[j] for j in s] for s in sols], count
    H = [1]
    while group * H[-1] % p != 1:
        H.append(group * H[-1] % p)
    seen, opts, meta = set(), [], []
    for M in S:
        if M in seen:
            continue
        o = sorted({mul(M, h, p) for h in H})
        seen.update(o)
        es = [e for N in o for e in N]
        if len(es) != len(set(es)):
            continue
        if len(o) == 1:
            for f in range(nfix):
                opts.append(es + [('fix', f)])
                meta.append(o)
        else:
            opts.append(es)
            meta.append(o)
    sols, count, _ = xc(edges + [('fix', f) for f in range(nfix)], [], opts, dump=dump, maxsol=maxsol)
    return [[N for j in s for N in meta[j]] for s in sols], count


def completion(M, N, p):
    """Cyclic completion of the starters M, N (one triple per orbit), or None."""
    U = set(M) | set(N)
    orb = lambda t: min(tuple(sorted((x + s) % p for x in t)) for s in range(p))
    tri = [t for t in combinations(range(p), 3) if not any(e in U for e in combinations(t, 2))]
    opts = [list(combinations(t, 2)) + [orb(t)] for t in tri]
    need = [e for e in combinations(range(p), 2) if e not in U]
    need += sorted({orb(t) for t in combinations(range(p), 3)})
    have = {k for o in opts for k in o}
    if any(k not in have for k in need):
        return None
    sols, count, _ = xc(need, [], opts, dump=True, maxsol=1)
    if not count:
        return None
    T = [tri[j] for j in sols[0]]
    assert sorted({orb(t) for t in T}) == sorted({orb(t) for t in combinations(range(p), 3)})
    assert sorted(e for t in T for e in combinations(t, 2)) == sorted(set(combinations(range(p), 2)) - U)
    return T


def check_factorization(F, p):
    assert all(is_starter(M, p) for M in F) and len(F) == p - 2
    assert sorted(e for M in F for e in M) == list(combinations(range(1, p), 2))


if __name__ == '__main__':
    counts = {}
    for p in (5, 7, 11, 13, 17, 19):
        S = starters(p)
        assert all(is_starter(M, p) for M in S) and len(set(S)) == len(S)
        counts[p] = len(S)
        if p <= 17:
            allm = starters(p, diff=False)
            assert sorted(M for M in allm if is_starter(M, p)) == sorted(S)
    assert counts == {5: 1, 7: 3, 11: 25, 13: 133, 17: 3857, 19: 25905}
    print('starters of Z_p:', counts)
    for p in (5, 7, 11):
        assert factorizations(p, starters(p))[1] == 0
    F13, c13 = factorizations(13, starters(13))
    assert c13 == 4
    for F in F13:
        check_factorization(F, 13)
        bad = sum(completion(F[y], F[z], 13) is None for y, z in combinations(range(11), 2))
        assert bad == 31
    print('p = 5, 7, 11: no starter factorization; p = 13: 4, each with 31 of 55 pairs not completable')
    S17 = starters(17)
    (F17,), _ = factorizations(17, S17, maxsol=1)
    check_factorization(F17, 17)
    assert all(completion(F17[y], F17[z], 17) is not None for y, z in combinations(range(15), 2))
    print('p = 17: a starter factorization whose 105 pairs all have a cyclic completion:')
    for M in F17:
        print('  ', ' '.join(f'{a}-{b}' for a, b in M))
    _, cd = factorizations(17, S17, group=16, nfix=1, dump=False)
    assert cd == 92608
    print('p = 17: 92608 factorizations invariant under x -> -x with one invariant starter')
    (F19,), _ = factorizations(19, starters(19), maxsol=1, group=7, nfix=2)
    check_factorization(F19, 19)
    assert sorted(mul(M, 7, 19) for M in F19) == sorted(F19)
    assert sum(mul(M, 7, 19) == M for M in F19) == 2
    print('p = 19: a factorization invariant under x -> 7x with two invariant starters')
    _, cneg = factorizations(11, starters(11, diff=False), maxsol=1)
    assert cneg == 1                                                    # negative control
    print('negative control: without the difference condition a 1-factorization of K_10 is found')
    print('all checks passed')
