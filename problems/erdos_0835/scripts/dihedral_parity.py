"""Checks for Proposition 10.1 and Corollary 10.2 of ../research_notes.md (dihedral symmetries).

Proposition 10.1: let P >= 5 be prime and S an STS(P+2) on Z_P + {a, b} that meets every
Z_P-orbit of 3-sets exactly once and is invariant under an involution s acting as x -> -x
on Z_P. (i) s cannot fix a and b. (ii) If s swaps a and b, then n(n-3) = 0 (mod 4) for
n = (P-1)/2, that is P = 1 or 7 (mod 8). The proof counts the pairs {x, y} of nonzero
residues with exactly one of x, y in {-1, ..., -n}.

This script
  1. decides by exhaustive exact cover (d17_lsqs20.Problem and ./xc) for every prime
     5 <= P <= 19 whether such an S exists, in both cases (i) and (ii), and compares
     with the proposition: (i) never, (ii) exactly for P = 7, 17;
  2. on the solutions found (P = 7, 17), checks the count of the proof term by term:
     n^2 = n + 2 #mixed(M) + (mixed pairs in triangles), with #mixed(M) = n (mod 2) and
     the triangle part = 0 (mod 4);
  3. Proposition 10.3 (reverse STS): decides by exhaustive exact cover for v = 7, 9, 13, 15
     whether an STS(v) invariant under a fixed involution with exactly one fixed point
     exists (expected: only v = 9), finds one for v = 19, and checks the parity count
     t^2 = t + (mixed pairs in triangles), triangle part = 0 (mod 4), on them;
  4. checks that Theorem 6.1 admits only involutions with 0 or 2 fixed points for every
     candidate k <= 60 (so by Corollary 10.4 all involutory symmetries are fixed-point-free
     when k = 2, 4 mod 8), and lists the even k <= 300 with k+1 prime and k = 2, 4 (mod 8).
  5. no analogue for multipliers of order 3: for P = 7, 13, 19 it finds a cyclic STS(P+2) on
     Z_P + {a, b} (each Z_P-orbit met once) invariant under x -> w x with w of order 3 mod P,
     fixing a and b.
As a negative control it checks that the deliberately wrong condition n(n-1) = 0 (mod 4)
disagrees with the exhaustive search.

Run: cc -O2 -o xc xc.c && python3 dihedral_parity.py   (about 15 seconds)
Expected: 'all checks passed'.
"""
from itertools import combinations
from math import isqrt

from d17_lsqs20 import Problem, xc
from check_symmetry import survivors


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def exists(P, swap, keep=False):
    sF = {P: P + 1, P + 1: P} if swap else {P: P, P + 1: P + 1}
    pr = Problem(P, 2, [P, P + 1], sF)
    _, cases = pr.step1()
    sols = []
    for sel in cases:
        ext, _ = pr.extend(sel, 1)
        for s in ext:
            used = pr.keys_of(s)
            rest = [i for i, (_, ks) in enumerate(pr.options) if not any(k in used for k in ks)]
            need = pr.items - used
            keys = [pr.options[i][1] for i in rest]
            if not need <= {k for ks in keys for k in ks}:
                continue
            found, c, _ = xc(sorted(need, key=str), [], keys, dump=True, maxsol=1)
            if c:
                blocks = [b for i in s for b in pr.options[i][0]]
                blocks += [b for j in found[0] for b in pr.options[rest[j]][0]]
                sols.append(blocks)
                if not keep:
                    return True, sols
    return bool(sols), sols


def check_count(P, blocks):
    """Term-by-term check of the counting in the proof of Proposition 10.1 (ii)."""
    n = (P - 1) // 2
    a, b = P, P + 1
    neg = set(range(P - n, P))
    star = [x for x in range(1, P)]
    mixed = lambda e: len(set(e) & neg) == 1
    pairs = [e for B in blocks for e in combinations(B, 2)]
    assert len(pairs) == len(set(pairs)) == (P + 2) * (P + 1) // 2          # an STS
    assert sum(1 for e in combinations(star, 2) if mixed(e)) == n * n
    iso = [B for B in blocks if 0 in B and a not in B]
    assert sorted(tuple(sorted(B)) for B in iso) == sorted(tuple(sorted((0, x, P - x))) for x in range(1, n + 1))
    M = [tuple(x for x in B if x != a) for B in blocks if a in B and b not in B]
    assert sorted(x for e in M for x in e) == star                          # perfect matching
    mM = sum(1 for e in M if mixed(e))
    assert mM % 2 == n % 2
    tri = [B for B in blocks if a not in B and b not in B and 0 not in B]
    mT = sum(1 for B in tri for e in combinations(B, 2) if mixed(e))
    assert mT % 4 == 0
    assert n * n == n + 2 * mM + mT
    return True


def multiplier3(P):
    """Is there a cyclic LSTS(P+2) on Z_P + {P, P+1} invariant under x -> w x (w^3 = 1)?"""
    w = next(x for x in range(2, P) if pow(x, 3, P) == 1)
    mu = lambda x: w * x % P if x < P else x
    orb = lambda b: min(tuple(sorted((x + s) % P if x < P else x for x in b)) for s in range(P))
    opts, seen = [], set()
    for b in combinations(range(P + 2), 3):
        if b in seen:
            continue
        o = [b]
        while tuple(sorted(mu(x) for x in o[-1])) != b:
            o.append(tuple(sorted(mu(x) for x in o[-1])))
        seen.update(o)
        ks = [k for x in o for k in (*combinations(x, 2), orb(x))]
        if len(set(ks)) == len(ks):
            opts.append(ks)
    items = sorted({k for ks in opts for k in ks}, key=str)
    assert set(items) == set(combinations(range(P + 2), 2)) | {orb(b) for b in combinations(range(P + 2), 3)}
    return xc(items, [], opts, maxsol=1)[1] > 0


def reverse_sts(v, maxsol=0):
    """STS(v) on 0..v-1 invariant under s = (0 1)(2 3)...(v-3 v-2), fixing v-1."""
    fixed = v - 1
    s = lambda x: x if x == fixed else x ^ 1
    opts, blocks = [], []
    for b in combinations(range(v), 3):
        p = tuple(sorted(s(x) for x in b))
        if p < b:
            continue
        o = [b] if p == b else [b, p]
        ks = [k for x in o for k in combinations(x, 2)]
        if len(set(ks)) == len(ks):
            opts.append(ks)
            blocks.append(o)
    sols, count, _ = xc(list(combinations(range(v), 2)), [], opts, dump=True, maxsol=maxsol)
    return count, [[b for j in sol for b in blocks[j]] for sol in sols]


def check_reverse(v, blocks):
    t = (v - 1) // 2
    neg = {2 * i + 1 for i in range(t)}            # one point of each transposition
    mixed = lambda e: len(set(e) & neg) == 1
    assert sum(1 for e in combinations(range(v - 1), 2) if mixed(e)) == t * t
    through = [B for B in blocks if v - 1 in B]
    assert sorted(tuple(sorted(x for x in B if x != v - 1)) for B in through) == [(2 * i, 2 * i + 1) for i in range(t)]
    mT = sum(1 for B in blocks if v - 1 not in B for e in combinations(B, 2) if mixed(e))
    assert mT % 4 == 0 and t * t == t + mT
    return True


if __name__ == '__main__':
    primes = [P for P in range(5, 20) if is_prime(P)]
    for P in primes:
        n = (P - 1) // 2
        e_swap, sols = exists(P, True)
        e_fix, _ = exists(P, False)
        predicted = n * (n - 3) % 4 == 0
        print(f'P = {P:2d} (P mod 8 = {P % 8}): swapped fixed points {"exists" if e_swap else "none"}, '
              f'both fixed {"exists" if e_fix else "none"}; Proposition 10.1 predicts '
              f'{"possible" if predicted else "none"} and none')
        assert e_swap == predicted and not e_fix
        if e_swap:
            assert check_count(P, sols[0])
    # negative control: a wrong parity condition is contradicted by the search
    wrong = {P: ((P - 1) // 2) * ((P - 1) // 2 - 1) % 4 == 0 for P in primes}
    assert any(wrong[P] != exists(P, True)[0] for P in primes)
    for v in (7, 9, 13, 15, 19):
        count, sols = reverse_sts(v, maxsol=0 if v <= 15 else 1)
        predicted = ((v - 1) // 2) % 4 in (0, 1)
        print(f'reverse STS({v}) (v mod 8 = {v % 8}): {count} with this involution; '
              f'Proposition 10.3 predicts {"possible" if predicted else "none"}')
        assert (count > 0) == predicted
        for blocks in sols[:3]:
            assert check_reverse(v, blocks)
    for k in range(16, 61, 2):
        if is_prime(k + 1):
            es = {row[2] for row in survivors(k) if row[0] == 2}
            assert es == {0, 2}, (k, es)
    print('Theorem 6.1 admits involutions with 0 or 2 fixed points only, for 16 <= k <= 60')
    ks = [k for k in range(4, 301, 2) if is_prime(k + 1) and k % 8 in (2, 4)]
    print('k <= 300 with k+1 prime and k = 2, 4 (mod 8) (Corollaries 10.2 and 10.4 apply):', ks)
    for P in (7, 13, 19):
        assert multiplier3(P)
    print('multiplier of order 3: invariant cyclic LSTS(P+2) exists for P = 7, 13, 19')
    print('all checks passed')
