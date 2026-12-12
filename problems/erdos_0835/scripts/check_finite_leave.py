#!/usr/bin/env python3
"""Check the additive SQS(20) obstruction and three-point reconstruction.

Run with Python 3, no dependencies. The main certificate uses only Gaussian
elimination over F3 and 3^7 vector assignments, no SAT or isomorphism search.
"""
from collections import Counter, defaultdict
from itertools import combinations as choose, product
from math import comb


def orbit(t, p):
    return min(tuple(sorted((x + z) % p for x in t)) for z in range(p))


def reconstruct(p, finite, labels, cyclic=False):
    """Raise ValueError on a bad input; otherwise return the full SQS."""
    O = set(range(p))
    extras = {p, p + 1, p + 2}
    def check(value, why):
        if not value:
            raise ValueError(why)
    Q = {tuple(sorted(t)) for t in finite}
    check(all(len(t) == len(set(t)) == 4 and set(t) <= O for t in Q), "bad finite block")
    check(len(Q) * 24 == (p-1)*(p-2)*(p-3), "wrong finite size")
    all_triples = set(choose(range(p), 3))
    covered = Counter(t for b in Q for t in choose(b, 3))
    check(all(v == 1 for v in covered.values()), "repeated finite triple")
    L = all_triples - set(covered)
    check(set(labels) == L and set(labels.values()) <= {0, 1, 2}, "bad leave labeling")
    h = (p-1)*(p-5)//6
    deg = [sum(x in b for b in Q) for x in range(p)]
    check(sorted(deg) == [h] + [h+1]*(p-1), "bad finite vertex degrees")
    if cyclic:
        check(len({orbit(b, p) for b in Q}) == len(Q), "repeated quadruple orbit")
        check(len({(orbit(t, p), c) for t, c in labels.items()}) == len(L),
              "repeated leave-orbit color")
    blocks = set(Q)
    for t, i in labels.items():
        blocks.add(t + (p+i,))
    inc = defaultdict(list)
    for t, i in labels.items():
        for e in choose(t, 2):
            inc[e].append(i)
    for e in choose(range(p), 2):
        c = inc[e]
        check(len(c) in (1, 3) and len(set(c)) == len(c), "bad leave incidence")
        if len(c) == 1:
            blocks.add(tuple(sorted(set(e) | (extras - {p+c[0]}))))
    blocks.add(tuple(sorted(extras | {deg.index(h)})))
    counts = Counter(t for b in blocks for t in choose(b, 3))
    check(len(counts) == comb(p+3, 3) and set(counts.values()) == {1}, "not an SQS")
    if cyclic:
        def full_orbit(b):
            return min(tuple(sorted((x+s)%p if x<p else x for x in b)) for s in range(p))
        check(len({full_orbit(b) for b in blocks}) == len(blocks), "not a transversal")
    return blocks


def nullspace(n, lines):
    # Reduced row echelon form, in-place, modulo 3. Return a basis.
    mat = [[int(j in line) for j in range(n)] for line in lines]
    pivots = []
    for j in range(n):
        k = len(pivots)
        lead = next((h for h in range(k, len(mat)) if mat[h][j]), None)
        if lead is None:
            continue
        mat[k], mat[lead] = mat[lead], mat[k]
        factor = mat[k][j]  # 1 and 2 are their own inverses mod 3
        row = mat[k] = [factor * v % 3 for v in mat[k]]
        for h, other in enumerate(mat):
            if h != k and other[j]:
                c = other[j]
                mat[h] = [(x - c*y) % 3 for x, y in zip(other, row)]
        pivots.append(j)
    basis = []
    for f in sorted(set(range(n)) - set(pivots)):
        vec = [0]*n
        vec[f] = 1
        for k, j in enumerate(pivots):
            vec[j] = -mat[k][f] % 3
        assert all(sum(vec[j] for j in row) % 3 == 0 for row in lines)
        basis.append(vec)
    return basis


def additive_17():
    p = 17
    O = range(p)
    Q = [b for b in choose(O, 4) if not sum(b) % p]
    seen = {t for b in Q for t in choose(b, 3)}
    L = [t for t in choose(O, 3) if t not in seen]
    assert len(Q) == 140 and len(seen) == 4*len(Q) and len(L) == 120
    assert L == [t for t in choose(O, 3) if -sum(t) % p in t]
    assert sorted(sum(x in b for b in Q) for x in O) == [32] + [33]*16
    pairs, orbits = defaultdict(list), defaultdict(list)
    for j, t in enumerate(L):
        for e in choose(t, 2):
            pairs[e].append(j)
        orbits[orbit(t, p)].append(j)
    assert Counter(map(len, pairs.values())) == {1:24, 3:112}
    assert len(orbits) == 40 and all(len(g) == 3 for g in orbits.values())
    lines = [g for g in pairs.values() if len(g) == 3]
    b = nullspace(120, lines)
    assert len(b) == 8
    least_bad = len(lines)
    examined = 0
    # In this systematic basis the free coordinates are the coefficients.
    # Constants solve all 3-term equations; subtract the first free coordinate.
    for coeff in product(range(3), repeat=len(b)-1):
        z = [sum(c*v for c,v in zip(coeff, vs))%3 for vs in zip(*b[1:])]
        bad = sum(z[g[0]] == z[g[1]] for g in lines)
        least_bad = min(least_bad, bad)
        examined += 1
    assert examined == 2187 and least_bad == 16
    assert len(nullspace(120, lines + list(orbits.values()))) == 1
    print("Z/17: 140 finite blocks, 120 leave triples")
    print("Pair constraints alone: 112 lines, F3 rank 112; 2187 normalized vectors;"
          " minimum monochromatic lines = 16")
    print("With 40 translation-orbit lines: rank 119, constants only")


def positive_controls():
    # The affine Boolean SQS(8) and SQS(16) exist. Delete three points,
    # label the uncovered triples by them, and recover the original blocks
    # exactly. They are controls for reconstruction, not cyclic transversals.
    for v in (8, 16):
        p = v-3
        B = {t for t in choose(range(v), 4) if t[0]^t[1]^t[2]^t[3] == 0}
        Q = {t for t in B if t[-1]<p}
        labels = {t[:3]: t[3]-p for t in B if t[2]<p <= t[3]}
        assert reconstruct(p, Q, labels) == B
        corrupt = dict(labels)
        t = next(iter(corrupt))
        corrupt[t] = (corrupt[t]+1)%3
        try:
            reconstruct(p, Q, corrupt)
        except ValueError:
            pass
        else:
            raise AssertionError("corrupted leave unexpectedly accepted")
        print(f"Positive control: reconstructed all {len(B)} blocks of SQS({v});"
              " a one-color corruption rejected")


if __name__ == "__main__":
    additive_17()
    positive_controls()
