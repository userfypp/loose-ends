"""Items 3 and 4 of Proposition 13.1 for given starter partitions of Z_17 (see ../cyclic_star_coloring.md).

By default the partition is the one printed by starter_factorization.py (Section 13 of
../research_notes.md), in which all 105 pairs of starters have a cyclic completion.
  1. xc lists every completion of each of the 105 pairs (about 190 s each; --workers runs them in
     parallel). Lists are cached in --cache (default star_partition_cache in the temp directory) for
     one pair per class under the multipliers, so they can be reused for other partitions; every
     completion used is checked from scratch.
  2. For every y, star_assemble looks for one completion of each pair (M_y, M_z), z != y, pairwise
     disjoint: by the lemma of the note, this is item 4 at y with the starters of the partition.
Run: cc -O2 -o xc xc.c && cc -O3 -o star_assemble star_assemble.c &&
     python3 star_partition.py [--workers 9] [--cache DIR] [FILE ...]
Each FILE holds one partition, one starter per line as pairs a-b separated by spaces (the format
starter_factorization.py prints). Expected for the default partition: 'item 4 fails at every point'.
"""
import hashlib
import itertools
import json
import os
import subprocess
import sys
import tempfile
import time
from collections import Counter
from multiprocessing import Pool

from starter_factorization import starters, factorizations, is_starter, mul
from d17_lsqs20 import xc

P = 17
HERE = os.path.dirname(os.path.abspath(__file__))
ASSEMBLE = os.path.join(HERE, 'star_assemble')


def arg(name, default):
    return type(default)(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


CACHE = arg('--cache', os.path.join(tempfile.gettempdir(), 'star_partition_cache'))


def canon(t):
    return min(tuple(sorted((x - s) % P for x in t)) for s in range(P))


ORBITS = sorted({canon(t) for t in itertools.combinations(range(P), 3)})


def gaps(t):
    a, b, c = sorted(t)
    g = (b - a, c - b, P - c + a)
    return min(g, g[1:] + g[:1], g[2:] + g[:2])


GAPS = sorted({gaps(t) for t in itertools.combinations(range(P), 3)})


def free(U):
    """The triples of Z_17 containing no pair of U."""
    return [t for t in itertools.combinations(range(P), 3) if not any(e in U for e in itertools.combinations(t, 2))]


def is_completion(M, N, T):
    """Item 3 for (M, N), checked from scratch; orbits compared through cyclic gaps."""
    if not (is_starter(M, P) and is_starter(N, P)) or set(M) & set(N):
        return False
    if sorted(gaps(t) for t in T) != GAPS:
        return False
    cover = Counter(tuple(sorted(e)) for t in T for e in itertools.combinations(t, 2))
    want = set(itertools.combinations(range(P), 2)) - set(M) - set(N)
    return set(cover) == want and set(cover.values()) == {1}


def times(c, T):
    return sorted(tuple(sorted(x * c % P for x in t)) for t in T)


def canonical(M, N):
    """The least (A, B) = sorted((cM, cN)) over the multipliers c, and such a c."""
    return min((tuple(sorted([mul(M, c, P), mul(N, c, P)])), c) for c in range(1, P))


def path(A, B):
    return os.path.join(CACHE, hashlib.sha256(json.dumps([A, B]).encode()).hexdigest()[:20] + '.json')


def lists(AB):
    """All completions of the canonical pair (A, B), from the cache or by xc."""
    A, B = AB
    f = path(A, B)
    if not os.path.exists(f):
        U = set(A) | set(B)
        tri = free(U)
        opts = [list(itertools.combinations(t, 2)) + [canon(t)] for t in tri]
        need = [e for e in itertools.combinations(range(P), 2) if e not in U] + ORBITS
        sols, count, nodes = xc(need, [], opts, dump=True)
        with open(f + '.tmp', 'w') as g:
            json.dump({'pair': [A, B], 'T': sorted(sorted(tri[j] for j in s) for s in sols), 'nodes': nodes}, g)
        os.replace(f + '.tmp', f)
    d = json.load(open(f))
    assert d['pair'] == json.loads(json.dumps([A, B]))
    return AB, [[tuple(t) for t in T] for T in d['T']], d['nodes']


def read_partition(fname):
    return sorted(tuple(sorted(tuple(sorted(map(int, w.split('-')))) for w in line.split()))
                  for line in open(fname) if line.strip())


def decide(F, L, label):
    """Item 4 at every point of the partition F, given the lists L[M, N]; returns the points that pass."""
    passes = []
    for y, M in enumerate(F):
        V = free(set(M))
        idx = {t: i for i, t in enumerate(V)}
        others = [N for N in F if N != M]
        body = (f'{len(V)} {len(ORBITS)} {len(others)}\n'
                + ''.join(f'{len(L[M, N])}\n' + ''.join(' '.join(str(idx[t]) for t in T) + '\n' for T in L[M, N])
                          for N in others)
                + f'{len(others)} 1\n' + ' '.join(map(str, range(len(others)))) + '\n')
        out = subprocess.run([ASSEMBLE], input=body, capture_output=True, text=True, check=True).stdout
        w = out.split('partitions', 1)[1].split()
        sols = [l for l in out.splitlines() if l.startswith('sol')]
        assert int(w[2]) == len(sols)
        for l in sols:   # a solution is a 14-coloring of G(M_y) with these starters: check it
            Ts = [L[M, N][j] for N, j in zip(others, map(int, l.split()[2:]))]
            assert Counter(t for T in Ts for t in T) == Counter(V)
        print(f'{label} y = {y}: {len(sols)} solutions, {w[4]} nodes, deepest node {w[6]} completions', flush=True)
        if sols:
            passes.append(y)
    return passes


def main():
    t0 = time.time()
    os.makedirs(CACHE, exist_ok=True)
    files = [a for a in sys.argv[1:] if os.path.isfile(a) and a != CACHE]
    if files:
        parts = [(f, read_partition(f)) for f in files]
    else:
        (F,), _ = factorizations(P, starters(P), maxsol=1)
        parts = [('printed', sorted(F))]
    for label, F in parts:
        assert len(F) == P - 2 and all(is_starter(M, P) for M in F)
        assert sorted(e for M in F for e in M) == list(itertools.combinations(range(1, P), 2))
    can = {(M, N): canonical(M, N) for _, F in parts for M, N in itertools.combinations(F, 2)}
    with Pool(arg('--workers', 9)) as pool:
        res = {AB: (Ts, nd) for AB, Ts, nd in pool.imap_unordered(lists, sorted({AB for AB, c in can.values()}))}
    print(f'{len(res)} classes of pairs listed [{time.time() - t0:.0f} s]', flush=True)
    for label, F in parts:
        L, nodes = {}, 0
        for M, N in itertools.combinations(F, 2):
            AB, c = can[M, N]
            Ts = [times(pow(c, -1, P), T) for T in res[AB][0]]
            assert all(is_completion(M, N, T) for T in Ts) and len(set(map(tuple, Ts))) == len(Ts)
            L[M, N] = L[N, M] = Ts
            nodes += res[AB][1]
        counts = [len(L[M, N]) for M, N in itertools.combinations(F, 2)]
        print(f'{label}: 105 pairs, {sum(counts)} completions (min {min(counts)}, max {max(counts)}),'
              f' {nodes} xc nodes, all checked', flush=True)
        passes = decide(F, L, label)
        print(f'{label}: item 4 fails at every point' if not passes else f'{label}: item 4 holds at {passes}')
    print(f'done [{time.time() - t0:.0f} s]')


if __name__ == '__main__':
    main()
