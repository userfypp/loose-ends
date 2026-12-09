"""Item 4 of Proposition 13.1 at the least class of the starter partitions of Z_17 (Section 5 of
../cyclic_star_coloring.md). Running it for i = 1, ..., 101 would decide G = Z_17 at k = 16.

partitions_count.c orders the 242 multiplier classes of starters (M* first, then the classes with a
pair {x,-x}) and lists, for the class of order i with least member M_i, the partitions through M_i
that use only starters of classes of order >= i. Up to the multipliers these are all the
partitions whose least class is i, and every partition has a least class among the first 102
(Section 0 of partitions_count.c). For class i this script
  1. checks the class table of partitions_count against its own computation of the classes, lists
     the partitions (in --parts parallel parts) and checks that each is a starter partition through
     M_i with all its starters in classes of order >= i;
  2. lists the completions of (M_i, N) for every starter N used by these partitions, by xc, with the
     cache of star_partition.py (one list per class of pairs under the multipliers, --cache), and
     checks every completion from scratch;
  3. runs star_assemble: for each partition, 14 pairwise disjoint completions, one for each pair
     (M_i, N) with N in the partition, would be item 4 at the point of M_i. A solution is checked.
Class 0 (M*) is Section 3 (star_patterned.py). --count-only stops after step 1 and prints the
number of lists that step 2 needs. --shard k K computes only part k of K of these lists and stops,
so that several machines can fill one cache (the lists are files named by their pair; copy them
together and run without --shard).
Run: cc -O2 -o xc xc.c && cc -O3 -o star_assemble star_assemble.c && cc -O3 -o partitions_count
     partitions_count.c && python3 star_class.py i [--workers 9] [--parts 9] [--cache DIR]
     [--count-only | --shard k K]
Expected for each class: '... item 4 fails at the point of M_i in every partition'.
"""
import itertools
import os
import subprocess
import sys
import time
from collections import Counter
from multiprocessing import Pool

import star_partition as spart
from star_patterned import assemble, cover_input
from starter_factorization import is_starter, mul

P = 17
HERE = os.path.dirname(os.path.abspath(__file__))
COUNT = os.path.join(HERE, 'partitions_count')


def arg(name, default):
    return type(default)(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def table():
    """The starters in the order of partitions_count, and its classes, checked here."""
    out = subprocess.run([COUNT, 'table'], capture_output=True, text=True, check=True).stdout.splitlines()
    S = [tuple(tuple(map(int, w.split('-'))) for w in l.split()[1:]) for l in out if not l.startswith('class')]
    reps = [int(l.split()[3]) for l in out if l.startswith('class')]
    assert len(S) == 3857 and len(set(S)) == len(S) and all(is_starter(M, P) for M in S)
    idx = {M: s for s, M in enumerate(S)}
    rep = [min(idx[mul(M, c, P)] for c in range(1, P)) for M in S]
    nsym = [sum(a + b == P for a, b in M) for M in S]
    order = sorted(set(rep), key=lambda r: (nsym[r] != 8, -nsym[r], r))
    assert reps == order, 'class order differs from partitions_count'
    return S, rep, {r: i for i, r in enumerate(order)}, order


def dump(job):
    i, k, K = job
    out = subprocess.run([COUNT, 'dump', str(i), str(k), str(K)], capture_output=True, text=True, check=True).stdout
    return [tuple(map(int, l.split())) for l in out.splitlines()]


def main():
    t0 = time.time()
    i = int(sys.argv[1])
    workers, parts = arg('--workers', 9), arg('--parts', 9)
    S, rep, pos, order = table()
    assert 1 <= i < 102 and sum(a + b == P for a, b in S[order[i]]) >= 1
    Mi = S[order[i]]
    with Pool(workers) as pool:
        plist = sorted(p for ps in pool.map(dump, [(i, k, 4 * parts) for k in range(4 * parts)]) for p in ps)
    allpairs = list(itertools.combinations(range(1, P), 2))
    for p in plist:
        assert len(p) == P - 3 and sorted(e for s in (order[i],) + p for e in S[s]) == allpairs
        assert all(pos[rep[s]] >= i for s in p)
    assert len(set(plist)) == len(plist)
    used = sorted({s for p in plist for s in p})
    print(f'class {i}: M_i = {" ".join(f"{a}-{b}" for a, b in Mi)}; {len(plist)} partitions through M_i with'
          f' least class {i}, all checked; {len(used)} starters used [{time.time() - t0:.0f} s]', flush=True)
    if '--count-only' in sys.argv or not plist:
        print(f'{len(used)} lists needed')
        return
    os.makedirs(spart.CACHE, exist_ok=True)
    can = {s: spart.canonical(Mi, S[s]) for s in used}
    todo = sorted({AB for AB, c in can.values()})
    if '--shard' in sys.argv:   # lists only, part k of K: for several machines sharing the cache
        k, K = (int(sys.argv[sys.argv.index('--shard') + j]) for j in (1, 2))
        with Pool(workers) as pool:
            n = sum(1 for _ in pool.imap_unordered(spart.lists, todo[k::K]))
        print(f'{n} of the {len(todo)} lists of class {i} are in {spart.CACHE} [{time.time() - t0:.0f} s]')
        return
    with Pool(workers) as pool:
        res = {AB: (Ts, nd) for AB, Ts, nd in pool.imap_unordered(spart.lists, todo)}
    V = spart.free(set(Mi))
    tid = {t: v for v, t in enumerate(V)}
    blocks, total, nodes = [], 0, 0
    for s in used:
        AB, c = can[s]
        Ts = [spart.times(pow(c, -1, P), T) for T in res[AB][0]]
        assert all(spart.is_completion(Mi, S[s], T) for T in Ts) and len(set(map(tuple, Ts))) == len(Ts)
        blocks.append([[tid[t] for t in T] for T in Ts])
        total += len(Ts)
        nodes += res[AB][1]
    print(f'{len(used)} lists, {total} completions, {nodes} xc nodes, all checked [{time.time() - t0:.0f} s]', flush=True)
    upos = {s: j for j, s in enumerate(used)}
    sols, n, cnodes, depth, hist = assemble(cover_input(len(V), len(spart.ORBITS), P - 3, blocks,
                                                        [[upos[s] for s in p] for p in plist]), parts)
    assert n == len(plist)
    print(f'{n} partitions searched: {len(sols)} solutions, {cnodes} nodes, deepest node {depth} completions'
          f' [{time.time() - t0:.0f} s]')
    for q, *js in sols:   # item 4 at M_i in partition q: check it
        Ts = [blocks[upos[s]][j] for s, j in zip(plist[q], js)]
        ok = Counter(v for T in Ts for v in T) == Counter(range(len(V)))
        print('item 4 holds at M_i in partition', [S[s] for s in plist[q]], 'checked:', ok)
    if not sols:
        print(f'class {i}: item 4 fails at the point of M_i in every partition')


if __name__ == '__main__':
    main()
