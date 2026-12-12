"""Computation of Section 3 of ../cyclic_star_coloring.md: G(M*) has no 14-coloring, where
M* = {{x, -x}} is the patterned starter of Z_17.

By the lemma of that note, a 14-coloring of G(M*) is a partition of V(M*) (the 560 triples of Z_17
with no pair of M*) into 14 cyclic completions T_i of pairs (M*, N_i), where M* and the N_i form a
starter partition of the pairs of Z_17 minus 0.
  1. Completions. The 2240 starters disjoint from M* form 140 classes of size 16 under the multipliers,
     which all fix M*. For one N in each class, xc lists every completion of (M*, N) (about 7.5e8 nodes
     each, 8 CPU-hours in all; --workers runs them in parallel; results are cached in --cache, default
     star_patterned_cache in the temp directory). The 16 multipliers map them to the completions of all
     2240 starters, and each image is checked from scratch (is_completion).
  2. Partitions. xc lists the starter partitions through M*, split by the starter on the first pair;
     each is checked to be a partition of the 112 pairs of Z_17 minus 0 outside M*.
  3. Cover. For every partition, star_assemble.c looks for one completion of each of its 14 starters,
     pairwise disjoint; the partitions are split into --parts parts run in parallel. It is first checked
     against xc on random instances, and on 20 real partitions after planting a cover in each. A
     solution would be a 14-coloring and is checked independently.
  4. The completion counts and their SHA-256 are compared with star_patterned_counts.tsv.
Run: cc -O2 -o xc xc.c && cc -O3 -o star_assemble star_assemble.c &&
     python3 star_patterned.py [--workers 9] [--parts 9] [--cache DIR] [--skip-cover] [--dump-cover FILE]
--dump-cover writes the input of step 3, for the separate check cover_check.c.
Expected: '140 classes, 64825 completions ...', '716336 starter partitions through M*',
'no partition has 14 disjoint completions: G(M*) has no 14-coloring' and 'all checks passed'.
"""
import hashlib
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
from multiprocessing import Pool

from starter_factorization import starters, mul, is_starter
from d17_lsqs20 import xc

P = 17
M64 = (1 << 64) - 1
STAR = tuple(sorted((x, P - x) for x in range(1, (P + 1) // 2)))
HERE = os.path.dirname(os.path.abspath(__file__))
ASSEMBLE = os.path.join(HERE, 'star_assemble')
TSV = os.path.join(HERE, 'star_patterned_counts.tsv')


def arg(name, default):
    return type(default)(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


CACHE = arg('--cache', os.path.join(tempfile.gettempdir(), 'star_patterned_cache'))


def canon(t):
    return min(tuple(sorted((x - s) % P for x in t)) for s in range(P))


ORBITS = sorted({canon(t) for t in itertools.combinations(range(P), 3)})


def representatives():
    D = [N for N in starters(P) if not set(N) & set(STAR)]
    seen, R = set(), []
    for N in D:
        if N not in seen:
            orb = {mul(N, c, P) for c in range(1, P)}
            assert len(orb) == 16
            seen |= orb
            R.append(N)
    return D, R


def completions(N):
    U = set(STAR) | set(N)
    tri = [t for t in itertools.combinations(range(P), 3)
           if not any(e in U for e in itertools.combinations(t, 2))]
    opts = [list(itertools.combinations(t, 2)) + [canon(t)] for t in tri]
    need = [e for e in itertools.combinations(range(P), 2) if e not in U] + ORBITS
    sols, count, nodes = xc(need, [], opts, dump=True)
    return sorted(sorted(tri[j] for j in s) for s in sols), nodes


def gaps(t):
    a, b, c = sorted(t)
    g = (b - a, c - b, P - c + a)
    return min(g, g[1:] + g[:1], g[2:] + g[:2])


GAPS = sorted({gaps(t) for t in itertools.combinations(range(P), 3)})


def is_completion(N, T):
    """Independent check of item 3 of Proposition 13.1 for the pair (M*, N); orbits by cyclic gaps."""
    if not is_starter(N, P) or set(N) & set(STAR):
        return False
    if sorted(gaps(t) for t in T) != GAPS:
        return False
    cover = Counter(tuple(sorted(e)) for t in T for e in itertools.combinations(t, 2))
    want = set(itertools.combinations(range(P), 2)) - set(STAR) - set(N)
    return set(cover) == want and set(cover.values()) == {1}


MS = set(STAR)
TRI = [t for t in itertools.combinations(range(P), 3) if not any(e in MS for e in itertools.combinations(t, 2))]
PAIRS = [e for e in itertools.combinations(range(1, P), 2) if e not in MS]
TIDX = {t: i for i, t in enumerate(TRI)}
PK = {e: k for k, e in enumerate(PAIRS)}


def times(c, T):
    return sorted(tuple(sorted(x * c % P for x in t)) for t in T)


def load(i, N):
    """Completions of (M*, N) for representative i: from the cache, or computed by xc and cached."""
    path = os.path.join(CACHE, f'N{i:03d}.json')
    if not os.path.exists(path):
        Ts, nodes = completions(N)
        with open(path + '.tmp', 'w') as f:
            json.dump({'N': N, 'T': Ts, 'nodes': nodes}, f)
        os.replace(path + '.tmp', path)
    d = json.load(open(path))
    assert tuple(map(tuple, d['N'])) == N
    return sorted(sorted(tuple(t) for t in T) for T in d['T']), d['nodes']


def digest(Ts):
    return hashlib.sha256(json.dumps(sorted(Ts)).encode()).hexdigest()


def work(job):
    """Completions for representative i, and a check of all their images under the 16 multipliers."""
    i, N = job
    Ts, nodes = load(i, N)
    assert len(set(map(tuple, Ts))) == len(Ts)
    for T in Ts:
        for c in range(1, P):
            assert is_completion(mul(N, c, P), times(c, T)), (i, c)
    return i, len(Ts), digest(Ts), nodes


def partitions_from(job):
    """The starter partitions through M* in which opts[s] covers the first pair (xc)."""
    s, opts = job
    rest = [t for t in range(len(opts)) if 0 not in opts[t]]
    sols, count, nodes = xc(list(range(len(PAIRS))), [], [opts[s]] + [opts[t] for t in rest], dump=True)
    return [sorted([s] + [rest[k - 1] for k in sol if k]) for sol in sols], nodes


def mix(z):
    """The splitmix64 finalizer, as in partitions_check.c."""
    z = (z + 0x9e3779b97f4a7c15) & M64
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & M64
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & M64
    return z ^ (z >> 31)


def partition_hash(D, plist):
    """The 64-bit hash of a set of starter partitions that partitions_check.c also prints."""
    hs = [mix(sum(1 + P * a + b for a, b in N) & M64) for N in D]
    return sum(mix(sum(hs[s] for s in p) & M64) for p in plist) & M64


def cover_input(L, K, Q, lists, parts):
    return (f'{L} {K} {len(lists)}\n'
            + ''.join(f'{len(B)}\n' + ''.join(' '.join(map(str, b)) + '\n' for b in B) for B in lists)
            + f'{Q} {len(parts)}\n' + ''.join(' '.join(map(str, p)) + '\n' for p in parts))


def assemble(body, parts):
    """Run star_assemble on parts 0..parts-1 in parallel; solutions, totals and depth histogram."""
    procs = [subprocess.Popen([ASSEMBLE, str(k), str(parts)], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, text=True) for k in range(parts)]
    for pr in procs:      # each process reads all of its input before it writes anything
        pr.stdin.write(body)
        pr.stdin.close()
    outs = [pr.stdout.read() for pr in procs]
    assert all(pr.wait() == 0 for pr in procs)
    sols = [list(map(int, l.split()[1:])) for o in outs for l in o.splitlines() if l.startswith('sol')]
    tail = [o.split('partitions', 1)[1].split() for o in outs]
    n, count, nodes = (sum(int(t[k]) for t in tail) for k in (0, 2, 4))
    depth = max(int(t[6]) for t in tail)
    hist = [sum(int(t[k]) for t in tail) for k in range(8, len(tail[0]))]
    assert count == len(sols)
    return sols, n, nodes, depth, hist


def selftest(n_inst=60):
    """star_assemble against xc on random instances, half with a planted solution."""
    for seed in range(n_inst):
        r = random.Random(seed)
        Q, K = r.choice([2, 3, 4]), r.choice([2, 3, 5])
        V, S = Q * K, Q + r.choice([0, 2, 4])
        lists = [[r.sample(range(V), K) for _ in range(r.choice([1, 4, 12]))] for _ in range(S)]
        parts = [r.sample(range(S), Q) for _ in range(r.choice([1, 4, 10]))]
        if seed % 2 == 0:
            U = r.sample(range(V), V)
            for j, s in enumerate(parts[0]):
                lists[s].insert(r.randrange(len(lists[s]) + 1), U[j * K:(j + 1) * K])
        body = cover_input(V, K, Q, lists, parts)
        whole, split = assemble(body, 1)[0], assemble(body, 3)[0]
        ref = Counter()
        for p, part in enumerate(parts):
            ref[p] = xc(list(range(V + Q)), [], [b + [V + j] for j, s in enumerate(part) for b in lists[s]])[1]
        ref = +ref
        assert Counter(s[0] for s in whole) == Counter(s[0] for s in split) == ref, seed
        assert sorted(whole) == sorted(split), seed
    print(f'star_assemble agrees with xc on {n_inst} random instances')


def realtest(L, K, lists, parts, n=20):
    """star_assemble against xc on n of the real partitions, with the real lists, after planting in each
    a cover made of three real completions (pairwise disjoint) and synthetic blocks."""
    r = random.Random(5)
    chosen = [parts[j] for j in sorted(r.sample(range(len(parts)), n))]
    lists = [list(B) for B in lists]
    for part in chosen:
        real = {}
        for j in r.sample(range(len(part)), len(part)):
            cand = [b for b in lists[part[j]] if all(not set(b) & set(c) for c in real.values())]
            if cand:
                real[j] = r.choice(cand)
            if len(real) == 3:
                break
        assert len(real) == 3
        used = {v for b in real.values() for v in b}
        rest = r.sample([v for v in range(L) if v not in used], L - len(used))
        for k, j in enumerate(j for j in range(len(part)) if j not in real):
            lists[part[j]].insert(r.randrange(len(lists[part[j]]) + 1), rest[k * K:(k + 1) * K])
    sols = assemble(cover_input(L, K, len(chosen[0]), lists, chosen), 2)[0]
    ref = Counter()
    for p, part in enumerate(chosen):
        ref[p] = xc(list(range(L + len(part))), [], [b + [L + j] for j, s in enumerate(part) for b in lists[s]])[1]
    assert Counter(s[0] for s in sols) == +ref and len(+ref) == n
    print(f'star_assemble agrees with xc on {n} real partitions with planted covers')


def main():
    t0 = time.time()
    workers, parts = arg('--workers', 9), arg('--parts', 9)
    os.makedirs(CACHE, exist_ok=True)
    selftest()
    D, R = representatives()
    assert len(D) == 2240 and len(R) == 140

    # 1. completions
    with Pool(workers) as pool:
        res = {i: rest for i, *rest in pool.imap_unordered(work, list(enumerate(R)))}
    counts = [res[i][0] for i in range(len(R))]
    rows = [f'{i}\t{" ".join(f"{a},{b}" for a, b in R[i])}\t{counts[i]}\t{res[i][1]}' for i in range(len(R))]
    if os.path.exists(TSV) and '--write-tsv' not in sys.argv:
        assert open(TSV).read().splitlines() == rows, 'completion lists differ from star_patterned_counts.tsv'
        print('completion counts and hashes agree with star_patterned_counts.tsv')
    else:
        open(TSV, 'w').write('\n'.join(rows) + '\n')
        print('wrote', TSV)
    print(f'{len(R)} classes, {sum(counts)} completions (min {min(counts)}, max {max(counts)}),'
          f' {sum(res[i][2] for i in res)} xc nodes; all {16 * sum(counts)} images checked'
          f' [{time.time() - t0:.0f} s]', flush=True)
    if '--skip-cover' in sys.argv:
        print('partitions and cover skipped (--skip-cover)')
        return

    # 2. starter partitions through M*
    opts = [sorted(PK[e] for e in N) for N in D]
    with Pool(workers) as pool:
        out = pool.map(partitions_from, [(s, opts) for s in range(len(D)) if 0 in opts[s]])
    plist = sorted(p for ps, _ in out for p in ps)
    assert len(set(map(tuple, plist))) == len(plist)
    assert all(sorted(k for s in p for k in opts[s]) == list(range(len(PAIRS))) for p in plist)
    assert all(a < b for N in D for a, b in N)
    print(f'{len(plist)} starter partitions through M* ({sum(nd for _, nd in out)} xc nodes), all checked;'
          f' hash {partition_hash(D, plist)} (compare with partitions_check.c)'
          f' [{time.time() - t0:.0f} s]', flush=True)

    # 3. one completion per starter, pairwise disjoint
    DIDX = {N: s for s, N in enumerate(D)}
    rep = {DIDX[mul(N, c, P)]: (i, c) for i, N in enumerate(R) for c in range(1, P)}
    assert sorted(rep) == list(range(len(D)))
    Ts = [load(i, N)[0] for i, N in enumerate(R)]
    tperm = {c: [TIDX[tuple(sorted(x * c % P for x in t))] for t in TRI] for c in range(1, P)}
    base = [[[TIDX[t] for t in T] for T in Ti] for Ti in Ts]
    lists = [[[tperm[c][v] for v in b] for b in base[i]] for i, c in (rep[s] for s in range(len(D)))]
    realtest(len(TRI), len(ORBITS), lists, plist)
    body = cover_input(len(TRI), len(ORBITS), P - 3, lists, plist)
    if '--dump-cover' in sys.argv:   # the same input for cover_check.c
        open(arg('--dump-cover', ''), 'w').write(body)
    sols, n, nodes, depth, hist = assemble(body, parts)
    assert n == len(plist)
    print(f'{n} partitions searched: {len(sols)} solutions, {nodes} nodes, deepest node {depth} blocks;'
          f' partitions by deepest node: {dict((d, h) for d, h in enumerate(hist) if h)}'
          f' [{time.time() - t0:.0f} s]')
    for p, *js in sols:   # a solution would be a 14-coloring of G(M*): check it independently
        bl = [(D[s], times(rep[s][1], Ts[rep[s][0]][j])) for s, j in zip(plist[p], js)]
        ok = (Counter(t for N, T in bl for t in T) == Counter(TRI)
              and all(is_completion(N, T) for N, T in bl))
        print('14-coloring of G(M*) found, checked:', ok, [N for N, T in bl])
    if not sols:
        print('no partition has 14 disjoint completions: G(M*) has no 14-coloring')
    print('all checks passed')


if __name__ == '__main__':
    main()
