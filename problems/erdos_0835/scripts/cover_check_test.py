"""Tests of cover_check.c, the separate check of step 3 of ../cyclic_star_coloring.md, Section 3.
  1. 300 random small instances, half with a planted cover: the covers of each partition, counted by
     cover_check and by xc (one item per vertex and per starter of the partition).
  2. With FILE (the input written by star_patterned.py --dump-cover): 30 random real partitions, each
     given a planted cover made of three real completions and 11 synthetic blocks; cover_check,
     star_assemble and xc must find the same covers.
Run: cc -O2 -o xc xc.c && cc -O3 -o star_assemble star_assemble.c && cc -O3 -o cover_check
     cover_check.c && python3 cover_check_test.py [FILE]
Expected: 'random instances: 300, disagreements 0' and, with FILE, 'real partitions: 30 with a planted
cover, cover_check agrees, star_assemble agrees'.
"""
import os
import random
import subprocess
import sys
from collections import Counter

import star_patterned as sp
from d17_lsqs20 import xc

HERE = os.path.dirname(os.path.abspath(__file__))


def cover_check(body):
    out = subprocess.run([os.path.join(HERE, 'cover_check'), '1'], input=body, capture_output=True, text=True,
                         check=True).stdout.splitlines()
    return Counter({int(l.split()[1]): int(l.split()[2]) for l in out if l.startswith('sol')})


def reference(V, Q, lists, parts):
    ref = Counter()
    for p, part in enumerate(parts):
        ref[p] = xc(list(range(V + Q)), [], [b + [V + j] for j, s in enumerate(part) for b in lists[s]])[1]
    return +ref


def random_instances(n=300):
    bad = 0
    for seed in range(n):
        r = random.Random(seed)
        Q, K = r.choice([2, 3, 4]), r.choice([2, 3, 5])
        V, S = Q * K, Q + r.choice([0, 2, 4])
        lists = [[r.sample(range(V), K) for _ in range(r.choice([0, 1, 4, 12]))] for _ in range(S)]
        parts = [r.sample(range(S), Q) for _ in range(r.choice([1, 4, 10]))]
        if seed % 2 == 0:
            U = r.sample(range(V), V)
            for j, s in enumerate(parts[0]):
                lists[s].insert(r.randrange(len(lists[s]) + 1), U[j * K:(j + 1) * K])
        bad += cover_check(sp.cover_input(V, K, Q, lists, parts)) != reference(V, Q, lists, parts)
    print(f'random instances: {n}, disagreements {bad}', flush=True)
    return bad == 0


def planted(fname, n=30):
    data = open(fname).read()
    head, tail = data.split('\n14 ', 1)
    head = head.split('\n')
    V, K, S = map(int, head[0].split())
    lists, pos = [], 1
    for s in range(S):
        k = int(head[pos])
        lists.append([list(map(int, head[pos + 1 + j].split())) for j in range(k)])
        pos += 1 + k
    parts = [list(map(int, l.split())) for l in tail.split('\n')[1:] if l.strip()]
    r = random.Random(17)
    chosen = [parts[j] for j in sorted(r.sample(range(len(parts)), n))]
    for part in chosen:
        real = {}
        for j in r.sample(range(14), 14):
            cand = [b for b in lists[part[j]] if all(not set(b) & set(c) for c in real.values())]
            if cand:
                real[j] = r.choice(cand)
            if len(real) == 3:
                break
        used = {v for b in real.values() for v in b}
        rest = r.sample([v for v in range(V) if v not in used], V - len(used))
        for k, j in enumerate(j for j in range(14) if j not in real):
            lists[part[j]].insert(r.randrange(len(lists[part[j]]) + 1), rest[k * K:(k + 1) * K])
    body = sp.cover_input(V, K, 14, lists, chosen)
    ref = reference(V, 14, lists, chosen)
    got = cover_check(body)
    sa = Counter(s[0] for s in sp.assemble(body, 2)[0])
    ok = len(ref) == n and got == ref and sa == ref
    print(f'real partitions: {len(ref)} with a planted cover, cover_check {"agrees" if got == ref else "DIFFERS"},'
          f' star_assemble {"agrees" if sa == ref else "DIFFERS"}')
    return ok


if __name__ == '__main__':
    ok = random_instances()
    if len(sys.argv) > 1:
        ok = planted(sys.argv[1]) and ok
    sys.exit(0 if ok else 1)
