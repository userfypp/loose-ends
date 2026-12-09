"""Independent check of step 1 of ../cyclic_star_coloring.md, Section 3: recompute the completion
lists of the 140 pairs (M*, N) with completions.c, which does not share code with xc.c, and compare
their counts and SHA-256 hashes with star_patterned_counts.tsv (written from the xc lists).
Run: cc -O3 -o completions completions.c && python3 completions_check.py [--workers 9]
About 17 CPU-hours. Expected: 'all 140 completion lists agree with star_patterned_counts.tsv'.
"""
import hashlib
import json
import os
import subprocess
import sys
import time
from multiprocessing import Pool

P = 17
HERE = os.path.dirname(os.path.abspath(__file__))
STAR = [(x, P - x) for x in range(1, (P + 1) // 2)]


def check(row):
    i, N, count, digest = row
    inp = f'{P}\n' + ''.join(f'{a} {b}\n' for a, b in STAR + N)
    out = subprocess.run([os.path.join(HERE, 'completions')], input=inp, capture_output=True, text=True,
                         check=True).stdout.splitlines()
    Ts = sorted(sorted(tuple(map(int, w.split(','))) for w in line.split()) for line in out[:-1])
    w = out[-1].split()
    assert w[0] == 'count' and int(w[1]) == len(Ts)
    d = hashlib.sha256(json.dumps(sorted(Ts)).encode()).hexdigest()
    return i, len(Ts) == count and d == digest, len(Ts), int(w[3])


def main():
    t0 = time.time()
    rows = []
    for line in open(os.path.join(HERE, 'star_patterned_counts.tsv')):
        i, N, count, digest = line.rstrip('\n').split('\t')
        rows.append((int(i), [tuple(map(int, e.split(','))) for e in N.split()], int(count), digest))
    if '--rows' in sys.argv:
        a, b = map(int, sys.argv[sys.argv.index('--rows') + 1].split('-'))
        rows = rows[a:b + 1]
    workers = int(sys.argv[sys.argv.index('--workers') + 1]) if '--workers' in sys.argv else 9
    bad, total, nodes = [], 0, 0
    with Pool(workers) as pool:
        for i, ok, n, nd in pool.imap_unordered(check, rows):
            total += n
            nodes += nd
            if not ok:
                bad.append(i)
            print(f'row {i}: {n} completions, {nd} nodes, {"agrees" if ok else "DIFFERS"}'
                  f' [{time.time() - t0:.0f} s]', flush=True)
    print(f'{len(rows)} lists, {total} completions, {nodes} nodes')
    if bad:
        print('lists that differ:', sorted(bad))
        sys.exit(1)
    print(f'all {len(rows)} completion lists agree with star_patterned_counts.tsv')


if __name__ == '__main__':
    main()
