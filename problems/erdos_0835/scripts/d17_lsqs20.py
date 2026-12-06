"""No D_17-invariant cyclic large set of SQS(20): exhaustive exact-cover search.

Points: Z_17 = {0..16} and three fixed points 17, 18, 19. The reflection s maps x -> -x on
Z_17, fixes 17 and swaps 18 and 19. We look for an SQS(20) S_0 (every 3-set in exactly one
block) that meets every Z_17-orbit of 4-sets exactly once and satisfies s(S_0) = S_0. By
Remark 7.2 of ../research_notes.md, a coloring for Erdős #835 at k = 16 whose symmetry group
contains D_17 would give such an S_0.

Exact cover: items are the 1140 triples and the 285 Z_17-orbits of 4-sets, each covered
exactly once; options are the s-orbits {B, sB} of 4-sets that do not repeat a triple or an
orbit. The search has three steps, each a relaxation of the full problem, then a full check.
  1. Blocks through 17: cover every item containing 17 exactly once (other items at most
     once). Multiplication x -> u x (u in Z_17^*) maps the problem to itself, so one
     representative per class suffices: 33136 solutions in 2071 classes.
  2. For each class, blocks through 18 (and so, by s, through 19): cover every remaining
     item containing 18 exactly once, other items at most once.
  3. For each pair from steps 1-2, every remaining item exactly once (the finite blocks).
Expected: no pair survives step 3, so S_0 does not exist.

Usage (after cc -O2 -o xc xc.c in this directory):
  python3 d17_lsqs20.py controls          checks xc on known counts (n-queens with secondary
                                          items, perfect matchings, STS(7), STS(9)) and runs the
                                          same pipeline one level down, where solutions exist:
                                          the D_17-invariant and the cyclic LSTS(19)
  python3 d17_lsqs20.py cases             step 1; writes d17_cases.txt (2071 lines)
  python3 d17_lsqs20.py run FIRST LAST    steps 2-3 for classes FIRST..LAST-1; appends to
                                          d17_results.txt one line per class:
                                          'class n_T1 completions nodes'
  python3 d17_lsqs20.py summary           checks that every class has a line with 0 completions
  python3 d17_lsqs20.py small             the same search for cyclic LSQS(10), LSQS(14) and
                                          LSQS(16) (Z_P + 3 fixed points), with and without the
                                          reflection
  python3 d17_lsqs20.py estimate          Knuth's random-probe estimate (./xc estimate) of the
                                          search tree for all cyclic LSTS(19) on Z_17 + 2 points,
                                          the first step of the same method without the
                                          reflection; calibrated on STS(9) (840) and on step 1
                                          above (33136)
The full run takes about 10 hours on 4 cores (about 60 s per class).
"""
import os
import subprocess
import sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
XC = os.path.join(HERE, 'xc')


class Problem:
    """Cyclic large set LS(t, t+1, P + |F|): Z_P on 0..P-1 and fixed points F (listed in the
    order used by the search), with the reflection x -> -x on Z_P acting on F by sF."""

    def __init__(self, P, t, F, sF):
        self.P, self.t, self.F, self.sF = P, t, F, sF
        self.V = P + len(F)
        self.options = []
        for b in combinations(range(self.V), t + 1):
            p = self.refl(b)
            if p < b:
                continue
            blocks = (b,) if p == b else (b, p)
            keys = [k for x in blocks for k in (*combinations(x, t), self.orbit(x))]
            if len(set(keys)) == len(keys):
                self.options.append((blocks, keys))
        self.items = {k for _, ks in self.options for k in ks}

    def refl(self, b):
        if self.sF is None:                          # no reflection: plain cyclic case
            return tuple(b)
        return tuple(sorted((-x) % self.P if x < self.P else self.sF[x] for x in b))

    def orbit(self, b):
        P = self.P
        return min(tuple(sorted((x + s) % P if x < P else x for x in b)) for s in range(P))

    def mult(self, b, u):
        return tuple(sorted(u * x % self.P if x < self.P else x for x in b))

    def keys_of(self, sel):
        ks = [k for i in sel for k in self.options[i][1]]
        assert len(ks) == len(set(ks))
        return set(ks)

    def step1(self):
        """Options through F[0]; returns (number of solutions, one representative per class
        under x -> u x, sorted by canonical form)."""
        f = self.F[0]
        opts = [(i, ks) for i, (bl, ks) in enumerate(self.options) if any(f in b for b in bl)]
        need = {k for k in self.items if f in k}
        sec = {k for _, ks in opts for k in ks} - need
        sols, count, _ = xc(sorted(need, key=str), sorted(sec, key=str), [ks for _, ks in opts], dump=True)
        classes = {}
        for s in sols:
            sel = sorted(opts[j][0] for j in s)
            blocks = [b for i in sel for b in self.options[i][0]]
            canon = min(tuple(sorted(self.mult(b, u) for b in blocks)) for u in range(1, self.P))
            classes.setdefault(canon, sel)
        return count, [classes[c] for c in sorted(classes)]

    def extend(self, sel, level, maxsol=0):
        """All extensions of sel by options through F[level] (avoiding F[:level]); items
        containing F[level] exactly once, the others at most once."""
        f, done = self.F[level], self.F[:level]
        used = self.keys_of(sel)
        opts = [(i, ks) for i, (bl, ks) in enumerate(self.options)
                if any(f in b for b in bl) and not any(g in b for b in bl for g in done)
                and not any(k in used for k in ks)]
        need = {k for k in self.items if f in k} - used
        covered = {k for _, ks in opts for k in ks}
        if not need <= covered:
            return [], 0
        sols, _, nodes = xc(sorted(need, key=str), sorted(covered - need, key=str),
                            [ks for _, ks in opts], dump=True, maxsol=maxsol)
        return [sel + [opts[j][0] for j in s] for s in sols], nodes

    def complete(self, sel):
        """Number (0 or 1) of completions of sel covering every remaining item exactly once."""
        used = self.keys_of(sel)
        rest = [ks for _, ks in self.options if not any(k in used for k in ks)]
        need = self.items - used
        if not need <= {k for ks in rest for k in ks}:
            return 0
        return xc(sorted(need, key=str), [], rest, maxsol=1)[1]

    def search(self, sel, stop_at_first=False):
        """Extend sel through F[1], then run the final check on each extension.
        Returns (number of extensions, number of completions, nodes)."""
        partial, nodes = self.extend(sel, 1)
        found = 0
        for s in partial:
            found += self.complete(s)
            if found and stop_at_first:
                break
        return len(partial), found, nodes


def xc(prim, sec, opts, dump=False, maxsol=0):
    """Run xc; returns (solutions as option indices, count, nodes)."""
    idx = {k: i for i, k in enumerate(list(prim) + list(sec))}
    lines = [f"{len(prim)} {len(sec)} {len(opts)}"]
    lines += [f"{len(ks)} " + ' '.join(str(idx[k]) for k in ks) for ks in opts]
    args = [XC, str(maxsol)] + (['dump'] if dump else [])
    p = subprocess.run(args, input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True)
    out = p.stdout.split('\n')
    end = next(i for i, l in enumerate(out) if l.startswith('count'))
    count = int(out[end].split()[1])
    sols = [list(map(int, l.split())) for l in out[:end]]   # an empty line is the empty cover
    assert not dump or len(sols) == count
    nodes = int(p.stderr.split()[-1])
    return sols, count, nodes


def estimate(prim, sec, opts, probes, seed):
    idx = {k: i for i, k in enumerate(list(prim) + list(sec))}
    lines = [f"{len(prim)} {len(sec)} {len(opts)}"]
    lines += [f"{len(ks)} " + ' '.join(str(idx[k]) for k in ks) for ks in opts]
    p = subprocess.run([XC, 'estimate', str(probes), str(seed)], input='\n'.join(lines) + '\n',
                       capture_output=True, text=True, check=True)
    w = p.stdout.split()
    return float(w[3]), float(w[5]), float(w[7])          # nodes, solutions, standard error


def main_problem():
    """The case of the claim: P = 17, SQS (t = 3), F = 17 (fixed by s), 18, 19 (swapped)."""
    pr = Problem(17, 3, [17, 18, 19], {17: 17, 18: 19, 19: 18})
    assert len(pr.items) == 1140 + 285
    return pr


def controls():
    def count(prim, sec, opts):
        return xc(prim, sec, opts)[1]
    q = []
    for n in range(1, 11):
        opts = [[('r', r), ('c', c), ('d', r + c), ('e', r - c)] for r in range(n) for c in range(n)]
        sec = sorted({k for o in opts for k in o if k[0] in 'de'})
        q.append(count([('r', i) for i in range(n)] + [('c', i) for i in range(n)], sec, opts))
    assert q == [1, 0, 0, 2, 10, 4, 40, 92, 352, 724], q
    for m, want in [(3, 15), (5, 945), (6, 10395)]:
        assert count(list(range(2 * m)), [], [list(e) for e in combinations(range(2 * m), 2)]) == want
    for v, want in [(7, 30), (9, 840)]:
        pairs = list(combinations(range(v), 2))
        assert count(pairs, [], [list(combinations(t, 2)) for t in combinations(range(v), 3)]) == want
    print('xc: n-queens, perfect matchings, STS(7) and STS(9) counts correct')
    # Positive control: the same pipeline one level down, D_17-invariant cyclic LSTS(19)
    # (Z_17 + two fixed points swapped by the reflection), which exists.
    pr = Problem(17, 2, [17, 18], {17: 18, 18: 17})
    n, cases = pr.step1()
    found = 0
    for sel in cases:
        found += pr.search(sel, stop_at_first=True)[1]
        if found:
            break
    print(f'LSTS(19) control: {n} solutions through 17 in {len(cases)} classes; a completion found: {bool(found)}')
    assert found
    # Second control, exercising the step through 18: cyclic LSTS(19) without reflection
    # (the certificate in cyclic_large_set.py shows that it exists).
    pr = Problem(17, 2, [17, 18], None)
    n, cases = pr.step1()
    found = ext = 0
    for sel in cases:
        e, f, _ = pr.search(sel, stop_at_first=True)
        ext += e
        found += f
        if found:
            break
    print(f'cyclic LSTS(19) control: {len(cases)} classes through 17; '
          f'{ext} extensions through 18 tried; a completion found: {bool(found)}')
    assert found and ext


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'controls'
    if cmd == 'controls':
        controls()
        return
    if cmd == 'estimate':
        pairs = list(combinations(range(9), 2))
        n, sols, se = estimate(pairs, [], [list(combinations(t, 3 - 1)) for t in combinations(range(9), 3)], 100000, 1)
        print(f'STS(9): estimated {sols:.0f} solutions (true 840)')
        assert round(sols) == 840
        pr = main_problem()
        f = pr.F[0]
        opts = [ks for bl, ks in pr.options if any(f in b for b in bl)]
        need = {k for k in pr.items if f in k}
        sec = {k for ks in opts for k in ks} - need
        n, sols, se = estimate(sorted(need, key=str), sorted(sec, key=str), opts, 20000, 1)
        print(f'step 1 of the D_17 search: estimated {sols:.3g} +- {se:.2g} solutions (true 33136), {n:.3g} nodes')
        assert abs(sols - 33136) < 4 * se
        pr = Problem(17, 2, [17, 18], None)
        n, sols, se = estimate(sorted(pr.items, key=str), [], [ks for _, ks in pr.options], 20000, 1)
        print(f'all cyclic LSTS(19): estimated {n:.2g} nodes')
        return
    pr = main_problem()
    cases_file = os.path.join(HERE, 'd17_cases.txt')
    results_file = os.path.join(HERE, 'd17_results.txt')
    if cmd == 'cases':
        count, cases = pr.step1()
        print('step 1:', count, 'solutions,', len(cases), 'classes')
        assert count == 33136 and len(cases) == 2071
        with open(cases_file, 'w') as f:
            for sel in cases:
                f.write(' '.join(map(str, sel)) + '\n')
    elif cmd == 'run':
        first, last = int(sys.argv[2]), int(sys.argv[3])
        cases = [list(map(int, l.split())) for l in open(cases_file)]
        done = set()
        if os.path.exists(results_file):
            done = {int(l.split()[0]) for l in open(results_file) if l.strip()}
        for c in range(first, min(last, len(cases))):
            if c in done:
                continue
            n1, found, nodes = pr.search(cases[c])
            with open(results_file, 'a') as f:
                f.write(f'{c} {n1} {found} {nodes}\n')
            print(c, n1, found, nodes, flush=True)
    elif cmd == 'small':
        for P in (7, 11, 13):
            for name, sF in (('dihedral', {P: P, P + 1: P + 2, P + 2: P + 1}), ('cyclic', None)):
                pr = Problem(P, 3, [P, P + 1, P + 2], sF)
                n, cases = pr.step1()
                ext = found = 0
                for sel in cases:
                    e, f, _ = pr.search(sel)
                    ext += e
                    found += f
                print(f'{name} LSQS({P + 3}): {n} choices through {P} in {len(cases)} classes, '
                      f'{ext} extensions through {P + 1}, {found} completions', flush=True)
    elif cmd == 'summary':
        rows = {}
        for l in open(results_file):
            c, n1, found, nodes = map(int, l.split())
            rows[c] = (n1, found)
        missing = [c for c in range(2071) if c not in rows]
        bad = [c for c, (n1, f) in rows.items() if f]
        print(f'{len(rows)} classes done, {len(missing)} missing, '
              f'{sum(r[0] for r in rows.values())} choices of the blocks through 18, '
              f'{len(bad)} with a completion')
        if not missing and not bad:
            print('no D_17-invariant cyclic LSQS(20)')


if __name__ == '__main__':
    main()
