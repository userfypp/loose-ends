"""k = 18, G >= Z_19 x| Z_3 (u acts on O = Z_19 as x -> 7x).  Lemma of cyclic_star_coloring.md at the
u-fixed point y: G(M_y) needs a 16-colouring with col(7t) = pi(col(t)), pi = 1 fixed colour (y')
+ five 3-cycles, M_y and M_y' invariant under x -> 7x.
  starters      : list the x7-invariant starters of Z_19 and their classes under Z_19^*
  inv  [i]      : x7-invariant completions of (M, N) for invariant starters N disjoint from M
  emit i        : exact-cover instance (xc format) of a u-invariant 16-colouring of G(M_i)
"""
import sys
from itertools import combinations
p, w = 19, 7
Zs = list(range(1, p))

def starters():
    out = []
    def rec(left, diffs, cur):
        if not left:
            out.append(frozenset(cur)); return
        a = min(left)
        for b in left:
            if b == a: continue
            d = min((b - a) % p, (a - b) % p)
            if d in diffs: continue
            rec(left - {a, b}, diffs | {d}, cur + [frozenset({a, b})])
    rec(frozenset(Zs), frozenset(), [])
    return out

def mul(c, M):
    return frozenset(frozenset(c * x % p for x in P) for P in M)

ALL = starters()
assert len(ALL) == 25905
INV = sorted([M for M in ALL if mul(w, M) == M], key=lambda M: sorted(tuple(sorted(P)) for P in M))

def classes():
    seen, reps = set(), []
    for M in INV:
        if M in seen: continue
        orb = {mul(c, M) for c in Zs}
        seen |= orb; reps.append(M)
    return reps

def triples_V(M):
    Mset = set(M)
    return [frozenset(t) for t in combinations(range(p), 3)
            if not any(frozenset(e) in Mset for e in combinations(t, 2))]

def orbit_id(t):
    return min(tuple(sorted((x - s) % p for x in t)) for s in range(p))

def inv_completions(M, N):
    """x7-invariant T: one triple per translation orbit, covering exactly pairs outside M u N."""
    excl = set(M) | set(N)
    allowed = [frozenset(t) for t in combinations(range(p), 3)
               if not any(frozenset(e) in excl for e in combinations(t, 2))]
    # group allowed triples into x7-orbits; an option = orbit of triple (1 or 3 triples)
    opts, seen = [], set()
    for t in allowed:
        if t in seen: continue
        o = {t, frozenset(w * x % p for x in t), frozenset(w * w * x % p for x in t)}
        if not all(s in set(allowed) for s in o):
            continue
        seen |= o
        opts.append(list(o))
    # items: translation orbits (primary), pairs outside excl (primary: each covered once)
    orbs = sorted({orbit_id(t) for t in combinations(range(p), 3)})
    oi = {o: i for i, o in enumerate(orbs)}
    pairs = [frozenset(e) for e in combinations(range(p), 2) if frozenset(e) not in excl]
    pi = {e: len(orbs) + i for i, e in enumerate(pairs)}
    rows = []
    for o in opts:
        items = []
        for t in o:
            items.append(oi[orbit_id(t)])
            items += [pi[frozenset(e)] for e in combinations(sorted(t), 2)]
        if len(set(items)) == len(items):
            rows.append((sorted(items), o))
    return len(orbs) + len(pairs), rows

def solve_xc(nitems, rows, maxsol=0):
    import subprocess, os
    inp = f"{nitems} 0 {len(rows)}\n" + "".join(f"{len(r)} " + " ".join(map(str, r)) + "\n" for r, _ in rows)
    xc = os.path.join(os.path.dirname(os.path.abspath(__file__)), "xc")
    out = subprocess.run([xc, str(maxsol), "dump"], input=inp, capture_output=True, text=True).stdout
    sols = [list(map(int, l.split())) for l in out.splitlines() if l and not l.startswith("count")]
    return sols

if __name__ == "__main__":
    cmd = sys.argv[1]
    reps = classes()
    if cmd == "starters":
        print(len(INV), "x7-invariant starters,", len(reps), "classes under Z_19^*")
        for i, M in enumerate(reps):
            disj = [N for N in INV if not (set(N) & set(M))]
            print(i, sorted(tuple(sorted(P)) for P in M), "invariant disjoint:", len(disj))
    elif cmd == "inv":
        sel = [int(sys.argv[2])] if len(sys.argv) > 2 else range(len(reps))
        for i in sel:
            M = reps[i]
            tot = 0
            for N in INV:
                if set(N) & set(M): continue
                n, rows = inv_completions(M, N)
                sols = solve_xc(n, rows)
                # verify each
                for s in sols:
                    T = [t for j in s for t in rows[j][1]]
                    assert len(T) == 51 and len({orbit_id(t) for t in T}) == 51
                    cov = [frozenset(e) for t in T for e in combinations(sorted(t), 2)]
                    assert len(cov) == len(set(cov)) == 171 - 18
                    assert not (set(cov) & (set(M) | set(N)))
                    assert {frozenset(w * x % p for x in t) for t in T} == set(T)
                tot += len(sols)
                print(f"class {i}: N={sorted(tuple(sorted(P)) for P in N)} inv completions {len(sols)}")
            print(f"class {i}: total invariant completions {tot}")

def coloring_instance(M, T0=None, fix_first=False):
    """Exact cover of a u-invariant 16-colouring of G(M); colour 0 fixed, 1+3b+r -> 1+3b+(r+1)%3.
    If T0 is given, colour 0 is fixed to T0 (an x7-invariant completion)."""
    pi = lambda z: 0 if z == 0 else 1 + 3 * ((z - 1) // 3) + ((z - 1) % 3 + 1) % 3
    m7 = lambda t: frozenset(w * x % p for x in t)
    V = triples_V(M)
    Mset = set(M)
    items = {}
    def it(key):
        if key not in items: items[key] = len(items)
        return items[key]
    for t in V: it(('t', t))
    for o in sorted({orbit_id(t) for t in V}):
        for z in range(16): it(('o', o, z))
    for a in range(1, p):
        for z in range(16): it(('p', frozenset({0, a}), z))
    nprim = len(items)
    for e in combinations(range(1, p), 2):
        if frozenset(e) not in Mset:
            for z in range(16): it(('p', frozenset(e), z))
    rows, seen = [], set()
    T0 = set(T0) if T0 is not None else None
    for t in V:
        for z in range(16):
            if (t, z) in seen: continue
            orb = [(t, z), (m7(t), pi(z)), (m7(m7(t)), pi(pi(z)))]
            seen |= set(orb)
            orb = list(dict.fromkeys(orb))
            if T0 is not None and any((s in T0) != (c == 0) for s, c in orb):
                continue
            its = []
            for s, c in orb:
                its.append(items[('t', s)]); its.append(items[('o', orbit_id(s), c)])
                its += [items[('p', frozenset(e), c)] for e in combinations(sorted(s), 2)]
            if len(set(its)) == len(its):
                rows.append((sorted(its), orb))
    return nprim, len(items) - nprim, rows

def write_xc(fn, nprim, nsec, rows):
    with open(fn, "w") as f:
        f.write(f"{nprim} {nsec} {len(rows)}\n")
        for r, _ in rows:
            f.write(f"{len(r)} " + " ".join(map(str, r)) + "\n")

if __name__ == "__main__" and sys.argv[1] == "emit":
    i = int(sys.argv[2]); M = classes()[i]
    mode = sys.argv[3] if len(sys.argv) > 3 else "free"
    if mode == "free":
        npr, ns, rows = coloring_instance(M)
        write_xc(f"frob_c{i}_free.xc", npr, ns, rows)
        print("free:", npr, ns, len(rows))
    else:   # fix T0: all invariant completions of (M, N) for invariant N, one file each
        cnt = 0
        for N in INV:
            if set(N) & set(M): continue
            n, rws = inv_completions(M, N)
            for s in solve_xc(n, rws):
                T = [t for j in s for t in rws[j][1]]
                npr, ns, rows = coloring_instance(M, T)
                write_xc(f"frob_c{i}_T{cnt}.xc", npr, ns, rows)
                cnt += 1
        print("files:", cnt, "last:", npr, ns, len(rows))
