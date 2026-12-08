#!/usr/bin/env python3
"""Construct and verify signed cyclic transversals, using integer arithmetic only."""
from collections import Counter
from itertools import combinations as choose
from math import factorial


def rotate(a, p, j):
    return tuple(sorted((x+j)%p if x<p else x for x in a))


def orbit_reps(items, p):
    left = set(items)
    for t in items:
        if t not in left:
            continue
        cycle = [t]
        u = rotate(t, p, 1)
        while u != t:
            cycle.append(u)
            u = rotate(u, p, 1)
        left.difference_update(cycle)
        yield cycle


def signed_transversal(p, s):
    assert 1 <= s < p and all(p%d for d in range(2, int(p**.5)+1))
    X = range(p+s-1)
    rows = list(choose(X, s-1))
    cols = list(choose(X, s))
    orbits = list(orbit_reps(cols, p))
    assert all(len(orb) == p for orb in orbits)
    reps = {o[0] for o in orbits}

    def incidence(weights):
        result = Counter()
        for a,v in weights.items():
            for r in choose(a,s-1):
                result[r] += v
        return result

    dr = incidence({a:1 for a in reps})
    u = {}
    for o in orbit_reps(rows, p):
        d = [dr[t]-1 for t in o]
        assert sum(d) == 0
        # (g u-u)(o[i]) = u(o[i-1])-u(o[i]).
        val = 0
        for t, z in zip(o,d):
            val -= z
            u[t] = val
        assert val == 0
    assert all(u[rotate(t,p,-1)]-u[t] == dr[t]-1 for t in rows)

    hu = Counter()
    fac = [factorial(j) for j in range(s+1)]
    for r, value in u.items():
        if not value:
            continue
        rr = set(r)
        # Any 2s-1 subset containing r suffices; no symmetry required.
        yy = sorted(rr | set([x for x in X if x not in rr][:s]))
        for a in choose(yy,s):
            j = len(rr.intersection(a))
            hu[a] += value*(-1)**(s-1-j)*fac[j]*fac[s-1-j]
    dhu = incidence(hu)
    assert all(dhu[t] == fac[s]*u[t] for t in rows)

    e = pow(fac[s], -1, p)
    f = (1-e*fac[s])//p
    weights = {}
    for a in cols:
        gy = hu[rotate(a,p,-1)]-hu[a]
        weights[a] = e*(fac[s]*(a in reps)-gy) + f
    assert all(z == 1 for z in incidence(weights).values())
    assert len(incidence(weights)) == len(rows)
    assert all(sum(weights[a] for a in o)==1 for o in orbits)
    if s == p-1 and s%2==0:
        universe = set(X)
        assert all(z == weights[tuple(sorted(universe-set(t)))] for t,z in weights.items())
    print(f"p={p}, s={s}: checked {len(rows)} incidences and {len(orbits)} orbit sums; "
          f"coefficient range [{min(weights.values())},{max(weights.values())}]")


if __name__ == "__main__":
    for p,s in [(2,1),(3,2),(5,2),(5,4),(7,4),(7,6),(11,4),(17,4)]:
        signed_transversal(p,s)
