"""Checks for Section 11 of ../research_notes.md (symmetries of a coloring at k = 18).

  1. Lists the prime-order symmetry types (q, m, e, a, f) that pass Theorem 6.1 at k = 18
     (check_symmetry.survivors) and compares them with the table of Section 11. After
     Corollary 10.4 removes the involution with 2 fixed points, every nonidentity type fixes
     at most 17 points.
  2. Multipliers normalizing a (k+1)-cycle: an element u acting on the cycle as x -> a x with
     a of order d, and on the k-1 other points with cycle lengths dividing d. The script lists
     the d for which every prime-order power of u has an admissible type, with the color type
     forced by the normalizer (one fixed color, the rest in cycles of length q). Expected:
     d in {1, 2} at k = 16 (Corollary 6.3: Z_17 or D_17), d in {1, 3} at k = 18 with u of type
     five 3-cycles and 2 fixed points outside the cycle (Proposition 11.1). Negative control:
     without Corollary 10.4, d = 2 reappears at k = 18.
  3. Sylow counts used for the orders 380 and 1140 in the proof of Proposition 11.1.
  4. The parity identity 2I = n C(n,2) + C(n,3) (mod 4) for an SQS(2n) with a fixed-point-free
     involution and I invariant blocks, on solutions of orders 10, 14, 16 found by exact cover;
     a deliberately wrong identity (without the C(n,3) term) is contradicted.
  5. Element orders at k = 18 (Corollary 11.2): joint cycle types (points, colors) whose
     prime-order powers all have a type of the table after Corollaries 10.4, 12.4 and 14.2.
     The color action need not be faithful. Expected orders 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 17,
     18, 19, 34, 35, 36. Negative control: without Corollaries 12.4 and 14.2 the orders 10, 15
     and 30 reappear.
  6. Section 15: a fixed-point-free involutory symmetry fixes every color, and none exists for
     k = 0 (mod 4). With this, the element orders at k = 16 are 1, 2, 3, 5, 7, 14, 15, 17, and
     at k = 18 they are unchanged (the involution type is eighteen 2-cycles with 19 fixed
     colors). Negative control: keeping the fixed-point-free involutions at k = 16 brings back
     the orders 4, 6, 8, 10 and 16.
With the argument 'estimate' it also runs Knuth's estimator on the Z_19 x| Z_3-invariant cyclic
LSQS(22) of Section 11 (about 3 minutes): step 1 about 2e18 nodes, whole problem about 3e21.

Run: cc -O2 -o xc xc.c && python3 k18_symmetry.py   (about 30 seconds)
Expected: the lines above and 'all checks passed'.
"""
import sys
from itertools import combinations
from math import comb, gcd, lcm

from check_symmetry import survivors, partitions, power_type, is_prime
from d17_lsqs20 import xc, estimate


def types(k, cor104=True):
    surv = set(survivors(k))
    if cor104 and k % 8 in (2, 4) and is_prime(k + 1):
        surv = {t for t in surv if not (t[0] == 2 and t[2] > 0)}       # Corollary 10.4
    return surv


def multipliers(k, cor104=True):
    """d -> F-cycle types (partition of k-1) of a multiplier of order d on the (k+1)-cycle."""
    P, surv, out = k + 1, types(k, cor104), {}
    for d in (d for d in range(1, k + 1) if k % d == 0):
        qs = [q for q in range(2, d + 1) if d % q == 0 and is_prime(q)]
        divs = [x for x in range(1, d + 1) if d % x == 0]
        for pf in partitions(k - 1, divs):
            ct = dict(pf)
            ct[1] = ct.get(1, 0) + 1                    # the fixed point on the cycle
            if d > 1:
                ct[d] = ct.get(d, 0) + (P - 1) // d
            if all((q, *power_type(ct, d // q, q), (P - 1) // q, 1) in surv for q in qs):
                out.setdefault(d, []).append(dict(sorted(pf.items())))
    return out


def int_partitions(n, maxp=None):
    maxp = n if maxp is None else maxp
    if n == 0:
        yield {}
        return
    for p in range(min(n, maxp), 0, -1):
        for r in int_partitions(n - p, p):
            r = dict(r)
            r[p] = r.get(p, 0) + 1
            yield r


def element_orders(k, allowed):
    """n -> point cycle types of elements of order n with some color cycle type (lcm dividing n)
    whose prime-order powers all have a type in `allowed`."""
    ctypes = list(int_partitions(k + 1))
    found = {}
    for pt in int_partitions(2 * k):
        n = lcm(*pt)
        if n == 1:
            continue
        primes = [q for q in range(2, n + 1) if n % q == 0 and is_prime(q)]
        for ct in ctypes:
            if n % lcm(*ct):
                continue
            if all((q, *power_type(pt, n // q, q), *color_power(ct, n // q)) in allowed
                   for q in primes):
                found.setdefault(n, []).append(dict(sorted(pt.items())))
                break
    return found


def color_power(ct, d):
    """(number of nontrivial cycles, number of fixed points) of the d-th power."""
    a = f = 0
    for length, count in ct.items():
        g = gcd(length, d)
        if length // g == 1:
            f += count * length
        else:
            a += count * g
    return a, f


def sylow_counts(n, p):
    m = n
    while m % p == 0:
        m //= p
    return [x for x in range(1, m + 1) if m % x == 0 and x % p == 1]


def fpf_sqs(v, maxsol):
    """SQS(v) on 0..v-1 invariant under x -> x xor 1 (fixed-point-free)."""
    s = lambda x: x ^ 1
    opts, blocks = [], []
    for b in combinations(range(v), 4):
        p = tuple(sorted(s(x) for x in b))
        if p < b:
            continue
        o = [b] if p == b else [b, p]
        ks = [t for x in o for t in combinations(x, 3)]
        if len(set(ks)) == len(ks):
            opts.append(ks)
            blocks.append(o)
    sols, _, _ = xc(list(combinations(range(v), 3)), [], opts, dump=True, maxsol=maxsol)
    return [[b for j in sol for b in blocks[j]] for sol in sols]


def lsqs22_z57():
    """Exact cover for the u-invariant cyclic LSQS(22): Z_19 on 0..18, u: x -> 7x, (19 20 21)."""
    P, w, cyc = 19, 7, {19: 20, 20: 21, 21: 19}
    u = lambda b: tuple(sorted(w * x % P if x < P else cyc[x] for x in b))
    orbit = lambda b: min(tuple(sorted((x + s) % P if x < P else x for x in b)) for s in range(P))
    opts, seen = [], set()
    for b in combinations(range(22), 4):
        if b in seen:
            continue
        o = [b]
        while u(o[-1]) != b:
            o.append(u(o[-1]))
        seen.update(o)
        ks = [t for x in o for t in (*combinations(x, 3), orbit(x))]
        if len(set(ks)) == len(ks):
            opts.append(ks)
    items = sorted({t for ks in opts for t in ks}, key=str)
    assert len(items) == comb(22, 3) + comb(22, 4) // 19
    return opts, items


EXPECTED_18 = {(2, 17, 2, 9, 1), (3, 11, 3, 6, 1), (5, 6, 6, 3, 4), (11, 3, 3, 1, 8),
               (17, 2, 2, 1, 2), (19, 1, 17, 1, 0)}
EXPECTED_18 |= {(2, 18, 0, a, 19 - 2 * a) for a in range(10)}
EXPECTED_18 |= {(3, 12, 0, a, 19 - 3 * a) for a in (4, 5, 6)}
EXPECTED_18 |= {(5, 7, 1, a, 19 - 5 * a) for a in (1, 2, 3)}
EXPECTED_18 |= {(7, 5, 1, a, 19 - 7 * a) for a in (1, 2)}

if __name__ == '__main__':
    assert set(survivors(18)) == EXPECTED_18
    t18 = types(18)
    assert t18 == EXPECTED_18 - {(2, 17, 2, 9, 1)}
    assert max(t[2] for t in t18) == 17 and all(t[2] == 0 for t in t18 if t[0] == 2)
    print('k = 18: prime orders', sorted({t[0] for t in t18}), '; involutions fixed-point-free; '
          'nonidentity elements fix at most 17 points')
    m16, m18 = multipliers(16), multipliers(18)
    print('multiplier orders: k = 16', sorted(m16), '; k = 18', sorted(m18), 'with', m18[3])
    assert sorted(m16) == [1, 2] and sorted(m18) == [1, 3] and m18[3] == [{1: 2, 3: 5}]
    assert 2 in multipliers(18, cor104=False)                           # negative control
    assert sylow_counts(380, 19) == [1, 20] and sylow_counts(380, 5) == [1, 76]
    assert 20 * 18 + 76 * 4 > 380
    assert sylow_counts(1140, 19) == [1, 20] and sylow_counts(1140, 5) == [1, 6, 76]
    assert 720 % 19 and 1140 // 76 == 15 and 20 * 18 + 76 * 4 + 76 * 8 > 1140
    assert [d for d in range(20, 1141) if 1140 % d == 0 and d % 20 == 0] == [20, 60, 380, 1140]
    print('Sylow counts for orders 380 and 1140 checked')
    refined = t18 - {(2, 18, 0, 9, 1), (5, 6, 6, 3, 4)}            # Corollaries 12.4, 14.2
    orders = element_orders(18, refined)
    assert sorted(orders) == [2, 3, 4, 5, 6, 7, 9, 11, 12, 17, 18, 19, 34, 35, 36]
    assert all(len(v) == 1 for n, v in orders.items() if n != 3)
    print('k = 18: element orders', [1] + sorted(orders))
    print('  point cycle types', {n: v[0] for n, v in sorted(orders.items()) if n != 3})
    assert {10, 15, 30} <= set(element_orders(18, t18))               # negative control
    t16 = set(survivors(16))
    s16 = {t for t in t16 if not (t[0] == 2 and t[2] == 0)}             # Section 15, k = 0 mod 4
    o16 = element_orders(16, s16)
    assert sorted(o16) == [2, 3, 5, 7, 14, 15, 17]
    assert {4, 6, 8, 10, 16} <= set(element_orders(16, t16))          # negative control
    s18 = {t for t in refined if not (t[0] == 2 and t[3] > 0)}          # Section 15, colors fixed
    assert sorted(t for t in s18 if t[0] == 2) == [(2, 18, 0, 0, 19)]
    assert sorted(element_orders(18, s18)) == sorted(orders)
    print('Section 15: k = 16 element orders', [1] + sorted(o16), '; k = 18 unchanged')
    wrong = 0
    for v in (10, 14, 16):
        n = v // 2
        for B in fpf_sqs(v, 5):
            assert len(B) == comb(v, 3) // 4
            I = sum(1 for b in B if tuple(sorted(x ^ 1 for x in b)) == b)
            assert (2 * I - n * comb(n, 2) - comb(n, 3)) % 4 == 0
            wrong += (2 * I - n * comb(n, 2)) % 4 != 0
        print(f'SQS({v}) with a fixed-point-free involution: parity identity holds on 5 solutions')
    assert wrong                                                        # negative control
    if sys.argv[1:] == ['estimate']:
        opts, items = lsqs22_z57()
        o1 = [ks for ks in opts if any(19 in t for t in ks if len(t) == 3)]
        need = sorted({t for ks in o1 for t in ks if 19 in t}, key=str)
        sec = sorted({t for ks in o1 for t in ks} - set(need), key=str)
        print(f'Z_57-invariant LSQS(22): {len(items)} items, {len(opts)} options')
        for seed in (1, 2, 3):
            print('  step 1 (blocks through 19): nodes %.3g' % estimate(need, sec, o1, 20000, seed)[0])
        print('  whole problem: nodes %.3g' % estimate(items, [], opts, 20000, 1)[0])
    print('all checks passed')
