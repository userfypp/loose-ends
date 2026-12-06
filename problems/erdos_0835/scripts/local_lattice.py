"""Linear (lattice) obstructions to the exact covers of d17_lsqs20.py, prime by prime.

An exact cover is a 0/1 combination of options summing to the all-ones vector over the items.
If the all-ones vector is not in the span of the options over Z/p^a for some prime power p^a,
no exact cover exists; this is the kind of certificate behind Proposition 10.1 (mod 2). We
first apply unit propagation (an item in exactly one remaining option forces that option),
then decide membership over Z/p^a by Smith elimination with full pivoting on the entry of
least p-adic valuation; column operations are applied to the target vector as well.

Checks:
  1. dihedral LSTS(P+2), P = 7, 11, 13, 17, 19 (the setting of Proposition 10.1 (ii)):
     all-ones outside the span mod 2 exactly when P = 3, 5 (mod 8), inside mod 2^6 and
     mod 3^4 otherwise. This reproduces Proposition 10.1 by machine.
  2. dihedral LSQS(14) (P = 11): outside mod 2; cyclic LSQS(10), LSQS(14): inside for every
     modulus tested, although neither exists (so the test can only fail in one direction).
  3. the D_17-invariant cyclic LSQS(20) of Theorem 7.3: inside mod 2^6, 3^4 and p for
     5 <= p <= 17. So Theorem 7.3 has no proof of this linear kind; the search is needed.
The routine in_span is also compared with brute force on 300 random 3x4 matrices over Z/4 and
Z/9; the dihedral LSTS(13), LSTS(15), LSTS(21) and LSQS(14) show that the test can fail.

Run: python3 local_lattice.py   (about 2 minutes; needs numpy)
Expected: the lines above and 'all checks passed'.
"""
import numpy as np

from d17_lsqs20 import Problem


def propagate(pr):
    """Unit propagation on the exact cover of pr; returns (options, items) or None if dead."""
    opts, used = [ks for _, ks in pr.options], set()
    while True:
        cnt = {}
        for ks in opts:
            for k in ks:
                cnt[k] = cnt.get(k, 0) + 1
        need = pr.items - used
        if any(cnt.get(k, 0) == 0 for k in need):
            return None
        one = [k for k in need if cnt[k] == 1]
        if not one:
            return opts, need
        o = next(ks for ks in opts if one[0] in ks)
        used |= set(o)
        opts = [ks for ks in opts if not any(x in used for x in ks)]


def matrix(pr):
    r = propagate(pr)
    if r is None:
        return None
    opts, need = r
    items = sorted(need, key=str)
    idx = {k: i for i, k in enumerate(items)}
    A = np.zeros((len(opts), len(items)), dtype=np.int64)
    for i, ks in enumerate(opts):
        for k in ks:
            A[i, idx[k]] += 1
    return A


def valuation(x, p, a):
    v = np.full(x.shape, a, dtype=np.int64)
    y, cur = x.copy(), x != 0
    v[cur] = 0
    for i in range(1, a):
        cur = cur & (y % p == 0)
        v[cur] = i
        y[cur] //= p
    return v


def in_span(A, t, p, a):
    """Is t in the row span of A over Z/p^a?"""
    q = p ** a
    A, t = A % q, t % q
    nr, nc = A.shape
    r, diag = 0, []
    while r < min(nr, nc):
        V = valuation(A[r:, r:], p, a)
        i, j = divmod(int(V.argmin()), V.shape[1])
        v = int(V[i, j])
        if v >= a:
            break
        i, j = i + r, j + r
        A[[r, i]] = A[[i, r]]
        A[:, [r, j]] = A[:, [j, r]]
        t[[r, j]] = t[[j, r]]
        uinv = pow(int(A[r, r]) // p ** v % q, -1, q)
        col = A[r + 1:, r] // p ** v * uinv % q
        A[r + 1:] = (A[r + 1:] - np.outer(col, A[r])) % q
        row = A[r, r + 1:] // p ** v * uinv % q
        A[:, r + 1:] = (A[:, r + 1:] - np.outer(A[:, r], row)) % q
        t[r + 1:] = (t[r + 1:] - t[r] * row) % q
        diag.append(v)
        r += 1
    return all(t[i] % p ** diag[i] == 0 for i in range(r)) and not t[r:].any()


MODULI = [(2, 1), (2, 6), (3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]


def ones_inside(pr, moduli=MODULI):
    A = matrix(pr)
    if A is None:
        return None
    ones = np.ones(A.shape[1], dtype=np.int64)
    return {f'{p}^{a}': in_span(A, ones, p, a) for p, a in moduli}


def show(label, res):
    if res is None:
        print(f'{label}: dead by propagation')
    else:
        print(f'{label}: ' + ' '.join(f'{m}:{"in" if ok else "OUT"}' for m, ok in res.items()), flush=True)
    return res


if __name__ == '__main__':
    for P in (7, 11, 13, 17, 19):
        res = show(f'dihedral LSTS({P + 2})', ones_inside(Problem(P, 2, [P, P + 1], {P: P + 1, P + 1: P})))
        assert res['2^1'] == (P % 8 in (1, 7))
        if P % 8 in (1, 7):
            assert all(res.values())
    res = show('dihedral LSQS(14)', ones_inside(Problem(11, 3, [11, 12, 13], {11: 11, 12: 13, 13: 12}), MODULI[:3]))
    assert not res['2^1']
    for P in (7, 11):
        res = show(f'cyclic LSQS({P + 3})', ones_inside(Problem(P, 3, [P, P + 1, P + 2], None), MODULI[:3]))
        assert all(res.values())
    res = show('D17-invariant cyclic LSQS(20)', ones_inside(Problem(17, 3, [17, 18, 19], {17: 17, 18: 19, 19: 18})))
    assert all(res.values())
    # test of in_span itself against brute force on random small matrices over Z/4 and Z/9
    rng = np.random.default_rng(1)
    agree = outside = 0
    for _ in range(300):
        p, a = [(2, 2), (3, 2)][_ % 2]
        q = p ** a
        A = rng.integers(0, q, (3, 4)) * rng.integers(0, 2, (3, 4)) * p ** rng.integers(0, 2, (3, 1))
        t = rng.integers(0, q, 4)
        span = {tuple(np.array(c) @ A % q) for c in np.ndindex(*(q,) * 3)}
        assert in_span(A, t, p, a) == (tuple(t % q) in span)
        outside += tuple(t % q) not in span
    print(f'in_span agrees with brute force on 300 random matrices ({outside} targets outside)')
    assert outside
    print('all checks passed')
