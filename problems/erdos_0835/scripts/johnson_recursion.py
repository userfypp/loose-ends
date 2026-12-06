"""Recursive Johnson bound for A(2k, 4, k) against the size C(2k,k)/(k+1) of a color class.

A(n,4,w) <= min(floor(n/w * A(n-1,4,w-1)), floor(n/(n-w) * A(n-1,4,w))), seeded with
A(n,4,2) = floor(n/2), the exact packing numbers A(n,4,3), A(n,4,4) = J(n,4,4)
(Bao-Ji, arXiv:1401.2022), and A(15,4,5) <= 272, A(17,4,5) <= 475 (no S(4,5,15),
no S(4,5,17)). A color class of a coloring with P(k) is a code with these
parameters, so P(k) needs A(2k,4,k) >= C(2k,k)/(k+1).

Run: python3 johnson_recursion.py
Expected: 'excluded [10, 12]' among even k <= 70 with k+1 prime; with every
A(n,4,4) lowered by 1 (a deliberately wrong seed) every k >= 4 is excluded.
"""
from math import comb, isqrt


def a3(n):
    return n * ((n - 1) // 2) // 3 - (1 if n % 6 == 5 else 0)


def a4(n):
    x = (n - 1) * ((n - 2) // 2) // 3
    return n * (x - 1) // 4 if n % 6 == 0 else n * x // 4


def table(N, shift4=0, extra=None):
    extra = extra or {}
    J = [[0] * (N + 1) for _ in range(N + 1)]
    for n in range(N + 1):
        for w in range(n + 1):
            u = min(w, n - w)
            if u <= 1:
                J[n][w] = 1
            elif u == 2:
                J[n][w] = n // 2
            elif u == 3:
                J[n][w] = a3(n)
            elif u == 4:
                J[n][w] = a4(n) - shift4
            else:
                J[n][w] = min(n * J[n - 1][w - 1] // w, n * J[n - 1][w] // (n - w))
            if (n, u) in extra:
                J[n][w] = min(J[n][w], extra[(n, u)])
    return J


def excluded(N, **kw):
    J = table(N, **kw)
    ks = [k for k in range(2, N // 2 + 1)
          if k % 2 == 0 and all((k + 1) % d for d in range(2, isqrt(k + 1) + 1))]
    return [k for k in ks if J[2 * k][k] < comb(2 * k, k) // (k + 1)]


if __name__ == '__main__':
    assert a4(6) == 3 and a4(12) == 51
    ex = excluded(140, extra={(15, 5): 272, (17, 5): 475})
    print('excluded', ex)
    assert ex == [10, 12]
    assert excluded(140) == []
    wrong = excluded(140, shift4=1)
    assert wrong == [k for k in range(4, 71) if k % 2 == 0 and all((k + 1) % d for d in range(2, isqrt(k + 1) + 1))]
    J = table(30)
    print('A(20,4,5) <=', J[20][5], '(an S(4,5,21) needs a residual code of size 912)')
    assert J[20][5] == 912
