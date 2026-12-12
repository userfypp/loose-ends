"""T4: which seed makes the Agrell-Vardy-Zeger table exclude k = 10 and k = 12 (Jorgensen, Example 4.6).

A(n,4,w) <= floor(n/w * A(n-1,4,w-1)) iterated from A(m,4,5) up to A(2k,4,k), compared with C_k.
Usage: python3 t4_johnson_chain.py
"""
from math import comb


def chain(k, seed):
    m = k + 5          # A(k+5, 4, 5) <= seed
    a = seed
    n, w = m, 5
    while w < k:
        n, w = n + 1, w + 1
        a = (n * a) // w
    assert (n, w) == (2 * k, k)
    return a


for k, seeds in [(10, [273, 272, 271]), (12, [476, 475, 474]), (16, [1197, 1196])]:
    Ck = comb(2 * k, k) // (k + 1)
    for s in seeds:
        a = chain(k, s)
        print(f"k={k}: A({k+5},4,5)<={s} -> A({2*k},4,{k})<={a}  vs C_k={Ck}  {'EXCLUDED' if a < Ck else 'not excluded'}")
