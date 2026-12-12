#!/usr/bin/env python3
"""Check the additive starter criterion; standard library only."""
from itertools import product
from math import gcd, prod


def order(a, m):
    t, y = 1, a % m
    while y != 1:
        y = y * a % m
        t += 1
    return t


def primes(n):
    return [p for p in range(2, n+1) if n%p == 0 and
            all(p%d for d in range(2, int(p**.5)+1))]


def starters(moduli, brute=False):
    """Elements are tuples in the product of cyclic groups."""
    order_a = prod(moduli)
    assert gcd(order_a, 6) == 1
    data = list(product(*(range(n) for n in moduli)))
    O = set(data[1:])
    def mul(k, x):
        return tuple(k*v%n for v,n in zip(x, moduli))
    def diff(x, y):
        return tuple((a-b)%n for a,b,n in zip(x,y,moduli))
    def typ(x, y):
        v = diff(x,y)
        return min(v, mul(-1,v))
    def edge(x, y):
        return tuple(sorted((x,y)))
    def rainbow(M):
        return (len(M) == len(O)//2 and {v for e in M for v in e} == O and
                len({typ(x,y) for x,y in M}) == len(M))
    anti = {edge(x,mul(-1,x)) for x in O}
    rest = {edge(x,mul(-3,x)) for x in O}
    assert not anti & rest and len(rest)==len(O)
    expected = all(order(-3,p)%4 == 2 for p in primes(order_a))
    if expected:
        M=[anti,set(),set()]
        seen=set()
        for x in sorted(O):
            if x in seen:
                continue
            y=x; j=0
            while y not in seen:
                seen.add(y)
                z=mul(-3,y)
                M[1+j%2].add(edge(y,z))
                j+=1; y=z
            assert y == x and j % 4 == 2
        assert all(rainbow(V) for V in M) and M[1]|M[2]==rest and not M[1]&M[2]
    if brute:
        E=list(sorted(anti|rest))
        # Two edges cannot share a colour if they have a common endpoint
        # or the same unsigned difference. Search this finite graph directly.
        N=[{j for j,f in enumerate(E) if j!=i and
            (set(e)&set(f) or typ(*e)==typ(*f))} for i,e in enumerate(E)]
        col=[-1]*len(E)
        def search():
            if -1 not in col:
                return True
            options=[(set(range(3))-{col[j] for j in N[i]},i)
                     for i in range(len(E)) if col[i]<0]
            choices,i=min(options,key=lambda item:(len(item[0]),-len(N[item[1]])))
            for c in sorted(choices):
                col[i]=c
                if search():
                    return True
                col[i]=-1
            return False
        assert search()==expected
    return expected


if __name__ == "__main__":
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        yes=starters((p,),brute=True)
        print(f"p={p}: ord(-3)={order(-3,p)}, starter front={yes}, ord(-2)={order(-2,p)}")
    for dims in ((11,11),(23,23),(11,23),(121,),(5,11),(7,7),(13,17)):
        print(f"product {dims}: starter front={starters(dims)}")
