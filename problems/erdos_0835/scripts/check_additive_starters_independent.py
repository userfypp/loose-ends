#!/usr/bin/env python3
"""Check the exact starter criterion on odd abelian group examples.

Input groups are products of cyclic groups. The proof in
additive_starter_criterion.md, not the finite test, covers all orders.
"""
from itertools import product
from math import prod

def ord_neg3(p):
    u=-3%p;k=1
    while u!=1:u=(-3*u)%p;k+=1
    return k

def primes(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:n//=p
        p+=1
    if n!=1:yield n

def check(moduli):
    n=prod(moduli)
    assert n>1 and n%2 and n%3
    zero=tuple(0 for _ in moduli)
    V=set(product(*(range(d) for d in moduli)))-{zero}
    def scalar(a,x):return tuple(a*y%d for y,d in zip(x,moduli))
    def diff(x,y):return tuple((a-b)%d for a,b,d in zip(x,y,moduli))
    def sig(x):return min(x,scalar(-1,x))
    def edge(x,y):return tuple(sorted((x,y)))
    circles=[]
    left=set(V)
    while left:
        u=min(left); x=u; C=[]
        while x in left:
            left.remove(x);C.append(x);x=scalar(-3,x)
        assert x==u
        circles.append(C)
    bad=[p for p in primes(n) if ord_neg3(p)%4!=2]
    all_opp={edge(x,scalar(-1,x)) for x in V}
    all_scale={edge(x,scalar(-3,x)) for x in V}
    assert len(all_opp)==(n-1)//2 and len(all_scale)==n-1 and not (all_opp&all_scale)
    if bad:
        # A bad prime yields an odd cycle, or an even antipodal offset.
        p=bad[0]; a=ord_neg3(p)
        d=next(i for i,d in enumerate(moduli) if d%p==0)
        x=tuple(moduli[d]//p if k==d else 0 for k in range(len(moduli)))
        S=next(C for C in circles if x in C)
        assert len(S)==a
        assert a%2 or (a%4==0 and scalar(pow(-3,a//2),x)==scalar(-1,x))
        return False
    match=[set(all_opp),set(),set()]
    for C in circles:
        L=len(C)
        assert L%4==2
        for i,x in enumerate(C):
            assert C[(i+L//2)%L]==scalar(-1,x)
            match[1+i%2].add(edge(x,C[(i+1)%L]))
    assert set.union(*match)==all_opp|all_scale
    assert sum(map(len,match))==len(all_opp|all_scale)
    for S in match:
        assert len(S)==(n-1)//2
        assert sorted(x for e in S for x in e)==sorted(V)
        assert {sig(diff(x,y)) for x,y in S}=={sig(x) for x in V}
    return True

if __name__=='__main__':
    cases=[(n,) for n in range(5,501,2) if n%3]+[(11,11),(11,23),(5,11),(7,7),(11,121),(13,19),(13,13)]
    outcome={g:check(g) for g in cases}
    assert outcome[(11,11)] and outcome[(11,23)] and not outcome[(5,11)]
    assert not outcome[(17,)] and outcome[(23,)] and not outcome[(19,)]
    print(len(outcome),'groups checked;',sum(outcome.values()),'with three starters;',len(outcome)-sum(outcome.values()),'obstructed.')
