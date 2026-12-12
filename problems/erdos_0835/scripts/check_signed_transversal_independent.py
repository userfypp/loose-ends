#!/usr/bin/env python3
"""Independent control of the signed cyclic-transversal construction."""
from collections import Counter
from itertools import combinations
from math import factorial
from random import Random

def run(p,s,seed):
    V=tuple(range(p+s-1)); B=list(combinations(V,s)); T=list(combinations(V,s-1))
    fixed=tuple(range(p,p+s-1))
    order=factorial(s)
    def shift(a,i=1):return tuple(sorted(((x+i)%p if x<p else x) for x in a))
    def orbs(L):
        rem=set(L)
        while rem:
            a=min(rem);c=[a]
            while shift(c[-1])!=a:c.append(shift(c[-1]))
            yield c
            rem.difference_update(c)
    rng=Random(seed)
    selectors={rng.choice(o) for o in orbs(B)}
    z=Counter()
    for b in selectors:
        for a in combinations(b,s-1):z[a]+=1
    z={a:z[a]-1 for a in T}
    u={}
    # With g acting on density vectors by (gu)[T]=u[g^{-1}T],
    # set u on a forward cycle by subtracting z successively.
    for o in orbs(T):
        assert sum(z[a] for a in o)==0
        u[o[0]]=0
        for a,b in zip(o,o[1:]):u[b]=u[a]-z[b]
    assert all(u[shift(a,-1)]-u[a]==z[a] for a in T)
    h=Counter()
    for R,c in u.items():
        if not c:continue
        Y=set(R)|set([x for x in V if x not in R][:s])
        for a in combinations(sorted(Y),s):
            j=len(set(a)&set(R))
            h[a]+=c*(-1)**(s-1-j)*factorial(j)*factorial(s-1-j)
    alpha=pow(order,-1,p)
    beta=(1-alpha*order)//p
    x={b:alpha*(order*(b in selectors)-h[shift(b,-1)]+h[b])+beta for b in B}
    row=Counter()
    for b,c in x.items():
        for a in combinations(b,s-1):row[a]+=c
    assert all(row[a]==1 for a in T)
    assert all(sum(x[b] for b in o)==1 for o in orbs(B))
    if len(V)==2*s and s%2==0:
        assert all(x[b]==x[tuple(a for a in V if a not in b)] for b in B)
    print(p,s,len(T),len(B),min(x.values()),max(x.values()))

if __name__=='__main__':
    for p,s in [(3,2),(5,2),(5,3),(5,4),(7,4),(7,6),(11,4),(11,5)]:
        run(p,s,1716)
