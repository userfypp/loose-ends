#!/usr/bin/env python3
"""Verify rational Gram-diagonal obstructions for the additive finite core.
Run without packages. The p=17 certificate gives kernel dimension 8,
eight scaling orbits, and weighted diagonal 192 rather than zero.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import argparse

CERTIFICATES = {
    11: [-8, 2, 9, 4, 0],
    13: [8, 12, -41, 19, 17, 0],
    17: [21, -10, -1, 0, -127, 124, 0, 0],
    19: [-47, 24, -259, 62, -4, -62, 259, 0, 0],
}

def kernel(r, n):
    pivots=[]
    for col in range(n):
        pos=len(pivots)
        found=next((i for i in range(pos,len(r)) if r[i][col]),None)
        if found is None:continue
        r[pos],r[found]=r[found],r[pos]
        a=r[pos][col]
        r[pos]=[x/a for x in r[pos]]
        nz=[(i,x) for i,x in enumerate(r[pos]) if x]
        for j,row in enumerate(r):
            if j==pos or not row[col]:continue
            y=row[col]
            for i,x in nz:row[i]-=y*x
        pivots.append(col)
    out=[]
    for c in set(range(n))-set(pivots):
        v=[Fraction(0)]*n
        v[c]=Fraction(1)
        for i,k in enumerate(pivots):v[k]=-r[i][c]
        out.append(v)
    return out

def run(p, cert, mutate=False):
    # Independent generator: a triple is in the leave iff its forced
    # zero-sum completion coincides with one of its members.
    L=[t for t in combinations(range(p),3) if (-sum(t))%p in t]
    pairs=defaultdict(list)
    for i,t in enumerate(L):
        for v in combinations(t,2):pairs[v].append(i)
    assert len(pairs)==p*(p-1)//2 and {len(v) for v in pairs.values()}=={1,3}
    E=[v for v in pairs.values() if len(v)==3]
    M=[[Fraction(i in v) for i in range(len(L))] for v in E]
    U=kernel(M,len(L))
    assert all(sum(u[i] for i in v)==0 for u in U for v in E)
    reps=[min(tuple(sorted(a*x%p for x in t)) for a in range(1,p)) for t in L]
    groups=sorted(set(reps))
    assert len(groups)==len(cert)
    w=[cert[groups.index(g)] for g in reps]
    if mutate:w[0]+=1
    assert sum(w)!=0
    assert all(sum(a*x*y for a,x,y in zip(w,u,v))==0
               for i,u in enumerate(U) for v in U[i:])
    print(p, 'triples',len(L),'pair-lines',len(E),'nullity',len(U),
          'scaling classes',len(groups),'nonzero weight sum',sum(w))

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--negative-control',action='store_true')
    x=a.parse_args()
    for p,w in CERTIFICATES.items():
        run(p,w,x.negative_control and p==17)
