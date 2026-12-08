#!/usr/bin/env python3
"""Exact controls for the middle-slice theorem. Standard Python; no solver."""
from fractions import Fraction as Fr
from itertools import combinations as choose, product
from math import factorial
from collections import Counter


def boolean8():
    return {b for b in choose(range(8),4) if (b[0]^b[1]^b[2]^b[3]) == 0}


def witt12():
    # Orbit of the six-set infinity plus the nonzero squares under PSL(2,11).
    p=11
    seed={11,1,3,4,5,9}
    def mob(a,b,c,d,x):
        num,den=(a,c) if x==p else ((a*x+b)%p,(c*x+d)%p)
        return num*pow(den,-1,p)%p if den else p
    blocks={tuple(sorted(mob(a,b,c,d,x) for x in seed))
            for a,b,c,d in product(range(p),repeat=4) if (a*d-b*c)%p==1}
    counts=Counter(t for b in blocks for t in choose(b,5))
    assert len(blocks)==132 and len(counts)==792 and set(counts.values())=={1}
    return blocks


def setup(k, base, trade=0, uniform=False):
    p=k+1
    x={a: (Fr(1,p) if uniform else int(a in base)) for a in choose(range(2*k),k)}
    # Transversals of k disjoint pairs, with alternating signs, have zero incidence.
    for a in x:
        if all(((i in a)+(k+i in a))==1 for i in range(k)):
            x[a]+=trade*(-1)**sum(i in a for i in range(k))
    cnt=Counter()
    for a,val in x.items():
        for u in choose(a,k-1):
            cnt[u]+=val
    assert set(cnt.values())=={1}
    return x


def test(k, x):
    m=k//2; p=k+1; O=set(range(p)); F=set(range(p,2*k)); X={}
    for a,val in x.items():
        R=tuple(sorted(O.intersection(a))); H=tuple(sorted(F.difference(a)))
        X.setdefault(len(R),{})[R,H]=val
    def E(values):
        return sum(v*(v-1) for v in values)
    def near(a,b):
        return len(set(a)-set(b))==1
    def shadow(layer, r):
        out=Counter()
        for (R,H),v in layer.items():
            for S in choose(R,r-1):
                out[S,H]+=v
        return out
    def johnson(layer,r):
        RR=list(choose(sorted(O),r)); HH=list(choose(sorted(F),r-1))
        nr={R:[S for S in RR if near(R,S)] for R in RR}
        nh={H:[J for J in HH if near(H,J)] for H in HH}
        return all(layer[R,H]+sum(layer[S,H] for S in nr[R])
                   ==1+sum(layer[R,J] for J in nh[H]) for R,H in layer)
    assert all(johnson(X[r],r) for r in X)
    # One deliberately changed central entry fails the rational compatibility equation.
    broken=X[m].copy(); broken[next(iter(broken))]+=1
    assert not johnson(broken,m)
    for r in range(1,m+1):
        assert E(shadow(X[r],r).values()) == sum((p-2*i)*E(X[i].values())
                                                   for i in range(1,r))
    # Reconstruct the lower layers from the central matrix without using x.
    result={m:X[m].copy()}
    for r in range(m,1,-1):
        sh=shadow(result[r],r)
        rr=r-1
        new={}
        for R in choose(sorted(O),r-1):
            for G in choose(sorted(F),r-2):
                g=set(G); Y=sorted(g|set(sorted(F-g)[:rr]))
                # Explicit H_G with D_F H_G=(r-1)! e_G.
                val=0
                for H in choose(Y,r-1):
                    j=len(g.intersection(H))
                    w=(-1)**(rr-1-j)*factorial(j)*factorial(rr-1-j)
                    val+=w*(1-sh[R,H])
                new[R,G]=Fr(val,factorial(rr))
        result[r-1]=new
    for r in range(1,m+1):
        assert result[r]==X[r]
        upper={(tuple(sorted(O-set(R))),tuple(sorted(F-set(H)))):v
               for (R,H),v in result[r].items()}
        assert upper==X[p-r]
    integral=all(v==int(v) for v in x.values())
    binary=all(v in (0,1) for v in x.values())
    middle=all(v in (0,1) for v in X[m].values())
    sparse=all(v in (0,1) for v in shadow(X[m],m).values())
    if integral:
        assert binary==(middle and sparse)
    print(f"k={k}: integral={integral}, true design={binary}, "
          f"middle binary={middle}, middle shadow binary={sparse}; identities and lift OK")


if __name__=="__main__":
    for k,b in [(2,{(0,1),(2,3)}),(4,boolean8()),(6,witt12())]:
        test(k,setup(k,b))
        test(k,setup(k,b,trade=3))
    test(6,setup(6,{},trade=0,uniform=True))
