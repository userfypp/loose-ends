#!/usr/bin/env python3
"""At p=17 check the boundary at seven moments via 24,310 root sets."""
from itertools import combinations
from math import comb

P=17
M=(P+1)//2 # m = r+2 = p-r-1 when r = (p-3)/2
R=(P-3)//2

def times_linear(coef,b):
    return [(-b*coef[0])%P]+[(coef[j-1]-b*coef[j])%P for j in range(1,len(coef))]+[coef[-1]]

def eval(coef,a):
    h=0
    for v in reversed(coef):h=(h*a+v)%P
    return h

def certify():
    n=0
    out=[]
    binoms=[[comb(i,j)%P if j<=i else 0 for j in range(P)] for i in range(P)]
    for roots in combinations(range(P),M):
        n+=1
        coeff=[1]
        for b in sorted(set(range(P))-set(roots)):coeff=times_linear(coeff,b)
        byval={}
        for a in roots:
            value=eval(coeff,a)
            powers=[pow(a,j,P) for j in range(len(coeff))]
            mu=next(d for d in range(1,len(coeff))
                    if sum(coeff[k]*binoms[k][d]*powers[k-d] for k in range(d,len(coeff)))%P)
            byval.setdefault(value,[]).extend([a]*mu)
        for val,others in byval.items():
            if len(others)!=P-M:continue
            candidate=tuple(sorted(roots+tuple(others)))
            assert len(candidate)==P and len(set(candidate))==M
            assert all(sum(pow(a,j,P) for a in candidate)%P==0 for j in range(1,R+1))
            out.append((roots,val,candidate))
    assert n==comb(P,M)
    print('p',P,'moments',R,'root sets',n,'non-rainbow nonconstant solutions',len(out))
    if out:print('example',out[0][2])

if __name__=='__main__':certify()
