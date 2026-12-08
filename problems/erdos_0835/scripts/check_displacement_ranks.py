#!/usr/bin/env python3
"""Compute ranks of first-moment displacement equations for cyclic LS(t,t+1,17+t).
Runs with Python 3, no dependencies. Both constructions of the equations agree.
"""
from collections import Counter
from itertools import combinations

def ranks(t,p=17):
    U=tuple(range(p+t))
    def tr(b,s):return tuple(sorted((x+s)%p if x<p else x for x in b))
    def canonical_map(r):
        seen={}
        for b in combinations(U,r):
            if b in seen:continue
            for s in range(p):
                seen[tr(b,s)]=(b,s)
        return seen
    TB=canonical_map(t)
    BB=canonical_map(t+1)
    fixed=tuple(range(p,p+t))
    T=list(sorted({b for b,_ in TB.values()}-{fixed}))
    B=list(sorted({b for b,_ in BB.values()}))
    index={b:i for i,b in enumerate(B)}
    rows=[]
    entries=[]
    for a in T:
        r=[0]*len(B);h=0;ec=Counter()
        for x in U:
            if x in a:continue
            b,s=BB[tuple(sorted((*a,x)))]
            r[index[b]]+=1
            h+=s;ec[(index[b],s)]+=1
        assert sum(r)==p and len(ec)==p
        rows.append(r+[h%p]);entries.append(ec)
    from_face={a:Counter() for a in T}
    for b in B:
        for a in combinations(b,t):
            at,s=TB[a]
            if at!=fixed:from_face[at][(index[b],(-s)%p)]+=1
    assert [from_face[a] for a in T]==entries
    reduced=[{j:v%p for j,v in enumerate(r) if v%p} for r in rows]
    co=[{i:1} for i in range(len(T))]
    pivots=[]; inv={i:pow(i,-1,p) for i in range(1,p)}
    def sub(v,other,c):
        for j,o in other.items():
            value=(v.get(j,0)-c*o)%p
            if value:v[j]=value
            elif j in v:del v[j]
    for j in range(len(B)):
        s=len(pivots)
        i=next((i for i in range(s,len(T)) if j in reduced[i]),None)
        if i is None:continue
        reduced[i],reduced[s]=reduced[s],reduced[i]
        co[i],co[s]=co[s],co[i]
        u=inv[reduced[s][j]]
        reduced[s]={k:(x*u)%p for k,x in reduced[s].items()}
        co[s]={k:(x*u)%p for k,x in co[s].items()}
        for i in range(s+1,len(T)):
            if j in reduced[i]:
                c=reduced[i][j]
                sub(reduced[i],reduced[s],c)
                sub(co[i],co[s],c)
        pivots.append(j)
    r=len(pivots)
    bad=0
    for v,row in zip(co[r:],reduced[r:]):
        sums=[0]*(len(B)+1)
        for i,c in v.items():
            for j,x in enumerate(rows[i]):sums[j]+=c*x
        assert all(x%p==0 for x in sums[:-1])
        assert sums[-1]%p==row.get(len(B),0)
        bad+=bool(sums[-1]%p)
    assert r<=len(T)
    repeats=Counter(max(row[:-1]) for row in rows)
    # Back substitution with free offsets zero when consistent.
    if not bad:
        witness=[0]*len(B)
        for j,row in reversed(list(zip(pivots,reduced))):
            witness[j]=(row.get(len(B),0)-sum(v*witness[k] for k,v in row.items() if j<k<len(B)))%p
        assert all(sum(x*y for x,y in zip(row,witness))%p==row[-1] for row in rows)
        failures=sum(len({(witness[j]-s)%p for j,s in ec})!=p for ec in entries)
    else:failures=None
    print('t',t,'variables',len(B),'rows',len(T),'rank',r,
          'augmented',r+bool(bad),'left nullity',len(T)-r,
          'max repetition histogram',sorted(repeats.items()),
          'AllDifferent failures of a linear solution',failures,'triangular nonzero',sum(map(len,reduced)))
    for v,row in zip(co[r:],reduced[r:]):
        print('left coefficient weights',Counter(v.values()),'rhs',row.get(len(B),0))

if __name__=='__main__':
    ranks(3)
    ranks(4)
