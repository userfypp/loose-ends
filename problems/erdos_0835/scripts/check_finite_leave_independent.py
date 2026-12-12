#!/usr/bin/env python3
"""Independent small-prime controls for the finite-leave reduction.
Run without dependencies for p=5,7. Optionally supply finite blocks as JSON
for p=17 (source verification and exact search for a reconstructed cover).
"""
import argparse
from collections import defaultdict, Counter
from itertools import combinations
import json

def orbit(S,p):
    return min(tuple(sorted((x+i)%p if x<p else x for x in S)) for i in range(p))

def construct(q,p,check_orbits=True):
    full=frozenset(combinations(range(p),3))
    assert len({orbit(block,p) for block in q})==len(q)
    chosen=[t for b in q for t in combinations(b,3)]
    assert len(set(chosen))==len(chosen) and set(chosen)<=full
    leave=sorted(full-set(chosen))
    pairs=defaultdict(list)
    orbits=defaultdict(list)
    for i,t in enumerate(leave):
        for e in combinations(t,2):
            pairs[e].append(i)
        orbits[orbit(t,p)].append(i)
    assert len(pairs)==p*(p-1)//2
    assert {len(c) for c in orbits.values()}=={3}
    if any(len(c)>3 for c in pairs.values()):
        return None
    h=Counter(x for b in q for x in b)
    h0=(p-1)*(p-5)//6
    special=[x for x in range(p) if h[x]==h0]
    if len(special)!=1 or any(h[x] not in (h0,h0+1) for x in range(p)):
        return None
    adj=[set() for _ in leave]
    for c in list(pairs.values())+(list(orbits.values()) if check_orbits else []):
        for a,b in combinations(c,2):
            adj[a].add(b)
            adj[b].add(a)
    label={}
    def dfs():
        if len(label)==len(adj):
            return True
        x=max((x for x in range(len(adj)) if x not in label),
              key=lambda x:(len({label[y] for y in adj[x] if y in label}),len(adj[x])))
        forbid={label[y] for y in adj[x] if y in label}
        avail=set(range(3))-forbid
        if not label:
            avail={0}
        for c in sorted(avail):
            label[x]=c
            if dfs():
                return True
            del label[x]
        return False
    if not dfs():
        return None
    result=q+[(special[0],p,p+1,p+2)]
    result += [t+(p+label[i],) for i,t in enumerate(leave)]
    for e,ts in pairs.items():
        missing=sorted(set(range(3))-{label[i] for i in ts})
        if missing:
            assert len(missing)==2
            result.append(e+tuple(p+i for i in missing))
    triples=Counter(t for b in result for t in combinations(b,3))
    assert len(triples)==(p+3)*(p+2)*(p+1)//6 and set(triples.values())=={1}
    if check_orbits:
        assert len({orbit(b,p) for b in result})==len(result)
    return result

def control(p):
    groups=defaultdict(list)
    for b in combinations(range(p),4):
        groups[orbit(b,p)].append((b, set(combinations(b,3))))
    complete=balanced_short=blocked=0
    q=[]
    def visit(i,used):
        nonlocal complete,balanced_short,blocked
        if i==len(groups):
            complete+=1
            qdeg=Counter(x for b in q for x in b)
            h0=(p-1)*(p-5)//6
            if sorted(qdeg[x] for x in range(p)) != [h0]+[h0+1]*(p-1):
                return
            l=Counter(e for t in set(combinations(range(p),3))-used for e in combinations(t,2))
            if max(l.values())>3:
                return
            balanced_short+=1
            if construct(q,p) is None:
                blocked+=1
            return
        for b,ts in ordered[i]:
            if used.isdisjoint(ts):
                q.append(b)
                visit(i+1,used|ts)
                q.pop()
    ordered=list(groups.values())
    visit(0,set())
    print(p,complete,balanced_short,blocked)
    return complete, balanced_short, blocked

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--finite-json')
    ns=a.parse_args()
    if ns.finite_json:
        q=[tuple(sorted(b)) for b in json.load(open(ns.finite_json))]
        assert len(q)==140 and all(len(set(b))==len(b)==4 and all(0<=x<17 for x in b) for b in q)
        y=construct(q,17)
        if y is None:
            print('No completion for this finite packing.')
        else:
            print(json.dumps(y))
    else:
        assert construct([(1,2,3,4)],5,check_orbits=False) is not None
        assert construct([(1,2,3,4)],5) is None
        for p in (5,7):
            control(p)
