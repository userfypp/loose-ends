#!/usr/bin/env python3
"""Exact-cover search for a pinned cyclic SQS(20) link.
The paired pins can always be imposed if the original P(16) has C17;
UNSAT for the complete pinned instance would exclude that original case.
"""
from argparse import ArgumentParser
from itertools import combinations
from collections import Counter
import json
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
import time,os,gzip

def orbit(t):
    return min(tuple(sorted((a+k)%17 if a<17 else a for a in t)) for k in range(17))

def make(q,e,enc,second=None):
    X=tuple(range(20)); T=list(combinations(X,3))
    anchor=(0,17,18,19); e=e+(18,19)
    force=[anchor,q,e]
    if second is not None:force.append(second+(17,19))
    blocked_tri={t for b in force for t in combinations(b,3)}
    used={orbit(b) for b in force}
    assert len(used)==len(force) and len(blocked_tri)==4*len(force)
    cand=[]
    te={t:[] for t in T if t not in blocked_tri}
    oo={o:[] for o in sorted({orbit(b) for b in combinations(X,4)}-used)}
    for b in combinations(X,4):
        o=orbit(b)
        bt=list(combinations(b,3))
        if o in used or any(t in blocked_tri for t in bt):continue
        cand.append(b);v=len(cand);oo[o].append(v)
        for t in bt:te[t].append(v)
    cnf=[];vp=IDPool(start_from=1+len(cand))
    for group in list(te.values())+list(oo.values()):
        cnf.append(group)
        if enc=='pairwise':
            cnf.extend([-u,-v] for u,v in combinations(group,2))
        elif len(group)>=2:
            cnf.extend(CardEnc.atmost(group,1,vpool=vp,encoding=EncType.seqcounter).clauses)
    assert len(te)==1140-4*len(force) and len(oo)==285-len(force)
    return cand,force,cnf,max(vp.top,len(cand))

def run(args):
    nums=lambda s:tuple(sorted(map(int,s.split(','))))
    q,e=nums(args.quad),nums(args.edge)
    assert len(set(q))==len(q)==4 and all(0<=v<17 for v in q)
    assert len(set(e))==len(e)==2 and all(1<=v<17 for v in e)
    second=nums(args.edge2) if args.edge2 else None
    assert second is None or (len(set(second))==len(second)==2 and all(1<=v<17 for v in second))
    cand,force,cnf,n=make(q,e,args.encoding,second)
    stem='pin_'+args.solver+'_'+args.quad.replace(',','_')+'_'+args.edge.replace(',','_')+'_'+args.encoding+('_'+args.edge2.replace(',','_') if args.edge2 else '')
    with open(stem+'.cnf','w') as f:
        print('p cnf',n,len(cnf),file=f)
        for cs in cnf:print(*cs,0,file=f)
    t0=time.monotonic()
    with Solver(name=args.solver,with_proof=args.proof,bootstrap_with=cnf) as S:
        print('start',stem,len(cand),'variables',n,'clauses',len(cnf),flush=True)
        for i in range(args.batches):
            S.conf_budget(args.conflicts)
            ans=S.solve_limited()
            print(i, 'SAT' if ans else 'UNSAT' if ans is False else 'UNKNOWN',
                  round(time.monotonic()-t0,1),S.accum_stats(),flush=True)
            if ans is True:
                w=force+[cand[a-1] for a in S.get_model() if 1<=a<=len(cand)]
                assert len(w)==285 and len({orbit(b) for b in w})==285
                assert Counter(t for b in w for t in combinations(b,3))==Counter(combinations(range(20),3))
                json.dump(w,open(stem+'.witness.json','w'))
                return
            if ans is False:
                if args.proof:
                    with gzip.open(stem+'.drat.gz','wt') as f:
                        for line in S.get_proof() or ():print(line,file=f)
                return
if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('--quad',default='0,1,2,3');a.add_argument('--edge',default='1,2')
    a.add_argument('--edge2')
    a.add_argument('--solver',default='cadical195')
    a.add_argument('--encoding',choices=['pairwise','seq'],default='pairwise')
    a.add_argument('--conflicts',type=int,default=200000)
    a.add_argument('--batches',type=int,default=20)
    a.add_argument('--proof',action='store_true')
    run(a.parse_args())
