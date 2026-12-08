#!/usr/bin/env python3
"""Replay rational pair-moment and theta-number certificate for cyclic SQS(20).
Requires Python 3.9+, NumPy and SciPy. No optimization package, network, or
floating-point branch decisions are used. Run unmodified: python check_theta.py
Optional: pass --witness FILE.json to save 408 exact rational parameters.
Stop immediately on a failed assertion; do not run with python -O.
"""
from itertools import combinations as C, permutations as P
from collections import defaultdict
import numpy as np, scipy.sparse as sp, time, math, sys
from math import comb,lcm
from fractions import Fraction as Frac
p=17; O=range(20); Q=np.array(list(C(O,4)),dtype=np.int32); n=len(Q)
def mask(t):return sum(1<<int(i) for i in t)
index=np.full(1<<20,-1,dtype=np.int32); index[[mask(q) for q in Q]]=np.arange(n)
print("building group",flush=True); start=time.time()
g=[]
for m in range(1,17):
 for c in range(17):
  for perm in P([17,18,19]):
   u=np.array([(m*x+c)%17 for x in range(17)]+list(perm),dtype=np.int32)
   g.append(index[np.sum(1<<u[Q],axis=1)].astype(np.int16))
g=np.array(g); assert g.shape==(1632,n) and np.all(g>=0); rng=np.arange(n)
rep=g.min(axis=0); hh=g.argmin(axis=0); R=np.unique(rep)
print("types",len(R),R.tolist(),flush=True)
rows=np.empty((len(R),n),dtype=np.int32); base=0; rowid={r:i for i,r in enumerate(R)}
for i,r in enumerate(R):
 stab=g[g[:,r]==r]; v=stab.min(axis=0); _,v=np.unique(v,return_inverse=True)
 rows[i,:]=base+v;base+=v.max()+1
ca=np.arange(base)
def find(t):
 while ca[t]!=t:
  ca[t]=ca[ca[t]];t=ca[t]
 return t
for i,r in enumerate(R):
 for j in rng:
  k=rows[rowid[rep[j]],g[hh[j],r]]
  a,b=find(rows[i,j]),find(k)
  if a!=b:ca[max(a,b)]=min(a,b)
_,zid=np.unique([find(i) for i in range(base)],return_inverse=True)
V=1+int(max(zid)); var=zid[rows]
print("variables",V,flush=True)
cl=defaultdict(list)
for j,q in enumerate(Q):
 for t in C(q,3):cl[tuple(t)].append(j)
 # least translate of q; g row offsets c start at 6*c
 k=int(min(g[6*c,j] for c in range(17)))
 cl[("o",k)].append(j)
assert len(cl)==1425 and all(len(v)==17 for v in cl.values())
groups=np.array(list(cl.values()),dtype=np.int16); upper=np.ones(V); lower=np.zeros(V)
for i,r in enumerate(R):
 positions=np.nonzero(np.any(groups==r,axis=1))[0]
 upper[var[i,groups[positions].ravel()]]=0
 lower[var[i,r]]=upper[var[i,r]]=1

fixed=np.where(upper==lower)[0]; nfix=len(fixed); fixid=np.full(V,-1);fixid[fixed]=np.arange(nfix)
ri=np.zeros(V,dtype=np.int32);rj=ri.copy()
for i,r in enumerate(R):
 ri[var[i]]=r; rj[var[i]]=rng
assert np.all(var[[rowid[i] for i in ri],rj]==np.arange(V))
ii=[];jj=[];ff=[]
for B in range(n):
 t=var[rowid[rep[B]],g[hh[B]]];u=np.flatnonzero(fixid[t]>=0)
 ii.extend([B]*len(u));jj.extend(u);ff.extend(fixid[t[u]])
ii,jj,ff=map(lambda x:np.asarray(x,dtype=np.int32),[ii,jj,ff])
qmask=np.sum(1<<Q,axis=1);pc=np.array([i.bit_count() for i in range(1<<20)],dtype=np.uint8)
den=lcm(*[comb(16,j) for j in range(5)])
a=np.array([(-1)**(4-s)*den//comb(16,4-s) for s in range(5)],dtype=np.int32)
orb=np.min(g[[6*t for t in range(17)]],axis=0);_,oid=np.unique(orb,return_inverse=True)
assert np.all(np.bincount(oid)==17); go=np.argsort(oid).reshape(-1,17)
K=np.empty((n,n),dtype=np.int32)
for B in range(n):
 w=a[pc[qmask[B]&qmask]];K[B]=17*w-w[go].sum(axis=1)[oid]
assert np.array_equal(K,K.T)
assert np.all(K[R][:,groups].sum(axis=2)==0)
assert len(R)==16 and nfix==473 and sum(lower[fixed])==16 and V-nfix==19939
print("fixed coordinates:",nfix,"including 16 diagonals;",V-nfix,"free",flush=True)
# K * indicator-orbital * K on the fixed pair representatives.
bd=np.bincount(ff).max()*int(np.abs(K).max())**2;assert bd<2**63
A=np.zeros((nfix,nfix),dtype=np.int64)
for s in range(nfix):
 i,j=ri[fixed[s]],rj[fixed[s]]
 np.add.at(A[s],ff,K[i,ii].astype(np.int64)*K[j,jj])
z=17*lower[fixed].astype(np.int64)-1
# One preselected nonsingular principal minor suffices: after solving it
# exactly, independently test *all* rows, including the omitted ones.
skip=[0, 13, 35, 36, 47, 49, 52, 56, 64, 74, 86, 94, 101, 109, 126, 138, 140, 145, 147, 152, 159, 174, 178, 180, 186, 195, 198, 220, 236, 237, 239, 243, 252, 270, 271, 287, 300, 301, 305, 316, 323, 339, 342, 343, 352, 372, 373, 375, 385, 386, 397, 411, 419, 425, 428, 431, 437, 439, 444, 445, 453, 457, 470, 471, 472]
sel=np.array([i for i in range(nfix) if i not in skip]); assert len(sel)==408
c=int(np.gcd.reduce(A.ravel())); A=A//c
B=A[np.ix_(sel,sel)].copy();b=z[sel];h=len(b);p=1000003
Aug=np.concatenate([B%p,np.eye(h,dtype=np.int64)],axis=1)
for j in range(h):
 t=j+np.flatnonzero(Aug[j:,j])[0];Aug[[t,j]]=Aug[[j,t]]
 Aug[j]=(Aug[j]*pow(int(Aug[j,j]),-1,p))%p
 v=Aug[:,j].copy();v[j]=0;Aug=(Aug-v[:,None]*Aug[j])%p
inv=Aug[:,h:]; assert h*int(np.abs(B).max())*p<2**63
assert np.array_equal(inv@B%p,np.eye(h,dtype=np.int64))
def reconstruct(a,N,lim):
 a0,a1=N,int(a);u0,u1=0,1
 while abs(a1)>lim:
  q,a2=divmod(a0,a1);a0,a1=a1,a2;u0,u1=u1,u0-q*u1
 if u1==0 or abs(u1)>lim or math.gcd(a1,u1)!=1: return None
 if u1<0:a1,u1=-a1,-u1
 return a1,u1
def check_lift(raw,N):
 lim=math.isqrt(N//2); den=1
 for v in raw:
  if abs((v*den+N//2)%N-N//2)<=lim:continue
  t=reconstruct(v,N,lim)
  if t is None:return
  den=math.lcm(den,t[1])
  if den>lim:return
 nums=np.array([(int(v)*den+N//2)%N-N//2 for v in raw],dtype=object)
 if max(abs(x) for x in nums)>lim:return
 if not np.array_equal(B.astype(object)@nums,b.astype(object)*den):return
 return nums,den
raw=np.array([0]*h,dtype=object);N=1;v=b
for it in range(1,801):
 y=(inv@(v%p))%p; v1=(v-B@y)
 assert np.all(v1%p==0);v=v1//p;raw+=y.astype(object)*N;N*=p
 if it%80==0:
  sol=check_lift(raw,N)
  if sol is not None:break
else:raise RuntimeError('No verified rational reconstruction within replay bound.')
nums,den=sol
assert np.array_equal(A[:,sel].astype(object)@nums,z.astype(object)*den)
D=den*c
print("exact rational solution for all",len(z),"fixed equations; denominator length:",len(str(D)),flush=True)
# With W supported on the selected fixed pair orbits, K W K is symmetric and
# annihilates every exact-cover row. Y=(J+KWK)/17 has diagonals 1, conflicts 0.
power=2**54;Wc=np.zeros(nfix,dtype=np.int64)
Wc[sel]=[(int(w)*power+D//2)//D for w in nums]
assert all(abs(2*(int(y)*D-power*int(x)))<=D for y,x in zip(Wc[sel],nums))
W=sp.coo_matrix((Wc[ff],(ii,jj)),shape=K.shape).tocsr()
Wmax=int(np.abs(W.data).max()); kn=int(np.abs(K).max());rowmax=int(np.bincount(ii).max())
assert Wmax*kn*rowmax<2**63 and (W!=W.T).nnz==0
Y=(W@K[R].T).T; sumbd=int(np.abs(K).sum(axis=0).max());Base=2**20
assert max(Base,int(abs(Y).max())//Base+1)*sumbd<2**63
# Split accumulated exact dyadics into limbs to exclude integer overflow.
t1=(Y//Base)@K.astype(np.int64);t0=(Y%Base)@K.astype(np.int64)
lam=485520;fac=10**10
assert kn*sumbd<2**63
assert np.array_equal(K[R].astype(np.int64)@K.astype(np.int64),lam*K[R].astype(np.int64))
assert sum(int(j) for j in np.diag(K))==lam*3488
grid=2**24;den=lam*lam*power
Eorb=np.empty(len(ri),dtype=np.int64);vmin=10**100;vmax=-10**100
for s,(i,j) in enumerate(zip(ri,rj)):
 ix=rowid[i];nkw=int(t1[ix,j])*Base+int(t0[ix,j])
 if upper[s]!=lower[s]:
  val=power+nkw;vmin=min(vmin,val);vmax=max(vmax,val)
 nume=fac*nkw-lam*power*int(K[i,j])
 Eorb[s]=(2*grid*nume+den)//(2*den)
err=sumbd**2
assert 2*vmin>err and 2*vmax+err<2*17*power
print('free conditional positivity, dyadic numerator range:',vmin,vmax,'at scale',power,'with absolute numerator error <=',Frac(err,2))
# K/lam=P is an orthogonal projector by symmetry and K^2=lam*K. Check the
# symmetric matrix E=10^10 P W_true P−P has spectral radius below 1. This
# gives strict positive definiteness of the covariance on range(P).
E=np.empty((n,n),dtype=np.int32)
for i in range(n):E[i]=Eorb[var[rowid[rep[i]],g[hh[i]]]]
assert np.array_equal(E,E.T)
ln=int(np.abs(E).sum(1).max());me=int(np.abs(E).max());assert ln*me<2**63
E2=E[R].astype(np.int64)@E.astype(np.int64);assert n*int(np.abs(E2).max())<2**63
l2=int(np.abs(E2).sum(axis=1).max())
eps=Frac(fac*sumbd*sumbd*rowmax,lam*lam*2*power)+Frac(n,2*grid)
bound=Frac(l2,grid**2)+eps*(2*Frac(ln,grid)+eps)
assert bound<1
print('E_grid, E_grid^2 max row l1 numerators:',ln,l2)
print('||E^2||inf <=',bound,'< 1; exact PSD certificate.')
print('All two-point constraints feasible; strengthened and ordinary theta = 285.')
if len(sys.argv)>1:
 import json
 assert len(sys.argv)==3 and sys.argv[1]=='--witness'
 with open(sys.argv[2],'w') as f:json.dump({'sel':sel.tolist(),'den':str(D),'nums':[str(x) for x in nums]},f)
