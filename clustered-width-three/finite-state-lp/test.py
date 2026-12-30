from itertools import product
from collections import defaultdict
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import sys
k=int(sys.argv[1]); c=int(sys.argv[2]); NEG=-10000
S=[(m,b) for m in range(1<<k) if m.bit_count()<=c for b in range(c-m.bit_count()+1 if m else 1)]
ix={x:i for i,x in enumerate(S)}
def restrict(m,j):
 return (m & ((1<<j)-1)) | ((m>>(j+1))<<j)
def budget(b,n):
 if n==0:
  yield ()
 elif n==1:
  for i in range(b+1): yield (i,)
 else:
  for i in range(b+1):
   for rest in budget(b-i,n-1):yield (i,)+rest
def cut(z):
 a=z[0];return tuple(v-a if v-a>=-m.bit_count() else NEG for v,(m,b) in zip(z,S)),a
def par(a,b):
 return cut([max(a[ix[m,h]]+b[ix[m,l]] for h,l in budget(v,2)) for m,v in S])
terms=[]
for m,b in S:
 t=[]
 for v in range(2):
  y=m|(v<<k); lim=b-v if m else c-v
  if y.bit_count()>c or lim<0:continue
  for bs in budget(lim,k):
   rs=[restrict(y,j) for j in range(k)]
   t.append((v,tuple(ix[r,x if r else 0] for r,x in zip(rs,bs))))
 terms.append(t)
def intro(args):
 return cut([max(v+sum(a[i] for a,i in zip(args,is_)) for v,is_ in ts) for ts in terms])
zero=(0,)*len(S)
states=[zero]; ids={zero:0}; rules=set(); tested=set()
def add(a):
 if a not in ids: ids[a]=len(states);states.append(a)
 return ids[a]
while True:
 n=len(states)
 for i in range(n):
  for j in range(i,n):
   key=(0,i,j)
   if key in tested:continue
   tested.add(key);z,e=par(states[i],states[j]);p=add(z);rules.add((p,(i,j),e,0))
 for js in product(range(n),repeat=k):
  key=(1,)+js
  if key in tested:continue
  tested.add(key);z,e=intro([states[j] for j in js]);p=add(z);rules.add((p,js,e,1))
 print('states',len(states),'rules',len(rules),flush=True)
 if len(states)==n:break
 if len(states)>1000:sys.exit(2)
N=len(states); A=lil_matrix((len(rules)+N+1,N+1)); B=[]
for row,(p,js,e,m) in enumerate(rules):
 A[row,p]+=1
 for j in js:A[row,j]-=1
 A[row,N]+=m;B.append(e)
A[len(B),0]=1;B.append(0)
for i,s in enumerate(states):
 A[len(B),i]=-1;A[len(B),N]=k;B.append(max(v+m.bit_count() for v,(m,b) in zip(s,S)))
obj=np.zeros(N+1);obj[N]=-1
sol=linprog(obj,A_ub=A.tocsr(),b_ub=B,bounds=[(None,None)]*N+[(0,1)],method='highs')
assert sol.success,sol.message
x=[Fraction(v).limit_denominator(100000) for v in sol.x]
assert x[0]<=0
for p,js,e,m in rules:assert x[p]+m*x[N]<=sum(x[j] for j in js)+e
for i,s in enumerate(states):assert x[i]+max(v+m.bit_count() for v,(m,b) in zip(s,S))>=k*x[N]
print('exact lower dual potential',x[N], 'verified',len(rules),flush=True)
# LP rational exact dual upper via nonnegative multipliers (negate HiGHS marginals).
mu=[-Fraction(v).limit_denominator(100000) for v in sol.ineqlin.marginals]
assert all(v>=0 for v in mu)
co=[Fraction(0)]*(N+1);rhs=Fraction(0)
AA=A.tocsr()
for i in [i for i,v in enumerate(mu) if v]:
 row=AA.getrow(i)
 for j,a in zip(row.indices,row.data):co[j]+=mu[i]*int(a)
 rhs+=mu[i]*B[i]
assert co==[Fraction(0)]*N+[Fraction(1)],co
assert rhs==x[N],(rhs,x[N])
print('exact upper dual certificate',rhs, 'nonzero multipliers',sum(v>0 for v in mu))
import json
json.dump(dict(k=k,c=c,states=states,rules=list(rules),potential=[str(v) for v in x],dual=[(i,str(v)) for i,v in enumerate(mu) if v],ineq=[(i,[int(j) for j in AA.getrow(i).indices],[int(a) for a in AA.getrow(i).data],B[i]) for i,v in enumerate(mu) if v]),open(f'cert{k}{c}.json','w'))
