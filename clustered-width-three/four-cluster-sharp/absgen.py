import numpy as np,json
from itertools import permutations
st={k: [(m,b) for m in range(1<<k) for b in range(5-m.bit_count() if m else 1)] for k in (3,4)}
P={3:list(permutations(range(3))),4:[(x,1-x,2+y,3-y) for x in range(2) for y in range(2)]}
inp=[list(map(int,l.split())) for l in open('canonical.txt')]
pot=json.load(open('potential_int.json'))['potential']
def expand(k,rows,scores):
 d=set()
 for raw,score in zip(rows,scores):
  raw=dict(zip(st[k],raw))
  for p in P[k]:
   a=[raw[sum(1<<p[q] for q in range(k) if m&(1<<q)),b] for m,b in st[k]]
   d.add(tuple(-100000 if v<-100 else 23*v+score for v in a))
 return np.array(sorted(d))
R=expand(3,inp[:130],pot[:130]);B=expand(4,inp[130:],pot[130:])
def pareto(a):
 keep=[]
 for x in a:
  if len(keep) and (np.array(keep)<=x).all(axis=1).any():continue
  keep=[y for y in keep if not np.all(x<=y)];keep.append(x)
 return np.array(keep)
Rmin=pareto(R);Bmin=pareto(B);print('full',R.shape,B.shape,'pareto',Rmin.shape,Bmin.shape)
np.savetxt('absroot.txt',Rmin,fmt='%d');np.savetxt('absbag.txt',Bmin,fmt='%d')

