import json
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
d=json.load(open('pump5.json'))
def perm(g,p):
 k,log=g;inv={old:new for new,old in enumerate(p)};return k,tuple(tuple(inv.get(v,v) for v in face) for face in log)
def append(g,h,mp0):
 k,log=g;l,other=h;mp=dict(enumerate(mp0));mp.update({l+i:k+len(log)+i for i in range(len(other))})
 return k,log+tuple(tuple(mp[v] for v in f) for f in other)
def face(j):return tuple(v for v in range(4) if v!=j)
def combine(mode,a,b,pi,pj,pp):
 a=perm(a,pi);b=perm(b,pj)
 if mode=='par':r=append(a,b,(0,1,2))
 elif mode=='pair':r=append(append((4,()),a,face(0)),b,face(1))
 else:
  k,log=append(a,b,face(2));assert k==4;r=3,((0,1,2),)+log
 return perm(r,pp)
@lru_cache(None)
def gen(i):
 if i==0:return 3,()
 mode,a,b,pi,pj,pp=d['nodes'][str(i)];return combine(mode,gen(a),gen(b),pi,pj,pp)
def pump(g):
 for i in d['steps']:
  mode,a,b,pi,pj,pp=d['nodes'][str(i)];assert b==i-1;g=combine(mode,gen(a),g,pi,pj,pp)
 return g

g=gen(d['seed'])
for r in range(11):
 k,log=g;assert k==3;edges=set(combinations(range(3),2));kids=defaultdict(list)
 for v,fa in enumerate(log,3):
  f=tuple(sorted(fa));assert len(set(f))==3 and max(f)<v
  assert all(e in edges for e in combinations(f,2));kids[f].append(v)
  edges.update((u,v) for u in f)
 assert len(edges)==3*(3+len(log))-6
 @lru_cache(None)
 def solve(f,selected,budget):
  chosen=set(selected);vals=[0]+[-10**6]*budget
  for v in kids[f]:
   branch=[]
   for cap in range(budget+1):
    b=-10**6
    for t in (0,1):
     if chosen and t>cap:continue
     y=chosen|({v} if t else set())
     c=cap-t if chosen else 4 if t else 0
     a=[0]+[-10**6]*c
     for u in f:
      ff=tuple(sorted((set(f)-{u})|{v}));m=tuple(sorted(y&set(ff)))
      a=[max(a[i]+solve(ff,m,h-i) for i in range(h+1) if m or h==i) for h in range(c+1)]
     b=max(b,t+max(a))
    branch.append(b)
   vals=[max(vals[i]+branch[h-i] for i in range(h+1)) for h in range(budget+1)]
  return max(vals)
 root=(0,1,2)
 best=max(len(m)+solve(root,m,b) for k in range(4) for m in combinations(root,k) for b in range(6-k if k else 1))
 print('independent graph',3+len(log),len(edges),best)
 assert 3+len(log)==27+7*r and best==17+4*r
 
 
 g=pump(g)

