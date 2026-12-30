"""Recompute the seed and every step using exact unpruned integer DP."""
import json
from functools import lru_cache
from pathlib import Path
C=4
S={k:[(m,b) for m in range(1<<k)
      for b in range(1 if m==0 else C-m.bit_count()+1)] for k in (3,4)}
data=json.loads(Path('pump.json').read_text())
def perm(a,p):
    return {(m,b):a[sum(1<<p[q] for q in range(len(p)) if m&(1<<q)),b]
            for m,b in S[len(p)]}
def merge(a,b,k):
    return {(m,h):max(a[m,i]+b[m,j] for i in range(h+1) for j in range(h-i+1))
            for m,h in S[k]}
def project(a,j):
    return {(m,b):a[u,b if u else 0] for m,b in S[4]
            for u in [(m&((1<<j)-1))|((m>>(j+1))<<j)]}
def introduce(a):
    return {(m,b):max(a[m|8*t,h]+t for t in (0,1)
                       for h in [b-t if m else (3 if t else 0)] if h>=0)
            for m,b in S[3]}
def apply(mode,a,b):
    if mode=='par': return merge(a,b,3)
    if mode=='pair': return merge(project(a,0),project(b,1),4)
    assert mode=='intro'
    return introduce(merge(a,project(b,2),4))
def combine(real,left,right):
    mode,i,j,pi,pj,pp=real
    a,na=left; b,nb=right
    row=perm(apply(mode,perm(a,pi),perm(b,pj)),pp)
    return row, na+nb+(mode=='intro')
@lru_cache(None)
def seed(i):
    if i==data['zero']:return ({q:0 for q in S[3]},0)
    real=data['seeds'][str(i)]['realization']
    return combine(real,seed(real[1]),seed(real[2]))
def pump(x):
    for step in reversed(data['cycle']):
        real=step['realization']
        assert {real[1],real[2]}=={step['hole'],step['side']}
        y=seed(step['side'])
        x=combine(real,x,y) if real[1]==step['hole'] else combine(real,y,x)
    return x
x=seed(data['seed'])
orig,n0=x
assert n0==34
assert tuple(orig[q]-orig[0,0] for q in S[3]) == (0,-2,-1,-1,0,-2,-1,-1,0,-2,-1,-1,-1,-1,0,0,-2,-1,-1,-2,-1,-1,-2,-1)
for r in range(11):
    row,n=x
    opt=max(row[m,b]+m.bit_count() for m,b in S[3])
    assert n+3==37+23*r and opt==21+12*r
    assert row=={q:v+12*r for q,v in orig.items()}
    print(r,n+3,opt)
    x=pump(x)
