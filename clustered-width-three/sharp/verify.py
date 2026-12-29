"""Independent integer DP and graph checks for the pumped stacked triangulations."""
import json
from itertools import combinations
from functools import lru_cache
from pathlib import Path
data=json.loads(Path(__file__).with_name('sharp.json').read_text())
def freeze(t):return None if t is None else tuple(map(freeze,t))
def fill(c,e):
    if c is None:return e
    j,inner,a,b=c
    kids=[freeze(a),freeze(b)]
    kids.insert(j,fill(inner,e))
    return tuple(kids)
seed=freeze(data['seed'])
pump=data['pump']
# Use tuple sets rather than the stored normalized array recurrence.
B=[tuple(i for i in range(3) if m&(1<<i)) for m in range(8)]
states=[(s,k) for s in B for k in range(4-len(s) if s else 1)]
@lru_cache(None)
def dp(t):
    if t is None:return 0,{(s,k):0 for s,k in states}
    kids=[dp(u) for u in t]
    out={}
    for s,k in states:
        vals=[]
        for chosen in (False,True):
            selected=set(s)|({3} if chosen else set())
            b=(k-int(chosen)) if s else (2 if chosen else 0)
            if len(selected)>3 or b<0:continue
            local=[tuple(i for i,v in enumerate(x for x in range(4) if x!=j) if v in selected) for j in range(3)]
            for h in range(b+1):
                for l in range(b-h+1):
                    for r in range(b-h-l+1):
                        vals.append(int(chosen)+sum(d[(a,z if a else 0)] for (_,d),a,z in zip(kids,local,(h,l,r))))
        out[s,k]=max(vals)
    return 1+sum(n for n,_ in kids),out
def normalized(t):
    n,d=dp(t)
    return [28*d[s,k]-13*n for s,k in states]
assert dp(seed)[0]==103 and dp(fill(pump,seed))[0]==215
assert normalized(seed)==normalized(fill(pump,seed))==data['profile']
def root_optimum(t):
    n,d=dp(t)
    return n+3,max(x+len(s) for (s,k),x in d.items())
def graph(t):
    g=[{1,2},{0,2},{0,1}];faces={(0,1,2)}
    def grow(t,tri):
        if t is None:return
        f=tuple(sorted(tri));assert f in faces
        faces.remove(f);v=len(g);g.append(set(tri))
        for u in tri:g[u].add(v)
        q=(*tri,v)
        for j,c in enumerate(t):
            face=tuple(x for i,x in enumerate(q) if i!=j)
            faces.add(tuple(sorted(face)))
            grow(c,face)
    grow(t,(0,1,2))
    assert sum(map(len,g))==6*len(g)-12
    return g
def legal(g,s):
    rem=set(s)
    while rem:
        q=[rem.pop()]
        for v in q:
            for u in g[v]&rem:rem.remove(u);q.append(u)
        if len(q)>3:return False
    return True
# Independent graph certificate: simplicial exchange and incompatible groups.
def verify_graph(t,expected):
    g=graph(t);N=len(g)
    A={v for v in range(N) if len(g[v])==3 and all(b in g[a] for a,b in combinations(g[v],2))}
    assert all(not g[v]&A for v in A)
    R=[v for v in range(N) if v not in A and len(g[v]&A)<3]
    H={v:set() for v in R}
    for a,b in combinations(R,2):
        na=g[a]&A;nb=g[b]&A
        if not ((b in g[a] or na&nb) and len(na|nb)>=2):
            H[a].add(b);H[b].add(a)
    colors={}
    while len(colors)<len(R):
        v=max((v for v in R if v not in colors),key=lambda v:(len({colors[x] for x in H[v] if x in colors}),len(H[v])))
        used={colors[x] for x in H[v] if x in colors}
        colors[v]=next(c for c in range(len(R)) if c not in used)
    groups=[[v for v in R if colors[v]==c] for c in sorted(set(colors.values()))]
    assert len(A)+len(groups)==expected
    for group in groups:
        for a,b in combinations(group,2):
            assert not legal(g,A|{a,b})
    # Explicit feasible witness by independent DP backtrace, root omitted.
    def choose(t,tri,s,k,offset):
        if t is None:return set()
        _,d=dp(t)
        for v in (0,1):
            selected=set(s)|({3} if v else set())
            budget=k-v if s else 2 if v else 0
            if len(selected)>3 or budget<0:continue
            ss=[tuple(i for i,b in enumerate(x for x in range(4) if x!=j) if b in selected) for j in range(3)]
            for h in range(budget+1):
                for l in range(budget-h+1):
                    for r in range(budget-h-l+1):
                        ks=[b if a else 0 for a,b in zip(ss,(h,l,r))]
                        if v+sum(dp(c)[1][a,b] for c,a,b in zip(t,ss,ks))!=d[s,k]:continue
                        W={offset} if v else set()
                        q=(*tri,offset);start=offset+1
                        for j,c in enumerate(t):
                            W|=choose(c,tuple(x for i,x in enumerate(q) if i!=j),ss[j],ks[j],start)
                            start+=dp(c)[0]
                        return W
        raise AssertionError('missing optimum')
    _,d=dp(t)
    s,k=max(d,key=lambda x:d[x]+len(x[0]))
    W=set(s)|choose(t,(0,1,2),s,k,3)
    assert len(W)==expected and legal(g,W)
    print('Independent group certificate:',N,'vertices,',len(A),'simplicial vertices,',len(groups),'groups, optimum',expected)
for r in range(11):
    t=seed;N,M=root_optimum(t)
    assert (N,M)==(106+112*r,50+52*r)
    if r in (0,1,2):verify_graph(t,M)
    print(r,N,M,28*M-13*N)
    seed=fill(pump,seed)
