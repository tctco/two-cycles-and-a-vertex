"""Audit the finite induction certificate, no nonstandard packages."""
import itertools as it
import json
from pathlib import Path
from random import Random

P = json.loads(Path(__file__).with_name('profiles.json').read_text())
# (selected boundary, allowed number of interior neighbours of each selected vertex)
states = [((),())] + [((i,),(d,)) for i in range(3) for d in range(2)] + [(s,(0,0)) for s in it.combinations(range(3),2)]
faces = [(1,2,3),(0,2,3),(0,1,3)]
def options(selected, face):
    for i,(S,cap) in enumerate(states):
        actual=tuple(face[v] for v in S)
        if set(actual)==set(selected).intersection(face):
            yield i,dict(zip(actual,cap))
def terms(intro, state):
    X, cap = states[state]
    f=faces if intro else [(0,1,2)]*2
    for v in (0,1) if intro else (0,):
        Y=X+(3,)*v
        if len(Y)>2:continue
        avail=dict(zip(X,cap))
        if v:
            if any(avail[x]<1 for x in X):continue
            for x in X:avail[x]-=1
            avail[3]=1-len(X)
        for choice in it.product(*(list(options(Y,z)) for z in f)):
            if all(sum(c[1].get(x,0) for c in choice)<=avail[x] for x in Y):
                yield ((5*v-2) if intro else 0, tuple(c[0] for c in choice))
terms2=[list(terms(False,i)) for i in range(10)]
terms3=[list(terms(True,i)) for i in range(10)]
def op(args,tab):
    result=[]
    for row in tab:
        values=[]
        for off,inds in row:
            vals=[p[i] for p,i in zip(args,inds)]
            if None not in vals:values.append(off+sum(vals))
        result.append(max(values) if values else None)
    return result
def le(a,b):
    return all(x is None or y is not None and x<=y for x,y in zip(a,b))
def cover(x):
    for i,p in enumerate(P):
        if le(p,x):return i
    raise AssertionError(x)
def check_orbits():
    # The 14 representatives printed in the paper. A missing lower bound is None.
    reps = [
        [0,0,0,0,0,0,0,0,0,0],
        [2,-3,2,-3,2,2,2,-8,-3,-3],
        [6,None,None,None,None,None,None,None,None,None],
        [4,None,None,None,None,4,4,None,None,None],
        [3,-2,-2,-2,-2,3,3,-2,-2,-2],
        [1,-4,1,1,1,1,1,-4,-4,1],
        [3,-2,3,-2,3,-2,3,-7,-7,-7],
        [5,None,None,None,None,0,5,None,None,None],
        [4,-1,-1,-1,-1,-1,4,-1,-6,-6],
        [2,None,None,2,2,2,2,None,None,2],
        [4,-1,-1,-1,-1,-1,-1,-1,-1,-1],
        [4,-1,4,None,None,-1,4,None,-6,None],
        [3,None,None,-2,3,3,3,None,None,-2],
        [5,0,0,0,0,None,None,0,None,None],
    ]
    expanded=set()
    for row in reps:
        for prm in it.permutations(range(3)):
            expanded.add(tuple(row[states.index((tuple(sorted(prm[x] for x in S)), cap))] for S,cap in states))
    assert len(expanded)==37 and expanded == {tuple(row) for row in P}
    print('14 printed representatives expand to exactly 37 certificate rows')

def check():
    assert len(P)==37 and [0]*10 in P and all(len(p)==10 and p[0] is not None and p[0]>=0 for p in P)
    c2=[[cover(op((a,b),terms2)) for b in P] for a in P]
    c3=[[[cover(op((a,b,c),terms3)) for c in P] for b in P] for a in P]
    print('Finite transition checks:',len(P)**2,'parallel,',len(P)**3,'introduction')
    return c2,c3

# Independent graph-level semantics using actual subsets, not the profile transition formula.
def exact(adj):
    n=len(adj)-3
    best=[None]*10
    for mask in range(1<<n):
        I=mask<<3
        k=mask.bit_count()
        for i,(S,cap) in enumerate(states):
            if best[i] is not None and 5*k-2*n<=best[i]:continue
            B=sum(1<<x for x in S)
            if any((adj[x]&I).bit_count()>d for x,d in zip(S,cap)):continue
            if any((adj[j]&(I|B)).bit_count()>1 for j in range(3,len(adj)) if I>>j&1):continue
            best[i]=5*k-2*n
    return best
def grammar_graph(g,root,adj):
    if g is None:return
    if g[0]=='p':
        for h in g[1:]:grammar_graph(h,root,adj)
        return
    v=len(adj);adj.append(0)
    for u in root:adj[u]|=1<<v;adj[v]|=1<<u
    for face,h in zip(faces,g[1:]):
        grammar_graph(h,tuple((root+(v,))[j] for j in face),adj)
def eval_grammar(g):
    if g is None:return [0]*10
    return op([eval_grammar(h) for h in g[1:]],terms2 if g[0]=='p' else terms3)
def random_grammar(n,rng):
    if n==0:return None
    if n>1 and rng.randrange(3)==0:
        k=rng.randrange(1,n)
        return ('p',random_grammar(k,rng),random_grammar(n-k,rng))
    s=sorted([0,rng.randrange(n),rng.randrange(n),n-1])
    return ('i',*(random_grammar(s[i+1]-s[i],rng) for i in range(3)))
def check_graphs():
    rng=Random(20261229)
    for n in range(14):
        for _ in range(24):
            g=random_grammar(n,rng);adj=[6,5,3]
            grammar_graph(g,(0,1,2),adj)
            assert len(adj)==n+3
            a,b=eval_grammar(g),exact(adj)
            assert a==b,(g,a,b)
            cover(a)
    print('Exact graph subset checks: 336 rooted 3-tree expressions (up to 16 total vertices)')
if __name__=='__main__':
    check_orbits()
    c2,c3=check()
    check_graphs()
    # Verify the path-power sharpness examples independently by direct subsets.
    for r in range(1,5):
        n=5*r
        adj=[sum(1<<j for j in range(n) if 0<abs(i-j)<=3) for i in range(n)]
        best=0
        for mask in range(1<<n):
            if mask.bit_count()<=best:continue
            if all((adj[i]&mask).bit_count()<=1 for i in range(n) if mask>>i&1):
                best=mask.bit_count()
        assert best==2*r
    print('Sharp path-cube examples checked on 5, 10, 15, and 20 vertices')
    Path(__file__).with_name('transitions.json').write_text(json.dumps({'parallel_terms':terms2,'introduce_terms':terms3,'parallel_witness':c2,'introduce_witness':c3},separators=(',',':'))+'\n')
