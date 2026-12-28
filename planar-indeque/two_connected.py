"""Exact constructive embeddings and witness checks for the 2-connected variant."""
from itertools import combinations
from facecheck import faces
from collections import deque

# Matching the vertex numbering in construction.py and recursive_family.py.
seedrot=[list(map(lambda x: ord(x)-97,r)) for r in 'bcdefgh,ahc,abid,acihgje,adjf,aeg,afjdh,agdib,chd,dge'.split(',')]
corerot=[[1,6,3,5,7],[0,7,2,4,6],[1,7,5,3,4],[0,6,4,2,5],
         [1,2,3,6],[0,3,2,7],[0,1,4,3],[0,5,2,1]]
seedF={1,2,7,8}; seedQ={4,5,6,9}

def adj(R): return [set(row) for row in R]
def component(A,S):
    if not S:return set()
    seen={next(iter(S))};q=deque(seen)
    while q:
        v=q.popleft()
        for w in (A[v]&S)-seen:seen.add(w);q.append(w)
    return seen

def cluster(A,S):
    S=set(S)
    while S:
        C=component(A,S)
        if any(len(A[v]&C)!=len(C)-1 for v in C):return False
        S-=C
    return True

def rotate(R,v,a,b):
    # insert b immediately after a in the cyclic list at v
    R[v].insert(R[v].index(a)+1,b)

def check(R,F,Q):
    A=adj(R)
    V=set(range(len(R)))
    assert all(len(R[i])==len(A[i]) and i not in A[i] for i in V)
    assert all(i in A[j] for i in V for j in A[i])
    assert len(component(A,V))==len(V)
    f=faces(R)
    assert len(V)-sum(map(len,A))//2+len(f)==2
    assert any(len(row)==4 and set(row)==F for row in f)
    assert any(len(row)==4 and set(row)==Q for row in f)
    assert not F&Q
    # Every single-vertex deletion is connected.
    assert all(len(component(A,V-{i}))==len(V)-1 for i in V)

def insert_apex(R,F):
    R=[row[:] for row in R]; n=len(R)
    f=next(row for row in faces(R) if len(row)==4 and set(row)==F)
    for i,v in enumerate(f):
        rotate(R,v,f[i-1],n)
    R.append(list(reversed(f)))
    return R

def merge(R, child, root, off, core_face):
    # One-vertex sum; choose a triangular outer face incident to the new apex.
    n=len(child)-1
    end=min(child[n])
    outer=next(f for f in faces(child) if len(f)==3 and n in f and end in f)
    kp=outer.index(n); before=outer[kp-1]; after=outer[(kp+1)%3]
    ring=child[n]; j=ring.index(after); block=ring[j:]+ring[:j]
    assert block[-1]==before
    existing=next(f for f in faces(R) if set(core_face)<=set(f))
    idx=existing.index(root); antecedent=existing[idx-1]
    trans=lambda v: root if v==n else off+v
    # Append the new interior rows: calls are made in child index order.
    assert len(R)==off
    R.extend([[trans(v) for v in child[i]] for i in range(n)])
    k=R[root].index(antecedent)+1
    R[root][k:k]=[trans(v) for v in block]
    return off+end

def connect_in_face(R,x,y):
    # Both endpoints lie in the same exterior face of the previously disjoint blocks.
    face=next(f for f in faces(R) if x in f and y in f)
    A=adj(R); assert y not in A[x] and not A[x]&A[y]
    rotate(R,x,face[face.index(x)-1],y)
    rotate(R,y,face[face.index(y)-1],x)

def grow(R,F,Q):
    n=len(R); B=[row[:] for row in corerot]
    H=insert_apex(R,F)
    # Different triangular core faces for the two decorated-root matching edges.
    endpoints=[]
    for i in range(4):
        cf={1,4,6} if i%2==0 else {2,5,7}
        endpoints.append(merge(B,H,4+i,8+i*n,cf))
    connect_in_face(B,endpoints[0],endpoints[2])
    connect_in_face(B,endpoints[1],endpoints[3])
    A=adj(B)
    for i,j in [(0,2),(1,3)]:
        assert endpoints[j] in A[endpoints[i]] and not A[endpoints[i]]&A[endpoints[j]]
    return B,{8+v for v in Q},{8+n+v for v in Q}

levels=[(seedrot,seedF,seedQ)]
seedA=adj(seedrot)
seedsets=[set(s) for s in combinations(range(10),4) if cluster(seedA,s)]
for t in range(3):
    R,F,Q=levels[-1]
    levels.append(grow(R,F,Q))

def witness(t,af=None,aq=None):
    R,F,Q=levels[t]
    assert af is None or af in F
    assert aq is None or aq in Q
    if t==0:
        return next(s for s in seedsets if af not in s and aq not in s)
    prev,pf,pq=levels[t-1];n=len(prev);S={0,1}
    for i in range(4):
        off=8+i*n
        omit=af-off if i==0 and af is not None else aq-off if i==1 and aq is not None else None
        S|={off+v for v in witness(t-1,min(pf),omit)}
    return S

cap=4
for t,(R,F,Q) in enumerate(levels):
    check(R,F,Q); A=adj(R)
    for f in [None]+sorted(F):
        for q in [None]+sorted(Q):
            W=witness(t,f,q)
            assert len(W)==cap and cluster(A,W) and f not in W and q not in W
    print('level',t,'vertices',len(R),'edges',sum(map(len,R))//2,'2-connected with facial ports',
          'all 25 two-vertex-avoidance witnesses of size',cap,'verified')
    cap=4*cap+2

if __name__ == '__main__':
    from facecheck import g6
    from pathlib import Path
    Path(__file__).with_name('graph48aug.g6').write_text(g6(adj(levels[1][0]))+'\n')
