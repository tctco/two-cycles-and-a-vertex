"""Exact verifier for the recursive two-port construction.
Uses three states for an external vertex adjacent to a facial port:
0 absent; 1 selected with no selected exterior neighbor (include its
apex in local component testing); 2 selected with an exterior selected
neighbor (exclude all vertices of the port, since apex and exterior
neighbor cannot both be adjacent to any port vertex).
The two port apices have no edge between them. If both have exterior
neighbors, even an edge between the apices imposes no extra constraint
on the private block because both ports are excluded.
"""
import itertools
from fractions import Fraction

def graph(n, edges):
    adj=[set() for _ in range(n)]
    for v,w in edges:
        assert v!=w
        adj[v].add(w);adj[w].add(v)
    return adj

def subsets(L):
    for k in range(len(L)+1):
        for s in itertools.combinations(L,k):
            yield set(s)
def cluster(a,S):
    remaining=set(S)
    while remaining:
        v=remaining.pop(); C={v}; stack=[v]
        while stack:
            w=stack.pop(); new=a[w]&remaining; remaining-=new; C|=new; stack.extend(new)
        if any(len(a[u]&C)!=len(C)-1 for u in C): return False
    return True
def es(a):
    return [(v,w) for v,nb in enumerate(a) for w in nb if v<w]

H=graph(10,[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),
    (1,2),(1,7),(2,3),(2,8),(3,4),(3,6),(3,7),(3,8),(3,9),
    (4,5),(4,9),(5,6),(6,7),(6,9),(7,8)])
F={1,2,7,8};Q={4,5,6,9}
assert not F&Q
# Exact rotation check: the two square cycles really are distinct faces.
ROT=[list(map(lambda x: ord(x)-97,r)) for r in 'bcdefgh,ahc,abid,acihgje,adjf,aeg,afjdh,agdib,chd,dge'.split(',')]
assert [set(row) for row in ROT]==H
from facecheck import faces
face_sets=[set(f) for f in faces(ROT) if len(f)==4]
assert F in face_sets and Q in face_sets

B=graph(8,[(i,(i+1)%4) for i in range(4)]+
    [(4+i,j) for i in range(4) for j in range(4) if j!=i]+[(4,6),(5,7)])
C=[S for S in subsets(range(8)) if cluster(B,S)]
Hplus=graph(12, es(H)+[(10,v) for v in F]+[(11,v) for v in Q])
states=list(itertools.product(range(3),repeat=2))
T={}
for a,b in states:
    best=0
    for S in subsets(range(10)):
        if (a==2 and S&F) or (b==2 and S&Q): continue
        X=S|({10} if a==1 else set())|({11} if b==1 else set())
        if cluster(Hplus,X): best=max(best,len(S))
    T[a,b]=best
print('seed port-state table:',T)
assert T[0,0]==4 and T[2,0]==T[0,2]==3 and T[2,2]==2

def step_table(T):
    U={}
    for a,b in states:
        outer=[a,b,0,0]
        best=-1
        for S in C:
            inner=[0 if r not in S else 2 if B[r]&S else 1 for r in range(4,8)]
            best=max(best,len(S)+sum(T[x,y] for x,y in zip(inner,outer)))
        U[a,b]=best
    return U

def grow(A,F,Q,witness):
    n=len(A)
    pairs=es(B)
    for i in range(4):
        off=8+i*n
        pairs += [(off+u,off+v) for u,v in es(A)]
        pairs += [(4+i,off+v) for v in F]
    # The exit port in copy 0 and copy 1 become the two new outer ports.
    return (graph(8+4*n,pairs),{8+v for v in Q},{8+n+v for v in Q},
            {0,1}|{8+i*n+v for i in range(4) for v in witness})

A=H; witness=max((s for s in subsets(range(10)) if cluster(H,s)),key=len)
n,cap=10,4
for level in range(10):
    print(level,n,cap,Fraction(cap,n),T)
    assert T[0,0]==cap and T[2,0]<=cap-1 and T[0,2]<=cap-1 and T[2,2]<=cap-2
    assert 19*cap==7*n+6
    if level<4:
        assert len(A)==n and len(witness)==cap and cluster(A,witness)
        assert not F&Q and len(F)==len(Q)==4
        if level<3:
            A,F,Q,witness=grow(A,F,Q,witness)
    T=step_table(T); n,cap=8+4*n,2+4*cap
print('Explicit witness graphs through level 3 and exact port-state DP through level 9 verified.')
