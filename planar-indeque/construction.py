from itertools import combinations
from facecheck import read,good,faces
H='I|eKmcpE_'
A=read(H)
F={1,2,7,8}
ROT=[list(map(lambda x: ord(x)-97,r)) for r in 'bcdefgh,ahc,abid,acihgje,adjf,aeg,afjdh,agdib,chd,dge'.split(',')]
assert [set(q) for q in ROT]==A
assert all(u in ROT[v] for u,nb in enumerate(ROT) for v in nb)
fs=faces(ROT)
assert any(set(f)==F and len(f)==len(F) for f in fs)
assert len(A)-sum(map(len,A))//2+len(fs)==2
sets4=[s for s in combinations(range(10),4) if good(A,s)]
assert len(sets4)==41 and all(F.intersection(s) for s in sets4)
assert not any(good(A,s) for s in combinations(range(10),5))
print('H: order',len(A),'edges',sum(map(len,A))//2,'faces',len(fs),'4-sets',len(sets4),'4-set witness',sets4[0],'avoid face',len([s for s in sets4 if not F.intersection(s)]))
def make(k,m):
    G=[set() for _ in range(k+10*m)]
    def edge(u,v):G[u].add(v);G[v].add(u)
    for u,v in combinations(range(k),2):edge(u,v)
    for i in range(m):
        off=k+10*i
        for u,nb in enumerate(A):
            for v in nb:edge(off+u,off+v)
        for v in F:edge(i,off+v)
    return G
def g6(A):
    n=len(A); bits=[int(i in A[j]) for j in range(1,n) for i in range(j)]
    bits += [0]*((-len(bits))%6)
    return chr(n+63)+''.join(chr(63+sum(b<<(5-k) for k,b in enumerate(bits[i:i+6]))) for i in range(0,len(bits),6))
for k,m in [(3,2),(4,3)]:
    G=make(k,m);S=[k-1]+[k+10*i+u for i in range(m) for u in sets4[0]]
    assert len(S)==4*m+1 and good(G,S)
    print(f'G {len(G)} vertices {sum(map(len,G))//2} edges lower witness',S)
    open(f'graph{len(G)}.g6','w').write(g6(G)+'\n')
P=[(618,802),(0,0),(1633,0),(831,1015),(690,943),(620,942),(552,1081),(0,1633),(1633,1633),(691,1013)]
E=[(u,v) for u,nb in enumerate(A) for v in nb if u<v]
def ori(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def between(a,b,c):return ori(a,b,c)==0 and min(a[0],b[0])<=c[0]<=max(a[0],b[0]) and min(a[1],b[1])<=c[1]<=max(a[1],b[1])
for u,v in E:
    assert all(not between(P[u],P[v],P[w]) for w in range(10) if w not in (u,v))
for (a,b),(c,d) in combinations(E,2):
    if len({a,b,c,d})<4:continue
    assert not (ori(P[a],P[b],P[c])*ori(P[a],P[b],P[d])<0 and ori(P[c],P[d],P[a])*ori(P[c],P[d],P[b])<0)
assert all(0<P[v][0]<1633 and 0<P[v][1]<1633 for v in range(10) if v not in F)
print('Exact integer straight-line planar embedding checked, outer square facial')

# A square with two vertices embedded in each of its two faces.
# The decorated vertex 4+i misses exactly square vertex i.
B=[set() for _ in range(8)]
def bedge(i,j): B[i].add(j);B[j].add(i)
for i in range(4):
    bedge(i,(i+1)%4)
    for j in range(4):
        if i!=j: bedge(i,4+j)
bedge(4,6);bedge(5,7)
# Exact rotation-system certificate for the two triangulated disks.
inside_faces=[(0,1,6),(1,2,4),(2,3,4),(3,0,6),(1,4,6),(3,6,4)]
def rotate(v): return (v+1)%4 if v<4 else v+1
outside_faces=[tuple(rotate(v) for v in reversed(f)) for f in inside_faces]
triangles=inside_faces+outside_faces
pred=[{} for _ in range(8)]
for a,b,c in triangles:
    for u,v,w in [(a,b,c),(b,c,a),(c,a,b)]:
        assert u in B[v] and w in B[v] and u not in pred[v]
        pred[v][u]=w
rot=[]
for v,prev in enumerate(pred):
    assert set(prev)==set(prev.values())==B[v]
    nxt={a:b for b,a in prev.items()}
    row=[min(B[v])]
    for _ in range(len(B[v])-1):
        row.append(nxt[row[-1]])
    assert len(set(row))==len(B[v]) and nxt[row[-1]]==row[0]
    rot.append(row)
assert len(faces(rot))==12
assert len(B)-sum(map(len,B))//2+len(faces(rot))==2
print('Core B: exact planar rotation certificate',rot)
def kept(S):
    S=set(S)
    return {i for i in S if i<4 or not B[i].intersection(S)}
best=max(len(kept(S)) for r in range(9) for S in combinations(range(8),r) if good(B,S))
assert best==2
G=[set() for _ in range(48)]
def edge(u,v): G[u].add(v);G[v].add(u)
for u,nb in enumerate(B):
    for v in nb: edge(u,v)
for i in range(4):
    off=8+10*i
    for u,nb in enumerate(A):
        for v in nb: edge(off+u,off+v)
    for v in F: edge(4+i,off+v)
S=[0,1]+[8+10*i+u for i in range(4) for u in sets4[0]]
assert len(S)==18 and good(G,S)
assert sum(map(len,G))//2==122
open('graph48.g6','w').write(g6(G)+'\n')
print('G48: 48 vertices, 122 edges, exact core score',best,'lower witness',S)
