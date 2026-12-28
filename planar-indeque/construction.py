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
