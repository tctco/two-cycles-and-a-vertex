import json
from itertools import combinations
from pathlib import Path
d=json.loads(Path(__file__).with_name("gadget.json").read_text())
A=set(d["A"])
B=list(map(set,d["groups"]))
R=set(d["R"])
W=set(d["optimum"])
parents=d["parents"]
assert len(parents)==97 and len(A)==28 and len(W)==47 and not W.intersection({0,1,2})
assert set.union(*B)==R and sum(map(len,B))==len(R)==72 and len(B)==19
assert not A&R
def new_graph():
    G=[set() for _ in range(3)]
    def edge(u,v):
        G[u].add(v);G[v].add(u)
    for u,v in combinations(range(3),2):edge(u,v)
    return G,{(0,1,2)}
def insert(G,F,par):
    a,b,c=sorted(par)
    assert (a,b,c) in F
    F.remove((a,b,c))
    v=len(G);G.append(set())
    for u in (a,b,c):
        G[v].add(u);G[u].add(v)
    F.update(tuple(sorted(t)) for t in ((a,b,v),(a,c,v),(b,c,v)))
    return v
def add_interior(G,F,vmap):
    for f in parents:
        vmap.append(insert(G,F,[vmap[u] for u in f]))
    return vmap
def components(G,S):
    S=set(S);out=[]
    while S:
        v=S.pop();walk=[v];cc={v}
        while walk:
            nxt=G[walk.pop()]&S;S-=nxt;walk.extend(nxt);cc|=nxt
        out.append(cc)
    return out
def legal(G,S):return all(len(c)<=3 for c in components(G,S))
G,F=new_graph()
add_interior(G,F,[0,1,2])
assert len(G)==100 and sum(map(len,G))==600-12
assert all(not G[v]&A for v in A)
for v in A:
    assert all(x in G[y] for x,y in combinations(G[v],2))
D=set(range(100))-A-R
assert len(D)==0
assert all(len(G[v]&A)>=3 for v in D)
for g in B:
    for u,v in combinations(g,2):
        assert (v in G[u] or G[u]&G[v]&A) and len((G[u]|G[v])&A)>=2
assert legal(G,W)
assert all(not legal(G,A|set(q)) for g in B for q in combinations(sorted(g),2))
print('100 vertices, 294 edges, 28 independent simplicial vertices, 19 incompatible residual groups, exact optimum 47.')
base=[set(x) for x in G]
# For each next block, glue three new vertices into one available face
# of the preceding block; all interblock edges touch the new outer triangle.
for r in range(1,21):
    G,F=new_graph();blocks=[add_interior(G,F,[0,1,2])]
    for k in range(1,r):
        face=next(f for f in sorted(F) if set(f)<=set(blocks[-1]))
        a,b,c=face
        x=insert(G,F,(a,b,c));y=insert(G,F,(b,c,x));z=insert(G,F,(c,x,y))
        blocks.append(add_interior(G,F,[x,y,z]))
    assert len(G)==100*r and sum(map(len,G))==2*(3*len(G)-6)
    S={block[i] for block in blocks for i in W}
    assert len(S)==47*r and legal(G,S)
    for block in blocks:
        inv={v:i for i,v in enumerate(block)}
        assert all({inv[w] for w in G[block[i]] if w in inv}==base[i] for i in range(100))
print("20 stacked triangulation family sizes checked; exact alpha_3=47r follows from restrictions and witness.")
