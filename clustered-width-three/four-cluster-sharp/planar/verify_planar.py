"""Generate stacked triangulations directly from the published context.
The DP below uses the face-insertion list, not the profile context evaluator.
"""
import json
from itertools import combinations
from functools import lru_cache
from pathlib import Path
data=json.loads(Path('pump.json').read_text())
# Object is (number of boundary vertices, ordered parent triangles).
def perm(g,p):
    k,log=g
    assert k==len(p) and sorted(p)==list(range(k))
    inv={old:new for new,old in enumerate(p)}
    return k,tuple(tuple(inv.get(v,v) for v in face) for face in log)
def append(g,h,rootmap):
    k,log=g
    l,other=h
    assert len(rootmap)==l
    mp=dict(enumerate(rootmap))
    start=k+len(log)
    mp.update({l+i:start+i for i in range(len(other))})
    return k,log+tuple(tuple(mp[v] for v in t) for t in other)
def face(j):return tuple(v for v in range(4) if j!=v)
def apply(mode,g,h):
    if mode=='par': return append(g,h,(0,1,2))
    if mode=='pair':
        return append(append((4,()),g,face(0)),h,face(1))
    assert mode=='intro'
    k,log=append(g,h,face(2))
    assert k==4
    return 3,((0,1,2),)+log
def combine(real,g,h):
    mode,i,j,pi,pj,pp=real
    return perm(apply(mode,perm(g,pi),perm(h,pj)),pp)
@lru_cache(None)
def seed(i):
    if i==data['zero']:return 3,()
    real=data['seeds'][str(i)]['realization']
    return combine(real,seed(real[1]),seed(real[2]))
def pump(g):
    for step in reversed(data['cycle']):
        r=step['realization'];h=seed(step['side'])
        g=combine(r,g,h) if r[1]==step['hole'] else combine(r,h,g)
    return g
def graph_and_tree(g):
    k,log=g
    assert k==3
    edges={frozenset(e) for e in combinations(range(3),2)};open_faces={frozenset(range(3))}
    kids={}
    for v,face in enumerate(log,3):
        fs=frozenset(face)
        assert len(fs)==3 and fs in open_faces
        open_faces.remove(fs);kids[fs]=v
        for edge in combinations(fs,2):open_faces.add(frozenset((*edge,v)))
        edges.update(frozenset((v,u)) for u in fs)
    n=3+len(log)
    assert len(edges)==3*n-6
    return n,kids
# Exact recursive DP on actual ordered face vertices. Enumerate which selected
# interior points can attach to the chosen face; child budgets add.
def optimum(kids):
    @lru_cache(None)
    def solve(face,selected,budget):
        face=frozenset(face);selected=frozenset(selected)
        assert selected<=face
        if face not in kids:return 0
        v=kids[face]
        children=[tuple(sorted((face-{u})|{v})) for u in sorted(face)]
        best=-1000000
        for t in [0,1]:
            chosen=selected|({v} if t else set())
            if selected and t>budget:continue
            cap=budget-t if selected else 3 if t else 0
            vals=[(0,0)]
            for f in children:
                m=tuple(sorted(chosen&set(f)))
                nxt=[]
                for used,value in vals:
                    for b in range(cap-used+1):
                        if not m and b:continue
                        nxt.append((used+b,value+solve(f,m,b)))
                # consolidate by used budget
                merged={}
                for u,z in nxt:merged[u]=max(z,merged.get(u,-1000000))
                vals=list(merged.items())
            best=max(best,t+max(v for _,v in vals))
        return best
    root=(0,1,2)
    return max(len(m)+solve(root,m,b) for k in range(4) for m in combinations(root,k)
               for b in range(5-k if k else 1))
if __name__=='__main__':
    g=seed(0)
    for r in range(1,11):
        g=pump(g)
        n,kids=graph_and_tree(g)
        z=optimum(kids)
        assert n==3+23*r and z==4+12*r,(r,n,z)
        print(r,n,z)
    g=pump(seed(0))
    Path('planar_seed_faces.json').write_text(json.dumps(g[1],indent=2)+'\n')
