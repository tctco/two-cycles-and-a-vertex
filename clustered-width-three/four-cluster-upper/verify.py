import json
from pathlib import Path
from itertools import combinations

d = json.loads(Path(__file__).with_name("certificate.json").read_text())
n = d["n"]
adj = [set() for _ in range(n)]
def connect(u,v):
    adj[u].add(v); adj[v].add(u)
for u,v in combinations(range(3),2): connect(u,v)
for v, p in enumerate(d["parents"],3):
    assert len(set(p)) == 3 and all(u<v for u in p)
    assert all(v in adj[u] for u,v in combinations(p,2))
    for u in p: connect(u,v)
assert len(d["parents"]) == n-3
A, C, D = map(set,(d["A"],d["C"],d["D"]))
assert A|C|D == set(range(n)) and len(A)+len(C)+len(D)==n
assert all(not adj[u]&A and len(adj[u]) == 3 and
           all(v in adj[w] for w,v in combinations(adj[u],2)) for u in A)
assert all(len(adj[u]&A)>=4 for u in D)
def legal(S):
    remaining=set(S)
    while remaining:
        q=[remaining.pop()]
        for u in q:
            new=adj[u]&remaining
            q.extend(new); remaining-=new
            if len(q)>4: return False
    return True
assert all(not legal(A|set(F)) for F in d["conflicts"])
best=[]
counts=[0]*10
def visit(prefix, choices):
    global best
    counts[len(prefix)] += 1
    if len(prefix)>len(best): best=prefix
    assert len(prefix)<9
    for i,u in enumerate(choices):
        s=prefix+[u]
        if legal(A|set(s)): visit(s,choices[i+1:])
visit([],sorted(C))
assert counts==d["counts"]
assert len(A)+len(best)==44 and legal(A|set(d["best"]))
print("Verified exact optimum",len(A)+len(best),"; valid extra-set counts:",counts)

