"""Exact component-based independent verification of the graph48.g6 certificate.
Once the eight core vertices have been fixed, the four private blocks are independent
conditional on their root's membership and whether it is adjacent to a selected
core vertex. This avoids a 2**48 brute force scan.
"""
from pathlib import Path
from itertools import combinations

def decode(s):
    n=ord(s[0])-63
    bits=[(ord(ch)-63)>>k&1 for ch in s[1:] for k in range(5,-1,-1)]
    a=[set() for _ in range(n)]
    for bit,(v,u) in zip(bits,((v,u) for v in range(1,n) for u in range(v))):
        if bit:
            a[v].add(u);a[u].add(v)
    return a

def cluster(a,S):
    left=set(S)
    while left:
        u=left.pop()
        component={u}
        todo=[u]
        while todo:
            v=todo.pop()
            new=a[v]&left
            left-=new
            component|=new
            todo.extend(new)
        if any(len(a[v]&component)!=len(component)-1 for v in component):
            return False
    return True

def subsets(L):
    for k in range(len(L)+1):
        for s in combinations(L,k):
            yield set(s)
a=decode(Path(__file__).with_name('graph48.g6').read_text().strip())
assert len(a)==48 and sum(map(len,a))==244
core=set(range(8))
H=[set(range(8+10*i,18+10*i)) for i in range(4)]
assert set.union(core,*H)==set(range(48))
for i,block in enumerate(H):
    for v in block:
        assert not a[v]-(block|{4+i})
cache={}
for i,block in enumerate(H):
    root=4+i
    for status in range(3):
        # status 0 root absent, 1 root alone in core, 2 root has a selected core neighbor
        cache[i,status]=max(len(t) for t in subsets(sorted(block)) if
            (status!=2 or not (t&a[root])) and
            cluster(a,t|({root} if status==1 else set())))
maximum=0
for S in subsets(sorted(core)):
    if not cluster(a,S):
        continue
    statuses=[0 if r not in S else 2 if a[r]&S else 1 for r in range(4,8)]
    value=len(S)+sum(cache[i,status] for i,status in enumerate(statuses))
    maximum=max(maximum,value)
assert maximum==18
print('Component enumeration:',cache,'exact maximum:',maximum)
