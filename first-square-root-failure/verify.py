"""Independent finite certificate, Python 3 standard library only."""
from itertools import combinations
from collections import Counter

def adj(n, d, x, y):
    return min((x-y)%n, (y-x)%n) in d

def cluster(n, d, s):
    return all(sum(adj(n,d,x,y) for x,y in combinations(t,2)) != 2
               for t in combinations(s,3))

def clique(n,d,s):
    return all(adj(n,d,x,y) for x,y in combinations(s,2))

def check(n, d, expected, anchored):
    counts = [sum(cluster(n,d,s) for s in combinations(range(n),k))
              for k in (4,5)]
    assert counts == expected, counts
    print(n, 'cluster 4-sets and 5-sets:', counts)
    rows = []
    for size in range(1,6):
        comps = [(0,*s) for s in combinations(range(1,n),size-1)
                 if clique(n,d,(0,*s))]
        if not comps:
            break
        res = [tuple(v for v in range(n) if v not in C and
                     all(not adj(n,d,v,u) for u in C)) for C in comps]
        max_c = max(max(k for k in range(len(R)+1)
                        if any(cluster(n,d,s) for s in combinations(R,k)))
                    for R in res)
        rows.append((size,len(comps),max(map(len,res)),max_c))
        assert size+max_c <=4
    assert rows == anchored, rows
    print('component size, count, residual order, residual cluster number:',rows)

check(17,{1,3,4,5,6},[153,0],[(1,1,6,3),(2,10,3,2),(3,24,1,1),(4,12,0,0)])
check(20,{1,3,4,5,6,7},[380,0],[(1,1,7,3),(2,12,4,2),(3,36,1,1),(4,28,0,0)])
