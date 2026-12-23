"""Reproduce the 9-vertex example and exhaustive minimum-order check."""
from itertools import combinations
from math import comb

def mask(vertices):
    return sum(1 << v for v in vertices)

def triples(n):
    return list(combinations(range(n), 3))

def bad_triples(adj):
    return [mask((a,b,c)) for a,b,c in triples(len(adj))
            if ((adj[a] >> b & 1) + (adj[a] >> c & 1)
                + (adj[b] >> c & 1)) == 2]

def is_cluster(s, forbidden):
    return all((s & t) != t for t in forbidden)

def graph(n, edges):
    adj = [0]*n
    for a,b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj

edges = [(4,5),(5,7),(7,6),(6,4),
         (1,2),(2,3),(3,8),(8,1),
         (0,1),(0,2),(0,3),(0,5),(0,6),(2,4)]
adj = graph(9, edges)
assert all((adj[i] & ((1<<i)-1)).bit_count() <= 2 for i in range(9))
forbidden = bad_triples(adj)
counts = [sum(is_cluster(s, forbidden)
              for s in range(1<<9) if s.bit_count() == k)
          for k in range(10)]
assert max(k for k,c in enumerate(counts) if c) == 4
assert is_cluster(mask((1,2,5,6)), forbidden)
print("14-edge H: counts by subset size =", counts)

def enumerate_ordered(n):
    """Each vertex has at most two neighbors of smaller index."""
    adj = [0]*n
    options = [[c for k in range(min(2,i)+1)
                for c in combinations(range(i),k)] for i in range(n)]
    def gen(i):
        if i == n:
            yield adj
            return
        for earlier in options[i]:
            for j in earlier:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            yield from gen(i+1)
            for j in earlier:
                adj[i] ^= 1 << j
                adj[j] ^= 1 << i
    yield from gen(0)

for n in (1,3,5,7):
    required = (n+1)//2
    subsets = [mask(c) for c in combinations(range(n),required)]
    count = failures = 0
    for adj in enumerate_ordered(n):
        forbidden = bad_triples(adj)
        count += 1
        if not any(is_cluster(s, forbidden) for s in subsets):
            failures += 1
    assert failures == 0
    print(f"n={n}: {count} ordered graphs, {failures} failures")
