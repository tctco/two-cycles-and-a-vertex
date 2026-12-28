"""Verify the explicit three-port gadget, without the discovery DP."""
from pathlib import Path
import itertools as it
import json

d = json.loads(Path(__file__).with_name("gadget.json").read_text())
V = set(range(d["n"]))
E = set(map(tuple, d["edges"]))
P = list(map(set, d["ports"]))
assert len(V) == 22 and len(E) == 57
adj = {v: set() for v in V}
for u, v in E:
    assert u < v and u in V and v in V
    adj[u].add(v)
    adj[v].add(u)

# The entire rooted gadget on 25 vertices is explicitly constructed as a 3-tree.
# Root labels are 0,1,2 during construction; interior labels are offset by 3.
full = set(it.combinations(range(3), 2))
for v, parents in d["construction"]:
    assert v == len({0, 1, 2} | {w for edge in full for w in edge})
    assert len(set(parents)) == 3 and all(u < v for u in parents)
    assert all(tuple(sorted(e)) in full for e in it.combinations(parents, 2))
    full |= {tuple(sorted((v, u))) for u in parents}
assert E == {(u - 3, v - 3) for u, v in full if u >= 3}
assert P == [{v - 3 for u, v in full if u == i and v >= 3} for i in range(3)]

A = {1, 6, 11, 17, 18, 19, 20, 21}
B = [{0, 2, 3, 4}, {5, 7, 8, 9}, {10, 12, 13, 14}]
D = {15, 16}
assert V == A | D | set.union(*B)
assert len(A) + len(D) + sum(map(len, B)) == len(V)
assert all(not (adj[v] & A) for v in A)
assert all(y in adj[x] for v in A for x, y in it.combinations(adj[v], 2))

def components(S):
    remaining = set(S)
    cs = []
    while remaining:
        C = {remaining.pop()}
        todo = list(C)
        while todo:
            u = todo.pop()
            new = adj[u] & remaining
            C |= new
            remaining -= new
            todo.extend(new)
        cs.append(C)
    return cs

def valid(S):
    return all(len(c) <= 3 for c in components(S))

# The simplicial exchange lemma justifies requiring all remaining A vertices.
# Separately enumerate the remaining subsets, without using the clique argument.
for removed in [set(), *P]:
    a = A - removed
    assert all(len(adj[v] & a) >= 3 for v in D - removed)
    for clique in B:
        assert all(v in adj[u] and len((adj[u] | adj[v]) & a) >= 2
                   for u, v in it.combinations(clique - removed, 2))
    R = sorted(V - removed - a)
    best = max(len(a) + bits.bit_count() for bits in range(1 << len(R))
               if valid(a | {v for i, v in enumerate(R) if bits >> i & 1}))
    assert best == (11 if not removed else 10)
    print("Removed", sorted(removed), "fixed simplicial set", len(a), "optimum", best)

W = A | {3, 9, 14}
assert len(W) == 11 and valid(W)
assert W & P[0] == {1}
assert {1} in components(W)
for i, witness in enumerate([W-{1}, (A-{21})|{4,9,14}, W-{1}]):
    assert len(witness)==10 and valid(witness) and not witness & P[i]
print("11-vertex witness, components:", sorted(map(sorted, components(W))))

# Independent direct enumeration on the 22-vertex gadget (optional full check
# is in verify_full.cpp); then exact core count for the two face attachments.
def core_best():
    best = 0
    faces = [{0, 1, 2}, {1, 2, 3}]
    for mask in range(16):
        S = {v for v in range(4) if mask >> v & 1}
        if len(S) > 3:
            continue
        touched = [bool(S & F) for F in faces]
        for full in it.product([False, True], repeat=2):
            # A full touched gadget necessarily contributes at least one
            # extra vertex to the selected core's connected component.
            if len(S) + sum(t and f for t, f in zip(touched, full)) > 3:
                continue
            best = max(best, len(S) + sum(11 if f else 10 for f in full))
    return best
assert core_best() == 23
print("48-vertex graph, exact alpha_3:", core_best())

# Check the construction and explicit global lower witness for several orders.
for r in range(1, 21):
    N = 48*r
    edges = {(u,v) for u in range(4*r) for v in range(u+1,min(u+4,4*r))}
    S = {4*i for i in range(r)}
    cursor = 4*r
    for i in range(r):
        for face in [[4*i,4*i+1,4*i+2],[4*i+1,4*i+2,4*i+3]]:
            label = dict(enumerate(face))
            for v, parents in d["construction"]:
                assert all(tuple(sorted((label[u],label[w]))) in edges
                           for u,w in it.combinations(parents,2))
                label[v] = cursor
                edges |= {tuple(sorted((cursor,label[u]))) for u in parents}
                if v-3 in W:
                    S.add(cursor)
                cursor += 1
    assert cursor == N and len(edges) == 3*N-6 and len(S) == 23*r
    links = {v:set() for v in S}
    for u,v in edges:
        if u in S and v in S:
            links[u].add(v); links[v].add(u)
    remaining = set(S)
    while remaining:
        C = {remaining.pop()}
        todo = list(C)
        while todo:
            new = links[todo.pop()] & remaining
            C |= new; remaining -= new; todo.extend(new)
        assert len(C) <= 3
print("Explicit 3-tree constructions and 23r witnesses verified for r=1..20.")
