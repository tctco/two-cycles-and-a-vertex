"""Enumerate and cross-check every admissible four-center signature profile."""
from itertools import product, combinations, permutations
import argparse
import json
import time

# A profile lists counts for neighborhood masks 1 through 15 in that order.
# Mask 15 is forbidden. A permutation of the four independent centers relabels
# the bits of every mask. Outside vertices can then be permuted within each mask.
PERM = [
    tuple(sum(1 << p[i] for i in range(4) if a >> i & 1) - 1
          for a in range(1, 16))
    for p in permutations(range(4))
]

def canonical(vec):
    return min(tuple(vec[j] for j in p) for p in PERM)

def by_group_size(n):
    k = 4
    c1 = [1 << i for i in range(k)]
    c2 = [sum(1 << i for i in c) for c in combinations(range(k), 2)]
    c3 = [sum(1 << i for i in c) for c in combinations(range(k), 3)]
    result = set()
    for s in product(range(4), repeat=k):
        if tuple(sorted(s, reverse=True)) != s:
            continue
        if sum(s) < 2 * (n-k) - 9*k:
            continue
        for tr in product(range(2), repeat=len(c3)):
            base = sum(s) + sum(tr)
            if base > n-k or base + 4*len(c2) < n-k:
                continue
            ds = [s[i] + sum(tr[j] for j, a in enumerate(c3) if a >> i & 1)
                  for i in range(k)]
            ps = [min(4, *(9-ds[i] for i in range(k) if a >> i & 1))
                  for a in c2]
            if any(p < 0 for p in ps):
                continue
            rem = n-k-base
            if rem > sum(ps) or sum(ds) + 2*rem > 9*k:
                continue
            for pv in product(*(range(p+1) for p in ps)):
                if sum(pv) != rem:
                    continue
                if any(ds[i] + sum(pv[j] for j, a in enumerate(c2) if a >> i & 1) > 9
                       for i in range(k)):
                    continue
                d = dict(zip(c1+c2+c3, s+pv+tr))
                result.add(canonical(tuple(d.get(a, 0) for a in range(1, 16))))
    return result

def by_recursive_budget(n):
    # Independent recursion: types in decreasing cardinality, no sorted
    # singleton restriction, only capacity/degree/remaining vertex bounds.
    masks = sorted(range(1, 15), key=lambda a: (-a.bit_count(), a))
    caps = {a: {1: 3, 2: 4, 3: 1}[a.bit_count()] for a in masks}
    found = set()
    vec = [0]*15
    deg = [0]*4
    visited = 0

    def go(i, rem):
        nonlocal visited
        visited += 1
        if rem == 0:
            found.add(canonical(tuple(vec)))
            return
        if i == len(masks) or rem < 0:
            return
        budget = sum(9-d for d in deg)
        if rem > budget or rem > sum(caps[a] for a in masks[i:]):
            return
        if rem > sum(min(caps[a], *(9-deg[v] for v in range(4) if a >> v & 1))
                     for a in masks[i:]):
            return
        min_weight = 0
        left = rem
        for a in sorted(masks[i:], key=int.bit_count):
            take = min(left, caps[a])
            min_weight += take*a.bit_count()
            left -= take
            if not left:
                break
        if min_weight > budget:
            return
        a = masks[i]
        ids = [v for v in range(4) if a >> v & 1]
        mx = min(caps[a], rem, *(9-deg[v] for v in ids))
        for c in range(mx+1):
            vec[a-1] = c
            for v in ids:
                deg[v] += c
            go(i+1, rem-c)
            for v in ids:
                deg[v] -= c
        vec[a-1] = 0

    go(0, n-4)
    return found, visited

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("out")
    args = parser.parse_args()
    start = time.monotonic()
    p = by_group_size(args.n)
    q, visited = by_recursive_budget(args.n)
    assert p == q, (len(p), len(q), len(p-q), len(q-p))
    with open(args.out, "w") as f:
        json.dump(sorted(p), f)
    print("n", args.n, "profiles", len(p), "independent DFS states", visited,
          "identical", True, "seconds", round(time.monotonic()-start, 3))
