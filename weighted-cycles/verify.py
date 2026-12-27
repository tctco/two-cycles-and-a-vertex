"""Independent small-instance checks for the weighted cyclic IUC family.

The arbitrary-k theorem is proved in the paper and Lean files. This script
checks actual toroidal adjacency, the graph witnesses, and dual coefficients;
it is not a replacement for the proof and makes no originality claim.
"""
from itertools import combinations, product

BASE = [27, 24, 65, 12, 108, 96, 6, 48, 51, 3, 24, 3]


def cycle_adj(a, b, n):
    return (a - b) % n in (0, 1, n - 1)


def rows_and_weights(k):
    n = 12 + 3*k
    rows = BASE[:2] + [3, 27, 24]*k + BASE[2:]
    marks = {0, 4 + 3*k, 8 + 3*k}
    return rows, [1 + (i in marks) for i in range(n)]


def verify_board(k):
    rows, weights = rows_and_weights(k)
    n = len(rows)
    selected = {(x, y) for y, m in enumerate(rows) for x in range(7) if m >> x & 1}
    def adj(a, b):
        return a != b and cycle_adj(a[0], b[0], 7) and cycle_adj(a[1], b[1], n)
    # Check literal neighborhood transitivity, without row-mask transition rules.
    for x, y in selected:
        ns = {((x+dx) % 7, (y+dy) % n) for dx, dy in product((-1, 0, 1), repeat=2)
              if dx or dy} & selected
        assert all(adj(a, b) for a, b in combinations(ns, 2))
    assert len(selected) == 30 + 8*k
    assert sum(weights[y] for _, y in selected) == 42 + 8*k
    return n, len(selected)


def factor_optimum(weights):
    """Exact cycle DP with fixed first two bits and wrap checks."""
    n = len(weights)
    best = 0
    for first, second in product((0, 1), repeat=2):
        states = {(first, second): first*weights[0] + second*weights[1]}
        for w in weights[2:]:
            new = {}
            for (a, b), value in states.items():
                for c in (0, 1):
                    if a and b and c:
                        continue
                    new[b, c] = max(new.get((b, c), -1), value + c*w)
            states = new
        for (a, b), value in states.items():
            if not (a and b and first) and not (b and first and second):
                best = max(best, value)
    return best


def dual_check(k):
    rows, weights = rows_and_weights(k)
    n = len(rows)
    marks = [i for i, v in enumerate(weights) if v == 2]
    # Twice the dual coefficients; integer arithmetic throughout.
    lam2 = [0]*n
    for a, b in zip(marks, marks[1:] + [n]):
        assert (b-a) % 3 == 1
        for j in range(a, b):
            lam2[j] = int((j-a) % 3 in (0, 1))
    for j in range(n):
        lhs = lam2[(j-1) % n] + lam2[j] + lam2[(j+1) % n] + int(j in marks)
        assert lhs == 2*weights[j]
    # Each triple has capacity 8 and each marked singleton has capacity 4.
    assert 8*sum(lam2) + 4*len(marks) == 2*(42+8*k)


if __name__ == "__main__":
    assert factor_optimum([1]*7) == 4
    for k in (0, 1, 2, 10, 50):
        n, selected = verify_board(k)
        _, weights = rows_and_weights(k)
        factor = factor_optimum(weights)
        assert factor == 10 + 2*k
        dual_check(k)
        print(f"k={k:2d} n={n:3d} selected={selected:3d} "
              f"factorwise={4*factor:3d} product={42+8*k:3d}")
