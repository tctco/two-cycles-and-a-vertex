"""Standard-library verification of the repeating graph family G_k.

The theorem is proved in the note; the exponential check below is only
an independent test on small instances. Run python verify.py --max-k 3.
"""
import argparse


def graph(k):
    n = 5 * k + 4
    adj = [0] * n

    def edge(a, b):
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    for i in range(k + 1):
        a, b, c, d = (5 * i + j for j in range(4))
        for x, y in ((a, b), (b, c), (c, d), (d, a)):
            edge(x, y)
        if i:
            z = 5 * i - 1
            prev_b, prev_c, prev_d = (5 * (i - 1) + j for j in (1, 2, 3))
            for x, y in ((a, prev_b), (a, prev_c), (z, prev_d),
                         (z, a), (z, b), (z, d)):
                edge(x, y)
    return adj


def check_degeneracy(adj, k):
    order = []
    for i in range(k, 0, -1):
        a, b, c, d = (5 * i + j for j in range(4))
        z = 5 * i - 1
        order.extend((c, b, d, z, a))
    order.extend(range(4))
    remaining = (1 << len(adj)) - 1
    for v in order:
        assert (adj[v] & remaining).bit_count() <= 2
        remaining ^= 1 << v
    assert remaining == 0


def count_clusters(adj):
    n = len(adj)
    valid = bytearray(1 << n)
    valid[0] = 1
    counts = [0] * (n + 1)
    counts[0] = 1
    for s in range(1, 1 << n):
        low = s & -s
        t = s ^ low
        if not valid[t]:
            continue
        v = low.bit_length() - 1
        neighbors = adj[v] & t
        if neighbors:
            # Since G[t] is a cluster graph, these neighbors must be
            # exactly one complete component of G[t].
            first = neighbors & -neighbors
            u = first.bit_length() - 1
            if ((adj[u] & t) | first) != neighbors:
                continue
        valid[s] = 1
        counts[s.bit_count()] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=3, choices=range(5))
    args = parser.parse_args()
    for k in range(args.max_k + 1):
        adj = graph(k)
        assert sum(x.bit_count() for x in adj) // 2 == 10 * k + 4
        check_degeneracy(adj, k)
        witness = sum(1 << (5 * i + j) for i in range(k + 1) for j in (1, 3))
        assert all(not (adj[v] & witness) for v in range(len(adj)) if witness >> v & 1)
        counts = count_clusters(adj)
        maximum = max(i for i, count in enumerate(counts) if count)
        assert maximum == 2 * k + 2
        print(f"k={k}: n={len(adj)}, alpha_omega={maximum}, counts={counts}")


if __name__ == "__main__":
    main()
