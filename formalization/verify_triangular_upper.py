"""Independent exhaustive check of the integer local charge certificate."""
from itertools import combinations

D = [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]
P = [(x,y) for x in range(-2,3) for y in range(-2,3)
     if max(abs(x), abs(y), abs(x+y)) <= 2]

def edge(i,j):
    return (P[i][0]-P[j][0], P[i][1]-P[j][1]) in D

bad = [sum(1 << i for i in t) for t in combinations(range(19),3)
       if sum(edge(i,j) for i,j in combinations(t,2)) == 2]

# Nonnegative charge g = f + 3, including reflected orientations.
g = {1:9, 5:9, 9:12, 13:9, 17:5, 25:12, 76:0,
     65:9, 33:12, 97:9, 49:12, 100:0}

def star(p,d):
    return [P.index(p)] + [
        P.index((p[0]+D[(k+d)%6][0], p[1]+D[(k+d)%6][1]))
        for k in range(6)]

outgoing = [star((0,0), k) for k in range(6)]
incoming = [star(d, (k+3)%6) for k,d in enumerate(D)]

def pack(m, inds):
    return sum(1 << j for j,i in enumerate(inds) if m >> i & 1)

def main():
    assert len(bad) == 87
    valid, minimum = 0, 100
    for m in range(1 << 19):
        if any(m & b == b for b in bad):
            continue
        valid += 1
        p = pack(m, outgoing[0])
        demand = (60 if p == 1 else 56 if p & 1 and p.bit_count() == 2
                  else 54 if p & 1 else 0)
        slack = (24 + sum(g.get(pack(m, inds), 3) for inds in outgoing)
                 - sum(g.get(pack(m, inds), 3) for inds in incoming) - demand)
        assert slack >= 0, (m, slack)
        minimum = min(minimum, slack)
    assert valid == 23360 and minimum == 0
    print(f"{valid} valid masks; minimum slack {minimum}.")

if __name__ == "__main__":
    main()
