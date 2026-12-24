"""Reproduce the explicit strict-admissible constructions in the note.

Uses only the Python standard library. Results are numerical illustrations,
not interval-certified proofs or exact capacity computations.
"""
from decimal import Decimal as D, localcontext
from itertools import combinations

def sin_cos(x):
    """High precision Taylor series for |x| <= 1/2."""
    s = xs = x
    c = xc = D(1)
    j = 1
    while True:
        xs *= -x*x / ((2*j)*(2*j+1))
        xc *= -x*x / ((2*j-1)*(2*j))
        ss, cc = s+xs, c+xc
        if ss == s and cc == c:
            return ss, cc
        s, c = ss, cc
        j += 1

def example(exponent):
    with localcontext() as ctx:
        # Keep enough digits to resolve the smallest t^2 close to 1.
        ctx.prec = max(100, 4*exponent + 100)
        e = D(10)**(-exponent)
        a = (2+e).sqrt()
        ts = [D('.5')]  # smaller than pi/6
        while ts[-1]**2 >= 12*e:
            ts.append(ts[-1]**3 / 384)
        xy = []
        for t in ts:
            s, c = sin_cos(t)
            xy.extend((sx*a*s, sy*c) for sx in (1,-1) for sy in (1,-1))
        assert len(set(xy)) == len(xy)
        # Compare squared sums to 4, equivalent to midpoint norm < 1.
        max_norm2 = max((x+xx)**2 + (y+yy)**2
                        for (x,y),(xx,yy) in combinations(xy,2))
        gap = D(4)-max_norm2
        assert gap > 0, (exponent, gap)
        print(f"eps=1e-{exponent:3d}  points={len(xy):2d}  "
              f"pairs={len(xy)*(len(xy)-1)//2:3d}  minimum gap={gap:.3E}")
        return len(xy)

if __name__ == "__main__":
    counts = [example(e) for e in (2, 6, 12, 24, 50, 100, 150, 300)]
    assert counts == sorted(counts)
