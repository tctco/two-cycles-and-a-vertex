"""Numerical illustrations/sanity checks; not a proof.

Exact formulas are in the note. Dimensionless inputs are used for
the cubic to improve conditioning. Only the standard library is needed.
"""
from math import sqrt, isclose
from random import Random


def enclosing(n, R, r, d):
    """Return semiaxes a,b and centre c along the line of centres."""
    if n < 2 or not 0 < r <= R or d < 0:
        raise ValueError("Require integer n>=2, R>=r>0, d>=0")
    r, d, scale = r / R, d / R, R
    if d + r <= 1:
        return scale, scale, 0., "nested"
    delta, S = (1 - r) * (1 + r), 1 + r*r
    if d <= n*delta/((n-1)*r):
        D = d+r
        p = 2*n/((n-1)*D+sqrt(((n-1)*D)**2+4*n))
        a = (n*D+p)/(n+1)
        b = sqrt(a*p)
        c = (D-p)/(n+1)
        return scale*a, scale*b, scale*c, "mixed"
    # Divide P by t^2, which is strictly increasing for t>0.
    def f(t):
        return n*t+(n-1)*d*d-(n*delta*delta+2*S*d*d)/t-(n+1)*d*d*(delta/t)**2
    lo, hi = delta, max(1., 2*delta)
    while f(hi)<0:
        hi *= 2
    for _ in range(100):
        m=(lo+hi)/2
        if m==lo or m==hi:
            break
        if f(m)>0:
            hi=m
        else:
            lo=m
    t=(lo+hi)/2
    z=sqrt(t)
    u=(t-delta)/(2*z)
    v=(t+delta)/(2*z)
    b=sqrt(1+u*u)
    e=d*b/z
    a=sqrt(b*b+e*e)
    c=d*u/z
    return scale*a,scale*b,scale*c,"both"


def check(n,R,r,d):
    a,b,c,kind=enclosing(n,R,r,d)
    if kind=="nested":
        assert d+r<=R and a==b==R and c==0
        return kind,0.,0.
    # Independent containment check via maximizing the original quadratic.
    e2=(a-b)*(a+b)
    assert e2>0 and a>=b>=R*(1-1e-12)
    gaps=[]
    axial=[]
    for rho,h in [(R,c),(r,d-c)]:
        t=min(1.,h*b*b/(rho*e2))
        F=((h+rho*t)/a)**2 + (rho/b)**2*(1-t*t)
        gaps.append(abs(F-1))
        axial.append((h+rho*t)/a)
    err=abs(axial[0]*axial[1]-1/n)
    assert max(gaps)<1e-9 and err<1e-8
    assert all(0<x<=1+1e-10 for x in axial)
    return kind,max(gaps),err


if __name__=="__main__":
    rng=Random(61228)
    cases=[]
    for i in range(20000):
        n=rng.randrange(2,41)
        R=10**rng.uniform(-2,2)
        r=R if i%10==0 else R*10**rng.uniform(-3,0)
        d=R-r+R*10**rng.uniform(-3,2)
        cases.append((n,R,r,d))
    for n in range(2,41):
        for r in (.01,.1,.5,.9,.99):
            d=n*(1-r*r)/((n-1)*r)
            for k in (.999999,1.,1.000001):
                cases.append((n,1.,r,d*k))
            cases.append((n,1.,r,(1-r)/2))
    counts={}
    gaps=[]; errors=[]
    for case in cases:
        label,gap,error=check(*case)
        counts[label]=counts.get(label,0)+1
        gaps.append(gap); errors.append(error)
    a,b,c,kind=enclosing(2,1,.5,3)
    assert isclose(a,2.5) and isclose(b,sqrt(5)/2) and isclose(c,1.)
    a,b,c,kind=enclosing(2,1,1,2)
    assert isclose(a*a,4.5) and isclose(b*b,1.5) and isclose(c,1.)
    print(f"{len(cases)} cases passed: {counts}")
    print(f"Max absolute containment residual {max(gaps):.3g}, contact-product residual {max(errors):.3g}")
