"""Numerical checks, independent direct shoelace and DFT formulas (not a proof)."""
import math
import cmath
import random

rng = random.Random(20261228)
checks = 0
max_res = 0.0
min_slack = float('inf')
def check(z, sharp=False):
    global checks, max_res, min_slack
    n = len(z)
    t = math.pi/n
    w = cmath.exp(2j*t)
    e = [z[(j+1)%n]-z[j] for j in range(n)]
    a = list(map(abs,e))
    A = sum((z[j].conjugate()*z[(j+1)%n]).imag for j in range(n))/2
    D = sum(v*v for v in a)-4*math.tan(t)*A
    V = sum((a[j]-a[(j+1)%n])**2 for j in range(n))
    E = sum(abs(e[(j+1)%n]-w*e[j])**2 for j in range(n))
    coefs = [sum(z[j]*w**(-k*j) for j in range(n))/n for k in range(n)]
    DD = n*sum(abs(coefs[k])**2*(4*math.sin(k*t)**2-4*math.tan(t)*math.sin(k*t)*math.cos(k*t)) for k in range(1,n))
    EE = n*sum(abs(coefs[k])**2*16*math.sin(k*t)**2*math.sin((k-1)*t)**2 for k in range(1,n))
    M = 4*math.cos(t)**2 if n%2==0 else 2*math.cos(t)*(1+math.cos(t))
    scale = max(1,sum(v*v for v in a))
    err = max(abs(D-DD),abs(E-EE))/scale
    max_res = max(max_res,err)
    assert err < 1e-10
    assert (E-V)/scale >= -1e-10
    assert (M*D-E)/scale >= -1e-10
    min_slack=min(min_slack,(D-V/(n-2))/scale) if n>=4 else min_slack
    if n>=4: assert (D-V/(n-2))/scale >= -1e-10
    if sharp: assert abs(M*D-V)/scale < 1e-10 and V > 1e-8
    checks += 1
def cyclic(gaps, r=1):
    theta = 0
    z=[]
    for gap in gaps:
        z.append(r*cmath.exp(2j*theta))
        theta+=gap
    return z
for n in range(3,41):
    for _ in range(130):
        z=[complex(rng.uniform(-2,2),rng.uniform(-2,2)) for _ in range(n)]
        check(z)
        gaps=[rng.random()**3 for _ in range(n)]
        check(cyclic([math.pi*x/sum(gaps) for x in gaps]))
    if n%2==0:
        t=math.pi/n
        for frac in [0.01,0.07,0.2,0.5,0.9,0.99]:
            check(cyclic([t*(1+frac*(-1)**j) for j in range(n)]),sharp=True)
# Independent triangle test, using exact integer Heron variables:
for _ in range(2000):
    x,y,z = [rng.randrange(1,10000) for _ in range(3)]
    p,q,r=x*y,y*z,z*x
    assert (p+q+r)**2>=3*x*y*z*(x+y+z)
print(f"{checks} polygon checks, including 114 sharp even cyclic cases; 2000 exact triangle checks")
print(f"max normalized Fourier identity error {max_res:.3g}; minimum normalized original-conjecture slack {min_slack:.3g}")
