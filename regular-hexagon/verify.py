"""Small independent checks of side deletion geometry and local first derivatives."""
from itertools import combinations
from fractions import Fraction as F
import random

def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def sub(a,b): return a[0]-b[0], a[1]-b[1]
def area2(p): return sum(cross(v,p[(i+1)%len(p)]) for i,v in enumerate(p))
def intersect(p,v,q,w):
    k=cross(sub(q,p),w)/cross(v,w)
    return p[0]+k*v[0],p[1]+k*v[1]

def costs(p):
    e=[sub(p[(i+1)%6],v) for i,v in enumerate(p)]
    s=area2(p)
    return [cross(e[i-1],e[i])*cross(e[i],e[(i+1)%6]) /
            (cross(e[i-1],e[(i+1)%6])*s) for i in range(6)]

def enclosure(p,removed):
    ids=[i for i in range(6) if i not in removed]
    e=[sub(p[(i+1)%6],v) for i,v in enumerate(p)]
    Q=[]
    for i,j in zip(ids,ids[1:]+ids[:1]):
        if cross(e[i],e[j])<=0: return None
        Q.append(intersect(p[i],e[i],p[j],e[j]))
    assert all(cross(e[i],sub(q,p[i]))>=0 for i in ids for q in Q)
    return area2(Q)/area2(p)

P0=[(F(0),F(0)),(F(2,3),-F(1,3)),(F(1),F(0)),
    (F(2,3),F(2,3)),(F(0),F(1)),(-F(1,3),F(2,3))]
pairs=[(i,j) for i,j in combinations(range(6),2) if 2<=j-i<=4]
M=[[8,-1,-1,-1,5,2],[-8,-9,-5,-3,1,0],[-2,3,1,9,1,0],
   [0,1,9,1,3,-2],[0,1,-3,-5,-9,-8],[2,5,-1,-1,-1,8]]
rng=random.Random(27451)
n=0
for k in range(2000):
    p=[(x+F(rng.randrange(-50,51),1000),y+F(rng.randrange(-50,51),1000))
       if i%2 else (x,y) for i,(x,y) in enumerate(P0)]
    c=costs(p)
    results=[]
    for i,j in pairs:
        ratio=enclosure(p,(i,j))
        assert ratio==1+c[i]+c[j]
        results.append(ratio)
    assert min(results)<=F(4,3)
    n+=1
print("exact nearby hexagons:",n,"all nine side pairs checked")

n=0
for _ in range(5000):
    t=F(rng.randrange(1,999),1000)
    p=F(rng.randrange(1,1999),1000)
    q=1+t-p
    if p*q<=t*t or q<=0: continue
    P=[(F(0),F(0)),(p,-t),(F(1),F(0)),(q,p),(F(0),F(1)),(-t,q)]
    removed=(0,2) if q>=p else (1,3)
    r=enclosure(P,removed)
    assert r==1+2*t*(p*q-t*t)/((max(p,q)**2-max(p,q)*t+t*t)*(1+3*t))
    assert r<=F(4,3)
    assert (r==F(4,3))==(t==F(1,3) and p==q)
    n+=1
print("exact 3-fold hexagons:",n)

# First derivatives from independent central differences, not symbolic proof.
err=0.0
h=F(1,10**6)
for i in range(6):
    plus=[list(v) for v in P0]; minus=[list(v) for v in P0]
    j=1+2*(i//2); k=i%2
    plus[j][k]+=h; minus[j][k]-=h
    a,b=costs(plus),costs(minus)
    err=max(err,*(abs(float((x-y)/(2*h)-F(M[r][i],12))) for r,(x,y) in enumerate(zip(a,b))))
print("central difference max error",err)
assert err<1e-8

# Exact regular-model chord enumeration. Support normals are rational integers;
# the floating sort is only angular order, checked by signs of exact determinants.
from math import gcd, atan2
Pint=[(0,0),(2,-1),(3,0),(2,2),(0,3),(-1,2)]
normals=set()
for a,b in combinations(Pint,2):
    x,y=sub(b,a)
    g=gcd(x,y)
    for sign in (-1,1):
        normals.add((sign*y//g,-sign*x//g))
N=sorted(normals,key=lambda v:atan2(v[1],v[0]))
C=[max(a*x+b*y for x,y in Pint) for a,b in N]
assert len(N)==12 and all(cross(N[i],N[(i+1)%12])>0 for i in range(12))
assert area2(Pint)==18
for k in (3,4):
    ratios=[]
    for I in combinations(range(len(N)),k):
        Q=[]
        for i,j in zip(I,I[1:]+I[:1]):
            a,b=N[i]; d,e=N[j]; c,f=C[i],C[j]
            D=a*e-b*d
            if D<=0: break
            Q.append((F(c*e-b*f,D),F(a*f-c*d,D)))
        if len(Q)!=k: continue
        if not all(N[i][0]*x+N[i][1]*y<=C[i] for i in I for x,y in Q):
            continue
        ratios.append(area2(Q)/18)
    print("regular chord supports",k,"feasible",len(ratios),"minimum",min(ratios))
    assert (len(ratios),min(ratios))==((40,F(3,2)) if k==3 else (255,F(4,3)))

for i in range(-50,51):
    t=F(1,3)+F(i,1000); s=(1+t)/2
    P=[(F(0),F(0)),(s,-t),(F(1),F(0)),(s,s),(F(0),F(1)),(-t,s)]
    E=[sub(P[(i+1)%6],v) for i,v in enumerate(P)]
    L=[(P[5],E[5]),(P[1],(F(1),F(0))),(P[2],E[2]),(P[3],E[3])]
    R=[(P[5],E[5]),(P[0],E[0]),(P[2],(F(0),F(1))),(P[3],E[3])]
    fL=(3*t+1)*(-t**3+2*t*t+1)/((t+1)*(3*t*t+1))
    fR=(17*t**3+7*t*t+7*t+1)/((t+1)*(3*t+1)*(3*t*t+1))
    for lines,val in [(L,fL),(R,fR)]:
        Q=[intersect(*x,*y) for x,y in zip(lines,lines[1:]+lines[:1])]
        assert all(cross(v,sub(x,p))>=0 for p,v in lines for x in P+Q)
        assert area2(Q)/area2(P)==val
    assert min(fL,fR)<=F(4,3)-abs(t-F(1,3))/12
print("exact two chord-axis templates: 101 cases")
