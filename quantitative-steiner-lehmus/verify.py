import math, random
from fractions import Fraction
rng=random.Random(1840)
lo,hi=0.5,1.0
for _ in range(60):
 mid=(lo+hi)/2
 if 10*mid**3-mid**2-4*mid-1<0: lo=mid
 else: hi=mid
r=(lo+hi)/2

def local(k):
 return math.sqrt(k*(2*k+1))*(2*k*k+k+1)/(2*k*(k+1)**2)

def ratio(k,d):
 # compute lengths independently from the law of cosines. Rationalize only
 # the difference to avoid subtractive cancellation at small asymmetry.
 a,b,c=k+d,k-d,1.0
 sa= b*c*(1-(a/(b+c))**2)
 sb= a*c*(1-(b/(a+c))**2)
 return (math.sqrt(sb)-math.sqrt(sa))/(2*d)
C=local(r)
m,M=10,0
for _ in range(100000):
 k=.5+10**rng.uniform(-4,3)
 d=rng.uniform(1e-4,.49999)
 v=ratio(k,d)
 assert C-1e-8<=v<=2+1e-8, (k,d,v)
 assert local(k)-1e-8<=v<=2*(k+.5)/(k+1.5)+1e-8, (k,d,v)
 v2=ratio(k,d/2)
 assert v2<=v+1e-8, (k,d,v,v2)
 m,M=min(m,v),max(M,v)
print('root',r,'constant',C,'100000 on random triangles',m,M)
for n in [10,100,1000,10000]:
 print('extremal',n,ratio(r,1/n),ratio(n,.5-1/n**2))
# independently verify derivative numerator polynomial identity rationally.
for _ in range(1000):
 k=Fraction(rng.randrange(1,1000),rng.randrange(1,1000)); q=2*k*k+k+1
 dlog=2/(2*k+1)+2*(4*k+1)/q-1/k-4/(k+1)
 assert dlog==(10*k**3-k**2-4*k-1)/(k*(2*k+1)*q*(k+1))
print('1000 exact derivative identities checked')
