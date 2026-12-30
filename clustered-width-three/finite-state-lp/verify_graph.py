"""Independent small-graph test of clipped free/root optima."""
from itertools import product
from random import Random

def random_expr(n, k, rng):
    if n == 0:
        return None
    if n > 1 and rng.randrange(4) == 0:
        a = rng.randrange(1, n)
        return ("P", random_expr(a,k,rng), random_expr(n-a,k,rng))
    sizes = [0]*k
    for _ in range(n-1):
        sizes[rng.randrange(k)] += 1
    return ("T", *(random_expr(a,k,rng) for a in sizes))

def graph(e,k):
    adj = [((1<<k)-1) ^ (1<<i) for i in range(k)]
    def walk(t, roots):
        if t is None: return
        if t[0] == "P":
            for child in t[1:]: walk(child,roots)
        else:
            v=len(adj); adj.append(0)
            for u in roots:
                adj[u] |= 1<<v; adj[v] |= 1<<u
            bag=roots+[v]
            for j,child in enumerate(t[1:]):
                walk(child,bag[:j]+bag[j+1:])
    walk(e,list(range(k)))
    return adj

def brute(adj,k,c):
    free=opt=0
    for mask in range(1<<len(adj)):
        allowed=True; left=mask
        while left:
            work=left&-left; comp=work
            while work:
                u=work&-work; work ^= u
                new=adj[u.bit_length()-1]&mask&~comp
                work |= new; comp |= new
                if comp.bit_count()>c:
                    allowed=False; break
            if not allowed: break
            left &= ~comp
        if allowed:
            opt=max(opt,mask.bit_count())
            if mask&((1<<k)-1)==0: free=max(free,mask.bit_count())
    return free,opt

def dp(e,k,c,clipped):
    states=[(m,b) for m in range(1<<k) if m.bit_count()<=c
            for b in range(c-m.bit_count()+1 if m else 1)]
    if e is None: return {s:0 for s in states}
    child=[dp(t,k,c,clipped) for t in e[1:]]
    ans={}
    for m,b in states:
        vals=[]
        if e[0]=="P":
            for h,l in product(range(b+1),repeat=2):
                if h+l<=b and (m,h) in child[0] and (m,l) in child[1]:
                    vals.append(child[0][m,h]+child[1][m,l])
        else:
            for t in (0,1):
                y=m+(t<<k)
                budget=b-t if m else (c-1 if t else 0)
                if y.bit_count()>c or budget<0: continue
                sub=[]
                for j in range(k):
                    old=[i for i in range(k+1) if i!=j]
                    sub.append(sum((1<<a) for a,i in enumerate(old) if y&(1<<i)))
                for budgets in product(range(budget+1),repeat=k):
                    if sum(budgets)>budget:continue
                    keys=[(s,a if s else 0) for s,a in zip(sub,budgets)]
                    if all(key in ch for key,ch in zip(keys,child)):
                        vals.append(t+sum(ch[key] for key,ch in zip(keys,child)))
        if vals: ans[m,b]=max(vals)
    if clipped:
        free=ans[0,0]
        ans={key:v for key,v in ans.items() if v>=free-key[0].bit_count()}
    return ans

def check(k,c,n=120):
    rng=Random(20261230+k*10+c)
    dropped=0
    for _ in range(n):
        expr=random_expr(rng.randrange(1,11),k,rng)
        ref=brute(graph(expr,k),k,c)
        a,b=dp(expr,k,c,False),dp(expr,k,c,True)
        best=lambda d:(d[0,0],max(v+m.bit_count() for (m,_),v in d.items()))
        assert best(a)==best(b)==ref,(expr,ref,best(a),best(b))
        dropped+=sum(b.get(key)!=v for key,v in a.items())
    print(f"k={k}, c={c}: {n} direct graph checks passed; {dropped} conditional entries pruned or changed")
if __name__=="__main__":
    for k,c in [(2,3),(2,4),(3,4)]:check(k,c)
