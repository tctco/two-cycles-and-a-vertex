"""Generate one CNF for all independent-center profiles and produce DRAT proof."""
from itertools import combinations
from pysat.solvers import Cadical195
from pysat.formula import IDPool
import argparse,time,json,os
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("n", type=int)
parser.add_argument("profiles")
parser.add_argument("outdir")
parser.add_argument("--conf-budget", type=int, default=3000000)
parser.add_argument("--cnf-only", action="store_true", help="generate the formula without solving")
args = parser.parse_args()
n=args.n; k=4; filename=args.profiles
assert n >= 22
os.makedirs(args.outdir, exist_ok=True)
profiles=json.load(open(filename))
pool=IDPool()
ei={e:pool.id(('edge',e)) for e in combinations(range(n),2)}
def ed(a,b):return ei[tuple(sorted((a,b)))]
ti={t:pool.id(('triple',t)) for t in combinations(range(n),3)}
clauses=[]
for (a,b,c),t in ti.items():
    p,q,r=ed(a,b),ed(a,c),ed(b,c)
    clauses += [[-t,p,q,r],[-t,-p,-q],[-t,-p,-r],[-t,-q,-r],
                [t,-p,q,r],[t,p,-q,r],[t,p,q,-r]]
# If H has independence at most k, every k+1 vertices span an edge.
if k<4:
    for s in combinations(range(n),k+1):
        clauses.append([ed(a,b) for a,b in combinations(s,2)])
for five in combinations(range(n),5):
    clauses.append([ti[t] for t in combinations(five,3)])
# Degree <=9 via a simple prefix threshold counter. A true edge forces threshold 1,
# previous thresholds persist, and a true edge increments them.
for v in range(n):
    edges=[ed(v,w) for w in range(n) if v!=w]
    prev={}
    for i,e in enumerate(edges):
        cur={j:pool.id(('prefix',v,i,j)) for j in range(1,min(10,i+1)+1)}
        clauses.append([-e,cur[1]])
        for j,s in prev.items():clauses.append([-s,cur[j]])
        for j in cur:
            if j>1 and j-1 in prev:clauses.append([-e,-prev[j-1],cur[j]])
        prev=cur
    clauses.append([-prev[10]])
for i,j in combinations(range(k),2):clauses.append([-ed(i,j)])
def assumptions(profile):
    assumps=[];end=k
    for a,count in enumerate(profile,1):
        vs=list(range(end,end+count));end+=count
        for v in vs:
            for i in range(k):assumps.append(ed(i,v) if a>>i&1 else -ed(i,v))
        if a.bit_count()==1:
            for v,w in combinations(vs,2):assumps.append(ed(v,w))
        if a.bit_count()==2 and count==4:
            for i,j in combinations(range(4),2):assumps.append(ed(vs[i],vs[j]) if i//2==j//2 else -ed(vs[i],vs[j]))
        if a.bit_count()==2 and count==3:
            for i,j in combinations(range(3),2):assumps.append(ed(vs[i],vs[j]) if (i,j)==(0,1) else -ed(vs[i],vs[j]))
    assert end==n
    return assumps
sels=[]
for ix,profile in enumerate(profiles):
    s=pool.id(('profile',ix));sels.append(s)
    for lit in assumptions(profile):clauses.append([-s,lit])
clauses.append(sels)
print('n,k,profiles,clauses,vars',n,k,len(profiles),len(clauses),pool.top,flush=True)
base=os.path.join(args.outdir,f'cert_{n}_{k}')
with open(base+'.cnf','w') as f:
    f.write(f'p cnf {pool.top} {len(clauses)}\n')
    for cl in clauses:f.write(' '.join(map(str,cl))+' 0\n')
if args.cnf_only:
    raise SystemExit(0)
start=time.monotonic()
with Cadical195(bootstrap_with=clauses,with_proof=True) as solver:
    solver.conf_budget(args.conf_budget)
    sat=solver.solve_limited()
    print('result',sat,'sec',time.monotonic()-start,'stats',solver.accum_stats(),flush=True)
    if sat is False:
        pf=solver.get_proof(); print('proof lines',len(pf),flush=True)
        with open(base+'.drat','w') as f:f.write('\n'.join(pf)+'\n')
    elif sat:
        model=set(solver.get_model())
        with open(base+'.model','w') as f:
            f.write(f'{n} 0\n')
            for (a,b),i in ei.items():
                if -i in model:f.write(f'{a} {b}\n')
    if sat is None:
        raise SystemExit('UNKNOWN: conflict budget exhausted; no mathematical claim.')
