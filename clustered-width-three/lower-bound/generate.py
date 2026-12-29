from pathlib import Path
p=Path(__file__).resolve().parent
states=[(m,b) for m in range(8) for b in range(0,(3-m.bit_count() if m else 0)+1)]
def restrict(m,j): return sum(((m>>u)&1)<<i for i,u in enumerate([x for x in range(4) if x!=j]))
idx=lambda m,b: states.index((m,b if m else 0))
par=[]; intro=[]
for m,k in states:
  par.append([(0,[(0,idx(m,h)),(1,idx(m,l))]) for h in range(k+1) for l in range(k-h+1)])
  ts=[]
  for v in range(2):
    y=m|(v<<3); budget=k-v if m else 2 if v else 0
    if y.bit_count()>3 or budget<0: continue
    for h in range(budget+1):
      for l in range(budget-h+1):
        for r in range(budget-h-l+1):
          ts.append((28*v-13,[(j,idx(restrict(y,j),b)) for j,b in enumerate((h,l,r))]))
  intro.append(ts)
  assert ts
def termstr(t):
  return "("+str(t[0])+", ["+", ".join(f"({a}, {b})" for a,b in t[1])+"])"
def tsstr(ts):
  return "#[\n"+",\n".join("  ["+", ".join(map(termstr,tt))+"]" for tt in ts)+"\n]"
rows=[list(map(int,l.split())) for l in (p/'profiles.tsv').read_text().splitlines()]
rowstr=lambda r:"#["+", ".join("none" if x==-100000 else f"some ({x})" for x in r)+"]"
data="def parTerms : Array (List Term) := "+tsstr(par)+"\ndef introTerms : Array (List Term) := "+tsstr(intro)+"\ndef certArray : Array (Array Score) := #[\n"+",\n".join("  "+rowstr(r) for r in rows)+"\n]\n"
(p/'Generated.lean.part').write_text(data)


# Split row literals to keep Lean's elaborator efficient.
path=p/'Generated.lean.part'
pre,rest=path.read_text().split('def certArray : Array (Array Score) := #[\n')
rs=rest.strip().splitlines()[:-1]
assert len(rs)==234
out=pre+''.join(f'def certR{i} : Array Score := '+r.strip().rstrip(',')+'\n' for i,r in enumerate(rs))+'def certArray : Array (Array Score) := #['+', '.join('certR'+str(i) for i in range(len(rs)))+']\n'
(p/'Generated.fast').write_text(out)
