"use strict";
// Generate simple k-trees by choosing an unused facet. Each color induces
// a matching plus isolated vertices. Independent postcheck counts degrees.
let seed = 12345678;
function rand() {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed / 2**32;
}
function assert(x, msg) { if (!x) throw Error(msg); }
function trial(k, n) {
  const edges = Array.from({length:n}, () => []);
  const colors = [], used = [], front = [], reserved = new Set();
  function add(i,j) { edges[i].push(j); edges[j].push(i); }
  for (let i=0;i<k+1;i++) {
    colors.push(i===0?[0,1]:i===1?[0,2]:[2*i-1,2*i]);
    used.push(new Set());
    for(let j=0;j<i;j++) add(i,j);
  }
  used[0].add(0); used[1].add(0);
  const disjoint=f=>new Set(f.flatMap(i=>colors[i])).size===2*k;
  function push(f,v=null,c=null) {
    if(disjoint(f)) {
      assert(v!==null && c!==null && f.includes(v) &&
        colors[v].includes(c) && !used[v].has(c) &&
        !reserved.has(`${v},${c}`), "bad reservation");
      reserved.add(`${v},${c}`);
    }
    front.push({f,v,c});
  }
  for(let i=0;i<k+1;i++) {
    const f=Array.from({length:k+1},(_,j)=>j).filter(j=>j!==i);
    push(f,i===0?1:i===1?0:null,i===0?2:i===1?1:null);
  }
  for(let i=k+1;i<n;i++) {
    const j=Math.floor(rand()*front.length);
    const {f,v,c}=front.splice(j,1)[0];
    const present=new Set(f.flatMap(j=>colors[j]));
    const free=Array.from({length:2*k+1},(_,i)=>i).filter(i=>!present.has(i));
    used.push(new Set());
    if(disjoint(f)) {
      assert(free.length===1 && reserved.delete(`${v},${c}`) &&
        !used[v].has(c), "bad disjoint face");
      colors.push([c,free[0]]); used[v].add(c); used[i].add(c);
    } else {
      assert(free.length>=2, "bad overlapping face");
      colors.push(free.slice(0,2));
    }
    for(const j of f) add(i,j);
    let fresh=colors[i].filter(c=>!used[i].has(c));
    for(const j of f) {
      const g=f.filter(u=>u!==j).concat(i);
      if(disjoint(g)) {
        assert(fresh.length>0, "too many disjoint children");
        push(g,i,fresh.pop());
      } else push(g);
    }
  }
  for(let i=0;i<n;i++) {
    assert(colors[i].length===2 && colors[i][0]!==colors[i][1], "bad assignment");
    for(const c of colors[i])
      assert(edges[i].filter(j=>colors[j].includes(c)).length<=1, "bad degree");
  }
  const weights=Array.from({length:n},()=>Math.floor(1000*rand()));
  const total=weights.reduce((a,b)=>a+b), ws=Array(2*k+1).fill(0);
  for(let i=0;i<n;i++) for(const c of colors[i]) ws[c]+=weights[i];
  assert(ws.reduce((a,b)=>a+b)===2*total, "bad double count");
  assert(Math.max(...ws)*(2*k+1)>=2*total, "bad lower bound");
  return edges.reduce((a,b)=>a+b.length,0)/2;
}
let graphs=0, edges=0;
for(let k=1;k<=8;k++) for(let i=0;i<100;i++) {
  edges += trial(k,25+Math.floor(rand()*126)); graphs++;
}
console.log({graphs,edges,seed});
// Independently exhaust all subsets of the fan K1 join P_(3m).
for(let m=1;m<=6;m++) {
  const n=3*m+1, w=Array(n).fill(1); w[0]=2*m-2;
  const adj=(a,b)=>a!==b && (a===0 || b===0 || Math.abs(a-b)===1);
  let best=0;
  for(let mask=0;mask<2**n;mask++) {
    const s=Array.from({length:n},(_,i)=>i).filter(i=>mask>>i&1);
    let ok=true;
    for(const i of s) for(const j of s) for(const l of s) {
      if(adj(i,j)&&adj(j,l)&&i!==l&&!adj(i,l)) {ok=false;break;}
    }
    if(ok) best=Math.max(best,s.reduce((a,b)=>a+w[b],0));
  }
  assert(best===2*m,"incorrect fan optimum");
  console.log({m,best,total:5*m-2});
}

// Check the connection lemma independently using maximal-bag trees rooted at
// a boundary face. No positive-copy edge may be lost, added, or crossed.
function key(s) { return s.slice().sort((a,b)=>a-b).join(","); }
function faces(b) { return b.map((_,i)=>b.filter((_,j)=>i!==j)); }
function base(d) {
  let bags=[Array.from({length:d+1},(_,i)=>i)];
  let active=faces(bags[0]), n=d+1;
  for(let i=0;i<20;i++) {
    const f=active.splice(Math.floor(rand()*active.length),1)[0], b=f.concat(n++);
    bags.push(b);
    for(const g of faces(b)) if(key(g)!==key(f)) active.push(g);
  }
  return {bags,active,n};
}
function connectorCheck(d) {
  const H=base(d), useface=H.active[Math.floor(rand()*H.active.length)];
  const root=H.bags.findIndex(b=>useface.every(v=>b.includes(v)));
  const eb=new Set(), feat=new Map();
  for(let i=0;i<H.bags.length;i++) {
    const b=H.bags[i];
    for(const a of b) for(const c of b) if(a<c) eb.add(key([a,c]));
    for(const f of faces(b)) {
      const k=key(f); if(!feat.has(k))feat.set(k,[]); feat.get(k).push(i);
    }
  }
  const nb=H.bags.map(()=>[]);
  for(const ids of feat.values()) if(ids.length===2) {
    nb[ids[0]].push(ids[1]);nb[ids[1]].push(ids[0]);
  }
  const active=new Map(H.active.map(f=>[key(f),f])), edges=new Set(eb);
  const copies=[Array.from({length:H.n},(_,i)=>i)];let n=H.n;
  function add(f) {
    assert(active.delete(key(f)), "facet reused");
    const v=n++, b=f.concat(v);
    for(const u of f) edges.add(key([u,v]));
    for(const g of faces(b)) if(key(g)!==key(f)) active.set(key(g),g);
    return v;
  }
  for(let step=0;step<4;step++) {
    // Replace all facet members by connectors, then by a fresh copy root face.
    let f=[...active.values()][Math.floor(rand()*active.size)];
    for(let i=0;i<d;i++){let v=add(f);f=f.map((u,j)=>j===i?v:u);}
    for(let i=0;i<d;i++){let v=add(f);f=f.map((u,j)=>j===i?v:u);}
    let map=new Map(useface.map((v,j)=>[v,f[j]]));
    function grow(i,parent,old) {
      const b=H.bags[i], missing=b.filter(v=>!old.includes(v));
      assert(missing.length===1 && !map.has(missing[0]), "invalid reroot");
      map.set(missing[0],add(old.map(v=>map.get(v))));
      for(const j of nb[i]) if(j!==parent)
        grow(j,i,H.bags[j].filter(v=>b.includes(v)));
    }
    grow(root,-1,useface);
    assert(map.size===H.n,"incomplete copy");
    copies.push(Array.from({length:H.n},(_,i)=>map.get(i)));
  }
  for(const copy of copies) for(let i=0;i<H.n;i++) for(let j=i+1;j<H.n;j++)
    assert(edges.has(key([copy[i],copy[j]]))===eb.has(key([i,j])), "non-induced copy");
  for(let i=0;i<copies.length;i++) for(let j=i+1;j<copies.length;j++)
    for(const a of copies[i]) for(const b of copies[j])
      assert(!edges.has(key([a,b])), "cross-copy edge");
}
let constructions=0;
for(let d=1;d<=6;d++) for(let i=0;i<20;i++){connectorCheck(d);constructions++;}
console.log({connectorConstructions:constructions,copiesPerConstruction:5});
