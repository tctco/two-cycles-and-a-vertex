// Optional heuristic discovery of the certificate. Run verify.py first to create
// transitions.json. The proof uses the uncapped closure check, not this search.
const fs = require('node:fs');
const path = require('node:path');
const T = JSON.parse(fs.readFileSync(path.join(__dirname, 'transitions.json')));
const target = JSON.parse(fs.readFileSync(path.join(__dirname, 'profiles.json')));
const neg = -1e9, C = 10, B = 8;
const mod = x => (x % 5 + 5) % 5;
const cap = (x, n) => x < -B ? neg : Math.min(C - mod(C + 2*n), x);
const add = (a,b) => a === neg || b === neg ? neg : a+b;
const states = [[],[0],[0],[1],[1],[2],[2],[0,1],[0,2],[1,2]];
const idx = (a,b) => a.length===0 ? 0 : a.length===1 ? 1+2*a[0]+b : a[0]===0 ? 6+a[1] : 9;
const permutations = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const permMap = permutations.map(p=>states.map((s,i)=>idx(s.map(v=>p[v]).sort((a,b)=>a-b), s.length===1 && i%2===0 ? 1 : 0)));
function op(args,tab,n) {
    return tab.map(terms=>cap(Math.max(...terms.map(([off,indices]) =>
        indices.reduce((sum,j,i)=>add(sum,args[i][j]),off))),n));
}
const le = (a,b) => a.every((x,j)=>x<=b[j]);
let A = [{p:Array(10).fill(0),n:0}], visited = new Set();
function insert(p,n){
    if(p[0]<0) throw new Error('inconclusive abstract state, not a counterexample');
    const key=n+';'+p.join(',');
    if(visited.has(key)) return;
    visited.add(key);
    if(A.some(a=>a.n===n&&le(a.p,p))) return;
    A=A.filter(a=>a.n!==n||!le(p,a.p));
    A.push({p,n});
}
function insertSym(p,n){for(const pm of permMap)insert(pm.map(j=>p[j]),n);}
let closed=false;
for(let round=0;round<12;round++){
    const P=A.slice();
    for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++){
        const a=P[i],b=P[j],n=mod(a.n+b.n);
        insertSym(op([a.p,b.p],T.parallel_terms,n),n);
    }
    for(const a of P)for(const b of P)for(const c of P){
        const n=mod(a.n+b.n+c.n+1);
        insertSym(op([a.p,b.p,c.p],T.introduce_terms,n),n);
    }
    console.log('round',round,'rows',A.length,'visited',visited.size);
    if(A.length===P.length&&A.every(a=>P.some(p=>a.n===p.n&&le(a.p,p.p)&&le(p.p,a.p)))){closed=true;break;}
}
if(!closed)throw new Error('heuristic search did not close');
let rows=A.map(a=>a.p);
rows=rows.filter((a,i)=>!rows.some((b,j)=>i!==j&&le(b,a)&&(j<i||b.some((v,k)=>v<a[k]))));
rows=rows.map(a=>a.map(v=>v===neg?null:v));
const canon = p=>p.map(a=>JSON.stringify(a)).sort().join('\n');
if(canon(rows)!==canon(target))throw new Error('discovered different set of profiles; reverify before using');
console.log('Reproduced the exact 37 lower profiles.');
