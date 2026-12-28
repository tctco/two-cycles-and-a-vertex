// Independent direct coordinate checks, including sharp regular examples.
const assert=require("node:assert/strict");
let seed=714319; const rand=()=>((seed=Math.imul(seed,1664525)+1013904223>>>0)/2**32);
const add=(a,b)=>a+b, sum=a=>a.reduce(add,0);
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1], cross=(a,b)=>a[0]*b[1]-a[1]*b[0], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
const len=a=>Math.hypot(...a);
function hull(pts){pts.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const half=p=>{let h=[];for(let x of p){while(h.length>=2&&cross(sub(h.at(-1),h.at(-2)),sub(x,h.at(-2)))<=0)h.pop();h.push(x)}return h.slice(0,-1)};return half(pts).concat(half(pts.toReversed()))}
let checks=0, minSlack=Infinity, maxReg=0;
function check(V,P,regular=false){
 let W=V.map(p=>sub(p,P)),n=W.length,c=Math.cos(Math.PI/n),R=W.map(len),S=[],K=[],A=[],T=[],U=[],Z=[];
 for(let i=0;i<n;i++){let j=(i+1)%n;let a=len(sub(W[i],W[j])),s=R[i]+R[j];let d=cross(W[i],W[j])/a; // side distance
 let B=W[i].map((x,k)=>(R[j]*x+R[i]*W[j][k])/s); // bisector endpoint by section formula
 let k=Math.sqrt(Math.max(0,s*s-a*a)),t=2*len(B);
 assert(d>0); assert(t<=k+1e-10*s); assert(2*d<=t+1e-10*s);
 A.push(a);S.push(s);K.push(k);T.push(t);U.push(2*d);Z.push(rand()*k)}
 let totalS=sum(S),totalK=sum(K),sp=c*totalS-totalK,eps=1e-9*totalS;
 assert(sp>=-eps);
 for(let X of [T,U,Z]){
 let q=sum(A.map((a,i)=>Math.hypot(a,X[i]))),x=sum(X),gap=c*q-x,rhs=sp+(1-c)*(totalK-x);
 assert(gap+eps>=rhs);assert(q<=totalS+eps);
 minSlack=Math.min(minSlack,gap/totalS);
 if(regular&&X!==Z){maxReg=Math.max(maxReg,Math.abs(gap)/totalS);assert(Math.abs(gap)<eps)}
 }
 checks++;
}
for(let i=0;i<10000;i++){let V=hull(Array.from({length:4+Math.floor(rand()*20)},()=>[2*rand()-1,2*rand()-1]));if(V.length<3)continue;
 let weights=V.map(()=>rand()**5+.000001),mass=sum(weights);let P=[0,1].map(k=>sum(V.map((v,j)=>v[k]*weights[j]))/mass);check(V,P)}
for(let n=3;n<=100;n++)check(Array.from({length:n},(_,i)=>[Math.cos(2*Math.PI*i/n),Math.sin(2*Math.PI*i/n)]),[0,0],true);
console.log({checks,minSlack,maxReg});
let elliptic=0;
for(let trial=0;trial<500;trial++){
 let n=3+Math.floor(rand()*20),ecc=.05+.35*rand(),phase=2*Math.PI*rand(),rotation=2*Math.PI*rand(),b=Math.sqrt(1-ecc*ecc);
 let V=Array.from({length:n},(_,i)=>{let a=phase+2*Math.PI*i/n,x=ecc+Math.cos(a),y=b*Math.sin(a);return [x*Math.cos(rotation)-y*Math.sin(rotation),x*Math.sin(rotation)+y*Math.cos(rotation)]});
 assert(V.every((v,i)=>cross(v,V[(i+1)%n])>0));
 let R=V.map(len),K=sum(V.map((v,i)=>{let j=(i+1)%n;return Math.sqrt(Math.max(0,(R[i]+R[j])**2-len(sub(v,V[j]))**2))})),target=2*Math.cos(Math.PI/n)*sum(R);
 assert(Math.abs(K-target)<1e-10*target);check(V,[0,0]);elliptic++;
}
console.log({elliptic,checksTotal:checks});
