// Independent sanity checks for the telescoping path reduction and angular inequality.
const assert=require("node:assert/strict");let seed=929;
const rand=()=>((seed=Math.imul(seed,1664525)+1013904223>>>0)/2**32);
let maxResidual=0, minAngular=Infinity;
for(let trial=0;trial<5000;trial++){
 const n=1+Math.floor(rand()*100),theta=Math.PI/n,c=Math.cos(theta);
 let x=Array.from({length:n},()=>2*rand()-1);x.push(-x[0]);
 const y=x.map((v,i)=>v-x[0]*Math.cos(i*theta)),p=x.map((_,i)=>Math.sin(i*theta));
 let Q=0, rhs=0;
 for(let i=0;i<n;i++)Q+=c*x[i]**2-x[i]*x[i+1];
 for(let i=1;i<n-1;i++)rhs+=.5*p[i]*p[i+1]*(y[i]/p[i]-y[i+1]/p[i+1])**2;
 const d=Math.abs(Q-rhs);maxResidual=Math.max(maxResidual,d);assert(d<1e-9*n);
 let r=Array.from({length:n},()=>2*rand()-1),phi=Array.from({length:n},()=>10*rand()-5);r.push(r[0]);phi.push(phi[0]+Math.PI);
 let gap=0;for(let i=0;i<n;i++)gap+=c*r[i]**2-r[i]*r[i+1]*Math.cos(phi[i+1]-phi[i]);minAngular=Math.min(minAngular,gap);assert(gap>=-1e-9*n);
}
console.log({cyclicChecks:5000,maxResidual,minAngular});
