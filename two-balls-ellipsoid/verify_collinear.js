// Numerical sanity checks only. Exact proof based on contact moments.

function qroots(A,B,C) {
 const m=Math.max(Math.abs(A),Math.abs(B),Math.abs(C),1e-300);
 A/=m; B/=m; C/=m;
 if(Math.abs(A)<1e-14) return Math.abs(B)<1e-14?[]:[-C/B];
 const disc=B*B-4*A*C;
 if(disc < -1e-12) return [];
 const z=-0.5*(B+Math.sign(B||1)*Math.sqrt(Math.max(0,disc)));
 if(z===0) return [-B/(2*A)];
 return [z/A,C/z];
}
function pair(n, a, b) {
 let [q,R]=a,[x,r]=b; if(R<r) { [q,R,x,r]=[x,r,q,R]; }
 let d=Math.abs(x-q),sgn=Math.sign(x-q);
 if(d+r<=R+1e-13) return [R,R,q];
 let D=d+r,delta=R*R-r*r,S=R*R+r*r;
 if(d<=n*delta/((n-1)*r)){
 let p=2*n*R*R/((n-1)*D+Math.sqrt(((n-1)*D)**2+4*n*R*R));
 let aa=(n*D+p)/(n+1), bb=Math.sqrt(aa*p),c=(D-p)/(n+1);
 return [aa,bb,q+sgn*c];
 }
 let f=t=>n*t+(n-1)*d*d-(n*delta*delta+2*S*d*d)/t-(n+1)*d*d*(delta/t)**2;
 let lo=delta,hi=Math.max(1,2*delta);
 while(f(hi)<0) hi*=2;
 for(let i=0;i<90;i++){let t=(lo+hi)/2;if(t===lo||t===hi)break; if(f(t)>0)hi=t;else lo=t;}
 let t=(lo+hi)/2,z=Math.sqrt(t),u=(t-delta)/(2*z),bb=Math.sqrt(R*R+u*u),e=d*bb/z;
 return [Math.hypot(bb,e),bb,q+sgn*d*u/z];
}
function contact(E,ball) {
 let [a,b,c]=E,[x,r]=ball,h=x-c,e2=(a-b)*(a+b);
 if(a<=0||b<=0||e2<0) return [Infinity,NaN];
 let t=e2<1e-14?Math.sign(h):Math.max(-1,Math.min(1,h*b*b/(r*e2)));
 return [((h+r*t)/a)**2+(r/b)**2*(1-t*t),(h+r*t)/a];
}
function candidateTriple(n, bs){
 let out=[];
 let [h1,h2,h3]=bs.map(p=>p[0]),[r1,r2,r3]=bs.map(p=>p[1]);
 // fit parabola r²=-k q²+l q+m
 let d12=h2-h1,d23=h3-h2;
 if(Math.abs(d12)>1e-12&&Math.abs(d23)>1e-12&&Math.abs(h3-h1)>1e-12) {
 let slope1=(r2*r2-r1*r1)/d12,slope2=(r3*r3-r2*r2)/d23;
 let k=(slope1-slope2)/(h3-h1);
 if(k>0){
 let c=(slope1+k*(h1+h2))/(2*k), B=r1*r1+k*(h1-c)**2;
 out.push([Math.sqrt(B+B/k),Math.sqrt(B),c,"LLL"]);
 }
 }
 // two endpoints left and right, and one latitude.
 for(let i=0;i<3;i++) for(let j=0;j<3;j++) if(i!==j){
 let k=3-i-j;
 let L=bs[i][0]-bs[i][1],U=bs[j][0]+bs[j][1],a=(U-L)/2,c=(U+L)/2;
 let h=bs[k][0]-c,r=bs[k][1];
 for(let B of qroots(1,-(a*a+r*r-h*h),a*a*r*r))
 if(a>0&&B>0&&B<a*a&&B<=a*r+1e-8)out.push([a,Math.sqrt(B),c,"EEL"]);
 }
 // one endpoint, two latitudes, reflect left pole into right.
 for(let ep=0;ep<3;ep++) for(let s of [1,-1]){
 let ids=[0,1,2].filter(j=>j!==ep),i=ids[0],j=ids[1];
 let U=s*bs[ep][0]+bs[ep][1],D=U-s*bs[i][0],F=U-s*bs[j][0];
 let r=bs[i][1],R=bs[j][1],delta=R*R-r*r,L1=2*(F-D),L0=-(F-D)*(D+F);
 if(Math.abs(F-D)<1e-12) continue;
 if(Math.abs(delta)<1e-12) {
 let a=(D+F)/2,h=a-D,c=s*(U-a);
 for(let B of qroots(1,-(a*a+r*r-h*h),a*a*r*r))
 if(a>0&&B>0&&B<a*a&&B<=a*r+1e-8)out.push([a,Math.sqrt(B),c,"ELL-equal"]);
 } else {
 // δ L(2aD−D²) − δ²(a−D)² − r² L(L+δ)=0.
 let A=delta*L1*2*D-delta*delta-r*r*L1*L1;
 let B=delta*(L0*2*D-L1*D*D)+2*delta*delta*D-r*r*(2*L1*L0+L1*delta);
 let C=-delta*L0*D*D-delta*delta*D*D-r*r*(L0*L0+L0*delta);
 for(let a of qroots(A,B,C)){
 let kk=delta/(L1*a+L0), BB=kk*a*a/(1+kk);
 if(a>0&&kk>0&&BB>0&&BB<a*a)out.push([a,Math.sqrt(BB),s*(U-a),"ELL"]);
 }
 }
 }
 return out;
}
function certified(n,E,bs,eps=1e-7){
 if(!E.slice(0,3).every(Number.isFinite))return false;
 let [a,b,c]=E;if(a<b-1e-10||b<=0)return false;
 if(Math.abs(a-b)<1e-10) return bs.every(([x,r])=>Math.abs(x-c)+r<=a+eps) && bs.some(([x,r])=>Math.abs(x-c)<eps&&Math.abs(r-a)<eps);
 let z=bs.map(p=>contact(E,p));
 if(z.some(p=>p[0]>1+eps||!Number.isFinite(p[0])))return false;
 let xs=z.filter(p=>Math.abs(p[0]-1)<=eps).map(p=>p[1]).sort((a,b)=>a-b);
 xs=xs.filter((x,i)=>i===0||Math.abs(x-xs[i-1])>1e-8);
 for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++){
 if(Math.abs(xs[i]*xs[j]+1/n)<eps)return true;
 for(let k=j+1;k<xs.length;k++){
 let z=[xs[i],xs[j],xs[k]],w=z.map((x,i)=>{let others=z.filter((_,j)=>j!==i);return (1/n+others[0]*others[1])/((x-others[0])*(x-others[1]));});
 if(w.every(x=>x>=-eps))return true;
 }
 }
 return false;
}
function solve(n,bs){
 // certified candidate exists; use all one/two/three test bases
 for(let i=0;i<bs.length;i++){
 let E=[bs[i][1],bs[i][1],bs[i][0],"single"];
 if(certified(n,E,bs))return E;
 for(let j=i+1;j<bs.length;j++){
 let E=pair(n,bs[i],bs[j]);if(certified(n,E,bs))return [...E,"pair"];
 for(let k=j+1;k<bs.length;k++){
 for(let E of candidateTriple(n,[bs[i],bs[j],bs[k]]))if(certified(n,E,bs))return E;
 }
 }
 }
 return null;
}


function basisCert(n,E,base,all,eps=1e-7) {
 if(!certified(n,E,base,eps))return false;
 let [a,b,c]=E;
 if(Math.abs(a-b)<1e-10)return all.every(([x,r])=>Math.abs(x-c)+r<=a+eps);
 return all.every(p=>{let q=contact(E,p)[0];return Number.isFinite(q)&&q<=1+eps;});
}
function solveBasis(n,bs){
 for(let i=0;i<bs.length;i++){
  let E=[bs[i][1],bs[i][1],bs[i][0],"single"];if(basisCert(n,E,[bs[i]],bs))return E;
  for(let j=i+1;j<bs.length;j++){
   let E=pair(n,bs[i],bs[j]);if(basisCert(n,E,[bs[i],bs[j]],bs))return [...E,"pair"];
   for(let k=j+1;k<bs.length;k++){
    let base=[bs[i],bs[j],bs[k]];
    for(let E of candidateTriple(n,base))if(basisCert(n,E,base,bs))return E;
   }
  }
 }
 return null;
}
let seed=20261228;function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
let stats={},fails=[],maxRel=0,total=0;
for(let kind=0;kind<5;kind++)for(let i=0;i<1500;i++){
 let n=2+Math.floor(rand()*20),m=3+Math.floor(rand()*8), bs=[];
 let r=.1+2*rand();
 for(let j=0;j<m;j++){
 let q=20*rand()-10, rr=.02+3*rand();
 if(kind===1)rr=r;
 if(kind===2)q=Math.round(q*2)/2;
 if(kind===3){q=Math.round(q);rr=Math.round(rr*4)/4+.25;}
 if(kind===4){q=Math.round(q)*.01;rr=1+rand()*1e-3;}
 bs.push([q,rr]);
 }
 let E=solveBasis(n,bs);total++;
 if(!E){if(fails.length<8)fails.push({n,bs,kind});stats.fail=(stats.fail||0)+1;continue;}
 stats[E[3]]=(stats[E[3]]||0)+1;
 let old=solve(n,bs);
 if(old){let err=Math.abs(Math.log(E[0]/old[0])+(n-1)*Math.log(E[1]/old[1]));maxRel=Math.max(maxRel,err);}
}
console.log(JSON.stringify({total,stats,fails,maxLogVolumeDifference:maxRel,sharp:solveBasis(7,[[-2,.25],[0,1],[2,.25]])},null,2));
if(fails.length) process.exitCode=1;
