// Dependency-free Node.js consistency checks, not a proof.
let seed=13001; const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32};
const cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
const hull=ps=>{ps=ps.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);let lo=[],hi=[];for(let p of ps){while(lo.length>1&&cross(lo.at(-2),lo.at(-1),p)<=1e-12)lo.pop();lo.push(p)}for(let p of ps.slice().reverse()){while(hi.length>1&&cross(hi.at(-2),hi.at(-1),p)<=1e-12)hi.pop();hi.push(p)}return lo.slice(0,-1).concat(hi.slice(0,-1))};
const area=ps=>ps.reduce((s,p,i)=>s+p[0]*ps[(i+1)%ps.length][1]-p[1]*ps[(i+1)%ps.length][0],0)/2;
const n=72,dirs=Array.from({length:n},(_,i)=>[Math.cos(2*Math.PI*i/n),Math.sin(2*Math.PI*i/n)]);
// Barycentric weights of zero for triples of directions surrounding zero.
const tris=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){let a=j-i,b=k-j,c=n-k+i;if(Math.max(a,b,c)>=n/2)continue;let w=[b,c,a].map(t=>Math.sin(2*Math.PI*t/n));let s=w.reduce((x,y)=>x+y,0);tris.push([i,j,k,...w.map(x=>x/s)])}
const target=12*Math.sqrt(3);
const check=P=>{let H=hull(P),D=hull(H.flatMap(p=>H.map(q=>[p[0]-q[0],p[1]-q[1]])));let h=dirs.map(u=>Math.max(...H.map(p=>p[0]*u[0]+p[1]*u[1])));let g=h.map((x,i)=>(x-h[(i+n/2)%n])/2);let d=0;for(let [i,j,k,a,b,c] of tris)d=Math.max(d,a*g[i]+b*g[j]+c*g[k]);let E=area(D)/2-2*area(H);return {d,E,ratio:E/(d*d),margin:E-target*d*d};}
let mini=Infinity,fail=0;for(let i=0;i<1200;i++){let p=Array.from({length:3+Math.floor(rng()*25)},()=>[2*rng()-1,2*rng()-1]);let r=check(p);if(r.margin < -1e-8)fail++;if(r.d>1e-7)mini=Math.min(mini,r.ratio);}
let T=[0,1,2].map(i=>[Math.cos(i*2*Math.PI/3),Math.sin(i*2*Math.PI/3)]);
let eq=check(T), sums=[];for(let i=0;i<100;i++){let z=Array.from({length:5},()=>[rng(),rng()]),S=hull(z.concat(z.map(p=>p.map(x=>-x))));let P=T.flatMap(p=>S.map(q=>[p[0]+q[0],p[1]+q[1]]));sums.push(check(P).ratio)}
// Explicit smooth constant-width approximants: odd Fourier modes 3,9,... .
// For g_N=sum cos(k theta)/(k^2-1), d=sum 1/(k^2-1) due to threefold rotational symmetry.
// E=pi*sum 1/(k^2-1). h=1/2+eps*g_N is width one and has positive curvature
// when eps*N<1/2. The ratio E/(2*d^2) approaches the constant 6 sqrt(3).
const smooth=[1,3,10,100,1000,10000].map(N=>{let s=0;for(let i=0;i<N;i++){let k=6*i+3;s+=1/(k*k-1)}return {N,areaDeficitOverDistance2:Math.PI/(2*s),curvatureLowerBound:.25}});
console.log(JSON.stringify({directionTriples:tris.length,randomPolygons:1200,fail,minimumPositiveGridRatio:mini,expectedEnergyCoefficient:target,equilateral:eq,symmetricSummandRatioRange:[Math.min(...sums),Math.max(...sums)],smooth},null,2));
if(fail||Math.abs(eq.d-.25)>1e-10||Math.abs(eq.ratio-target)>1e-8||sums.some(x=>Math.abs(x-target)>1e-8)||smooth.some(x=>x.areaDeficitOverDistance2<target/2-1e-10))process.exit(1)
