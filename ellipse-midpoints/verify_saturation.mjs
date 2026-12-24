// Exact rational pair checks. Node.js; no dependencies.
const gcd = (a,b) => b === 0n ? a : gcd(b,a%b);
const candidates = new Map();
function push(a,b) {
  const d = gcd(a,b); a /= d; b /= d;
  candidates.set(`${a}/${b}`,[a,b]);
}
for (let i=0n;i<=256n;i++) push(i,256n);
for (let d=9n;d<=80n;d++)
  for (const k of [1n,3n,5n,7n]) push(k,1n<<d);
const grid=[...candidates.values()].sort(([a,b],[c,d]) =>
  a*d<c*b ? -1 : a*d>c*b ? 1 : 0);
function counts(ar,ad) {
  // A = ar/ad. The point with half-angle tangent a/b is later
  // than c/d. Clear positive denominators in the polynomial test.
  const dp=[]; let full=0,inner=0;
  for (let i=0;i<grid.length;i++) {
    const [a,b]=grid[i]; let k=1;
    for (let j=0;j<i;j++) {
      const [c,d]=grid[j];
      const m=a*d-c*b, p=a*d+c*b, q=b*d+a*c;
      const lhs=m*m*(a*a+b*b)*(c*c+d*d)*ad;
      const rhs=(ar-ad)*p*p*q*q;
      if (lhs>rhs) k=Math.max(k,dp[j]+1);
    }
    // Adjacent strict comparisons suffice by monotonicity in s.
    dp.push(k); full=Math.max(full,k);
    // Horizontal coordinate <= 1, tested without square roots.
    if (4n*ar*a*a*b*b<=ad*(a*a+b*b)**2n)
      inner=Math.max(inner,k);
  }
  return [inner,full];
}
const fixtures=[
  [20001n,10000n,3,3],[201n,100n,2,3],[203n,100n,2,2],
  [21n,10n,2,2],[22n,10n,1,2],[3n,1n,1,1],[4n,1n,1,1]
];
console.log(`Grid size: ${grid.length}`);
for (const [a,b,m,l] of fixtures) {
  const observed=counts(a,b);
  if (observed[0]!==m||observed[1]!==l) throw Error("grid check failed");
  console.log(`A=${a}/${b}: M=${m}, L=${l}`);
}
// Exact sign bracket for z^4+4z^3+4z^2+8z-1.
const q=1000000000000n;
const polynomialNumerator=p=>p**4n+4n*p**3n*q+4n*p*p*q*q+8n*p*q**3n-q**4n;
if (!(polynomialNumerator(117290961836n)<0n &&
      polynomialNumerator(117290961837n)>0n))
  throw Error("quartic bracket failed");
console.log("All grid checks and the strict quartic bracket passed.");
