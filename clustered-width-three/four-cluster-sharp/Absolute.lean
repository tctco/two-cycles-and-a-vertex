import Std
import AbsoluteData
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace AbsoluteFour
abbrev Row := Array Nat
abbrev Pair := Nat × Nat
abbrev Spec := Array Pair
abbrev Table := Array (Array Pair)
-- Code 0 is minus infinity; all positive codes are scores plus 64.
def pop (m : Nat) : Nat := (List.range 4).foldl (fun a i => a + if m.testBit i then 1 else 0) 0
def spec (k : Nat) : Spec := Id.run do
  let mut out := #[]
  for m in [0:2^k] do
    for b in [0:if m=0 then 1 else 5-pop m] do
      out := out.push (m,b)
  return out
def rootSpec := spec 3
def bagSpec := spec 4
def ix (s : Spec) (m b : Nat) : Nat := s.toList.idxOf (m,b)
def projMask (m j : Nat) : Nat := m % (2^j) + (m / (2^(j+1))) * (2^j)
def makeProj (j : Nat) : Array Nat := bagSpec.map fun (m,b) =>
  let a := projMask m j
  ix rootSpec a (if a==0 then 0 else b)
def proj0 := makeProj 0
def proj1 := makeProj 1
def proj2 := makeProj 2
def project (pr : Array Nat) (r : Row) : Row := pr.map fun i => r[i]!
def makeTerms (s : Spec) : Table := s.map fun (m,b) => Id.run do
  let mut out := #[]
  for h in [0:b+1] do
    for l in [0:b-h+1] do
      out := out.push (ix s m h, ix s m l)
  return out
def rootTerms := makeTerms rootSpec
def bagTerms := makeTerms bagSpec
def introTerms : Table := rootSpec.map fun (m,b) => Id.run do
  let mut out := #[]
  for v in [0:2] do
    let y := m+8*v
    if m==0 then out := out.push (ix bagSpec y (if v==0 then 0 else 3),v)
    else if v<=b then out := out.push (ix bagSpec y (b-v),v)
  return out
def introExpanded : Array (Array (Nat × Nat × Nat)) :=
  introTerms.map fun ts => ts.foldl (fun out (i,v) =>
    out ++ (bagTerms[i]!.map fun (h,l) => (h,l,if v==0 then 76 else 53))) #[]
def decode (c : UInt8) : Nat :=
  let n := c.toNat
  if n>=65 && n<=90 then n-65
  else if n>=97 && n<=122 then n-97+26
  else if n>=48 && n<=57 then n-48+52
  else if n==43 then 62 else if n==47 then 63 else 10000
def unpack (s : Array String) : Array Nat := Id.run do
  let mut out := #[]
  for chunk in s do
    let bytes := chunk.toUTF8.data
    for k in [0:bytes.size/2] do
      out := out.push (64*decode bytes[2*k]! + decode bytes[2*k+1]!)
  return out
def rows (n : Nat) (ss : Array String) : Array Row :=
  let data := unpack ss
  (Array.range (data.size/n)).map fun i =>
    (Array.range n).map fun j => data[n*i+j]!
def R := rows 24 rootBytes
def B := rows 44 bagBytes
def W := unpack witnessBytes
def rootOK : Bool := Id.run do
  if R.size != 229 || B.size != 1400 || W.size != 425482 then return false
  if rootSpec.size != 24 || bagSpec.size != 44 then return false
  if !(R.any (fun r => r.all (·<=64))) then return false
  for r in R do
    if !r.all (·<256) then return false
    if !(Array.range 24).any (fun i =>
       r[i]! != 0 && r[i]!+23*pop (rootSpec[i]!.1)>=100) then return false
  for b in B do
    if !b.all (·<256) then return false
  return true
@[inline] def pairCoord (ts : Array Pair) (r s : Row) (t : Nat) : Bool :=
  t==0 || ts.any (fun (i,j) => let x:=r[i]!; let y:=s[j]!
             x != 0 && y != 0 && x+y>=t+64)
@[inline] def introCoord (ts : Array (Nat × Nat × Nat)) (r s : Row) (t : Nat) : Bool :=
  t==0 || ts.any (fun (i,j,c) => let x:=r[i]!; let y:=s[j]!
             x != 0 && y != 0 && x+y>=t+c)
def pairOK (ts : Table) (r s t : Row) : Bool :=
  (Array.range ts.size).all (fun i => pairCoord ts[i]! r s t[i]!)
def introOK (r s t : Row) : Bool :=
  (Array.range 24).all (fun i => introCoord introExpanded[i]! r s t[i]!)
def checksPairs (lo hi : Nat) : Bool := Id.run do
  let rr:=R
  let bb:=B
  let ww:=W
  let p:=rr.map (project proj0)
  let q:=rr.map (project proj1)
  for i in [lo:hi] do
    for j in [0:229] do
      let w:=ww[229*i+j]!
      if w>=rr.size || !pairOK rootTerms rr[i]! rr[j]! rr[w]! then return false
      let u:=ww[229*229+229*i+j]!
      if u>=bb.size || !pairOK bagTerms p[i]! q[j]! bb[u]! then return false
  return true
def checksIntro (lo hi : Nat) : Bool := Id.run do
  let rr:=R
  let bb:=B
  let ww:=W
  let p:=rr.map (project proj2)
  for i in [lo:hi] do
    for j in [0:229] do
      let w:=ww[2*229*229+229*i+j]!
      if w>=rr.size || !introOK bb[i]! p[j]! rr[w]! then return false
  return true
theorem root_valid : rootOK = true := by native_decide
theorem pair_valid : checksPairs 0 229 = true := by native_decide
theorem intro_valid : checksIntro 0 1400 = true := by native_decide
#print axioms root_valid
#print axioms pair_valid
#print axioms intro_valid
end AbsoluteFour
