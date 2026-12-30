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

def rootSharpOK : Bool :=
  R.size == 229 && rootSpec.size == 24 &&
  R.all (fun r => (Array.range 24).any (fun i =>
    r[i]! != 0 && r[i]! + 23 * pop (rootSpec[i]!.1) >= 108))

theorem root_sharp_valid : rootSharpOK = true := by native_decide

-- The seven-vertex planar 3-tree obtained by stacking on all three inner faces of K4.
def edges : List (Nat × Nat) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),
   (0,4),(1,4),(3,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)]
def close (mask reached : Nat) : Nat :=
  edges.foldl (fun acc (u,v) =>
    if mask.testBit u && mask.testBit v && (acc.testBit u || acc.testBit v)
    then acc ||| (2^u) ||| (2^v) else acc) reached
def component (mask u : Nat) : Nat :=
  (List.range 7).foldl (fun acc _ => close mask acc) (2^u)
def count (mask : Nat) : Nat :=
  (List.range 7).countP (fun u => mask.testBit u)
def valid (mask : Nat) : Bool :=
  (List.range 7).all (fun u => !mask.testBit u || count (component mask u) <= 4)
def optimum : Nat :=
  (List.range 128).foldl (fun acc m => if valid m then max acc (count m) else acc) 0
theorem example_optimum : optimum = 4 := by native_decide
#print axioms root_sharp_valid
#print axioms example_optimum
end AbsoluteFour
