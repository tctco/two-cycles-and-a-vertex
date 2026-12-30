import SharpUpper
set_option maxHeartbeats 0
namespace SharpFiveRaw
open SharpFive
abbrev Row := Array Int
def perm (p : List Nat) (r : Row) : Row := (permMap p).map (fun i => r[i]!)
def proj (j : Nat) (r : Row) : Row := (projMap j).map (fun i => r[i]!)
def rawMerge (tab : Table) (r s : Row) : Row := tab.map fun ts =>
  evalMax ts fun (u,v) => r[u]!+s[v]!
def intro (r : Row) : Row := introTerms.map fun ts =>
  evalMax ts fun (u,v) => r[u]!+Int.ofNat v
def pair (r s : Row) : Row := rawMerge bagTerms (proj 0 r) (proj 1 s)
def addThird (r s : Row) : Row := intro (rawMerge bagTerms r (proj 2 s))
def par (r s : Row) : Row := rawMerge rootTerms r s
def cache (_ : Nat) (r : Row) : Row := r
def zero : Row := Array.replicate 31 0
def g1 : Row := cache 59 (perm [0,1,2,3] (pair (perm [0,1,2] zero) (perm [0,1,2] zero)))
def g2 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g1) (perm [0,1,2] zero)))
def g3 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g1) (perm [0,1,2] g2)))
def g4 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g1) (perm [0,1,2] g3)))
def g5 : Row := cache 59 (perm [0,1,2,3] (pair (perm [0,1,2] zero) (perm [0,1,2] g3)))
def g6 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g5) (perm [0,1,2] g4)))
def g7 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g1) (perm [1,2,0] g6)))
def g8 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g1) (perm [1,2,0] g7)))
def g9 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g1) (perm [1,2,0] g8)))
def g10 : Row := cache 59 (perm [0,1,2,3] (pair (perm [0,1,2] g2) (perm [0,1,2] g2)))
def g11 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g10) (perm [0,1,2] g4)))
def g12 : Row := cache 59 (perm [0,1,2,3] (pair (perm [0,1,2] zero) (perm [0,1,2] g2)))
def g13 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g12) (perm [0,2,1] g11)))
def g14 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g1) (perm [1,2,0] g13)))
def g15 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g1) (perm [1,2,0] g14)))
def g16 : Row := cache 59 (perm [0,1,2,3] (pair (perm [0,1,2] g9) (perm [0,1,2] g15)))
def g17 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,3,2] g16) (perm [0,1,2] zero)))
def g18 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g12) (perm [1,2,0] g17)))
def g19 : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g12) (perm [1,2,0] g18)))
def step0 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g12) (perm [1,2,0] r)))
def step1 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g1) (perm [1,2,0] r)))
def step2 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g12) (perm [1,2,0] r)))
def step3 (r : Row) : Row := cache 31 (perm [0,1,2] (addThird (perm [0,1,2,3] g12) (perm [1,2,0] r)))
def pump (r : Row) : Row := step3 (step2 (step1 (step0 r)))
def expected : Row := #[15,13,14,14,14,15,14,15,15,15,15,12,13,14,14,14,15,15,15,15,13,14,14,14,13,14,15,15,12,13,14]
theorem seed_value : g19 = expected := by native_decide
theorem one_pump : pump g19 = g19.map (fun x => x+4) := by native_decide
theorem ten_pumps : (List.range 10).foldl (fun r _ => pump r) g19 = g19.map (fun x => x+40) := by native_decide
#print axioms seed_value
#print axioms one_pump
#print axioms ten_pumps
end SharpFiveRaw

