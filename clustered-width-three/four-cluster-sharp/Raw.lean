import UpperSymbolic
set_option maxHeartbeats 0
namespace FourRaw
open FourUpper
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
def zero : Row := Array.replicate 24 0
def g130 : Row := cache 44 (perm [0,1,2,3] (pair (perm [0,1,2] zero) (perm [0,1,2] zero)))
def g1 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,1,2] zero)))
def g131 : Row := cache 44 (perm [0,1,2,3] (pair (perm [0,1,2] zero) (perm [0,1,2] g1)))
def g2 : Row := cache 24 (perm [0,1,2] (par (perm [0,1,2] g1) (perm [0,1,2] g1)))
def g486 : Row := cache 44 (perm [0,1,2,3] (pair (perm [0,1,2] g2) (perm [0,1,2] g2)))
def g8 : Row := cache 24 (perm [2,0,1] (addThird (perm [0,1,2,3] g486) (perm [0,1,2] zero)))
def g21 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g8)))
def g34 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,2,1] g21)))
def g90 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g34)))
def g73 : Row := cache 24 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,0,1] g90)))
def g102 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g73)))
def g26 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,1,2] g102)))
def g24 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,2,1] g26)))
def g50 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g24)))
def g78 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,2,1] g50)))
def g101 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [1,2,0] g78)))
def g56 : Row := cache 24 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,1,0] g101)))
def g87 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g56)))
def g83 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g87)))
def g58 : Row := cache 24 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,0,1] g83)))
def g53 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [1,2,0] g58)))
def g99 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g53)))
def g6 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,2,1] g99)))
def g20 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g6)))
def g55 : Row := cache 24 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,1,0] g20)))
def g85 : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] g55)))
def step0 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [2,0,1] r)))
def step1 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,2,1] r)))
def step2 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] r)))
def step3 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,2,1] r)))
def step4 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [1,2,0] r)))
def step5 (r : Row) : Row := cache 24 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,1,0] r)))
def step6 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [0,2,1] r)))
def step7 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] r)))
def step8 (r : Row) : Row := cache 24 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,0,1] r)))
def step9 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [1,2,0] r)))
def step10 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] r)))
def step11 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g131) (perm [0,2,1] r)))
def step12 (r : Row) : Row := cache 24 (perm [0,1,2] (addThird (perm [0,1,2,3] g130) (perm [1,2,0] r)))
def step13 (r : Row) : Row := cache 24 (perm [1,0,2] (addThird (perm [0,1,2,3] g131) (perm [2,1,0] r)))
def step14 (r : Row) : Row := cache 44 (perm [0,1,2,3] (pair (perm [0,1,2] zero) (perm [1,0,2] r)))
def step15 (r : Row) : Row := cache 24 (perm [0,2,1] (addThird (perm [0,1,3,2] r) (perm [0,1,2] zero)))
def pump (r : Row) : Row := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (r))))))))))))))))

def target : Row := #[19,17,18,18,19,17,18,18,19,17,18,18,18,18,19,19,17,18,18,17,18,18,17,18]
theorem seed_value : g85 = target := by native_decide
theorem one_pump : pump g85 = g85.map (fun x => x+12) := by native_decide
theorem ten_pumps : (List.range 10).foldl (fun r _ => pump r) g85 = g85.map (fun x => x+120) := by native_decide
#print axioms seed_value
#print axioms one_pump
#print axioms ten_pumps
end FourRaw

