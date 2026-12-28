import Std
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace ClusteredWidthThree

def adjacency : Array Nat := #[
  446, 1, 2097401, 2097173, 109, 981, 52, 1064741, 1054369, 3488, 64384,
  1664, 1074560, 906368, 242688, 1008640, 974848, 114688, 106496, 106496, 4480, 12]
def vertices : List Nat := List.range 22
def A : List Nat := [1,6,11,17,18,19,20,21]
def excluded : List Nat := [15,16]
def blocks : List (List Nat) := [[0,2,3,4], [5,7,8,9], [10,12,13,14]]
def ports : List (List Nat) := [[0,1,2], [0,2,3,21], [0,1]]
def removedCases : List (List Nat) := [] :: ports
def edge (u v : Nat) : Bool := adjacency[u]!.testBit v

def clique (S : List Nat) : Bool :=
  S.all (fun u => S.all (fun v => u == v || edge u v))

def neighborList (v : Nat) : List Nat := vertices.filter (edge v)

theorem graphSimple :
    vertices.all (fun u => !edge u u && vertices.all (fun v => edge u v == edge v u)) = true := by decide

theorem partition :
    (A ++ excluded ++ blocks.flatten).length = 22 ∧
    vertices.all (fun v => ((A ++ excluded ++ blocks.flatten).filter (· == v)).length == 1) = true := by decide

theorem simplicialIndependent :
    A.all (fun v => (A.all (fun w => !edge v w)) && clique (neighborList v)) = true := by decide

def remaining (R S : List Nat) : List Nat := S.filter (fun v => !R.contains v)
def countNeighbors (S : List Nat) (v : Nat) : Nat := (S.filter (edge v)).length

def blockOK (R : List Nat) : Bool :=
  let a := remaining R A
  (remaining R excluded).all (fun v => countNeighbors a v >= 3) &&
    blocks.all (fun B =>
      let C := remaining R B
      clique C &&
        C.all (fun u => C.all (fun v =>
          u == v || (a.filter (fun w => edge u w || edge v w)).length >= 2)))

theorem localCertificate : removedCases.all blockOK = true := by decide

theorem remainingSizes : removedCases.map (fun R => (remaining R A).length) = [8,7,7,7] := by decide

-- Direct connectivity witness: one selected port-0 neighbor, isolated.
def W : List Nat := A ++ [3,9,14]
def witnessComponents : List (List Nat) :=
  [[1],[3,21],[6],[9,11],[14,17],[18],[19],[20]]

theorem witnessSize : W.length = 11 := by decide
theorem witnessPartition :
    witnessComponents.flatten.length = W.length ∧
    vertices.all (fun v =>
      (witnessComponents.flatten.filter (· == v)).length == (W.filter (· == v)).length) = true := by decide
theorem witnessComponentsOK :
    witnessComponents.all (fun C =>
      C.length <= 3 && clique C &&
        C.all (fun u => witnessComponents.all (fun D =>
          C == D || D.all (fun v => !edge u v)))) = true := by decide
theorem witnessPort : W.filter (fun v => [0,1,2].contains v) = [1] := by decide

-- Arithmetic used after the exchange lemma and the three-clique decomposition.
theorem gadgetUpper (a b₁ b₂ b₃ : Nat)
    (ha : a ≤ 8) (h₁ : b₁ ≤ 1) (h₂ : b₂ ≤ 1) (h₃ : b₃ ≤ 1) :
    a + b₁ + b₂ + b₃ ≤ 11 := by omega
theorem gadgetPortUpper (a b₁ b₂ b₃ : Nat)
    (ha : a ≤ 7) (h₁ : b₁ ≤ 1) (h₂ : b₂ ≤ 1) (h₃ : b₃ ≤ 1) :
    a + b₁ + b₂ + b₃ ≤ 10 := by omega

-- s selected vertices of K4; t touched gadgets; f full touched gadgets;
-- g selected interiors. If s>=2 both triangular faces are touched.
theorem coreUpper (s t f g : Nat)
    (hs : s ≤ 3) (hf : f ≤ t)
    (hfaces : 2 ≤ s → t = 2)
    (hcomp : s + f ≤ 3)
    (hinteriors : g + t ≤ 22 + f) :
    g + s ≤ 23 := by omega

theorem connectedFamilyBound (k selected : Nat) (h : selected ≤ 23*k) :
    48*selected ≤ 23*(48*k) := by omega

#print axioms graphSimple
#print axioms partition
#print axioms simplicialIndependent
#print axioms localCertificate
#print axioms remainingSizes
#print axioms witnessSize
#print axioms witnessPartition
#print axioms witnessComponentsOK
#print axioms witnessPort
#print axioms gadgetUpper
#print axioms gadgetPortUpper
#print axioms coreUpper
#print axioms connectedFamilyBound
end ClusteredWidthThree
