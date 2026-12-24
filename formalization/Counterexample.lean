import Std

/-! A kernel-checked certificate for the original nine-vertex counterexample.
   The vertex set is Fin 9, and each subset is represented by a nine-bit mask.
   Edges match the graph in two_cycles_and_a_vertex.tex exactly. -/
namespace TwoCycles

abbrev Vertex := Fin 9
abbrev SubsetMask := Fin 512

def edges : List (Nat × Nat) :=
  [(4,5), (5,7), (6,7), (4,6),
   (1,2), (2,3), (3,8), (1,8),
   (0,1), (0,2), (0,3), (0,5), (0,6), (2,4)]

def adjacent (v w : Vertex) : Bool :=
  edges.contains (min v.val w.val, max v.val w.val)

def selected (s : SubsetMask) (v : Vertex) : Bool :=
  s.val.testBit v.val

def encode (s : Vertex → Bool) : SubsetMask :=
  (BitVec.cast (List.length_ofFn (f := s)) (BitVec.ofBoolListLE (List.ofFn s))).toFin

theorem encode_correct (s : Vertex → Bool) (v : Vertex) :
    selected (encode s) v = s v := by
  change (BitVec.cast (List.length_ofFn (f := s)) (BitVec.ofBoolListLE (List.ofFn s))).getLsbD v.val = s v
  simp only [BitVec.getLsbD_cast, BitVec.getLsb_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  rw [List.getElem_ofFn]
  rfl

theorem encode_surjective (s : Vertex → Bool) :
    selected (encode s) = s := funext (encode_correct s)

def subsetSize (s : Vertex → Bool) : Nat :=
  ((List.finRange 9).filter s).length

def size (s : SubsetMask) : Nat := subsetSize (selected s)

def linked (v w : Vertex) : Prop := v = w ∨ adjacent v w = true
instance (v w : Vertex) : Decidable (linked v w) := inferInstanceAs (Decidable (v = w ∨ adjacent v w = true))

/-- Reflexive adjacency is transitive on the selected vertices:
    equivalently, the induced graph is a disjoint union of cliques. -/
def cluster (s : Vertex → Bool) : Prop :=
  ∀ v w u : Vertex,
    s v = true → s w = true → s u = true →
    linked v w → linked w u → linked v u

def isCluster (s : SubsetMask) : Prop := cluster (selected s)

instance (s : SubsetMask) : Decidable (isCluster s) := by
  unfold isCluster cluster
  infer_instance

/-- Ordering by increasing label gives each vertex at most two earlier neighbors. -/
def earlierDegree (v : Vertex) : Nat :=
  ((List.finRange 9).filter fun w => w.val < v.val && adjacent v w).length

theorem no_loops : ∀ v : Vertex, adjacent v v = false := by decide
theorem symmetric : ∀ v w : Vertex, adjacent v w = adjacent w v := by decide
theorem two_degenerate_order : ∀ v : Vertex, earlierDegree v ≤ 2 := by decide

def witness : SubsetMask := 102  -- vertices 1,2,5,6

theorem witness_size : size witness = 4 := by decide
theorem witness_cluster : isCluster witness := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper_bound : ∀ s : SubsetMask, size s ≤ 4 ∨ ¬ isCluster s := by decide

theorem counterexample :
    (∀ v : Vertex, earlierDegree v ≤ 2) ∧
    (∃ s : SubsetMask, size s = 4 ∧ isCluster s) ∧
    (∀ s : SubsetMask, isCluster s → size s ≤ 4) := by
  refine ⟨two_degenerate_order, ⟨witness, witness_size, witness_cluster⟩, ?_⟩
  intro s hs
  cases upper_bound s with
  | inl h => exact h
  | inr h => exact False.elim (h hs)

def degreeIn (s : Vertex → Bool) (v : Vertex) : Nat :=
  ((List.finRange 9).filter fun w => s w && adjacent v w).length

def isTwoDegenerate : Prop :=
  ∀ s : Vertex → Bool, 0 < subsetSize s →
    ∃ v : Vertex, s v = true ∧ degreeIn s v ≤ 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degeneracy_masks_check :
    ∀ s : SubsetMask, 0 < size s →
    (List.finRange 9).any (fun v => selected s v && decide (degreeIn (selected s) v ≤ 2)) = true := by decide

theorem degeneracy_masks (s : SubsetMask) (hs : 0 < size s) :
    ∃ v : Vertex, selected s v = true ∧ degreeIn (selected s) v ≤ 2 := by
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp (degeneracy_masks_check s hs)
  rw [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨v, hv⟩

theorem two_degenerate : isTwoDegenerate := by
  intro s hs
  have h := degeneracy_masks (encode s)
  unfold size at h
  rw [encode_surjective s] at h
  exact h hs

/-- The finite counterexample stated over arbitrary Boolean subsets, not just
    masks. The graph is 2-degenerate and its maximum induced cluster has size 4. -/
theorem exact_counterexample :
    isTwoDegenerate ∧
    (∃ s : Vertex → Bool, subsetSize s = 4 ∧ cluster s) ∧
    (∀ s : Vertex → Bool, cluster s → subsetSize s ≤ 4) := by
  refine ⟨two_degenerate, ⟨selected witness, witness_size, witness_cluster⟩, ?_⟩
  intro s hs
  have h := counterexample.2.2 (encode s)
  unfold isCluster size at h
  rw [encode_surjective s] at h
  exact h hs

#print axioms no_loops
#print axioms symmetric
#print axioms two_degenerate_order
#print axioms exact_counterexample
end TwoCycles
