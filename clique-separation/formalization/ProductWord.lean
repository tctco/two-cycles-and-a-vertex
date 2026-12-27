import GraphRows
import CycleRigidity
namespace CycleRigidity
open Separation

def cycAdj (n x y : Nat) : Prop :=
  x < n ∧ y < n ∧ (x+1=y ∨ y+1=x ∨ x+1=n+y ∨ y+1=n+x)

theorem cyc_sym (n x y : Nat) : cycAdj n x y → cycAdj n y x := by
  unfold cycAdj
  omega

def edgeVertex (n i t : Nat) : Nat := if i+t<n then i+t else i+t-n

theorem edgeVertex_range (n i t : Nat) (hn : 2≤n) (hi : i<n) (ht : t≤1) :
    edgeVertex n i t < n := by
  unfold edgeVertex
  split <;> omega

/-- If two vertices from different cyclic edges touch, their edge starts
are within cyclic distance two. -/
theorem touched_edge_starts (n i j t u : Nat)
    (hn : 7≤n) (hi : i<n) (hj : j<n) (ht : t≤1) (hu : u≤1)
    (neq : i≠j)
    (touch : Close (cycAdj n) (edgeVertex n i t) (edgeVertex n j u)) :
    (∃ d, 1≤d ∧ d≤2 ∧ (j=i+d ∨ j+n=i+d)) ∨
    (∃ d, 1≤d ∧ d≤2 ∧ (i=j+d ∨ i+n=j+d)) := by
  have hc : edgeVertex n i t = edgeVertex n j u ∨
      cycAdj n (edgeVertex n i t) (edgeVertex n j u) := touch
  unfold cycAdj edgeVertex at hc
  split at hc <;> split at hc <;>
    first
    | (left; exact ⟨1,by omega,by omega,by omega⟩)
    | (left; exact ⟨2,by omega,by omega,by omega⟩)
    | (right; exact ⟨1,by omega,by omega,by omega⟩)
    | (right; exact ⟨2,by omega,by omega,by omega⟩)
    | (by_cases h1 : j=i+1 ∨ j+n=i+1
       · exact Or.inl ⟨1,by omega,by omega,h1⟩
       by_cases h2 : j=i+2 ∨ j+n=i+2
       · exact Or.inl ⟨2,by omega,by omega,h2⟩
       by_cases h3 : i=j+1 ∨ i+n=j+1
       · exact Or.inr ⟨1,by omega,by omega,h3⟩
       exact Or.inr ⟨2,by omega,by omega,by omega⟩)

theorem short_sym (m x y : Nat) (h : Short m x y) : Short m y x := by
  unfold Short at *
  omega

/-- Independent double blow-up of the complement of a squared cycle. -/
def baseAdj (m : Nat) (x y : Nat × Fin 2) : Prop :=
  x.1 ≠ y.1 ∧ ¬ Short m x.1 y.1

def productVertex (a m i t : Nat) (c : Fin 2) :
    (Nat × Fin 2) × Nat :=
    ((word a i,c), edgeVertex (3*a+m) i t)

/-- Across different starts, any two represented product points are
nonadjacent; hence no unintended edge between distinct vertical cliques. -/
theorem different_start_nonadj (a m i j t u : Nat) (c d : Fin 2)
    (hm : 7≤m) (hi : i<3*a+m) (hj : j<3*a+m)
    (ht : t≤1) (hu : u≤1) (ij : i≠j) :
    ¬ StrongAdj (baseAdj m) (cycAdj (3*a+m))
      (productVertex a m i t c) (productVertex a m j u d) := by
  intro adj
  have adjH : Close (cycAdj (3*a+m))
      (edgeVertex (3*a+m) i t) (edgeVertex (3*a+m) j u) := adj.2.2
  have steps := touched_edge_starts (3*a+m) i j t u
      (by omega) hi hj ht hu ij adjH
  have near : Short m (word a i) (word a j) := by
    rcases steps with ⟨v,h1,h2,hs⟩ | ⟨v,h1,h2,hs⟩
    · exact word_short a m i j v hm hi hj ⟨h1,h2⟩ hs
    · exact short_sym m _ _ (word_short a m j i v hm hj hi ⟨h1,h2⟩ hs)
  have adjG : Close (baseAdj m) (word a i,c) (word a j,d) := adj.2.1
  rcases adjG with eq | ⟨_,contr⟩
  · exact near.2.2.1 (congrArg Prod.fst eq)
  · exact contr near


theorem edgeVertex_injective_on_side (n i t u : Nat) (hn : 7≤n)
    (hi : i<n) (ht : t≤1) (hu : u≤1)
    (h : edgeVertex n i t = edgeVertex n i u) : t=u := by
  unfold edgeVertex at h
  split at h <;> split at h <;> omega

theorem productVertex_injective (a m i j t u : Nat) (c d : Fin 2)
    (hm : 7≤m) (hi : i<3*a+m) (hj : j<3*a+m)
    (ht : t≤1) (hu : u≤1)
    (eq : productVertex a m i t c = productVertex a m j u d) :
    i=j ∧ t=u ∧ c=d := by
  have base : word a i = word a j := congrArg (fun p => p.1.1) eq
  have ev : edgeVertex (3*a+m) i t = edgeVertex (3*a+m) j u := congrArg Prod.snd eq
  have cd : c=d := congrArg (fun p => p.1.2) eq
  have ij : i=j := by
    apply Classical.byContradiction
    intro neq
    have steps := touched_edge_starts (3*a+m) i j t u (by omega) hi hj ht hu neq (Or.inl ev)
    have near : Short m (word a i) (word a j) := by
      rcases steps with ⟨v,h1,h2,hs⟩ | ⟨v,h1,h2,hs⟩
      · exact word_short a m i j v hm hi hj ⟨h1,h2⟩ hs
      · exact short_sym m _ _ (word_short a m j i v hm hj hi ⟨h1,h2⟩ hs)
    exact near.2.2.1 base
  subst j
  exact ⟨rfl,edgeVertex_injective_on_side _ _ _ _ (by omega) hi ht hu ev,cd⟩

theorem edgeVertex_pair_adj (n i t u : Nat) (hn : 7≤n)
    (hi : i<n) (ht : t≤1) (hu : u≤1) (ne : t≠u) :
    cycAdj n (edgeVertex n i t) (edgeVertex n i u) := by
  unfold cycAdj edgeVertex
  split <;> split <;> omega

theorem productVertex_adj_iff (a m i j t u : Nat) (c d : Fin 2)
    (hm : 7≤m) (hi : i<3*a+m) (hj : j<3*a+m)
    (ht : t≤1) (hu : u≤1) :
    StrongAdj (baseAdj m) (cycAdj (3*a+m))
      (productVertex a m i t c) (productVertex a m j u d) ↔
      i=j ∧ c=d ∧ t≠u := by
  constructor
  · intro h
    have ij : i=j := by
      apply Classical.byContradiction
      intro neq
      exact different_start_nonadj a m i j t u c d hm hi hj ht hu neq h
    subst j
    have eq : (word a i,c)=(word a i,d) := by
      rcases h.2.1 with h | h
      · exact h
      · exact False.elim (h.1 rfl)
    have cd : c=d := congrArg Prod.snd eq
    subst d
    refine ⟨rfl,rfl,?_⟩
    intro e
    subst u
    exact h.1 rfl
  · intro ⟨rfl,rfl,ne⟩
    refine ⟨?_,Or.inl rfl,Or.inr (edgeVertex_pair_adj _ _ _ _ (by omega) hi ht hu ne)⟩
    intro e
    exact ne (productVertex_injective a m i i t u c c hm hi hi ht hu e).2.1


def idClone (k : Nat) : Fin 2 := ⟨(k/2)%2,by omega⟩
def point (a m k : Nat) := productVertex a m (k/4) (k%2) (idClone k)
def witnesses (a m : Nat) := (List.range (4*(3*a+m))).map (point a m)

theorem index_injective (a m k l : Nat) (hm : 7≤m)
    (hk : k<4*(3*a+m)) (hl : l<4*(3*a+m))
    (eq : point a m k = point a m l) : k=l := by
  have h := productVertex_injective a m (k/4) (l/4) (k%2) (l%2)
      (idClone k) (idClone l) hm (by omega) (by omega) (by omega) (by omega) eq
  have hc : (k/2)%2=(l/2)%2 := congrArg Fin.val h.2.2
  omega

theorem witnesses_nodup (a m : Nat) (hm : 7≤m) :
    (witnesses a m).Nodup := by
  unfold witnesses List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro k l hk hl neq eq
  exact neq (index_injective a m k l hm (List.mem_range.mp hk) (List.mem_range.mp hl) eq)

theorem witnesses_count (a m : Nat) : (witnesses a m).length = 4*(3*a+m) := by
  simp [witnesses]

theorem witnesses_cluster (a m : Nat) (hm : 7≤m) :
    P3Free (StrongAdj (baseAdj m) (cycAdj (3*a+m))) (witnesses a m) := by
  intro x hx y hy z hz neq xy yz
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  have hk' := List.mem_range.mp hk
  have hl' := List.mem_range.mp hl
  have hr' := List.mem_range.mp hr
  have A := (productVertex_adj_iff a m (k/4) (l/4) (k%2) (l%2)
      (idClone k) (idClone l) hm (by omega) (by omega) (by omega) (by omega)).mp xy
  have B := (productVertex_adj_iff a m (l/4) (r/4) (l%2) (r%2)
      (idClone l) (idClone r) hm (by omega) (by omega) (by omega) (by omega)).mp yz
  have x1 := A.1
  have x2 := B.1
  have x3 : (k/2)%2=(l/2)%2 := congrArg Fin.val A.2.1
  have x4 : (l/2)%2=(r/2)%2 := congrArg Fin.val B.2.1
  have x5 := A.2.2
  have x6 := B.2.2
  have e : k=r := by omega
  exact False.elim (neq (congrArg (point a m) e))

#print axioms witnesses_nodup
#print axioms witnesses_count
#print axioms witnesses_cluster
#print axioms productVertex_injective
#print axioms productVertex_adj_iff
#print axioms touched_edge_starts
#print axioms different_start_nonadj
end CycleRigidity
