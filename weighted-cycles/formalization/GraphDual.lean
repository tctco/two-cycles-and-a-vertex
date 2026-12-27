import P3Weighted
import GeneralDual
open P3Weighted WeightedCycleDual
namespace GraphDual

def e7 (i j : Nat) : Bool :=
  decide (i%7=j%7 ∨ (i+1)%7=j%7 ∨ (j+1)%7=i%7)

theorem e7refl (i : Nat) : e7 i i=true := by
  unfold e7; simp

theorem noRun3_bit (a b c : Bool) (h : ¬ (a=true ∧ b=true ∧ c=true)) :
    bit a + bit b + bit c ≤ 2 := by
  cases a <;> cases b <;> cases c <;> simp_all [bit]

theorem bad_triple (p : Nat → Bool) (h : Cluster e7 p) (i j k : Nat)
    (hij : e7 i j=true) (hjk : e7 j k=true) (hik : e7 i k=false) :
    bit (p i)+bit (p j)+bit (p k)≤2 := by
  apply noRun3_bit
  intro ⟨hi,hj,hk⟩
  have h' := h i j k hi hj hk hij hjk
  simp [hik] at h'

theorem cycle7_cap (p : Nat → Bool) (h : Cluster e7 p) :
    score (fun _=>1) p (List.range 7) ≤ 4 := by
  have t0 := bad_triple p h 0 1 2 (by decide) (by decide) (by decide)
  have t1 := bad_triple p h 1 2 3 (by decide) (by decide) (by decide)
  have t2 := bad_triple p h 2 3 4 (by decide) (by decide) (by decide)
  have t3 := bad_triple p h 3 4 5 (by decide) (by decide) (by decide)
  have t4 := bad_triple p h 4 5 6 (by decide) (by decide) (by decide)
  have t5 := bad_triple p h 5 6 0 (by decide) (by decide) (by decide)
  have t6 := bad_triple p h 6 0 1 (by decide) (by decide) (by decide)
  have hlist : List.range 7 = [0,1,2,3,4,5,6] := by decide
  simp only [hlist,score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.one_mul,Nat.add_zero]
  omega

-- Actual cyclic product adjacency is encoded by e7 and cycleNear.
-- Score sums unit-weight vertices in the x-coordinate; marked y rows
-- have weight 2, everyone else weight 1.
theorem cycle7_weighted_family_upper (s : Nat → Nat → Bool) (q : Nat)
    (hc : CyclicProductCluster (3*q+9) e7 s)
    (wrap0 : s (3*q+9) = s 0) (wrap1 : s (3*q+10) = s 1) :
    let a := fun i => score (fun _=>1) (s i) (List.range 7)
    rsum a (3*q+9)+a 0+a (3*q+1)+a (3*q+5) ≤ 8*q+34 := by
  dsimp
  let a := fun i => score (fun _=>1) (s i) (List.range 7)
  have hs : ∀ i, a i ≤ 4 := fun i => cycle7_cap (s i) (single_row_cluster _ e7 s i hc)
  have ht : ∀ i, a i + a (i+1) + a (i+2) ≤ 8 := by
    intro i
    exact cyclic_three_layer_bound _ e7 e7refl s (by omega) hc
      (fun _=>1) (List.range 7) 4 cycle7_cap i
  have w0 : a (3*q+9) = a 0 := by simp [a,wrap0]
  have w1 : a (3*q+10) = a 1 := by simp [a,wrap1]
  exact general_dual_upper a q hs ht w0 w1

def eN (n i j : Nat) : Bool :=
  decide (i%n=j%n ∨ (i+1)%n=j%n ∨ (j+1)%n=i%n)

theorem eN_iff (n i j : Nat) : eN n i j=true ↔ cycleNear n i j := by
  simp [eN,cycleNear]

theorem factor_three_bound (n : Nat) (hn : n≥4)
    (p : Nat → Bool) (hc : Cluster (eN n) p) (i : Nat) :
    bit (p i)+bit (p (i+1))+bit (p (i+2))≤2 := by
  apply noRun3_bit
  intro ⟨h0,h1,h2⟩
  have h01 : eN n i (i+1)=true := (eN_iff _ _ _).mpr (Or.inr (Or.inl rfl))
  have h12 : eN n (i+1) (i+2)=true := (eN_iff _ _ _).mpr (Or.inr (Or.inl rfl))
  have h02 := hc i (i+1) (i+2) h0 h1 h2 h01 h12
  exact cycle_near_02_false n i hn ((eN_iff _ _ _).mp h02)

theorem cycle_weighted_factor_upper (p : Nat → Bool) (q : Nat)
    (hc : Cluster (eN (3*q+9)) p)
    (wrap0 : p (3*q+9)=p 0) (wrap1 : p (3*q+10)=p 1) :
    let a := fun i => bit (p i)
    rsum a (3*q+9)+a 0+a (3*q+1)+a (3*q+5) ≤ 2*q+8 := by
  dsimp
  apply general_factor_upper
  · intro i; cases p i <;> simp [bit]
  · exact factor_three_bound _ (by omega) p hc
  · simp [wrap0]
  · simp [wrap1]

#print axioms cycle_weighted_factor_upper
#print axioms cycle7_cap
#print axioms cycle7_weighted_family_upper
end GraphDual

