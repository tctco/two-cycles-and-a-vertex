import Std
namespace WeightedCycleDual

def rsum (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rsum a n + a n

-- Two interlaced packings of q consecutive triples.
theorem gap_bound (a : Nat → Nat) (q : Nat)
    (triple : ∀ i, a i + a (i+1) + a (i+2) ≤ 8) :
    2 * rsum a (3*q+2) ≤
      16*q + a 0 + a 1 + a (3*q) + a (3*q+1) := by
  induction q with
  | zero => simp [rsum]; omega
  | succ q ih =>
    have t1 := triple (3*q)
    have t2 := triple (3*q+2)
    have h : 3*(q+1)+2 = (3*q+2)+3 := by omega
    rw [h]
    have hsum : rsum a ((3*q+2)+3) =
        rsum a (3*q+2) + a (3*q+2) + a (3*q+3) + a (3*q+4) := by
      rfl
    rw [hsum]
    have e1 : 3*(q+1) = 3*q+3 := by omega
    have e2 : 3*(q+1)+1 = 3*q+4 := by omega
    rw [e2,e1]
    have e3 : 3*q+2+1 = 3*q+3 := by omega
    have e4 : 3*q+2+2 = 3*q+4 := by omega
    rw [e3,e4] at t2
    omega

theorem general_dual_upper (a : Nat → Nat) (q : Nat)
    (single : ∀ i, a i ≤ 4)
    (triple : ∀ i, a i + a (i+1) + a (i+2) ≤ 8)
    (wrap0 : a (3*q+9) = a 0) (wrap1 : a (3*q+10) = a 1) :
    rsum a (3*q+9) + a 0 + a (3*q+1) + a (3*q+5) ≤ 8*q+34 := by
  have g := gap_bound a q triple
  have t1 := triple (3*q+1)
  have t2 := triple (3*q+3)
  have t3 := triple (3*q+5)
  have t4 := triple (3*q+7)
  have t5 := triple (3*q)
  have t6 := triple (3*q+4)
  have t7 := triple (3*q+8)
  have s0 := single 0
  have s1 := single (3*q+1)
  have s2 := single (3*q+5)
  have hsum : rsum a (3*q+9) = rsum a (3*q+2) +
    a (3*q+2) + a (3*q+3) + a (3*q+4) + a (3*q+5) +
    a (3*q+6) + a (3*q+7) + a (3*q+8) := by rfl
  rw [hsum]
  have e12 : 3*q+1+1 = 3*q+2 := by omega
  have e13 : 3*q+1+2 = 3*q+3 := by omega
  have e34 : 3*q+3+1 = 3*q+4 := by omega
  have e35 : 3*q+3+2 = 3*q+5 := by omega
  have e56 : 3*q+5+1 = 3*q+6 := by omega
  have e57 : 3*q+5+2 = 3*q+7 := by omega
  have e78 : 3*q+7+1 = 3*q+8 := by omega
  have e79 : 3*q+7+2 = 3*q+9 := by omega
  have e45 : 3*q+4+1 = 3*q+5 := by omega
  have e46 : 3*q+4+2 = 3*q+6 := by omega
  have e89 : 3*q+8+1 = 3*q+9 := by omega
  have e810 : 3*q+8+2 = 3*q+10 := by omega
  rw [e12,e13] at t1
  rw [e34,e35] at t2
  rw [e56,e57] at t3
  rw [e78,e79,wrap0] at t4
  rw [e45,e46] at t6
  rw [e89,e810,wrap0,wrap1] at t7
  omega

-- Specialize the same certificate to a binary factor. The
-- half-integral fractional bound rounds down to the exact integer bound.
theorem rsum_scale (a : Nat → Nat) (n : Nat) :
    rsum (fun i => 4*a i) n = 4 * rsum a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rsum,ih]; omega

theorem general_factor_upper (a : Nat → Nat) (q : Nat)
    (single : ∀ i, a i ≤ 1)
    (triple : ∀ i, a i + a (i+1) + a (i+2) ≤ 2)
    (wrap0 : a (3*q+9) = a 0) (wrap1 : a (3*q+10) = a 1) :
    rsum a (3*q+9) + a 0 + a (3*q+1) + a (3*q+5) ≤ 2*q+8 := by
  have h := general_dual_upper (fun i => 4*a i) q
    (by intro i; change 4*a i ≤ 4; have h := single i; omega)
    (by intro i; change 4*a i + 4*a (i+1) + 4*a (i+2) ≤ 8; have h := triple i; omega)
    (by simp [wrap0]) (by simp [wrap1])
  rw [rsum_scale] at h
  dsimp at h
  omega

def residue (i : Nat) : Nat := if i % 3 = 2 then 0 else 1

theorem residue_triple (i : Nat) :
    residue i + residue (i+1) + residue (i+2) = 2 := by
  unfold residue
  split <;> split <;> split <;> omega

theorem residue_count (r : Nat) : rsum residue (3*r) = 2*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h : 3*(r+1)=3*r+3 := by omega
    rw [h]
    have hs : rsum residue (3*r+3) =
        rsum residue (3*r) + residue (3*r) + residue (3*r+1) + residue (3*r+2) := by rfl
    rw [hs,ih]
    have ht := residue_triple (3*r)
    omega

theorem general_factor_attained (q : Nat) :
    rsum residue (3*q+9) + residue 0 + residue (3*q+1) +
      residue (3*q+5) = 2*q+8 ∧
    (∀ i, residue i ≤ 1) ∧
    (∀ i, residue i + residue (i+1) + residue (i+2) ≤ 2) ∧
    residue (3*q+9) = residue 0 ∧ residue (3*q+10) = residue 1 := by
  have e : 3*q+9 = 3*(q+3) := by omega
  have hc : rsum residue (3*q+9) = 2*(q+3) := by rw [e,residue_count]
  constructor
  · rw [hc]
    unfold residue
    split <;> split <;> split <;> omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; unfold residue; split <;> omega
    · intro i; have h := residue_triple i; omega
    · unfold residue; split <;> split <;> omega
    · unfold residue; split <;> split <;> omega

#print axioms general_factor_upper
#print axioms general_factor_attained
#print axioms gap_bound
#print axioms general_dual_upper
end WeightedCycleDual

