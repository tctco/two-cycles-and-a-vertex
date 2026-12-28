import Mathlib.Tactic
import Mathlib.Data.Real.Basic

open scoped BigOperators
namespace Barrow

/-- Elementary bridge between the two Euclidean expressions. -/
theorem bridge (s k t a : ℝ) (ht : 0 ≤ t) (htk : t ≤ k)
    (hks : k ≤ s) (ha : a^2 = s^2 - k^2) :
    s - k + t ≤ Real.sqrt (a^2 + t^2) := by
  have hn : 0 ≤ s - k + t := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr htk) (sub_nonneg.mpr hks)
  have he : a^2 + t^2 - (s-k+t)^2 = 2*(k-t)*(s-k) := by rw [ha]; ring
  have hroot := Real.sq_sqrt (by positivity : 0 ≤ a^2 + t^2)
  have hnon := Real.sqrt_nonneg (a^2 + t^2)
  nlinarith [mul_nonneg (sub_nonneg.mpr htk) (sub_nonneg.mpr hks)]

/-- Nonnegative slack can be retained after aggregation, not just the conjectured bound. -/
theorem aggregate {ι : Type*} (I : Finset ι) (s k t a : ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (ht : ∀ i ∈ I, 0 ≤ t i) (htk : ∀ i ∈ I, t i ≤ k i)
    (hks : ∀ i ∈ I, k i ≤ s i)
    (ha : ∀ i ∈ I, a i^2 = s i^2 - k i^2) :
    c * (∑ i ∈ I, Real.sqrt (a i^2 + t i^2)) - ∑ i ∈ I, t i ≥
      (c * (∑ i ∈ I, s i) - ∑ i ∈ I, k i) +
      (1-c) * ((∑ i ∈ I, k i) - ∑ i ∈ I, t i) := by
  have h := Finset.sum_le_sum (s := I) (fun i hi =>
    bridge (s i) (k i) (t i) (a i) (ht i hi) (htk i hi) (hks i hi) (ha i hi))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  have hh := mul_le_mul_of_nonneg_left h hc
  linarith

theorem upper (s k t a : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (htk : t ≤ k) (ha : a^2 = s^2-k^2) :
    Real.sqrt (a^2+t^2) ≤ s := by
  have hroot := Real.sq_sqrt (by positivity : 0 ≤ a^2+t^2)
  have hnon := Real.sqrt_nonneg (a^2+t^2)
  nlinarith [mul_nonneg (sub_nonneg.mpr htk) (show 0 ≤ k+t by linarith)]

/-- If the root inequality is an equality and the spectral gap is nonnegative,
the individual gap terms must vanish. -/
theorem equality_gap (c S K T Q : ℝ) (hc : c < 1)
    (hs : K ≤ c*S) (ht : T ≤ K)
    (ha : c*Q - T ≥ (c*S-K)+(1-c)*(K-T)) (he : c*Q=T) :
    T=K ∧ K=c*S := by
  have h := mul_nonneg (show 0 ≤ 1-c by linarith) (sub_nonneg.mpr ht)
  have h2 : (1-c)*(K-T) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3|h3
  · linarith
  · constructor <;> linarith

/-- AM-GM comparison in the angle bisector formula. -/
theorem harmonic_le_geometric (u v g : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hg : 0 ≤ g) (he : g^2=u*v) :
    4*u*v/(u+v) ≤ 2*g := by
  have hsum : 0 < u+v := by positivity
  have hg2 : 2*g ≤ u+v := by
    nlinarith [sq_nonneg (u-v)]
  apply (div_le_iff₀ hsum).2
  nlinarith [mul_nonneg hg (sub_nonneg.mpr hg2)]

theorem harmonic_eq (u v g : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hg : 0 ≤ g) (he : g^2=u*v)
    (h : 4*u*v/(u+v) = 2*g) : u=v := by
  have hsum : 0 < u+v := by positivity
  have h' := (div_eq_iff (ne_of_gt hsum)).mp h
  have hgpos : 0 < g := by
    have := mul_pos hu hv
    by_contra! h0
    have : g=0 := by linarith
    rw [this] at he
    linarith
  have hh : g*(u+v-2*g)=0 := by nlinarith
  have hu' := (mul_eq_zero.mp hh).resolve_left (ne_of_gt hgpos)
  nlinarith [sq_nonneg (u-v)]

end Barrow
#print axioms Barrow.bridge
#print axioms Barrow.aggregate
#print axioms Barrow.upper
#print axioms Barrow.equality_gap
#print axioms Barrow.harmonic_le_geometric
#print axioms Barrow.harmonic_eq
