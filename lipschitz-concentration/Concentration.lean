import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-! Algebraic and finite-order certificates. The continuous integration
and graph-coupling arguments remain mathematical proofs in the note. -/
namespace Concentration

noncomputable section

def cone (a L r : ℝ) : ℝ := max 0 (a-L*r)

theorem cone_nonneg (a L r : ℝ) : 0 ≤ cone a L r := le_max_left _ _

theorem no_return_below (a L x y vx vy : ℝ)
    (hy0 : 0 ≤ vy)
    (hstep : vx-vy ≤ L*(y-x)) (hx : cone a L x ≤ vx) :
    cone a L y ≤ vy := by
  unfold cone at *
  apply max_le hy0
  have hx' : a-L*x ≤ vx := le_trans (le_max_right _ _) hx
  linarith

theorem crossing_product (w k v c : ℝ)
    (hc : 0 ≤ c) (hv : 0 ≤ v)
    (h : (w ≤ k ∧ v ≤ c) ∨ (k ≤ w ∧ c ≤ v)) :
    0 ≤ (w-k)*(v^2-c^2) := by
  rcases h with ⟨hw, hv'⟩ | ⟨hw,hv'⟩
  · have h1 : w-k ≤ 0 := by linarith
    have h2 : v^2-c^2 ≤ 0 := by nlinarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have h1 : 0 ≤ w-k := by linarith
    have h2 : 0 ≤ v^2-c^2 := by nlinarith
    exact mul_nonneg h1 h2

theorem finite_weighted_gap {ι : Type*} (F : Finset ι) (W D : ι → ℝ)
    (k : ℝ) (hm : ∑ i ∈ F, D i = 0)
    (hsgn : ∀ i ∈ F, 0 ≤ (W i-k)*D i) :
    0 ≤ ∑ i ∈ F, W i * D i := by
  have h := Finset.sum_nonneg hsgn
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, mul_zero, sub_zero] at h
  exact h

theorem before_after_sum {ι : Type*} (F : Finset ι) (D : ι → ℝ)
    (I : ι → Bool) (hm : ∑ i ∈ F, D i = 0)
    (hsgn : ∀ i ∈ F, I i = false → 0 ≤ D i)
    : ∑ i ∈ F, (if I i then D i else 0) ≤ 0 := by
  have h : 0 ≤ ∑ i ∈ F, (if I i then 0 else D i) := by
    apply Finset.sum_nonneg
    intro i hi
    cases hI : I i
    · simp [hI, hsgn i hi hI]
    · simp [hI]
  have hsplit : (∑ i ∈ F, (if I i then D i else 0)) +
      (∑ i ∈ F, (if I i then 0 else D i)) = ∑ i ∈ F, D i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    cases I i <;> simp
  linarith

def var (s l : ℝ) := (1-s)*l^2+s*(1-l)^2

theorem var_bounds (s l : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    0 ≤ var s l ∧ var s l ≤ 1 := by
  unfold var
  constructor
  · have h0 : 0 ≤ 1-s := by linarith
    exact add_nonneg (mul_nonneg h0 (sq_nonneg _)) (mul_nonneg hs (sq_nonneg _))
  · have h1 : l^2 ≤ 1 := by nlinarith
    have h2 : (1-l)^2 ≤ 1 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-s by linarith)
    have h4 := mul_le_mul_of_nonneg_left h2 hs
    linarith

def mix (s x e : ℝ) := (1-s)*x^2+s*(x+e)^2

theorem mix_shift (s A e l : ℝ) :
    mix s (A-e*l) e - A^2 = 2*A*e*(s-l)+e^2*var s l := by
  unfold mix var
  ring

theorem outer_reduced (s t A B e l : ℝ)
    (ht : 0 ≤ t) (hst : t < s) (hs : s ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (he : 0 < e)
    (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hes : e < 2*B*(s-t))
    (hm : mix s (A-e*l) e + mix t (B-e*l) e = A^2+B^2) :
    mix t (B-e*l) e < B^2 := by
  by_contra hn
  push_neg at hn
  have hs0 : 0 ≤ s := by linarith
  have ht1 : t ≤ 1 := by linarith
  have vs := var_bounds s l hs0 hs hl hl'
  have vt := var_bounds t l ht ht1 hl hl'
  have houter := mix_shift t B e l
  have hinner := mix_shift s A e l
  have hbound := mul_le_mul_of_nonneg_left vt.2 (sq_nonneg e)
  have heq : 0 ≤ e*(2*B*(t-l)+e) := by nlinarith
  have hp : 0 ≤ 2*B*(t-l)+e := by
    exact nonneg_of_mul_nonneg_right heq he
  have hls : l < s := by
    by_contra hls
    push_neg at hls
    have hmul := mul_le_mul_of_nonneg_left (show t-l ≤ t-s by linarith) (show 0 ≤ 2*B by positivity)
    linarith
  have hsl : 0 < s-l := by linarith
  have hi : 0 < 2*A*e*(s-l) := by positivity
  have hv : 0 ≤ e^2*var s l := mul_nonneg (sq_nonneg _) vs.1
  have hpos : A^2 < mix s (A-e*l) e := by linarith
  linarith

theorem l1_outer_reduced (B e s t : ℝ) (he : 0 < e) (h : t < s) :
    (1-t)*(B-e*(s+t)/2)+t*(B-e*(s+t)/2+e) < B := by
  have hp : 0 < e*(s-t) := mul_pos he (sub_pos.mpr h)
  nlinarith

theorem large_height_mass (a t : ℝ) (h : a^2-a+1/3=t^2/2) :
    (2*a-1)^2=2*t^2-1/3 := by nlinarith

theorem small_cone_ratio (h g : ℝ) (hh : h ≠ 0) :
    (h^3/3)/(2*h^3/((g+2)*(g+3))) = (g+2)*(g+3)/6 := by
  field_simp [hh]
  ring

theorem path_four_witness :
    (3:ℝ)^2+2^2+1^2+0^2=14 ∧
    0^4*2^2+1^4*3^2+1^4*1^2+2^4*0^2=10 ∧
    ∀ a:ℝ, a^2+2*(a-1)^2+(a-2)^2=14 → 1+Real.sqrt 3=a →
      2*(a-1)^2+16*(a-2)^2>10 := by
  norm_num
  intro a hm ha
  have h3 : (Real.sqrt 3)^2 = 3 := by norm_num
  have hlt : Real.sqrt 3 < 7/4 := by
    have h0 := Real.sqrt_nonneg (3:ℝ)
    nlinarith
  rw [← ha]
  nlinarith

#print axioms no_return_below
#print axioms crossing_product
#print axioms finite_weighted_gap
#print axioms before_after_sum
#print axioms var_bounds
#print axioms mix_shift
#print axioms outer_reduced
#print axioms l1_outer_reduced
#print axioms large_height_mass
#print axioms small_cone_ratio
#print axioms path_four_witness

end
end Concentration
