import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Finite algebraic and trigonometric core of the sharp central-symmetry bound.
The support-function geometry, approximation, and integration argument are in the paper. -/
namespace SharpSymmetry

-- Pairing opposite directions gives the universal lower bound for distance to a symmetric body.
theorem pair_bound (p q d : ℝ) (hp : |p| ≤ d) (hq : |q| ≤ d) :
    |(p - q) / 2| ≤ d := by
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := abs_sub p q
  linarith

-- Conversely the even part of the support function attains the residual in each antipodal pair.
theorem pair_attains (g : ℝ) : max |g| |(-g)| = |g| := by simp

-- Three balanced positive contacts exclude a strictly better uniform translation.
theorem balanced_contacts (a b c d x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hbal : a*x + b*y + c*z = 0) :
    d ≤ max (d-x) (max (d-y) (d-z)) := by
  let m := max (d-x) (max (d-y) (d-z))
  have h1 : d-x ≤ m := le_max_left _ _
  have h2 : d-y ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : d-z ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have h1' := mul_le_mul_of_nonneg_left h1 ha
  have h2' := mul_le_mul_of_nonneg_left h2 hb
  have h3' := mul_le_mul_of_nonneg_left h3 hc
  change d ≤ m
  calc
    d = a*(d-x)+b*(d-y)+c*(d-z) := by linear_combination -d*hs+hbal
    _ ≤ a*m+b*m+c*m := by linarith
    _ = m := by linear_combination m*hs

-- Alternation: positive directions at 0, A, A+B with all successive gaps < pi.
-- The six interleaved gaps consist of pi-C, pi-B, pi-A twice.
theorem contact_gap_order (A B C π : ℝ)
    (hA' : A < π) (hB' : B < π) (hC' : C < π)
    (hs : A+B+C = 2*π) :
    0 < A+B-π ∧ A+B-π < A ∧ A < π ∧ π < A+B ∧
      A+B < A+π ∧ A+π < 2*π ∧
      (A+B-π = π-C) ∧ (A-(A+B-π) = π-B) ∧
      (π-A)+(π-B)+(π-C)=π := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · exact hA'
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

-- Integral cross terms vanish by antipodal parity. This is the pointwise cancellation.
theorem parity_cancel (e g ep gp : ℝ) :
    ((e+g)^2-(ep+gp)^2)+((e-g)^2-(ep-gp)^2) =
      2*(e^2-ep^2)+2*(g^2-gp^2) := by ring

-- Picone identity for a positive solution of p''+p=0: q=p'/p and q'=-1-q².
-- The final parenthesis below integrates to [q*w²] at the endpoints.
theorem picone_pointwise (w wp q qp : ℝ) (hq : qp = -1-q^2) :
    wp^2-w^2 = (wp-q*w)^2+(qp*w^2+2*q*w*wp) := by rw [hq]; ring

-- If y''+y=0, the cross term is the derivative of y' w.
theorem cross_term (y yp ypp w wp : ℝ) (h : ypp = -y) :
    yp*wp-y*w = ypp*w+yp*wp := by rw [h]; ring

-- For the interpolating sine arc, [y*y'] at the two ends gives 2 d² cot(l/2).
theorem endpoint_energy (d s c : ℝ) :
    (-d)*(-d*c/s)-d*(-d*c/s) = 2*d^2*(c/s) := by ring

-- Derive the trigonometric identity for positive half gaps summing to pi/2.
theorem cot_product (a b c : ℝ) (hs : a+b+c = Real.pi/2)
    (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) (hc : Real.sin c ≠ 0) :
    (Real.cos a / Real.sin a) * (Real.cos b / Real.sin b) * (Real.cos c / Real.sin c) =
      Real.cos a / Real.sin a + Real.cos b / Real.sin b + Real.cos c / Real.sin c := by
  have h : Real.cos (a+b+c) = 0 := by rw [hs, Real.cos_pi_div_two]
  rw [Real.cos_add, Real.cos_add, Real.sin_add] at h
  field_simp [ha,hb,hc]
  linear_combination h

-- A sum-of-squares proof of the required AM--GM inequality.
theorem amgm_identity (x y z : ℝ) :
    4*(x+y+z)^3-108*x*y*z =
      (x+y-2*z)^2*(4*(x+y)+z)+27*z*(x-y)^2 := by ring

theorem sum_cubed_ge (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  have h₁ : 0 ≤ (x+y-2*z)^2*(4*(x+y)+z) := by positivity
  have h₂ : 0 ≤ 27*z*(x-y)^2 := by positivity
  have h := amgm_identity x y z
  linarith

theorem cot_sum_bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x*y*z = x+y+z) : 3 * Real.sqrt 3 ≤ x+y+z := by
  have hs : 0 < x+y+z := by positivity
  have h := sum_cubed_ge x y z hx hy hz
  have hcub : 27*(x+y+z) ≤ (x+y+z)^3 := by linarith
  have hsq : 27 ≤ (x+y+z)^2 := by
    by_contra! hbad
    have hneg := mul_neg_of_pos_of_neg hs (sub_neg.mpr hbad)
    nlinarith
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hrootnonneg := Real.sqrt_nonneg (3:ℝ)
  nlinarith [sq_nonneg (x+y+z-3*Real.sqrt 3)]

-- Equality forces equal positive cotangents.
theorem cot_sum_equality (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x*y*z=x+y+z) (heq : x+y+z=3*Real.sqrt 3) : x=y ∧ y=z := by
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hcub : (x+y+z)^3=27*(x+y+z) := by rw [heq]; linear_combination 27*Real.sqrt 3*hroot
  have h₁ : 0 ≤ (x+y-2*z)^2*(4*(x+y)+z) := by positivity
  have h₂ : 0 ≤ 27*z*(x-y)^2 := by positivity
  have hzero : (x+y-2*z)^2*(4*(x+y)+z)+27*z*(x-y)^2=0 := by
    linear_combination -(amgm_identity x y z)+4*hcub-108*hprod
  have hz1 : (x+y-2*z)^2*(4*(x+y)+z)=0 := by linarith
  have hz2 : 27*z*(x-y)^2=0 := by linarith
  have hpos : 0 < 4*(x+y)+z := by positivity
  have hpos2 : 0 < 27*z := by positivity
  have ha := (mul_eq_zero.mp hz1).resolve_right (ne_of_gt hpos)
  have hb := (mul_eq_zero.mp hz2).resolve_left (ne_of_gt hpos2)
  have ha' : x+y-2*z=0 := by nlinarith
  have hb' : x-y=0 := by nlinarith
  exact ⟨by linarith, by linarith⟩

-- Assemble the paired interval-energy lower bound.
theorem sharp_energy (d x y z E : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x*y*z=x+y+z) (hE : 4*d^2*(x+y+z) ≤ E) :
    12*Real.sqrt 3*d^2 ≤ E := by
  have h := cot_sum_bound x y z hx hy hz hprod
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*d^2 by positivity)
  linarith

-- Circumradius R gives asymmetry R/4 and the equilateral-triangle deficit.
theorem equilateral_sharp (R : ℝ) :
    (3*Real.sqrt 3*R^2/4) = 12*Real.sqrt 3*(R/4)^2 := by ring

theorem area_stability (E A C d : ℝ) (hE : E=2*(C-A)) (h : 12*Real.sqrt 3*d^2 ≤ E) :
    6*Real.sqrt 3*d^2 ≤ C-A := by linarith

#print axioms pair_bound
#print axioms pair_attains
#print axioms balanced_contacts
#print axioms contact_gap_order
#print axioms parity_cancel
#print axioms picone_pointwise
#print axioms cross_term
#print axioms endpoint_energy
#print axioms cot_product
#print axioms sum_cubed_ge
#print axioms cot_sum_bound
#print axioms cot_sum_equality
#print axioms sharp_energy
#print axioms equilateral_sharp
#print axioms area_stability
end SharpSymmetry
