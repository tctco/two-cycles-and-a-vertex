import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Spectral and scalar core of the adjacent-side polygon inequality.
The discrete Fourier expansion of the polygon is proved in the accompanying note;
this module checks the inequalities for its real mode weights. -/

open Real
open scoped BigOperators
namespace Adjacent

theorem mode_identity (t x : ℝ) (hc : cos t ≠ 0) :
    4 * sin x ^ 2 - 4 * tan t * sin x * cos x =
      4 * sin x * sin (x-t) / cos t := by
  rw [tan_eq_sin_div_cos, sin_sub]
  field_simp
  ring

theorem mode_nonneg (t x : ℝ)
    (hc : 0 < cos t) (hx : 0 ≤ sin x) (hy : 0 ≤ sin (x-t)) :
    0 ≤ 4 * sin x ^ 2 - 4 * tan t * sin x * cos x := by
  rw [mode_identity t x hc.ne']
  positivity

theorem mode_rotated (t x : ℝ) (hc : cos t ≠ 0) :
    16 * sin x ^ 2 * sin (x-t) ^ 2 =
      (4 * cos t * sin x * sin (x-t)) *
        (4 * sin x ^ 2 - 4 * tan t * sin x * cos x) := by
  rw [mode_identity t x hc]
  field_simp
  ring

theorem product_identity (t x : ℝ) :
    2 * sin x * sin (x-t) = cos t - cos (2*x-t) := by
  have h : 2*x-t = x+(x-t) := by ring
  have h' : t = x-(x-t) := by ring
  rw [h, cos_add, h', cos_sub]
  ring

theorem product_odd_bound (t x : ℝ) :
    2 * sin x * sin (x-t) ≤ 1 + cos t := by
  rw [product_identity]
  linarith [neg_one_le_cos (2*x-t)]

theorem product_even_bound (t x : ℝ)
    (h : -cos t ≤ cos (2*x-t)) :
    sin x * sin (x-t) ≤ cos t := by
  linarith [product_identity t x]

theorem even_angle_control (t y : ℝ)
    (ht : 0 ≤ t) (hy : t ≤ |y|) (hyp : |y| ≤ π) :
    -cos t ≤ cos (π+y) := by
  have hcos : cos |y| ≤ cos t :=
    Real.strictAntiOn_cos.antitoneOn ⟨ht, le_trans hy hyp⟩
      ⟨abs_nonneg y, hyp⟩ hy
  rw [cos_add, cos_pi, sin_pi, zero_mul, sub_zero, neg_one_mul]
  rw [Real.cos_abs] at hcos
  linarith

theorem even_index_product (m k : ℕ) (hm : 2 ≤ m)
    (hk : 1 ≤ k) (hkm : k < 2*m) :
    let t := π / (2*(m:ℝ))
    sin ((k:ℝ)*t) * sin ((k:ℝ)*t-t) ≤ cos t := by
  dsimp only
  let t := π / (2*(m:ℝ))
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 < t := by dsimp [t]; positivity
  have heq : 2*(m:ℝ)*t = π := by
    dsimp [t]
    field_simp
  have hkR : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hkR' : (k:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show k ≤ 2*m by omega)
  let a : ℝ := 2*(k:ℝ)-1-2*(m:ℝ)
  let y := a*t
  have hlo : 1 ≤ |a| := by
    by_cases h : k ≤ m
    · have hR : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (show a ≤ 0 by dsimp [a]; linarith)]
      dsimp [a]
      linarith
    · have hR : (m:ℝ)+1 ≤ (k:ℝ) := by
        exact_mod_cast (show m+1 ≤ k by omega)
      rw [abs_of_nonneg (show 0 ≤ a by dsimp [a]; linarith)]
      dsimp [a]
      linarith
  have hhi : |a| ≤ 2*(m:ℝ) := by
    rw [abs_le]
    constructor <;> dsimp [a] <;> linarith
  have hy : t ≤ |y| := by
    dsimp [y]
    rw [abs_mul, abs_of_pos ht]
    nlinarith [mul_le_mul_of_nonneg_right hlo ht.le]
  have hyp : |y| ≤ π := by
    dsimp [y]
    rw [abs_mul, abs_of_pos ht, ← heq]
    exact mul_le_mul_of_nonneg_right hhi ht.le
  have hcos := even_angle_control t y ht.le hy hyp
  have hangle : π+y = 2*((k:ℝ)*t)-t := by
    dsimp [y, a]
    rw [← heq]
    ring
  rw [hangle] at hcos
  exact product_even_bound t ((k:ℝ)*t) hcos

theorem weighted_sum_comparison {ι : Type*} [Fintype ι]
    (w D E : ι → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, E i ≤ M * D i) :
    ∑ i, w i * E i ≤ M * (∑ i, w i * D i) := by
  calc
    ∑ i, w i * E i ≤ ∑ i, w i * (M * D i) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
    _ = ∑ i, M * (w i * D i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = M * (∑ i, w i * D i) := by rw [Finset.mul_sum]

theorem spectral_bound {ι : Type*} [Fintype ι]
    (t M : ℝ) (x w : ι → ℝ) (hc : 0 < cos t)
    (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ sin (x i)) (hy : ∀ i, 0 ≤ sin (x i - t))
    (hM : ∀ i, 4 * cos t * sin (x i) * sin (x i-t) ≤ M) :
    (∑ i, w i * (16 * sin (x i) ^ 2 * sin (x i-t) ^ 2)) ≤
      M * (∑ i, w i * (4 * sin (x i) ^ 2 -
        4 * tan t * sin (x i) * cos (x i))) := by
  apply weighted_sum_comparison _ _ _ _ hw
  intro i
  rw [mode_rotated t (x i) hc.ne']
  exact mul_le_mul_of_nonneg_right (hM i) (mode_nonneg t (x i) hc (hx i) (hy i))

theorem reverse_triangle_squared (a b x y u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha2 : a^2=x^2+y^2) (hb2 : b^2=u^2+v^2) :
    (a-b)^2 ≤ (x-u)^2+(y-v)^2 := by
  have hsq : (a*b)^2 = (x*u+y*v)^2+(x*v-y*u)^2 := by
    rw [mul_pow, ha2, hb2]
    ring
  have hdot : x*u+y*v ≤ a*b := by
    by_contra! h
    have hab := mul_nonneg ha hb
    have hp := mul_pos (sub_pos.mpr h) (show 0 < x*u+y*v+a*b by linarith)
    nlinarith [sq_nonneg (x*v-y*u)]
  nlinarith

theorem even_spectral {ι : Type*} [Fintype ι] (m : ℕ) (hm : 2 ≤ m)
    (k : ι → ℕ) (w : ι → ℝ)
    (hk : ∀ i, 1 ≤ k i) (hkm : ∀ i, k i < 2*m)
    (hw : ∀ i, 0 ≤ w i) :
    let t := π / (2*(m:ℝ))
    (∑ i, w i * (16 * sin ((k i:ℝ)*t)^2 * sin ((k i:ℝ)*t-t)^2)) ≤
      (4 * cos t^2) * (∑ i, w i * (4 * sin ((k i:ℝ)*t)^2 -
        4*tan t*sin ((k i:ℝ)*t)*cos ((k i:ℝ)*t))) := by
  dsimp only
  let t := π / (2*(m:ℝ))
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < t := by dsimp [t]; positivity
  have heq : 2*(m:ℝ)*t = π := by
    dsimp [t]
    field_simp
  have ht₂ : t < π/2 := by nlinarith
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht₂⟩
  have hkR : ∀ i, (1:ℝ) ≤ k i := fun i => by exact_mod_cast hk i
  have hkR' : ∀ i, (k i:ℝ) ≤ 2*(m:ℝ) := fun i => by
    exact_mod_cast (Nat.le_of_lt (hkm i))
  have hlo (i : ι) : 0 ≤ (k i:ℝ)*t-t := by nlinarith [hkR i]
  have hhi (i : ι) : (k i:ℝ)*t ≤ π := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (hkR' i) ht.le
  apply spectral_bound t (4*cos t^2) (fun i => (k i:ℝ)*t) w hc hw
  · intro i
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hlo i]) (hhi i)
  · intro i
    exact sin_nonneg_of_nonneg_of_le_pi (hlo i) (by linarith [hhi i])
  · intro i
    have h := even_index_product m (k i) hm (hk i) (hkm i)
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*cos t by positivity)]

theorem odd_spectral {ι : Type*} [Fintype ι] (t : ℝ) (x w : ι → ℝ)
    (hc : 0 < cos t) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ sin (x i)) (hy : ∀ i, 0 ≤ sin (x i-t)) :
    (∑ i, w i * (16*sin (x i)^2*sin (x i-t)^2)) ≤
      (2*cos t*(1+cos t)) * (∑ i, w i * (4*sin (x i)^2 -
        4*tan t*sin (x i)*cos (x i))) := by
  apply spectral_bound t _ x w hc hw hx hy
  intro i
  have h := product_odd_bound t (x i)
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*cos t by positivity)]

theorem pentagon_factor (c : ℝ) (_hc : 0 ≤ c)
    (h : 4*c^2 - 2*c - 1 = 0) :
    2*c*(1+c) < 3 := by
  have h' : c < 5/6 := by
    by_contra! hcontra
    have := mul_nonneg (sub_nonneg.mpr hcontra) (show 0 ≤ 4*c + 4*(5/6:ℝ)-2 by linarith)
    nlinarith
  nlinarith

theorem pentagon_cos_relation (c : ℝ) (h0 : 0 < c)
    (h : 4*c^3 - 3*c = -(2*c^2-1)) :
    4*c^2 - 2*c - 1 = 0 := by
  have hp : (c+1)*(4*c^2-2*c-1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with he | he
  · linarith
  · exact he

theorem pentagon_multiplier :
    2 * cos (π/5) * (1+cos (π/5)) < 3 := by
  apply pentagon_factor
  · exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).le
  · exact quadratic_root_cos_pi_div_five

theorem quadrilateral_multiplier :
    4 * cos (π/4)^2 = 2 := by
  rw [cos_pi_div_four]
  have h := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith

theorem large_n_multiplier (n : ℕ) (hn : 6 ≤ n) :
    4 * cos (π/(n:ℝ))^2 < (n:ℝ)-2 ∧
    2 * cos (π/(n:ℝ)) * (1+cos (π/(n:ℝ))) < (n:ℝ)-2 := by
  have hnR : (6:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < π/(n:ℝ) := by positivity
  have ht2 : π/(n:ℝ) < π/2 := by
    apply (div_lt_iff₀ (show 0 < (n:ℝ) by linarith)).2
    nlinarith [pi_pos]
  have hc : 0 < cos (π/(n:ℝ)) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht2⟩
  have hlt : cos (π/(n:ℝ)) < 1 := by
    have := Real.strictAntiOn_cos ⟨by norm_num, pi_pos.le⟩
      ⟨ht.le, by linarith [pi_pos]⟩ ht
    simpa using this
  have hprod := mul_pos (sub_pos.mpr hlt) (show 0 < cos (π/(n:ℝ)) + 1 by linarith)
  constructor <;> nlinarith

theorem triangle_core (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (A : ℝ) (hA : 0 ≤ A) (hHeron : A^2 = x*y*z*(x+y+z)) :
    4 * sqrt 3 * A ≤
    (x+y)^2+(y+z)^2+(z+x)^2-
      (((x+y)-(y+z))^2+((y+z)-(z+x))^2+((z+x)-(x+y))^2) := by
  have hSq : (x*y+y*z+z*x)^2 ≥ 3*A^2 := by
    rw [hHeron]
    nlinarith [sq_nonneg (x*y-y*z), sq_nonneg (y*z-z*x), sq_nonneg (z*x-x*y)]
  have hs : (sqrt 3)^2 = (3:ℝ) := sq_sqrt (by norm_num)
  have hnon : 0 ≤ sqrt 3 * A := mul_nonneg (sqrt_nonneg _) hA
  have hnon₂ : 0 ≤ x*y+y*z+z*x := by positivity
  have hq : sqrt 3 * A ≤ x*y+y*z+z*x := by
    by_contra! hc
    have hprod := mul_pos (sub_pos.mpr hc)
      (show 0 < sqrt 3 * A + (x*y+y*z+z*x) by linarith)
    have hrootSq : (sqrt 3 * A)^2 = 3*A^2 := by rw [mul_pow, hs]
    nlinarith [hrootSq]
  linarith

theorem alternating_core (s c u v : ℝ) (h : s^2+c^2=1) :
    (s*u+c*v)^2+(s*u-c*v)^2-2*s^2*(u^2-v^2) = 2*v^2 := by
  nlinarith [congrArg (fun x : ℝ => x*v^2) h]

end Adjacent
#print axioms Adjacent.mode_identity
#print axioms Adjacent.mode_nonneg
#print axioms Adjacent.mode_rotated
#print axioms Adjacent.product_identity
#print axioms Adjacent.product_odd_bound
#print axioms Adjacent.product_even_bound
#print axioms Adjacent.even_angle_control
#print axioms Adjacent.even_index_product
#print axioms Adjacent.weighted_sum_comparison
#print axioms Adjacent.spectral_bound
#print axioms Adjacent.reverse_triangle_squared
#print axioms Adjacent.even_spectral
#print axioms Adjacent.odd_spectral
#print axioms Adjacent.pentagon_factor
#print axioms Adjacent.pentagon_cos_relation
#print axioms Adjacent.pentagon_multiplier
#print axioms Adjacent.quadrilateral_multiplier
#print axioms Adjacent.large_n_multiplier
#print axioms Adjacent.triangle_core
#print axioms Adjacent.alternating_core
