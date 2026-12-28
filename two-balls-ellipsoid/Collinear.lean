import Mathlib.Tactic
import Mathlib.Data.Real.Basic

namespace CollinearBalls

-- Three-contact Lagrange weights: all three required moments.
theorem lagrange_moments (x y z t : ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let a := (t+y*z)/((x-y)*(x-z))
    let b := (t+x*z)/((y-x)*(y-z))
    let c := (t+x*y)/((z-x)*(z-y))
    a+b+c = 1 ∧ a*x+b*y+c*z = 0 ∧ a*x^2+b*y^2+c*z^2 = t := by
  dsimp only
  have hxy' : x-y ≠ 0 := sub_ne_zero.mpr hxy
  have hxz' : x-z ≠ 0 := sub_ne_zero.mpr hxz
  have hyz' : y-z ≠ 0 := sub_ne_zero.mpr hyz
  have hyx' : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hzx' : z-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
  have hzy' : z-y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyz)
  constructor
  · field_simp [hxy',hxz',hyz',hyx',hzx',hzy'] <;> ring
  constructor
  · field_simp [hxy',hxz',hyz',hyx',hzx',hzy'] <;> ring
  · field_simp [hxy',hxz',hyz',hyx',hzx',hzy'] <;> ring

-- Two opposite contacts must have product −t.
theorem two_contact_product (x y u v t : ℝ)
    (hs : u+v=1) (hm : u*x+v*y=0) (hq : u*x^2+v*y^2=t) :
    x*y = -t := by
  linear_combination -(x*y)*hs + (x+y)*hm - hq

-- The two-tip / zero-latitude example needs three distinct abscissae.
theorem sharp_no_pair (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (x y u v : ℝ)
    (hx : x = -1 ∨ x=0 ∨ x=1) (hy : y = -1 ∨ y=0 ∨ y=1)
    (hs : u+v=1) (hm : u*x+v*y=0) (hq : u*x^2+v*y^2=t) :
    False := by
  have p := two_contact_product x y u v t hs hm hq
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num at p <;> linarith

theorem sharp_three (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    0 < t/2 ∧ 0 < 1-t ∧
    t/2 + (1-t) + t/2 = 1 ∧
    (t/2)*(-1) + (1-t)*0 + (t/2)*1 = 0 ∧
    (t/2)*(-1)^2 + (1-t)*0^2 + (t/2)*1^2 = t := by
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · ring
  constructor <;> ring

-- Squared transverse axis eliminates the two-endpoint / one-latitude equation.
theorem eel_quadratic (a B r h : ℝ)
    (he : h^2*B = (a^2-B)*(B-r^2)) :
    B^2-(a^2+r^2-h^2)*B+a^2*r^2=0 := by
  linear_combination he

-- The sign convention for differences of squared offsets.
theorem offsets (a D F : ℝ) :
    (a-D)^2-(a-F)^2=(F-D)*(2*a-D-F) := by ring

-- One endpoint plus two latitudes: eliminate B and k.
theorem ell_elimination (a D F r R k B : ℝ)
    (hr : r^2=B-k*(a-D)^2)
    (hR : R^2=B-k*(a-F)^2)
    (hB : B*(1+k)=k*a^2) :
    let d := R^2-r^2
    let L := (F-D)*(2*a-D-F)
    d*L*(2*a*D-D^2)-d^2*(a-D)^2-r^2*L*(L+d)=0 := by
  dsimp only
  have hd : R^2-r^2=k*((F-D)*(2*a-D-F)) := by
    linear_combination hR-hr
  rw [hd]
  have h' : k*(2*a*D-D^2)-k^2*(a-D)^2-r^2*(1+k)=0 := by
    linear_combination -hB-(1+k)*hr
  linear_combination ((F-D)*(2*a-D-F))^2*h'

theorem equal_radii_center (a D F k : ℝ) (hDF : D ≠ F) (hk : k ≠ 0)
    (h : k*((a-D)^2-(a-F)^2)=0) :
    a=(D+F)/2 := by
  rw [offsets] at h
  have hh := (mul_eq_zero.mp h).resolve_left hk
  have hh' := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm hDF))
  linarith

-- The ELL polynomial is not identically zero for unequal radii, distinct centers.
theorem ell_poly_nonzero_at_midpoint (D F r d : ℝ)
    (hDF : D ≠ F) (hd : d ≠ 0) :
    let a := (D+F)/2
    let L := (F-D)*(2*a-D-F)
    d*L*(2*a*D-D^2)-d^2*(a-D)^2-r^2*L*(L+d) < 0 := by
  dsimp only
  have hL : (F-D)*(2*((D+F)/2)-D-F)=0 := by ring
  rw [hL]
  have h1 : 0 < d^2 := sq_pos_of_ne_zero hd
  have h2 : 0 < ((D+F)/2-D)^2 := by
    apply sq_pos_of_ne_zero
    intro he
    apply hDF
    linarith
  nlinarith [mul_pos h1 h2]

-- The explicit sharp three-ball example: axial endpoints and a central latitude.
theorem sharp_end_quadratic (s : ℝ) :
    1-((2+s/4)/(9/4))^2-(1/4)^2*(1-s^2) =
    (1-s)*(65*(1-s)+126)/1296 := by ring

theorem sharp_end_containment (s : ℝ) (hs : s ≤ 1) :
    ((2+s/4)/(9/4))^2+(1/4)^2*(1-s^2) ≤ 1 := by
  have h := sharp_end_quadratic s
  have h1 : 0 ≤ 1-s := by linarith
  have h2 : 0 ≤ 65*(1-s)+126 := by linarith
  have hp := mul_nonneg h1 h2
  linarith

theorem sharp_end_unique_contact (s : ℝ) (hs : s ≤ 1)
    (hc : ((2+s/4)/(9/4))^2+(1/4)^2*(1-s^2) = 1) :
    s=1 := by
  have h := sharp_end_quadratic s
  have h2 : 0 < 65*(1-s)+126 := by linarith
  have hp : (1-s)*(65*(1-s)+126)=0 := by linarith
  have hzero := (mul_eq_zero.mp hp).resolve_right (ne_of_gt h2)
  linarith

theorem sharp_center_unique_contact (s : ℝ)
    (hc : (s/(9/4))^2+(1-s^2)=1) : s=0 := by
  have hs : s^2=0 := by nlinarith
  exact sq_eq_zero_iff.mp hs

#print axioms lagrange_moments
#print axioms two_contact_product
#print axioms sharp_no_pair
#print axioms sharp_three
#print axioms eel_quadratic
#print axioms offsets
#print axioms ell_elimination
#print axioms equal_radii_center
#print axioms ell_poly_nonzero_at_midpoint
#print axioms sharp_end_quadratic
#print axioms sharp_end_containment
#print axioms sharp_end_unique_contact
#print axioms sharp_center_unique_contact

end CollinearBalls
