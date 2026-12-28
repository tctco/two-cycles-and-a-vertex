import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue

namespace QuantitativeSteinerLehmus
noncomputable section
set_option maxHeartbeats 1000000
def N (x : ℝ) : ℝ := (2*x+1)*(2*x^2+x+1)^2
def D (x : ℝ) : ℝ := 4*x*(x+1)^4
def P (x : ℝ) : ℝ := 10*x^3-x^2-4*x-1

theorem root_exists : ∃ r : ℝ, 3/4 ≤ r ∧ r ≤ 4/5 ∧ P r = 0 := by
  have hc : Continuous P := by unfold P; fun_prop
  have ht : (0:ℝ) ∈ Set.Icc (P (3/4)) (P (4/5)) := by
    constructor <;> norm_num [P]
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc (a := (3/4:ℝ)) (b := 4/5)
      (by norm_num) hc.continuousOn ht
  exact ⟨r, hr.1, hr.2, hroot⟩

theorem root_unique (r s : ℝ) (hr : 1/2 ≤ r) (hs : 1/2 ≤ s)
    (hpr : P r = 0) (hps : P s = 0) : r = s := by
  have h : 0 < 10*(r^2+r*s+s^2)-(r+s)-4 := by
    have h1 : 0 ≤ (r-1/2)*(r-1/2) := mul_self_nonneg _
    have h2 : 0 ≤ (s-1/2)*(s-1/2) := mul_self_nonneg _
    have h3 : 0 ≤ (r-1/2)*(s-1/2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hz : (r-s)*(10*(r^2+r*s+s^2)-(r+s)-4) = 0 := by
    unfold P at hpr hps
    linear_combination hpr - hps
  rcases mul_eq_zero.mp hz with h' | h'
  · linarith
  · linarith

theorem root_ratio_lt_one (r : ℝ) (hr : 3/4 ≤ r) (hr' : r ≤ 4/5) :
    N r < D r := by
  unfold N D
  have hp : 0 ≤ r^4*(1-r) := mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
  have h2 : (3/4:ℝ)^2 ≤ r^2 := by nlinarith [mul_nonneg (show 0 ≤ r-3/4 by linarith) (show 0 ≤ r+3/4 by linarith)]
  have h3 : 0 ≤ r^3 := pow_nonneg (by linarith) _
  nlinarith

theorem ratio_minimum (r x : ℝ) (hr : 3/4 ≤ r) (hr' : r ≤ 4/5)
    (hroot : P r = 0) (hx : 0 < x) : N r / D r ≤ N x / D x := by
  have rpos : 0 < r := by linarith
  have dpos : 0 < D r := by unfold D; positivity
  have dxpos : 0 < D x := by unfold D; positivity
  have hND := root_ratio_lt_one r hr hr'
  let a0 := D r/r^2
  let a1 := (4*D r-4*N r+2*r*a0)/r^2
  let a3 := 8*D r-4*N r
  let a2 := 12*D r-16*N r+2*r*a3
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have ha1 : 0 < a1 := by
    dsimp [a1]
    apply div_pos _ (by positivity)
    nlinarith [mul_pos rpos ha0]
  have ha3 : 0 < a3 := by dsimp [a3]; linarith
  have ha2 : 0 < a2 := by
    dsimp [a2]
    have hm : 0 ≤ (2*r-3/2)*a3 := mul_nonneg (by linarith) ha3.le
    have ha3e : a3 = 8*D r-4*N r := rfl
    nlinarith [ha3e, hm]
  have hfac : N x * D r - N r * D x =
      (x-r)^2*(a0+a1*x+a2*x^2+a3*x^3) := by
    have hident : N x * D r - N r * D x -
        (x-r)^2*(a0+a1*x+a2*x^2+a3*x^3) =
        4*(r+1)^3*(2*r^2+r+1)*(P r)*x^2*(x-r)/r^2 := by
      dsimp [a0,a1,a2,a3,N,D,P]
      field_simp [ne_of_gt rpos]
      ring
    rw [hroot] at hident
    simp at hident
    linarith
  apply (div_le_div_iff₀ dpos dxpos).2
  have hnum : 0 ≤ (x-r)^2*(a0+a1*x+a2*x^2+a3*x^3) := by positivity
  linarith

-- Radical bounds for the arithmetic mean of the two square roots.
theorem mean_bounds (k d gp gm : ℝ) (hk : 1/2 < k) (hd : 0 ≤ d)
    (hd' : d < 1/2) (hp : 0 ≤ gp) (hm : 0 ≤ gm)
    (hp2 : gp^2 = (k+d)*(1/2+d)) (hm2 : gm^2 = (k-d)*(1/2-d)) :
    (k+1/2)/4 ≤ ((gp+gm)/2)^2 ∧ ((gp+gm)/2)^2 ≤ k/2 := by
  have hprod : (gp*gm)^2 = (k^2-d^2)*(1/4-d^2) := by
    calc
      (gp*gm)^2 = gp^2*gm^2 := by ring
      _ = _ := by rw [hp2,hm2]; ring
  have hd2 : 0 < 1/4-d^2 := by nlinarith [mul_pos (show 0 < 1/2-d by linarith) (show 0 < 1/2+d by linarith)]
  have hk2 : 1/4 ≤ k^2 := by nlinarith [mul_pos (show 0 < k-1/2 by linarith) (show 0 < k+1/2 by linarith)]
  have hl : (1/4-d^2)^2 ≤ (gp*gm)^2 := by
    rw [hprod]
    nlinarith [mul_nonneg (show 0 ≤ k^2-1/4 by linarith) hd2.le]
  have hu : (gp*gm)^2 ≤ (k/2-d^2)^2 := by
    rw [hprod]
    nlinarith [mul_nonneg (sq_nonneg (k-1/2)) (sq_nonneg d)]
  have hgp : 0 ≤ gp*gm := mul_nonneg hp hm
  have hlo : 1/4-d^2 ≤ gp*gm := by
    by_contra! h
    nlinarith [mul_pos (show 0 < (1/4-d^2)-gp*gm by linarith) (show 0 < (1/4-d^2)+gp*gm by linarith)]
  have hhi : gp*gm ≤ k/2-d^2 := by
    have hnon : 0 < k/2-d^2 := by linarith
    by_contra! h
    nlinarith [mul_pos (show 0 < gp*gm-(k/2-d^2) by linarith) (show 0 < gp*gm+(k/2-d^2) by linarith)]
  constructor <;> nlinarith [hp2,hm2]

theorem secant_identity (k d gp gm : ℝ) (hk : 1/2 < k) (hd : 0 < d)
    (hd' : d < 1/2) (hp : 0 < gp) (hm : 0 < gm)
    (hp2 : gp^2 = (k+d)*(1/2+d)) (hm2 : gm^2 = (k-d)*(1/2-d)) :
    (gp/(k+1+d)-gm/(k+1-d))/(2*d) =
    ((k+1)*(k+1/2)/(2*((gp+gm)/2))-(gp+gm)/2)/((k+1)^2-d^2) := by
  have hpden : 0 < k+1+d := by linarith
  have hmden : 0 < k+1-d := by linarith
  have hsum : 0 < gp+gm := by linarith
  have hden : 0 < (k+1)^2-d^2 := by nlinarith [mul_pos hpden hmden]
  have hdiff : (gp-gm)*(gp+gm) = 2*d*(k+1/2) := by nlinarith [hp2,hm2]
  have hratio : (gp-gm)/(2*d) = (k+1/2)/(2*((gp+gm)/2)) := by
    have h2 : 2*((gp+gm)/2) = gp+gm := by ring
    rw [h2]
    apply (div_eq_div_iff (by positivity) (ne_of_gt hsum)).2
    simpa [mul_comm] using hdiff
  calc
    _ = ((k+1)*((gp-gm)/(2*d))-(gp+gm)/2)/((k+1)^2-d^2) := by
      field_simp [ne_of_gt hpden,ne_of_gt hmden,ne_of_gt hden,ne_of_gt hd]
      ring
    _ = _ := by rw [hratio]; ring

-- The exact extremal bounds at fixed mean side ratio k.
def F (k d : ℝ) : ℝ := Real.sqrt ((k+d)*(1/2+d))/(k+1+d)
def slope (k d : ℝ) : ℝ := 2*Real.sqrt (k+1/2)*(F k d-F k (-d))/(2*d)
def L (k : ℝ) : ℝ := Real.sqrt (k+1/2)/Real.sqrt (k/2)*(2*k^2+k+1)/(2*(k+1)^2)
def U (k : ℝ) : ℝ := 2*(k+1/2)/(k+3/2)

theorem slope_bounds (k d : ℝ) (hk : 1/2 < k) (hd : 0 < d) (hd' : d < 1/2) :
    L k < slope k d ∧ slope k d < U k := by
  let g := Real.sqrt ((k+d)*(1/2+d))
  let h := Real.sqrt ((k-d)*(1/2-d))
  let m := (g+h)/2
  let a := Real.sqrt (k/2)
  let b := Real.sqrt (k+1/2)
  have kp : 0 < k := by linarith
  have gp : 0 < g := by dsimp [g]; apply Real.sqrt_pos.2; positivity
  have hp : 0 < h := by dsimp [h]; apply Real.sqrt_pos.2; exact mul_pos (by linarith) (by linarith)
  have mp : 0 < m := by dsimp [m]; positivity
  have ap : 0 < a := by dsimp [a]; positivity
  have bp : 0 < b := by dsimp [b]; positivity
  have g2 : g^2 = (k+d)*(1/2+d) := Real.sq_sqrt (by positivity)
  have h2 : h^2 = (k-d)*(1/2-d) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have a2 : a^2 = k/2 := Real.sq_sqrt (by positivity)
  have b2 : b^2 = k+1/2 := Real.sq_sqrt (by positivity)
  have ⟨hl,hu⟩ := mean_bounds k d g h hk hd.le hd' gp.le hp.le g2 h2
  have hmlo : b/2 ≤ m := by
    change (k+1/2)/4 ≤ m^2 at hl
    by_contra! hh
    nlinarith [mul_pos (show 0 < b/2-m by linarith) (show 0 < b/2+m by linarith)]
  have hmhi : m ≤ a := by
    change m^2 ≤ k/2 at hu
    by_contra! hh
    nlinarith [mul_pos (show 0 < m-a by linarith) (show 0 < m+a by linarith)]
  have hden : 0 < (k+1)^2-d^2 := by
    nlinarith [mul_pos (show 0 < k+1+d by linarith) (show 0 < k+1-d by linarith)]
  have hdenlo : 0 < (k+1)^2-1/4 := by
    nlinarith [mul_pos (show 0 < k+1+1/2 by linarith) (show 0 < k+1-1/2 by linarith)]
  let A (z : ℝ) := (k+1)*(k+1/2)/(2*z)-z
  have hAe : A a = (2*k^2+k+1)/(4*a) := by
    dsimp [A]
    field_simp [ne_of_gt ap]
    linear_combination -16*a*a2
  have hBe : A (b/2) = b*(k+1/2) := by
    dsimp [A]
    field_simp [ne_of_gt bp]
    linear_combination -8*(k+1)*b2
  have hAm : A a ≤ A m := by
    have hdiv : (k+1)*(k+1/2)/(2*a) ≤ (k+1)*(k+1/2)/(2*m) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    dsimp [A]
    linarith
  have hBm : A m ≤ A (b/2) := by
    have hdiv : (k+1)*(k+1/2)/(2*m) ≤ (k+1)*(k+1/2)/(2*(b/2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    dsimp [A]
    linarith
  have hApos : 0 < A a := by rw [hAe]; positivity
  have hs : slope k d = 2*b*A m/((k+1)^2-d^2) := by
    have H := secant_identity k d g h hk hd hd' gp hp g2 h2
    unfold slope F
    change 2*b*(Real.sqrt ((k+d)*(1/2+d))/(k+1+d) -
      Real.sqrt ((k+ -d)*(1/2+ -d))/(k+1+ -d))/(2*d) = _
    simp only [← sub_eq_add_neg]
    change 2*b*(g/(k+1+d)-h/(k+1-d))/(2*d) = _
    rw [mul_div_assoc, H]
    change 2*b*(A m/((k+1)^2-d^2)) = _
    ring
  have hL : L k = 2*b*A a/(k+1)^2 := by
    rw [hAe]
    change b/a*(2*k^2+k+1)/(2*(k+1)^2) = _
    field_simp [ne_of_gt ap,show k+1 ≠ 0 by linarith]
    ring
  have hU : U k = 2*b*A (b/2)/((k+1)^2-1/4) := by
    rw [hBe]
    have H : 2*b*(b*(k+1/2)) = 2*(k+1/2)^2 := by
      calc
        _ = 2*b^2*(k+1/2) := by ring
        _ = _ := by rw [b2]; ring
    rw [H, show (k+1)^2-1/4 = (k+1/2)*(k+3/2) by ring]
    unfold U
    field_simp [show k+1/2 ≠ 0 by linarith, show k+3/2 ≠ 0 by linarith]
    ring

  constructor
  · rw [hL,hs]
    calc
      _ < 2*b*A a/((k+1)^2-d^2) := by
        exact div_lt_div_of_pos_left (by positivity) hden (by nlinarith [sq_pos_of_pos hd])
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul_of_nonneg_left hAm (by positivity)
  · rw [hs,hU]
    calc
      _ ≤ 2*b*A (b/2)/((k+1)^2-d^2) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul_of_nonneg_left hBm (by positivity)
      _ < _ := by
        exact div_lt_div_of_pos_left (by rw [hBe]; positivity) hdenlo (by
          nlinarith [mul_pos (show 0 < 1/2-d by linarith) (show 0 < 1/2+d by linarith)])

theorem L_sq (k : ℝ) (hk : 0 < k) : L k ^ 2 = N k / D k := by
  unfold L N D
  have h1 : (Real.sqrt (k+1/2))^2 = k+1/2 := Real.sq_sqrt (by positivity)
  have h2 : (Real.sqrt (k/2))^2 = k/2 := Real.sq_sqrt (by positivity)
  rw [div_pow,mul_pow,div_pow,h1,h2]
  field_simp
  ring

theorem sharp_consequence (r k d : ℝ) (hr : 3/4 ≤ r) (hr' : r ≤ 4/5)
    (hroot : P r = 0) (hk : 1/2 < k) (hd : 0 < d) (hd' : d < 1/2) :
    L r < slope k d ∧ slope k d < 2 := by
  have rp : 0 < r := by linarith
  have kp : 0 < k := by linarith
  have h := ratio_minimum r k hr hr' hroot kp
  rw [← L_sq r rp, ← L_sq k kp] at h
  have hLr : 0 ≤ L r := by unfold L; positivity
  have hLk : 0 ≤ L k := by unfold L; positivity
  have hL : L r ≤ L k := by
    by_contra! hh
    nlinarith [mul_pos (show 0 < L r-L k by linarith) (show 0 < L r+L k by linarith)]
  have ⟨hl,hu⟩ := slope_bounds k d hk hd hd'
  constructor
  · linarith
  · unfold U at hu
    have H : 2*(k+1/2)/(k+3/2) < 2 := (div_lt_iff₀ (by linarith)).2 (by linarith)
    linarith

#print axioms root_exists
#print axioms root_unique
#print axioms root_ratio_lt_one
#print axioms ratio_minimum
#print axioms mean_bounds
#print axioms secant_identity
#print axioms slope_bounds
#print axioms L_sq
#print axioms sharp_consequence
end
end QuantitativeSteinerLehmus
