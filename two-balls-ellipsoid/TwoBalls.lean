import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-! Algebraic checks for the minimum-volume ellipsoid of two balls.
The lemmas below concern containment, contact moments, and the two regimes.
The arbitrary-dimensional determinant/volume argument and root existence
are given in the accompanying mathematical proof. -/
namespace TwoBalls

-- The scaled difference between 1 and the squared ellipsoid norm
-- at a point of a sphere whose axial direction cosine is t.
def gap (a b h r t : ℝ) : ℝ :=
  a^2*b^2 - b^2*(h+r*t)^2 - a^2*r^2*(1-t^2)

theorem latitude_gap (a b e h r t : ℝ)
    (he : e^2 = a^2-b^2) (hh : h^2*b^2 = e^2*(b^2-r^2)) :
    e^2 * gap a b h r t = (e^2*r*t-b^2*h)^2 := by
  unfold gap
  linear_combination -(b^2*h^2+e^2*r^2*t^2)*he - a^2*hh

theorem latitude_contains (a b e h r t : ℝ)
    (he : e^2 = a^2-b^2) (hepos : 0 < e^2)
    (hh : h^2*b^2 = e^2*(b^2-r^2)) : 0 ≤ gap a b h r t := by
  have H := latitude_gap a b e h r t he hh
  exact nonneg_of_mul_nonneg_right (H.symm ▸ sq_nonneg _) hepos

theorem endpoint_gap (a b e r t : ℝ) (he : e^2 = a^2-b^2) :
    gap a b (a-r) r t = (1-t)*r*(2*a*(b^2-a*r)+e^2*r*(1-t)) := by
  unfold gap
  linear_combination -(1-t)^2*r^2*he

theorem endpoint_contains (a b e r t : ℝ) (he : e^2 = a^2-b^2)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (ht : t ≤ 1) (hp : a*r ≤ b^2) :
    0 ≤ gap a b (a-r) r t := by
  rw [endpoint_gap _ _ _ _ _ he]
  have h : 0 ≤ b^2-a*r := sub_nonneg.mpr hp
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht
  exact mul_nonneg (mul_nonneg ht' hr) (add_nonneg (mul_nonneg (by positivity) h) (mul_nonneg (mul_nonneg (sq_nonneg e) hr) ht'))

-- Positive coefficients in the mixed regime: p = b²/a.
theorem mixed_relations (n D p R a B c : ℝ)
    (ha : (n+1)*a = n*D+p) (hB : B = a*p) (hc : c = D-a)
    (hpoly : p^2+(n-1)*D*p=n*R^2) :
    a^2-B = n*a*c ∧ n*R^2 = n*B-p*c := by
  constructor
  · linear_combination a*ha - hB - n*a*hc
  · linear_combination -hpoly - p*ha + p*hc - n*hB

theorem mixed_root_threshold (n D p R r : ℝ)
    (hn : 1 < n) (hD : 0 < D) (hp : 0 < p) (hr : 0 < r)
    (hpoly : p^2+(n-1)*D*p=n*R^2) :
    r ≤ p ↔ r^2+(n-1)*D*r ≤ n*R^2 := by
  have hn1 : 0 < n-1 := by linarith
  have hfac : 0 < (p+r+(n-1)*D) := by positivity
  have heq : n*R^2 - (r^2+(n-1)*D*r) = (p-r)*(p+r+(n-1)*D) := by
    linear_combination -hpoly
  constructor
  · intro h
    have H := mul_nonneg (sub_nonneg.mpr h) hfac.le
    linarith
  · intro h
    have H : 0 ≤ (p-r)*(p+r+(n-1)*D) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left H hfac)

-- Both-latitude regime: z²=t, Δ=R²-r², S=R²+r².
def poly (n D S Δ t : ℝ) : ℝ :=
  n*t^3+(n-1)*D^2*t^2-(n*Δ^2+2*S*D^2)*t-(n+1)*D^2*Δ^2

theorem cubic_contact_relation (n D S Δ t : ℝ)
    (hp : poly n D S Δ t = 0) :
    n*(t+D^2)*(t^2-Δ^2)=D^2*(t^2+2*S*t+Δ^2) := by
  unfold poly at hp
  linear_combination hp

-- Comparison between the threshold and the cubic root. Division-free form.
theorem cubic_threshold (n d R r Δ S t : ℝ)
    (hΔ : Δ = R^2-r^2) (hS : S = R^2+r^2)
    (ht : (n-1)*t=(n+1)*Δ) :
    (n-1)^3 * poly n d S Δ t =
      4*n^2*(n+1)*Δ^3 - 4*(n+1)*(n-1)^2*d^2*Δ*r^2 := by
  unfold poly
  rw [hΔ] at ht ⊢
  rw [hS]
  -- polynomial identity after multiplying out by (n-1)^3
  linear_combination (n*((n-1)^2*t^2+(n-1)*t*(n+1)*(R^2-r^2)+(n+1)^2*(R^2-r^2)^2) + (n-1)^2*d^2*((n-1)*t+(n+1)*(R^2-r^2)) - (n-1)^2*(n*(R^2-r^2)^2+2*(R^2+r^2)*d^2))*ht

-- Contact certificate: the cross/first moments vanish and both axial
-- and transverse second moments equal 1/n.  We use a division-free form.
theorem contact_moments (n X Y w v : ℝ)
    (hX : 0 < X) (hY : 0 < Y)
    (hXY : n*X*Y=1) (hw : w*(X+Y)=Y) (hv : v*(X+Y)=X) :
    w+v=1 ∧ -w*X+v*Y=0 ∧ n*(w*X^2+v*Y^2)=1 := by
  have hsum : 0 < X+Y := by positivity
  have h1 : (w+v-1)*(X+Y)=0 := by linear_combination hw+hv
  have h2 : (-w*X+v*Y)*(X+Y)=0 := by linear_combination -X*hw+Y*hv
  have h3 : (n*(w*X^2+v*Y^2)-1)*(X+Y)=0 := by
    linear_combination n*X^2*hw+n*Y^2*hv+(X+Y)*hXY
  constructor
  · rcases mul_eq_zero.mp h1 with h|h <;> linarith
  constructor
  · rcases mul_eq_zero.mp h2 with h|h <;> linarith
  · rcases mul_eq_zero.mp h3 with h|h <;> linarith

-- For a two-dimensional affine competitor, the covariance certificate
-- bounds the determinant by one. This avoids appealing to spectral theory.
theorem planar_det_bound (a b c d x y : ℝ)
    (h : a^2+b^2+c^2+d^2+2*(x^2+y^2) ≤ 2) :
    |a*d-b*c| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (a-d), sq_nonneg (b+c),
    sq_nonneg (a+d), sq_nonneg (b-c), sq_nonneg x, sq_nonneg y]

-- The moment identity gives the competitor's average squared norm.
theorem planar_average (a b c d x y X Y U V w v : ℝ)
    (hm : w+v=1) (hmean : -w*X+v*Y=0)
    (haxial : 2*(w*X^2+v*Y^2)=1)
    (htrans : 2*(w*U^2+v*V^2)=1) :
    w*((-a*X+b*U+x)^2+(-c*X+d*U+y)^2+(-a*X-b*U+x)^2+(-c*X-d*U+y)^2)+
      v*((a*Y+b*V+x)^2+(c*Y+d*V+y)^2+(a*Y-b*V+x)^2+(c*Y-d*V+y)^2) =
      a^2+b^2+c^2+d^2+2*(x^2+y^2) := by
  linear_combination 2*(x^2+y^2)*hm+4*(a*x+c*y)*hmean+
    (a^2+c^2)*haxial+(b^2+d^2)*htrans

-- Normalize the cubic by t²; its value strictly increases on (0, ∞).
theorem normalized_cubic_mono (n d S delta x y : ℝ)
    (hn : 0 < n) (hS : 0 ≤ S) (hx : 0 < x) (hxy : x < y) :
    poly n d S delta x / x^2 < poly n d S delta y / y^2 := by
  have hy : 0 < y := lt_trans hx hxy
  have A : 0 ≤ n*delta^2+2*S*d^2 := by positivity
  have B : 0 ≤ (n+1)*d^2*delta^2 := by positivity
  have h1 : (n*delta^2+2*S*d^2)/y ≤ (n*delta^2+2*S*d^2)/x :=
    div_le_div_of_nonneg_left A hx hxy.le
  have hsq : x^2 ≤ y^2 := by nlinarith
  have h2 : (n+1)*d^2*delta^2/y^2 ≤ (n+1)*d^2*delta^2/x^2 :=
    div_le_div_of_nonneg_left B (by positivity) hsq
  have hnx : n*x < n*y := mul_lt_mul_of_pos_left hxy hn
  have normal (t : ℝ) (ht : 0 < t) : poly n d S delta t/t^2 =
      n*t+(n-1)*d^2-(n*delta^2+2*S*d^2)/t-(n+1)*d^2*delta^2/t^2 := by
    unfold poly
    field_simp
    ring
  rw [normal x hx, normal y hy]
  linarith

-- In the two-latitude case the root threshold is exactly the
-- condition under which the second latitude is on the unit sphere.
theorem both_latitude_valid (n k u v t delta : ℝ)
    (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (ht : t=(u+v)^2) (hd : delta=v^2-u^2)
    (hprod : n*(k*u)*(k*v)=1) :
    k*v ≤ 1 ↔ (n+1)*delta ≤ (n-1)*t := by
  have hfactor : (n-1)*t-(n+1)*delta=2*(u+v)*(n*u-v) := by
    rw [ht,hd]
    ring
  have hrel : n*(k*u)*(k*v)-(k*v)^2 = k^2*v*(n*u-v) := by ring
  have hkv : 0 < k*v := mul_pos hk hv
  have hfac : 0 < k^2*v := by positivity
  have hfac2 : 0 < 2*(u+v) := by positivity
  constructor
  · intro h
    have hs : (k*v)^2 ≤ 1 := by nlinarith [mul_nonneg hkv.le (sub_nonneg.mpr h)]
    have hnn : 0 ≤ k^2*v*(n*u-v) := by linarith
    have hnv := nonneg_of_mul_nonneg_right hnn hfac
    have H := mul_nonneg hfac2.le hnv
    linarith
  · intro h
    have H : 0 ≤ 2*(u+v)*(n*u-v) := by linarith
    have H' := nonneg_of_mul_nonneg_right H hfac2
    have H'' := mul_nonneg hfac.le H'
    nlinarith [sq_nonneg (k*v-1)]

-- End-to-end planar certificate conditional only on contact coordinates.
theorem planar_certificate (a b c d x y X Y U V w v : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hw0 : 0 ≤ w) (hv0 : 0 ≤ v)
    (hXY : 2*X*Y=1) (hw : w*(X+Y)=Y) (hv : v*(X+Y)=X)
    (hU : X^2+U^2=1) (hV : Y^2+V^2=1)
    (h1 : (-a*X+b*U+x)^2+(-c*X+d*U+y)^2 ≤ 1)
    (h2 : (-a*X-b*U+x)^2+(-c*X-d*U+y)^2 ≤ 1)
    (h3 : (a*Y+b*V+x)^2+(c*Y+d*V+y)^2 ≤ 1)
    (h4 : (a*Y-b*V+x)^2+(c*Y-d*V+y)^2 ≤ 1) :
    |a*d-b*c| ≤ 1 := by
  obtain ⟨hm, hmean, haxial⟩ := contact_moments 2 X Y w v hX hY hXY hw hv
  have htrans : 2*(w*U^2+v*V^2)=1 := by
    linear_combination 2*w*hU+2*v*hV+2*hm-haxial
  have h := planar_average a b c d x y X Y U V w v hm hmean haxial htrans
  apply planar_det_bound a b c d x y
  have A := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hw0
  have B := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hv0
  linarith

-- If the distance is above the transition, the positive root lies
-- strictly to the right of the normalized latitude threshold.
theorem positive_root_above_threshold (n d R r delta S t t0 : ℝ)
    (hn : 1 < n) (hr : 0 < r) (hdelta : 0 < delta)
    (hR : delta = R^2-r^2) (hS : S = R^2+r^2)
    (ht : 0 < t) (ht0eq : (n-1)*t0=(n+1)*delta)
    (hroot : poly n d S delta t=0)
    (hcase : n*delta < (n-1)*d*r) :
    t0 < t := by
  have hn1 : 0 < n-1 := by linarith
  have hn0 : 0 < n := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hlt : (n*delta)^2 < ((n-1)*d*r)^2 := by
    have a : 0 < n*delta := by positivity
    nlinarith [mul_pos (sub_pos.mpr hcase) (show 0 < (n-1)*d*r+n*delta by linarith)]
  have H := cubic_threshold n d R r delta S t0 hR hS ht0eq
  have H' : (n-1)^3*poly n d S delta t0 =
      4*(n+1)*delta*((n*delta)^2-((n-1)*d*r)^2) := by
    rw [H]
    ring
  have Hneg : (n-1)^3*poly n d S delta t0 < 0 := by
    rw [H']
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)
  have hneg := neg_of_mul_neg_right Hneg (show 0 ≤ (n-1)^3 by positivity)
  by_contra! hnle
  rcases lt_or_eq_of_le hnle with hlt'|heq
  · have hh := normalized_cubic_mono n d S delta t t0 hn0 hS0 ht hlt'
    rw [hroot,zero_div] at hh
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg t0))) hh
  · rw [← heq,hroot] at Hneg
    linarith

theorem mixed_latitude_tangency (n a b e c p R : ℝ)
    (hn : 0 < n) (hB : b^2=a*p) (hR : n*R^2=n*b^2-p*c)
    (hE : e^2=n*a*c) : c^2*b^2=e^2*(b^2-R^2) := by
  have H : n*(c^2*b^2-e^2*(b^2-R^2))=0 := by
    linear_combination n*c^2*hB+e^2*hR-p*c*hE
  rcases mul_eq_zero.mp H with h|h <;> linarith

-- All quantities in the two-latitude construction obey
-- z=u+v, u²+R²=v²+r²=b², ez=db, a²=b²+e².
theorem two_latitude_product (n d S delta t z u v a b e : ℝ)
    (hz : z=u+v) (ht : t=z^2) (hd : delta=v^2-u^2)
    (hB : 2*b^2=S+u^2+v^2) (he : e*z=d*b)
    (ha : a^2=b^2+e^2)
    (hroot : poly n d S delta t=0)
    (hdiv : 0 < z*b) :
    n*a^2*u*v=e^2*b^2 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hdiv
  have ht0 : t ≠ 0 := by rw [ht]; positivity
  have H1 : t^2-delta^2=4*t*u*v := by rw [ht,hz,hd]; ring
  have H2 : t^2+2*S*t+delta^2=4*t*b^2 := by
    rw [ht,hz,hd]
    linear_combination -2*(u+v)^2*hB
  have H3 := cubic_contact_relation n d S delta t hroot
  rw [H1,H2] at H3
  have H4 : n*(t+d^2)*u*v=d^2*b^2 := by
    have H : 4*t*(n*(t+d^2)*u*v-d^2*b^2)=0 := by linear_combination H3
    rcases mul_eq_zero.mp H with h|h
    · rcases mul_eq_zero.mp h with h|h <;> norm_num at h
      exact (ht0 h).elim
    · linarith
  have H5 : e^2*t=d^2*b^2 := by
    rw [ht, ← mul_pow,he,mul_pow]
  have H6 : t*a^2=(t+d^2)*b^2 := by
    linear_combination t*ha+H5
  have H7 : t*(n*a^2*u*v-e^2*b^2)=0 := by
    linear_combination n*u*v*H6+b^2*H4-b^2*H5
  rcases mul_eq_zero.mp H7 with h|h
  · exact (ht0 h).elim
  · linarith

end TwoBalls

#print axioms TwoBalls.latitude_gap
#print axioms TwoBalls.latitude_contains
#print axioms TwoBalls.endpoint_gap
#print axioms TwoBalls.endpoint_contains
#print axioms TwoBalls.mixed_relations
#print axioms TwoBalls.mixed_root_threshold
#print axioms TwoBalls.cubic_contact_relation
#print axioms TwoBalls.cubic_threshold
#print axioms TwoBalls.contact_moments
#print axioms TwoBalls.planar_det_bound
#print axioms TwoBalls.planar_average
#print axioms TwoBalls.normalized_cubic_mono
#print axioms TwoBalls.both_latitude_valid
#print axioms TwoBalls.planar_certificate
#print axioms TwoBalls.positive_root_above_threshold
#print axioms TwoBalls.mixed_latitude_tangency
#print axioms TwoBalls.two_latitude_product
