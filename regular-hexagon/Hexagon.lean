import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-! Algebraic certificates for the local circumscribed quadrilateral argument.
The geometric and analytic continuity arguments are in the accompanying note. -/

namespace Hexagon

noncomputable section

theorem symmetric_deficit (t p q : ℝ) (hpq : p + q = 1 + t) :
    (1 + 3*t)*(q^2-q*t+t^2) - 6*t*(p*q-t^2) =
      (1+3*t)*(3*t-1)^2/4 +
      (1+3*t)*(q-(1+t)/2) + (1+9*t)*(q-(1+t)/2)^2 := by
  linear_combination (-6*t*q)*hpq

theorem symmetric_deficit_nonneg (t p q : ℝ)
    (ht : 0 < t) (hpq : p+q=1+t) (horder : p ≤ q) :
    0 ≤ (1+3*t)*(q^2-q*t+t^2) - 6*t*(p*q-t^2) := by
  rw [symmetric_deficit t p q hpq]
  have h : 0 ≤ q-(1+t)/2 := by linarith
  positivity

theorem symmetric_deficit_eq (t p q : ℝ)
    (ht : 0 < t) (hpq : p+q=1+t) (horder : p ≤ q)
    (heq : (1+3*t)*(q^2-q*t+t^2) - 6*t*(p*q-t^2)=0) :
    t = 1/3 ∧ p = 2/3 ∧ q = 2/3 := by
  rw [symmetric_deficit t p q hpq] at heq
  have h : 0 ≤ q-(1+t)/2 := by linarith
  have h1 : 0 ≤ (1+3*t)*(3*t-1)^2/4 := by positivity
  have h2 : 0 ≤ (1+3*t)*(q-(1+t)/2) := by positivity
  have h3 : 0 ≤ (1+9*t)*(q-(1+t)/2)^2 := by positivity
  have h4 : (1+3*t)*(3*t-1)^2/4=0 := by linarith
  have h5 : (1+3*t)*(q-(1+t)/2)=0 := by linarith
  have ht1 : 1+3*t ≠ 0 := by linarith
  have hs : (3*t-1)^2=0 := by
    have hh : (1+3*t)*(3*t-1)^2=0 := by linarith
    rcases mul_eq_zero.mp hh with hh | hh
    · contradiction
    · exact hh
  have hq : q-(1+t)/2=0 := by
    rcases mul_eq_zero.mp h5 with hh | hh
    · contradiction
    · exact hh
  have hh : 3*t-1=0 := by nlinarith
  constructor
  · linarith
  constructor <;> linarith

theorem symmetric_axis_gap (t : ℝ) :
    (1+3*t^2) - 6*t*(1-t) = (3*t-1)^2 := by ring

def cross (u v : ℝ × ℝ) : ℝ := u.1*v.2-u.2*v.1
def crossD (u v du dv : ℝ × ℝ) : ℝ := cross du v + cross u dv
def grad12 (l e r dl de dr : ℝ × ℝ) (dS : ℝ) : ℝ :=
  6*(crossD l e dl de + crossD e r de dr - crossD l r dl dr)-dS

def b0 : ℝ × ℝ := (2/3,-1/3)
def b1 : ℝ × ℝ := (1/3,1/3)
def b2 : ℝ × ℝ := (-1/3,2/3)
def b3 : ℝ × ℝ := (-2/3,1/3)
def b4 : ℝ × ℝ := (-1/3,-1/3)
def b5 : ℝ × ℝ := (1/3,-2/3)

def m0 (a b c d e f : ℝ) := 8*a-b-c-d+5*e+2*f
def m1 (a b c d e _f : ℝ) := -8*a-9*b-5*c-3*d+e
def m2 (a b c d e _f : ℝ) := -2*a+3*b+c+9*d+e
def m3 (_a b c d e f : ℝ) := b+9*c+d+3*e-2*f
def m4 (_a b c d e f : ℝ) := b-3*c-5*d-9*e-8*f
def m5 (a b c d e f : ℝ) := 2*a+5*b-c-d-e+8*f

theorem gradient_rows (a b c d e f : ℝ) :
    grad12 b5 b0 b1 (-e,-f) (a,b) (-a,-b) (-b+c+d-e) = m0 a b c d e f ∧
    grad12 b0 b1 b2 (a,b) (-a,-b) (c,d) (-b+c+d-e) = m1 a b c d e f ∧
    grad12 b1 b2 b3 (-a,-b) (c,d) (-c,-d) (-b+c+d-e) = m2 a b c d e f ∧
    grad12 b2 b3 b4 (c,d) (-c,-d) (e,f) (-b+c+d-e) = m3 a b c d e f ∧
    grad12 b3 b4 b5 (-c,-d) (e,f) (-e,-f) (-b+c+d-e) = m4 a b c d e f ∧
    grad12 b4 b5 b0 (e,f) (-e,-f) (a,b) (-b+c+d-e) = m5 a b c d e f := by
  simp only [grad12,crossD,cross,b0,b1,b2,b3,b4,b5,m0,m1,m2,m3,m4,m5]
  repeat' constructor
  all_goals ring

theorem gradient_sum_zero (a b c d e f : ℝ) :
    m0 a b c d e f + m1 a b c d e f + m2 a b c d e f +
    m3 a b c d e f + m4 a b c d e f + m5 a b c d e f = 0 := by
  unfold m0 m1 m2 m3 m4 m5
  ring

theorem gradient_kernel (a b c d e f : ℝ)
    (h0 : m0 a b c d e f=0) (h1 : m1 a b c d e f=0)
    (h2 : m2 a b c d e f=0) (h3 : m3 a b c d e f=0)
    (h4 : m4 a b c d e f=0) :
    a=f ∧ b= -2*f ∧ c=f ∧ d=f ∧ e= -2*f := by
  simp only [m0,m1,m2,m3,m4] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem axis_kernel (u : ℝ) :
    m0 u (-2*u) u u (-2*u) u=0 ∧ m1 u (-2*u) u u (-2*u) u=0 ∧
    m2 u (-2*u) u u (-2*u) u=0 ∧ m3 u (-2*u) u u (-2*u) u=0 ∧
    m4 u (-2*u) u u (-2*u) u=0 ∧ m5 u (-2*u) u u (-2*u) u=0 := by
  simp only [m0,m1,m2,m3,m4,m5]
  repeat' constructor
  all_goals ring

theorem triangle_pairs_force_zero (a b c d e f : ℝ)
    (hs : a+b+c+d+e+f=0)
    (h02 : 0 ≤ a+c) (h04 : 0 ≤ a+e) (h24 : 0 ≤ c+e)
    (h13 : 0 ≤ b+d) (h15 : 0 ≤ b+f) (h35 : 0 ≤ d+f) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have h02' : a+c=0 := by linarith
  have h04' : a+e=0 := by linarith
  have h24' : c+e=0 := by linarith
  have h13' : b+d=0 := by linarith
  have h15' : b+f=0 := by linarith
  have h35' : d+f=0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem transverse_has_decrease (a b c d e : ℝ)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) :
    m0 a b c d e 0 + m2 a b c d e 0 < 0 ∨
    m0 a b c d e 0 + m4 a b c d e 0 < 0 ∨
    m2 a b c d e 0 + m4 a b c d e 0 < 0 ∨
    m1 a b c d e 0 + m3 a b c d e 0 < 0 ∨
    m1 a b c d e 0 + m5 a b c d e 0 < 0 ∨
    m3 a b c d e 0 + m5 a b c d e 0 < 0 := by
  by_contra h
  push_neg at h
  have hz := triangle_pairs_force_zero
    (m0 a b c d e 0) (m1 a b c d e 0) (m2 a b c d e 0)
    (m3 a b c d e 0) (m4 a b c d e 0) (m5 a b c d e 0)
    (gradient_sum_zero a b c d e 0) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have z := gradient_kernel a b c d e 0 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1
  rcases hn with ha|hb|hc|hd|he <;> simp_all


theorem left_chord_gap_identity (t : ℝ) :
    4*((t+1)*(3*t^2+1)) - 3*((3*t+1)*(-t^3+2*t^2+1)) =
    (3*t-1)*(3*t^3+2*t-1) := by ring

theorem right_chord_gap_identity (t : ℝ) :
    4*((t+1)*(3*t+1)*(3*t^2+1)) - 3*(17*t^3+7*t^2+7*t+1) =
    (3*t-1)*(12*t^3+3*t^2+2*t-1) := by ring

theorem chord_axis_factor_values :
    3*(1/3 : ℝ)^3+2*(1/3 : ℝ)-1 = -2/9 ∧
    12*(1/3 : ℝ)^3+3*(1/3 : ℝ)^2+2*(1/3 : ℝ)-1 = 4/9 := by
  norm_num

#print axioms left_chord_gap_identity
#print axioms right_chord_gap_identity
#print axioms chord_axis_factor_values
#print axioms symmetric_deficit
#print axioms symmetric_deficit_nonneg
#print axioms symmetric_deficit_eq
#print axioms symmetric_axis_gap
#print axioms gradient_rows
#print axioms gradient_sum_zero
#print axioms gradient_kernel
#print axioms axis_kernel
#print axioms triangle_pairs_force_zero
#print axioms transverse_has_decrease

end
end Hexagon
