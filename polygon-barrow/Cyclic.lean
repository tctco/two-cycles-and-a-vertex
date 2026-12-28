import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped BigOperators
namespace BarrowCyclic

def energy (c : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  c * (x i ^ 2 + x (i+1) ^ 2) - 2 * x i * x (i+1)

def bilinear (c : ℝ) (f y : ℕ → ℝ) (i : ℕ) : ℝ :=
  c * (f i * y i + f (i+1) * y (i+1)) -
    f i * y (i+1) - f (i+1) * y i

def delta (c : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  f (i+1) - c * f i

def recurs (c : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ i, f (i+2) = 2*c*f (i+1) - f i

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i+1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem bilinear_step {c : ℝ} {f : ℕ → ℝ} (y : ℕ → ℝ)
    (hf : recurs c f) (i : ℕ) :
    bilinear c f y i =
      delta c f (i+1) * y (i+1) - delta c f i * y i := by
  unfold bilinear delta
  rw [show i + 1 + 1 = i + 2 by omega, hf i]
  ring

theorem bilinear_sum {c : ℝ} {f : ℕ → ℝ} (y : ℕ → ℝ)
    (hf : recurs c f) (n : ℕ) :
    (∑ i ∈ Finset.range n, bilinear c f y i) =
      delta c f n * y n - delta c f 0 * y 0 := by
  calc
    _ = ∑ i ∈ Finset.range n,
        (delta c f (i+1)*y (i+1) - delta c f i*y i) :=
      Finset.sum_congr rfl (fun i _ => bilinear_step y hf i)
    _ = _ := telescope (fun i => delta c f i * y i) n

theorem cos_recurs (θ : ℝ) :
    recurs (Real.cos θ) (fun i => Real.cos ((i : ℝ)*θ)) := by
  intro i
  have h₁ : ((↑(i+2) : ℝ)*θ) = (↑(i+1):ℝ)*θ + θ := by push_cast; ring
  have h₂ : (i:ℝ)*θ = (↑(i+1):ℝ)*θ - θ := by push_cast; ring
  change Real.cos ((↑(i+2):ℝ)*θ) =
    2*Real.cos θ*Real.cos ((↑(i+1):ℝ)*θ) - Real.cos ((i:ℝ)*θ)
  rw [h₁, h₂, Real.cos_add, Real.cos_sub]
  ring

theorem sin_recurs (θ : ℝ) :
    recurs (Real.cos θ) (fun i => Real.sin ((i : ℝ)*θ)) := by
  intro i
  have h₁ : ((↑(i+2) : ℝ)*θ) = (↑(i+1):ℝ)*θ + θ := by push_cast; ring
  have h₂ : (i:ℝ)*θ = (↑(i+1):ℝ)*θ - θ := by push_cast; ring
  change Real.sin ((↑(i+2):ℝ)*θ) =
    2*Real.cos θ*Real.sin ((↑(i+1):ℝ)*θ) - Real.sin ((i:ℝ)*θ)
  rw [h₁, h₂, Real.sin_add, Real.sin_sub]
  ring

/-- Ground-state identity for a path, with a telescoping remainder. -/
theorem path_step {c : ℝ} {p : ℕ → ℝ} (u : ℕ → ℝ)
    (hp : recurs c p) (i : ℕ) :
    energy c (fun j => p j * u j) i =
      p i * p (i+1) * (u i - u (i+1))^2 +
      (delta c p (i+1) * p (i+1) * u (i+1)^2 -
        delta c p i * p i * u i^2) := by
  unfold energy delta
  rw [show i+1+1 = i+2 by omega, hp i]
  ring

/-- Positive solution on the interior with zero endpoints gives the path bound. -/
theorem path_energy_nonneg (n : ℕ) {c : ℝ} {p : ℕ → ℝ}
    (hp : recurs c p) (hp0 : p 0 = 0) (hpn : p n = 0)
    (hpos : ∀ i, 0 < i → i < n → 0 < p i)
    (y : ℕ → ℝ) (hy0 : y 0 = 0) (hyn : y n = 0) :
    0 ≤ ∑ i ∈ Finset.range n, energy c y i := by
  let u := fun i => y i / p i
  have hm : ∀ i, i ≤ n → y i = p i * u i := by
    intro i hi
    by_cases h0 : i = 0
    · subst i; simp [hy0, hp0, u]
    by_cases hn : i = n
    · subst i; simp [hyn, hpn, u]
    have hpi : p i ≠ 0 := ne_of_gt (hpos i (by omega) (by omega))
    simp [u, div_eq_mul_inv, mul_comm (p i), mul_assoc, hpi]
  have hnon : ∀ i, i ≤ n → 0 ≤ p i := by
    intro i hi
    by_cases h0 : i=0
    · simp [h0, hp0]
    by_cases hn : i=n
    · simp [hn, hpn]
    exact le_of_lt (hpos i (by omega) (by omega))
  have hre : (∑ i ∈ Finset.range n, energy c y i) =
      ∑ i ∈ Finset.range n, energy c (fun j => p j * u j) i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold energy
    rw [hm i (by omega), hm (i+1) (by omega)]
  rw [hre]
  have hid : (∑ i ∈ Finset.range n, energy c (fun j => p j*u j) i) =
      (∑ i ∈ Finset.range n, p i*p (i+1)*(u i-u (i+1))^2) +
      (∑ i ∈ Finset.range n,
         (delta c p (i+1)*p (i+1)*u (i+1)^2 - delta c p i*p i*u i^2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => path_step u hp i)
  rw [hid, telescope (fun i => delta c p i * p i * u i^2) n]
  simp only [hp0, hpn, mul_zero, zero_mul, sub_zero, add_zero]
  apply Finset.sum_nonneg
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact mul_nonneg (mul_nonneg (hnon i (by omega)) (hnon (i+1) (by omega))) (sq_nonneg _)

/-- The signed-cycle bound, obtained without Fourier analysis. -/
theorem antiperiodic_energy (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ)
    (hx : x n = -x 0) :
    0 ≤ ∑ i ∈ Finset.range n, energy (Real.cos (Real.pi / n)) x i := by
  let θ := Real.pi / (n:ℝ)
  let c := Real.cos θ
  let f := fun i : ℕ => Real.cos ((i:ℝ)*θ)
  let p := fun i : ℕ => Real.sin ((i:ℝ)*θ)
  let y := fun i => x i - x 0 * f i
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hθ : (n:ℝ)*θ=Real.pi := by dsimp [θ]; field_simp
  have hfn : f n = -1 := by simp [f, hθ, Real.cos_pi]
  have hf0 : f 0 = 1 := by simp [f]
  have hp0 : p 0 = 0 := by simp [p]
  have hpn : p n = 0 := by simp [p, hθ, Real.sin_pi]
  have hy0 : y 0 = 0 := by simp [y, hf0]
  have hyn : y n = 0 := by simp [y, hx, hfn]
  have hpos : ∀ i : ℕ, 0 < i → i < n → 0 < p i := by
    intro i hi hin
    have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn
    have hipos : 0 < (i:ℝ) := by exact_mod_cast hi
    have hil : (i:ℝ) < (n:ℝ) := by exact_mod_cast hin
    have hθpos : 0 < θ := div_pos Real.pi_pos hnpos
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hipos hθpos)
    rw [← hθ]
    exact mul_lt_mul_of_pos_right hil hθpos
  have hpath := path_energy_nonneg n (sin_recurs θ) hp0 hpn hpos y hy0 hyn
  have hd0 : delta c f 0 = 0 := by simp [delta, c, f]
  have hdN : delta c f n = 0 := by
    unfold delta
    rw [hfn]
    have harg : ((↑(n+1):ℝ)*θ) = Real.pi+θ := by push_cast; rw [add_mul, hθ, one_mul]
    change Real.cos ((↑(n+1):ℝ)*θ) - c * (-1) = 0
    rw [harg, Real.cos_add, Real.cos_pi, Real.sin_pi]
    simp [c]
  have hb := bilinear_sum y (cos_recurs θ) n
  have hff := bilinear_sum f (cos_recurs θ) n
  change (∑ i ∈ Finset.range n, bilinear c f y i) = _ at hb
  change (∑ i ∈ Finset.range n, bilinear c f f i) = _ at hff
  rw [hd0, hdN] at hb hff
  simp only [zero_mul, sub_zero] at hb hff
  have heq : ∀ i, energy c f i = bilinear c f f i := by
    intro i; unfold energy bilinear; ring
  have hef : (∑ i ∈ Finset.range n, energy c f i) = 0 := by
    simp_rw [heq]; exact hff
  have hdec : ∀ i, energy c x i =
    energy c y i + (x 0)^2*energy c f i + 2*x 0*bilinear c f y i := by
    intro i; unfold energy bilinear y; ring
  change 0 ≤ ∑ i ∈ Finset.range n, energy c x i
  simp_rw [hdec]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hef, hb]
  simpa using hpath

/-- A direct scalar form of the Wolstenholme–Ozeki signed-cycle estimate. -/
theorem antiperiodic (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ)
    (hx : x n = -x 0) :
    ∑ i ∈ Finset.range n, x i*x (i+1) ≤
      Real.cos (Real.pi / n) * ∑ i ∈ Finset.range n, x i^2 := by
  have hE := antiperiodic_energy n hn x hx
  have ht := telescope (fun i => x i^2) n
  rw [Finset.sum_sub_distrib, hx] at ht
  have hshift : (∑ i ∈ Finset.range n, x (i+1)^2) =
      ∑ i ∈ Finset.range n, x i^2 := by linarith
  unfold energy at hE
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      hshift] at hE
  simp_rw [mul_assoc (2:ℝ)] at hE
  rw [← Finset.mul_sum] at hE
  linarith

/-- The angular cyclic inequality, for arbitrary real radial amplitudes and a half-turn. -/
theorem wolstenholme (n : ℕ) (hn : 0 < n) (r φ : ℕ → ℝ)
    (hr : r n = r 0) (hφ : φ n = φ 0 + Real.pi) :
    ∑ i ∈ Finset.range n, r i*r (i+1)*Real.cos (φ (i+1)-φ i) ≤
      Real.cos (Real.pi / n) * ∑ i ∈ Finset.range n, r i^2 := by
  let x := fun i => r i * Real.cos (φ i)
  let y := fun i => r i * Real.sin (φ i)
  have hx : x n = -x 0 := by
    simp [x, hr, hφ, Real.cos_add, Real.cos_pi, Real.sin_pi]
  have hy : y n = -y 0 := by
    simp [y, hr, hφ, Real.sin_add, Real.cos_pi, Real.sin_pi]
  have h := add_le_add (antiperiodic n hn x hx) (antiperiodic n hn y hy)
  have hd : ∀ i, r i*r (i+1)*Real.cos (φ (i+1)-φ i) =
      x i*x (i+1)+y i*y (i+1) := by
    intro i
    dsimp [x,y]
    rw [Real.cos_sub]
    ring
  have hs : ∀ i, x i^2+y i^2 = r i^2 := by
    intro i
    dsimp [x,y]
    calc
      _ = r i^2*(Real.sin (φ i)^2+Real.cos (φ i)^2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  rw [← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib] at h
  simp_rw [hs, ← hd] at h
  exact h

end BarrowCyclic

#print axioms BarrowCyclic.antiperiodic
#print axioms BarrowCyclic.wolstenholme
