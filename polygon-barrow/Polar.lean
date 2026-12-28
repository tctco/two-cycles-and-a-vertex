import Cyclic
import Barrow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

open scoped BigOperators
namespace BarrowPolar

noncomputable section

/-- u,v are square roots of radial distances, α a half-angle. -/
def s (u v : ℝ) := u^2+v^2
def k (u v α : ℝ) := 2*u*v*Real.cos α
def a (u v α : ℝ) := Real.sqrt ((u^2-v^2)^2+4*u^2*v^2*Real.sin α^2)
def w2 (u v α : ℝ) := 4*u^2*v^2*Real.cos α / s u v
def r2 (u v α : ℝ) := 4*u^2*v^2*Real.sin α*Real.cos α / a u v α

theorem a_squared (u v α : ℝ) : a u v α ^ 2 = s u v ^ 2 - k u v α ^ 2 := by
  unfold a s k
  rw [Real.sq_sqrt (by positivity)]
  have h : Real.sin α^2 = 1-Real.cos α^2 := by linarith [Real.sin_sq_add_cos_sq α]
  rw [h]; ring

theorem a_positive (u v α : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hα : 0 < α) (hα' : α < Real.pi/2) : 0 < a u v α := by
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  unfold a
  exact Real.sqrt_pos.2 (by positivity)

theorem chord_lower (u v α : ℝ) :
    s u v * Real.sin α ≤ a u v α := by
  have he : a u v α ^2 - (s u v*Real.sin α)^2 =
      (u^2-v^2)^2*Real.cos α^2 := by
    rw [a_squared]
    unfold s k
    calc
      _ = ((u^2+v^2)^2 - (u^2+v^2)^2*(Real.sin α^2+Real.cos α^2)) +
          (u^2-v^2)^2*Real.cos α^2 := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  have ha : 0 ≤ a u v α := Real.sqrt_nonneg _
  nlinarith [mul_nonneg (sq_nonneg (u^2-v^2)) (sq_nonneg (Real.cos α))]

theorem local_bounds (u v α : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hα : 0 < α) (hα' : α < Real.pi/2) :
    0 ≤ r2 u v α ∧ r2 u v α ≤ w2 u v α ∧
     w2 u v α ≤ k u v α ∧ k u v α ≤ s u v := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo (show α ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
    exact ⟨by linarith [Real.pi_pos], hα'⟩)
  have ha := a_positive u v α hu hv hα hα'
  have hs : 0 < s u v := by unfold s; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold r2; positivity
  · unfold r2 w2
    apply (div_le_div_iff₀ ha hs).2
    have h := mul_le_mul_of_nonneg_left (chord_lower u v α)
      (show 0 ≤ 4*u^2*v^2*Real.cos α by positivity)
    linarith only [show 4*u^2*v^2*Real.sin α*Real.cos α*s u v =
        (4*u^2*v^2*Real.cos α)*(s u v*Real.sin α) by ring, h]
  · unfold w2 k
    apply (div_le_iff₀ hs).2
    unfold s
    nlinarith [mul_nonneg (show 0 ≤ 2*u*v*Real.cos α by positivity) (sq_nonneg (u-v))]
  · unfold k s
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one α) (show 0 ≤ 2*u*v by positivity),
      sq_nonneg (u-v)]

/-- The polar interval statement, without any spectral or cyclic estimate as a hypothesis. -/
theorem polar_remainder (n : ℕ) (hn : 3 ≤ n) (u φ t : ℕ → ℝ)
    (hu : ∀ i, i ≤ n → 0 < u i) (hcyc : u n = u 0)
    (hφ : φ n = φ 0 + Real.pi)
    (hα : ∀ i < n, 0 < φ (i+1)-φ i ∧ φ (i+1)-φ i < Real.pi/2)
    (ht : ∀ i < n, 0 ≤ t i ∧ t i ≤ k (u i) (u (i+1)) (φ (i+1)-φ i)) :
    let c := Real.cos (Real.pi/n)
    let S := ∑ i ∈ Finset.range n, s (u i) (u (i+1))
    let K := ∑ i ∈ Finset.range n, k (u i) (u (i+1)) (φ (i+1)-φ i)
    let T := ∑ i ∈ Finset.range n, t i
    c * (∑ i ∈ Finset.range n, Real.sqrt
          (a (u i) (u (i+1)) (φ (i+1)-φ i)^2 + t i^2)) - T ≥
       (c*S-K)+(1-c)*(K-T) ∧ (c*S-K)+(1-c)*(K-T) ≥ 0 := by
  dsimp only
  let c := Real.cos (Real.pi/n)
  let sf := fun i => s (u i) (u (i+1))
  let kf := fun i => k (u i) (u (i+1)) (φ (i+1)-φ i)
  let af := fun i => a (u i) (u (i+1)) (φ (i+1)-φ i)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hthree : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ c := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have h := div_nonneg Real.pi_pos.le hnR.le; linarith [Real.pi_pos]
    · apply (div_le_iff₀ hnR).2
      calc
        Real.pi ≤ Real.pi / 2 * 3 := by linarith [Real.pi_pos]
        _ ≤ Real.pi / 2 * n := mul_le_mul_of_nonneg_left hthree (by positivity)
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hK := BarrowCyclic.wolstenholme n (by omega) u φ hcyc hφ
  have htelescope := BarrowCyclic.telescope (fun i => u i^2) n
  rw [Finset.sum_sub_distrib, hcyc, sub_self] at htelescope
  have hshift : (∑ i ∈ Finset.range n, u (i+1)^2) =
      ∑ i ∈ Finset.range n, u i^2 := by linarith
  have hs : (∑ i ∈ Finset.range n, sf i) =
      2 * ∑ i ∈ Finset.range n, u i^2 := by
    simp only [sf,s,Finset.sum_add_distrib, hshift]
    ring
  have hk : (∑ i ∈ Finset.range n, kf i) =
      2 * ∑ i ∈ Finset.range n, u i*u (i+1)*Real.cos (φ (i+1)-φ i) := by
    simp only [kf,k,mul_assoc,Finset.mul_sum]
  have hbound : (∑ i ∈ Finset.range n, kf i) ≤ c*(∑ i ∈ Finset.range n, sf i) := by
    rw [hk, hs]
    change _ ≤ Real.cos (Real.pi/n) * _
    linarith
  have htbound : (∑ i ∈ Finset.range n, t i) ≤ ∑ i ∈ Finset.range n, kf i :=
    Finset.sum_le_sum (fun i hi => (ht i (Finset.mem_range.mp hi)).2)
  have hp : ∀ i ∈ Finset.range n, kf i ≤ sf i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (local_bounds (u i) (u (i+1)) _ (hu i (by omega)) (hu (i+1) (by omega))
      (hα i hi').1 (hα i hi').2).2.2.2
  have hagg := Barrow.aggregate (Finset.range n) sf kf t af c hc
    (fun i hi => (ht i (Finset.mem_range.mp hi)).1)
    (fun i hi => (ht i (Finset.mem_range.mp hi)).2)
    hp (fun i _ => a_squared (u i) (u (i+1)) _)
  have hrem := add_nonneg (sub_nonneg.mpr hbound)
    (mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr htbound))
  exact ⟨hagg, hrem⟩

/-- Both 2019 square-root conjectures in exact polar variables. -/
theorem liu_conjectures (n : ℕ) (hn : 3 ≤ n) (u φ : ℕ → ℝ)
    (hu : ∀ i, i ≤ n → 0 < u i) (hcyc : u n = u 0)
    (hφ : φ n = φ 0 + Real.pi)
    (hα : ∀ i < n, 0 < φ (i+1)-φ i ∧ φ (i+1)-φ i < Real.pi/2) :
    let c := Real.cos (Real.pi/n)
    let af := fun i => a (u i) (u (i+1)) (φ (i+1)-φ i)
    let wf := fun i => w2 (u i) (u (i+1)) (φ (i+1)-φ i)
    let rf := fun i => r2 (u i) (u (i+1)) (φ (i+1)-φ i)
    ((∑ i ∈ Finset.range n, wf i) ≤ c * ∑ i ∈ Finset.range n,
      Real.sqrt (af i^2 + wf i^2)) ∧
    ((∑ i ∈ Finset.range n, rf i) ≤ c * ∑ i ∈ Finset.range n,
      Real.sqrt (af i^2 + rf i^2)) := by
  dsimp only
  let wf := fun i => w2 (u i) (u (i+1)) (φ (i+1)-φ i)
  let rf := fun i => r2 (u i) (u (i+1)) (φ (i+1)-φ i)
  have hw : ∀ i < n, 0 ≤ wf i ∧ wf i ≤ k (u i) (u (i+1)) (φ (i+1)-φ i) := by
    intro i hi
    have h := local_bounds (u i) (u (i+1)) _ (hu i (by omega))
      (hu (i+1) (by omega)) (hα i hi).1 (hα i hi).2
    exact ⟨le_trans h.1 h.2.1,h.2.2.1⟩
  have hr : ∀ i < n, 0 ≤ rf i ∧ rf i ≤ k (u i) (u (i+1)) (φ (i+1)-φ i) := by
    intro i hi
    have h := local_bounds (u i) (u (i+1)) _ (hu i (by omega))
      (hu (i+1) (by omega)) (hα i hi).1 (hα i hi).2
    exact ⟨h.1, le_trans h.2.1 h.2.2.1⟩
  have h1 := polar_remainder n hn u φ wf hu hcyc hφ hα hw
  have h2 := polar_remainder n hn u φ rf hu hcyc hφ hα hr
  constructor
  · exact sub_nonneg.mp (le_trans h1.2 h1.1)
  · exact sub_nonneg.mp (le_trans h2.2 h2.1)

theorem bisector_eq_radius (u v α : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hα : 0 < α) (hα' : α < Real.pi/2) (he : w2 u v α = k u v α) :
    u = v := by
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
    exact ⟨by linarith [Real.pi_pos], hα'⟩)
  have hs : s u v ≠ 0 := by unfold s; positivity
  have h := (div_eq_iff hs).mp he
  unfold k s at h
  have hzero : (2*u*v*Real.cos α)*(u-v)^2 = 0 := by nlinarith
  have hne : 2*u*v*Real.cos α ≠ 0 := by positivity
  have hsq := (mul_eq_zero.mp hzero).resolve_left hne
  nlinarith

theorem cosine_sum_eq_angles (n : ℕ) (hn : 0 < n) (α : ℕ → ℝ)
    (hα : ∀ i < n, 0 < α i ∧ α i < Real.pi/2)
    (hs : ∑ i ∈ Finset.range n, α i = Real.pi)
    (hc : ∑ i ∈ Finset.range n, Real.cos (α i) =
      (n:ℝ) * Real.cos (Real.pi/n)) :
    ∀ i < n, α i = Real.pi/n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  let w := fun _ : ℕ => (1:ℝ)/n
  have hw : ∀ i ∈ Finset.range n, 0 < w i := by
    intro i hi; dsimp [w]; positivity
  have hw1 : ∑ i ∈ Finset.range n, w i = 1 := by
    simp [w, hnR.ne']
  have hm : ∀ i ∈ Finset.range n, α i ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    intro i hi
    have h := hα i (Finset.mem_range.mp hi)
    exact ⟨by linarith [Real.pi_pos],h.2.le⟩
  have havg : (∑ i ∈ Finset.range n, w i • α i) = Real.pi / n := by
    change (∑ i ∈ Finset.range n, ((1:ℝ)/n)*α i) = _
    rw [← Finset.mul_sum, hs]
    ring
  have havgc : (∑ i ∈ Finset.range n, w i • Real.cos (α i)) =
      Real.cos (Real.pi/n) := by
    change (∑ i ∈ Finset.range n, ((1:ℝ)/n)*Real.cos (α i)) = _
    rw [← Finset.mul_sum, hc]
    field_simp
  have hJ := (strictConcaveOn_cos_Icc.map_sum_eq_iff hw hw1 hm).mp
    (by rw [havg, havgc])
  intro i hi
  rw [hJ i (Finset.mem_range.mpr hi), havg]

/-- Equality in either conjecture forces regular polar coordinates. -/
theorem liu_equality_only (n : ℕ) (hn : 3 ≤ n) (u φ t : ℕ → ℝ)
    (hu : ∀ i, i ≤ n → 0 < u i) (hcyc : u n = u 0)
    (hφ : φ n = φ 0 + Real.pi)
    (hα : ∀ i < n, 0 < φ (i+1)-φ i ∧ φ (i+1)-φ i < Real.pi/2)
    (ht : ∀ i < n, 0 ≤ t i ∧ t i ≤ w2 (u i) (u (i+1)) (φ (i+1)-φ i))
    (he : Real.cos (Real.pi/n) * (∑ i ∈ Finset.range n, Real.sqrt
          (a (u i) (u (i+1)) (φ (i+1)-φ i)^2 + t i^2)) =
        ∑ i ∈ Finset.range n, t i) :
    (∀ i ≤ n, u i = u 0) ∧ (∀ i < n, φ (i+1)-φ i = Real.pi/n) := by
  let c := Real.cos (Real.pi/n)
  let α := fun i => φ (i+1)-φ i
  let sf := fun i => s (u i) (u (i+1))
  let kf := fun i => k (u i) (u (i+1)) (α i)
  let wf := fun i => w2 (u i) (u (i+1)) (α i)
  let af := fun i => a (u i) (u (i+1)) (α i)
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hthree : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < Real.pi/(n:ℝ) := by positivity
  have hθ' : Real.pi/(n:ℝ) ≤ Real.pi := by
    apply (div_le_iff₀ hnR).2
    simpa using mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ n by linarith) Real.pi_pos.le
  have hc1 : c < 1 := by
    simpa [c] using Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 by norm_num) hθ' hθ
  have hwbound : ∀ i < n, wf i ≤ kf i := by
    intro i hi
    exact (local_bounds (u i) (u (i+1)) _ (hu i (by omega))
      (hu (i+1) (by omega)) (hα i hi).1 (hα i hi).2).2.2.1
  have htk : ∀ i < n, 0 ≤ t i ∧ t i ≤ kf i := by
    intro i hi; exact ⟨(ht i hi).1, le_trans (ht i hi).2 (hwbound i hi)⟩
  have hagg := polar_remainder n hn u φ t hu hcyc hφ hα htk
  have hK := BarrowCyclic.wolstenholme n hn0 u φ hcyc hφ
  have htelescope := BarrowCyclic.telescope (fun i => u i^2) n
  rw [Finset.sum_sub_distrib, hcyc, sub_self] at htelescope
  have hshift : (∑ i ∈ Finset.range n, u (i+1)^2) =
      ∑ i ∈ Finset.range n, u i^2 := by linarith
  have hs : (∑ i ∈ Finset.range n, sf i) =
      2 * ∑ i ∈ Finset.range n, u i^2 := by
    simp only [sf,s,Finset.sum_add_distrib, hshift]
    ring
  have hk : (∑ i ∈ Finset.range n, kf i) =
      2 * ∑ i ∈ Finset.range n, u i*u (i+1)*Real.cos (φ (i+1)-φ i) := by
    simp only [kf,k,α,mul_assoc,Finset.mul_sum]
  have hbound : (∑ i ∈ Finset.range n, kf i) ≤ c*(∑ i ∈ Finset.range n, sf i) := by
    rw [hk, hs]
    change _ ≤ Real.cos (Real.pi/n) * _
    linarith
  have htbound : (∑ i ∈ Finset.range n, t i) ≤ ∑ i ∈ Finset.range n, kf i :=
    Finset.sum_le_sum (fun i hi => (htk i (Finset.mem_range.mp hi)).2)
  have hgap := Barrow.equality_gap c (∑ i ∈ Finset.range n, sf i)
    (∑ i ∈ Finset.range n, kf i) (∑ i ∈ Finset.range n, t i)
    (∑ i ∈ Finset.range n, Real.sqrt (af i^2+t i^2))
    hc1 hbound htbound hagg.1 he
  have hzero : (∑ i ∈ Finset.range n, (kf i-t i)) = 0 := by
    rw [Finset.sum_sub_distrib, hgap.1, sub_self]
  have hlocal := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => sub_nonneg.mpr (htk i (Finset.mem_range.mp hi)).2)).mp hzero
  have hnext : ∀ i < n, u i = u (i+1) := by
    intro i hi
    have heq := hlocal i (Finset.mem_range.mpr hi)
    have h1 : wf i = kf i := by linarith [(ht i hi).2,hwbound i hi]
    exact bisector_eq_radius _ _ _ (hu i (by omega)) (hu (i+1) (by omega))
      (hα i hi).1 (hα i hi).2 h1
  have hconst : ∀ i ≤ n, u i = u 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [← hnext i (by omega)]
      exact ih (by omega)
  have hS : ∑ i ∈ Finset.range n, sf i = (n:ℝ)*(2*u 0^2) := by
    calc
      _ = ∑ i ∈ Finset.range n, (2*u 0^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp only [sf,s,hconst i (by omega),hconst (i+1) (by omega)]
        ring
      _ = _ := by simp
  have hK' : ∑ i ∈ Finset.range n, kf i =
      (2*u 0^2) * ∑ i ∈ Finset.range n, Real.cos (α i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [kf,k,hconst i (by omega),hconst (i+1) (by omega)]
    ring
  have hcSum : ∑ i ∈ Finset.range n, Real.cos (α i) =
      (n:ℝ)*Real.cos (Real.pi/n) := by
    have h := hgap.2
    rw [hS, hK'] at h
    have heq : (2*u 0^2) * (∑ i ∈ Finset.range n, Real.cos (α i)) =
        (2*u 0^2) * ((n:ℝ)*Real.cos (Real.pi/n)) := by
      change _ = _; unfold c at h; nlinarith only [h]
    exact (mul_left_cancel₀ (by have := hu 0 (by omega); positivity : 2*u 0^2 ≠ 0)) heq
  have hαSum := BarrowCyclic.telescope φ n
  rw [hφ] at hαSum
  have hsα : ∑ i ∈ Finset.range n, α i = Real.pi := by dsimp [α]; linarith
  exact ⟨hconst,cosine_sum_eq_angles n hn0 α hα hsα hcSum⟩

/-- Exact sharpness on a centred regular polygon, first at one edge. -/
theorem regular_edge (q α : ℝ) (hq : 0 < q)
    (hα : 0 < α) (hα' : α < Real.pi/2) :
    Real.cos α * Real.sqrt (a q q α^2 + w2 q q α^2) = w2 q q α ∧
    Real.cos α * Real.sqrt (a q q α^2 + r2 q q α^2) = r2 q q α := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo (show α ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
    exact ⟨by linarith [Real.pi_pos], hα'⟩)
  have ha : a q q α = 2*q^2*Real.sin α := by
    unfold a
    rw [show (q^2-q^2)^2+4*q^2*q^2*Real.sin α^2 = (2*q^2*Real.sin α)^2 by ring,
      Real.sqrt_sq (by positivity)]
  have hw : w2 q q α = 2*q^2*Real.cos α := by
    unfold w2 s
    field_simp
    ring
  have hr : r2 q q α = 2*q^2*Real.cos α := by
    unfold r2
    rw [ha]
    field_simp
    ring
  have hroot : Real.sqrt ((2*q^2*Real.sin α)^2+(2*q^2*Real.cos α)^2) = 2*q^2 := by
    rw [show (2*q^2*Real.sin α)^2+(2*q^2*Real.cos α)^2 =
       (2*q^2)^2*(Real.sin α^2+Real.cos α^2) by ring,
       Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq (by positivity)]
  rw [ha,hw,hr,hroot]
  constructor <;> ring

/-- All centred regular polar samples attain equality, for every n≥3. -/
theorem liu_regular_equality (n : ℕ) (hn : 3 ≤ n) (u φ : ℕ → ℝ)
    (hu : 0 < u 0) (hreg : ∀ i ≤ n, u i = u 0)
    (hang : ∀ i < n, φ (i+1)-φ i = Real.pi/n) :
    let c := Real.cos (Real.pi/n)
    let af := fun i => a (u i) (u (i+1)) (φ (i+1)-φ i)
    let wf := fun i => w2 (u i) (u (i+1)) (φ (i+1)-φ i)
    let rf := fun i => r2 (u i) (u (i+1)) (φ (i+1)-φ i)
    c * (∑ i ∈ Finset.range n, Real.sqrt (af i^2 + wf i^2)) = ∑ i ∈ Finset.range n, wf i ∧
    c * (∑ i ∈ Finset.range n, Real.sqrt (af i^2 + rf i^2)) = ∑ i ∈ Finset.range n, rf i := by
  dsimp only
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hthree : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < Real.pi/(n:ℝ) := by positivity
  have hθ' : Real.pi/(n:ℝ) < Real.pi/2 := by
    apply (div_lt_iff₀ hnR).2
    calc
      Real.pi < Real.pi/2*3 := by linarith [Real.pi_pos]
      _ ≤ Real.pi/2*n := mul_le_mul_of_nonneg_left hthree (by positivity)
  have hloc := regular_edge (u 0) (Real.pi/n) hu hθ hθ'
  constructor <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i hi
  · have hi' := Finset.mem_range.mp hi
    rw [hreg i (by omega), hreg (i+1) (by omega), hang i hi']
    exact hloc.1
  · have hi' := Finset.mem_range.mp hi
    rw [hreg i (by omega), hreg (i+1) (by omega), hang i hi']
    exact hloc.2

end
end BarrowPolar

#print axioms BarrowPolar.polar_remainder
#print axioms BarrowPolar.liu_conjectures

#print axioms BarrowPolar.liu_equality_only

#print axioms BarrowPolar.liu_regular_equality
