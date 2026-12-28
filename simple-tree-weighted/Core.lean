import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Local combinatorial and arithmetic certificates for the weighted
simple k-tree theorem. The graph-construction induction is in the paper. -/
namespace SimpleTreeWeighted
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

def Separate (F : Finset V) (P : V → Finset C) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Disjoint (P x) (P y)

theorem overlap_forces_omission {F : Finset V} {P : V → Finset C}
    {x y z w : V} {c : C}
    (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y)
    (hcx : c ∈ P x) (hcy : c ∈ P y)
    (h : Separate (insert w (F.erase z)) P) : z = x ∨ z = y := by
  by_contra hn
  push_neg at hn
  have hx' : x ∈ insert w (F.erase z) := by
    exact mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hn.1, hx⟩)
  have hy' : y ∈ insert w (F.erase z) := by
    exact mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hn.2, hy⟩)
  exact (Finset.disjoint_left.mp (h x hx' y hy' hxy) hcx hcy)

theorem fresh_share_forces_omission {F : Finset V} {P : V → Finset C}
    {x z w : V} {c : C}
    (hx : x ∈ F) (hw : w ∉ F)
    (hcx : c ∈ P x) (hcw : c ∈ P w)
    (h : Separate (insert w (F.erase z)) P) : z = x := by
  by_contra hn
  have hx' : x ∈ insert w (F.erase z) := by
    exact mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hn, hx⟩)
  have hwx : w ≠ x := by
    intro he
    exact hw (he.symm ▸ hx)
  exact (Finset.disjoint_left.mp (h w (mem_insert_self _ _) x hx' hwx) hcw hcx)

theorem at_most_two_children {F : Finset V} {P : V → Finset C}
    {x y w : V} {c : C}
    (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y)
    (hcx : c ∈ P x) (hcy : c ∈ P y) :
    (by classical exact (F.filter (fun z => Separate (insert w (F.erase z)) P)).card ≤ 2) := by
  classical
  have hsub : F.filter (fun z => Separate (insert w (F.erase z)) P) ⊆ {x,y} := by
    intro z hz
    have hh := overlap_forces_omission hx hy hxy hcx hcy (mem_filter.mp hz).2
    simpa using hh
  exact (card_le_card hsub).trans (by simp [hxy])

theorem at_most_one_child {F : Finset V} {P : V → Finset C}
    {x w : V} {c : C}
    (hx : x ∈ F) (hw : w ∉ F) (hcx : c ∈ P x) (hcw : c ∈ P w) :
    (by classical exact (F.filter (fun z => Separate (insert w (F.erase z)) P)).card ≤ 1) := by
  classical
  have hsub : F.filter (fun z => Separate (insert w (F.erase z)) P) ⊆ {x} := by
    intro z hz
    have hh := fresh_share_forces_omission hx hw hcx hcw (mem_filter.mp hz).2
    simpa using hh
  exact (card_le_card hsub).trans (by simp)

theorem palette_card {F : Finset V} {P : V → Finset C}
    (h : ∀ x ∈ F, (P x).card = 2) :
    (F.sigma P).card = 2 * F.card := by
  rw [Finset.card_sigma]
  calc
    ∑ x ∈ F, (P x).card = ∑ _x ∈ F, 2 := sum_congr rfl h
    _ = 2 * F.card := by simp [Nat.mul_comm]

theorem overlap_palette_card {F : Finset V} {P : V → Finset C}
    (h : ∀ x ∈ F, (P x).card = 2)
    {x y : V} {c : C} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x ≠ y) (hcx : c ∈ P x) (hcy : c ∈ P y) :
    (F.biUnion P).card < 2 * F.card := by
  classical
  let S := F.sigma P
  let proj : (Σ _ : V, C) → C := Sigma.snd
  have he : S.image proj = F.biUnion P := by
    ext d
    simp only [mem_image, mem_biUnion, S, mem_sigma]
    constructor
    · rintro ⟨⟨v,e⟩, ⟨hv,he⟩, rfl⟩
      exact ⟨v,hv,he⟩
    · rintro ⟨v,hv,hd⟩
      exact ⟨⟨v,d⟩,⟨hv,hd⟩,rfl⟩
  have hn : ¬ Set.InjOn proj S := by
    intro hi
    have hxx : (⟨x,c⟩ : Sigma (fun _ : V => C)) ∈ S := mem_sigma.mpr ⟨hx,hcx⟩
    have hyy : (⟨y,c⟩ : Sigma (fun _ : V => C)) ∈ S := mem_sigma.mpr ⟨hy,hcy⟩
    have hh := hi hxx hyy (show proj ⟨x,c⟩ = proj ⟨y,c⟩ from rfl)
    exact hxy (congrArg Sigma.fst hh)
  have hlt : (S.image proj).card < S.card := by
    exact lt_of_le_of_ne card_image_le (fun heq => hn (card_image_iff.mp heq))
  rw [he] at hlt
  simpa only [S, palette_card h] using hlt

theorem separate_palette_card {F : Finset V} {P : V → Finset C}
    (h : ∀ x ∈ F, (P x).card = 2) (hs : Separate F P) :
    (F.biUnion P).card = 2 * F.card := by
  rw [card_biUnion]
  · calc
      ∑ x ∈ F, (P x).card = ∑ _x ∈ F, 2 := sum_congr rfl h
      _ = 2 * F.card := by simp [Nat.mul_comm]
  · exact hs

theorem absent_overlap {F : Finset V} {P : V → Finset C}
    {A : Finset C} {k : ℕ} (hF : F.card = k) (hA : A.card = 2*k+1)
    (hP : ∀ x ∈ F, (P x).card = 2)
    (hsub : F.biUnion P ⊆ A)
    {x y : V} {c : C} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x ≠ y) (hcx : c ∈ P x) (hcy : c ∈ P y) :
    2 ≤ (A \ F.biUnion P).card := by
  have hlt := overlap_palette_card hP hx hy hxy hcx hcy
  rw [card_sdiff hsub, hA]
  rw [hF] at hlt
  omega

theorem absent_separate {F : Finset V} {P : V → Finset C}
    {A : Finset C} {k : ℕ} (hF : F.card = k) (hA : A.card = 2*k+1)
    (hP : ∀ x ∈ F, (P x).card = 2)
    (hsub : F.biUnion P ⊆ A) (hs : Separate F P) :
    (A \ F.biUnion P).card = 1 := by
  rw [card_sdiff hsub, hA, separate_palette_card hP hs, hF]
  omega

theorem weight_average {s : Finset V} {A : Finset C}
    (P : V → Finset C) (w : V → ℝ)
    (hp : ∀ x ∈ s, (P x).card = 2)
    (hsub : ∀ x ∈ s, P x ⊆ A) :
    (∑ c ∈ A, ∑ x ∈ s, if c ∈ P x then w x else 0) = 2 * (∑ x ∈ s, w x) := by
  rw [sum_comm]
  calc
    (∑ x ∈ s, ∑ c ∈ A, if c ∈ P x then w x else 0)
       = (∑ x ∈ s, 2 * w x) := by
          apply sum_congr rfl
          intro x hx
          rw [← sum_filter]
          have he : A.filter (fun c => c ∈ P x) = P x := by
            ext c
            simp only [mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hsub x hx h, h⟩⟩
          rw [he, sum_const, hp x hx]
          norm_num
    _ = 2 * (∑ x ∈ s, w x) := by rw [mul_sum]

theorem recurrence (k : ℕ) (hk : 1 ≤ k) :
    (2 / (2*(k:ℝ)-1)) / (1 + 2/(2*(k:ℝ)-1)) = 2/(2*(k:ℝ)+1) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (2*(k:ℝ)-1) ≠ 0 := by linarith
  have h2 : (2*(k:ℝ)+1) ≠ 0 := by linarith
  have h3 : 1 + 2/(2*(k:ℝ)-1) ≠ 0 := by
    have hpos : 0 < 2 / (2*(k:ℝ)-1) := div_pos (by norm_num) (by linarith)
    linarith
  apply (div_eq_iff h3).2
  field_simp [h1, h2]
  <;> ring

#print axioms overlap_forces_omission
#print axioms fresh_share_forces_omission
#print axioms at_most_two_children
#print axioms at_most_one_child
#print axioms palette_card
#print axioms overlap_palette_card
#print axioms separate_palette_card
#print axioms absent_overlap
#print axioms absent_separate
#print axioms weight_average
#print axioms recurrence
end SimpleTreeWeighted
