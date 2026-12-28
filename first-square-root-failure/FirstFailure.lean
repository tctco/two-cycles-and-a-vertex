import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset

namespace SquareRootFailure
def linked {n : ℕ} (d : List ℕ) (x y : ZMod n) : Prop :=
  x = y ∨ (y - x).val ∈ d ∨ (x - y).val ∈ d

instance {n : ℕ} (d : List ℕ) (x y : ZMod n) [NeZero n] :
    Decidable (linked d x y) := by unfold linked; infer_instance

def cluster {n : ℕ} (d : List ℕ) (S : Finset (ZMod n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, linked d x y → linked d y z → linked d x z

instance {n : ℕ} (d : List ℕ) (S : Finset (ZMod n)) [NeZero n] :
    Decidable (cluster d S) := by unfold cluster; infer_instance

theorem linked_translate {n : ℕ} (d : List ℕ) (a x y : ZMod n) :
    linked d (x-a) (y-a) ↔ linked d x y := by
  simp only [linked, sub_left_inj, sub_sub_sub_cancel_right]

theorem cluster_translate {n : ℕ} (d : List ℕ) (a : ZMod n)
    (S : Finset (ZMod n)) (h : cluster d S) :
    cluster d (S.image (fun x => x-a)) := by
  intro x hx y hy z hz hxy hyz
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
  rw [linked_translate] at hxy hyz ⊢
  exact h x0 hx0 y0 hy0 z0 hz0 hxy hyz

theorem upper_from_anchored {n : ℕ} [NeZero n] (d : List ℕ)
    (h : ∀ T ∈ (Finset.univ.erase (0 : ZMod n)).powersetCard 4,
      ¬ cluster d (insert 0 T)) (S : Finset (ZMod n))
    (hs : cluster d S) : S.card ≤ 4 := by
  by_contra hn
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  have hc : cluster d T := fun x hx y hy z hz => hs x (hTS hx) y (hTS hy) z (hTS hz)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let U := T.image (fun x => x-a)
  have hU : U.card = 5 := by
    unfold U
    rw [Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h)]
    exact hcard
  have hz : (0 : ZMod n) ∈ U := Finset.mem_image.mpr ⟨a, ha, sub_self a⟩
  have hmem : U.erase 0 ∈ (Finset.univ.erase (0 : ZMod n)).powersetCard 4 := by
    rw [Finset.mem_powersetCard]
    constructor
    · exact Finset.erase_subset_erase _ (Finset.subset_univ U)
    · rw [Finset.card_erase_of_mem hz, hU]
  apply h _ hmem
  rw [Finset.insert_erase hz]
  exact cluster_translate d a T hc

def d17 : List ℕ := [1,3,4,5,6]
def d20 : List ℕ := [1,3,4,5,6,7]


def tripleGood {n : ℕ} (d : List ℕ) (a b c : ZMod n) [NeZero n] : Bool :=
  let ab := decide (linked d a b)
  let bc := decide (linked d b c)
  let ac := decide (linked d a c)
  !(ab && bc && !ac) && !(ab && ac && !bc) && !(bc && ac && !ab)

theorem linked_symm {n : ℕ} (d : List ℕ) (a b : ZMod n) :
    linked d a b ↔ linked d b a := by

  unfold linked
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · intro h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem triple_good_of_cluster {n : ℕ} [NeZero n] (d : List ℕ)
    (S : Finset (ZMod n)) (h : cluster d S)
    (a b c : ZMod n) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    tripleGood d a b c = true := by
  unfold tripleGood
  by_cases hab : linked d a b <;>
    by_cases hbc : linked d b c <;>
    by_cases hac : linked d a c <;>
    simp [hab,hbc,hac]
  · exact hac (h a ha b hb c hc hab hbc)
  · exact hbc (h b hb a ha c hc ((linked_symm d a b).mp hab) hac)
  · exact hab (h a ha c hc b hb hac ((linked_symm d b c).mp hbc))

def good5 {n : ℕ} [NeZero n] (d : List ℕ) (a b c e : ZMod n) : Bool :=
  tripleGood d 0 a b && tripleGood d 0 a c && tripleGood d 0 a e &&
  tripleGood d 0 b c && tripleGood d 0 b e && tripleGood d 0 c e &&
  tripleGood d a b c && tripleGood d a b e && tripleGood d a c e && tripleGood d b c e

theorem good5_of_cluster {n : ℕ} [NeZero n] (d : List ℕ) (a b c e : ZMod n)
    (h : cluster d ({0,a,b,c,e} : Finset (ZMod n))) :
    good5 d a b c e = true := by
  unfold good5
  repeat' rw [Bool.and_eq_true]
  repeat' constructor
  all_goals apply triple_good_of_cluster d _ h <;> simp


theorem small_pair {n : ℕ} [NeZero n] (hn : n ≤ 20)
    (T : Finset (ZMod n)) (ht : T.card = 5) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ (y-x).val ≤ 4 := by
  obtain ⟨x,hx,y,hy,hxy,heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := T) (t := Finset.range 4) (f := fun z : ZMod n => z.val / 5)
      (by rw [Finset.card_range, ht]; decide)
      (by intro z hz; rw [Finset.mem_range]; dsimp; have := ZMod.val_lt z; omega)
  by_cases h : x.val ≤ y.val
  · exact ⟨x,hx,y,hy,hxy,by rw [ZMod.val_sub h]; omega⟩
  · exact ⟨y,hy,x,hx,hxy.symm,by rw [ZMod.val_sub (show y.val ≤ x.val by omega)]; omega⟩

theorem upper_small_pair {n : ℕ} [NeZero n] (hn : n ≤ 20) (d : List ℕ)
    (h : ∀ a b c e : ZMod n, a.val ≤ 4 →
      a ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 →
      a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
      good5 d a b c e = false) (S : Finset (ZMod n)) (hs : cluster d S) :
      S.card ≤ 4 := by
  by_contra hcard
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  have hc : cluster d T := fun x hx y hy z hz => hs x (hTS hx) y (hTS hy) z (hTS hz)
  obtain ⟨x,hx,y,hy,hxy,hsmall⟩ := small_pair hn T hT
  let a := y-x
  let U := T.image (fun z => z-x)
  have hU : U.card = 5 := by
    unfold U
    rw [Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h)]
    exact hT
  have hz : (0 : ZMod n) ∈ U := Finset.mem_image.mpr ⟨x,hx,sub_self x⟩
  have ha : a ∈ U := Finset.mem_image.mpr ⟨y,hy,rfl⟩
  have hane : a ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hae : a ∈ U.erase 0 := Finset.mem_erase.mpr ⟨hane,ha⟩
  have hcardR : ((U.erase 0).erase a).card = 3 := by
    rw [Finset.card_erase_of_mem hae, Finset.card_erase_of_mem hz, hU]
  obtain ⟨b,c,e,hbc,hbe,hce,hr⟩ := Finset.card_eq_three.mp hcardR
  have hV : insert a ({b,c,e} : Finset (ZMod n)) = U.erase 0 := by
    rw [← hr, Finset.insert_erase hae]
  have hW : insert 0 (insert a ({b,c,e} : Finset (ZMod n))) = U := by
    rw [hV, Finset.insert_erase hz]
  have hsV : ∀ z ∈ ({b,c,e} : Finset (ZMod n)), z ≠ a ∧ z ≠ 0 := by
    intro z hz
    rw [← hr] at hz
    exact ⟨(Finset.mem_erase.mp hz).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1⟩
  have hb := hsV b (by simp)
  have hcc := hsV c (by simp)
  have he := hsV e (by simp)
  have hfalse := h a b c e hsmall hane hb.2 hcc.2 he.2 hb.1.symm hcc.1.symm he.1.symm hbc hbe hce
  have hclU := cluster_translate d x T hc
  change cluster d U at hclU
  rw [← hW] at hclU
  have htrue := good5_of_cluster d a b c e hclU
  rw [hfalse] at htrue
  contradiction


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tuple17_1 (b : ZMod 17) : ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ b → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) b c e = false := by
  fin_cases b
  · intro c e ha hb; exact False.elim (hb rfl)
  · intro c e ha hb hc he hab; exact False.elim (hab rfl)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (2 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (2 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (2 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (3 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (3 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (3 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (4 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (4 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (4 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (5 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (5 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (5 : ZMod 17) ≠ c → (5 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (5 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (6 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (6 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (6 : ZMod 17) ≠ c → (6 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (6 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (7 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (7 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (7 : ZMod 17) ≠ c → (7 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (7 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (8 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (8 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (8 : ZMod 17) ≠ c → (8 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (8 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (9 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (9 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (9 : ZMod 17) ≠ c → (9 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (9 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (10 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (10 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (10 : ZMod 17) ≠ c → (10 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (10 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (11 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (11 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (11 : ZMod 17) ≠ c → (11 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (11 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (12 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (12 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (12 : ZMod 17) ≠ c → (12 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (12 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (13 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (13 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (13 : ZMod 17) ≠ c → (13 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (13 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (14 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (14 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (14 : ZMod 17) ≠ c → (14 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (14 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (15 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (15 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (15 : ZMod 17) ≠ c → (15 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (15 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (1 : ZMod 17) ≠ 0 → (16 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 17) ≠ (16 : ZMod 17) → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → (16 : ZMod 17) ≠ c → (16 : ZMod 17) ≠ e → c ≠ e → good5 d17 (1 : ZMod 17) (16 : ZMod 17) c e = false from by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tuple17_2 (b : ZMod 17) : ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ b → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) b c e = false := by
  fin_cases b
  · intro c e ha hb; exact False.elim (hb rfl)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (1 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (1 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (1 : ZMod 17) c e = false from by decide)
  · intro c e ha hb hc he hab; exact False.elim (hab rfl)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (3 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (3 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (3 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (4 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (4 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (4 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (5 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (5 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (5 : ZMod 17) ≠ c → (5 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (5 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (6 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (6 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (6 : ZMod 17) ≠ c → (6 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (6 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (7 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (7 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (7 : ZMod 17) ≠ c → (7 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (7 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (8 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (8 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (8 : ZMod 17) ≠ c → (8 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (8 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (9 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (9 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (9 : ZMod 17) ≠ c → (9 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (9 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (10 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (10 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (10 : ZMod 17) ≠ c → (10 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (10 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (11 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (11 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (11 : ZMod 17) ≠ c → (11 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (11 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (12 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (12 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (12 : ZMod 17) ≠ c → (12 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (12 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (13 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (13 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (13 : ZMod 17) ≠ c → (13 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (13 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (14 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (14 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (14 : ZMod 17) ≠ c → (14 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (14 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (15 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (15 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (15 : ZMod 17) ≠ c → (15 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (15 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (2 : ZMod 17) ≠ 0 → (16 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 17) ≠ (16 : ZMod 17) → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → (16 : ZMod 17) ≠ c → (16 : ZMod 17) ≠ e → c ≠ e → good5 d17 (2 : ZMod 17) (16 : ZMod 17) c e = false from by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tuple17_3 (b : ZMod 17) : ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ b → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) b c e = false := by
  fin_cases b
  · intro c e ha hb; exact False.elim (hb rfl)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (1 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (1 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (1 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (2 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (2 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (2 : ZMod 17) c e = false from by decide)
  · intro c e ha hb hc he hab; exact False.elim (hab rfl)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (4 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (4 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (4 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (5 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (5 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (5 : ZMod 17) ≠ c → (5 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (5 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (6 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (6 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (6 : ZMod 17) ≠ c → (6 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (6 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (7 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (7 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (7 : ZMod 17) ≠ c → (7 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (7 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (8 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (8 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (8 : ZMod 17) ≠ c → (8 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (8 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (9 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (9 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (9 : ZMod 17) ≠ c → (9 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (9 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (10 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (10 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (10 : ZMod 17) ≠ c → (10 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (10 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (11 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (11 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (11 : ZMod 17) ≠ c → (11 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (11 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (12 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (12 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (12 : ZMod 17) ≠ c → (12 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (12 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (13 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (13 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (13 : ZMod 17) ≠ c → (13 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (13 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (14 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (14 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (14 : ZMod 17) ≠ c → (14 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (14 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (15 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (15 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (15 : ZMod 17) ≠ c → (15 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (15 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (3 : ZMod 17) ≠ 0 → (16 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 17) ≠ (16 : ZMod 17) → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → (16 : ZMod 17) ≠ c → (16 : ZMod 17) ≠ e → c ≠ e → good5 d17 (3 : ZMod 17) (16 : ZMod 17) c e = false from by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tuple17_4 (b : ZMod 17) : ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ b → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) b c e = false := by
  fin_cases b
  · intro c e ha hb; exact False.elim (hb rfl)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (1 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (1 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (1 : ZMod 17) ≠ c → (1 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (1 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (2 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (2 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (2 : ZMod 17) ≠ c → (2 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (2 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (3 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (3 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (3 : ZMod 17) ≠ c → (3 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (3 : ZMod 17) c e = false from by decide)
  · intro c e ha hb hc he hab; exact False.elim (hab rfl)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (5 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (5 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (5 : ZMod 17) ≠ c → (5 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (5 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (6 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (6 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (6 : ZMod 17) ≠ c → (6 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (6 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (7 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (7 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (7 : ZMod 17) ≠ c → (7 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (7 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (8 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (8 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (8 : ZMod 17) ≠ c → (8 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (8 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (9 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (9 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (9 : ZMod 17) ≠ c → (9 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (9 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (10 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (10 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (10 : ZMod 17) ≠ c → (10 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (10 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (11 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (11 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (11 : ZMod 17) ≠ c → (11 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (11 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (12 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (12 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (12 : ZMod 17) ≠ c → (12 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (12 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (13 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (13 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (13 : ZMod 17) ≠ c → (13 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (13 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (14 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (14 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (14 : ZMod 17) ≠ c → (14 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (14 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (15 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (15 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (15 : ZMod 17) ≠ c → (15 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (15 : ZMod 17) c e = false from by decide)
  · exact (show ∀ c e : ZMod 17, (4 : ZMod 17) ≠ 0 → (16 : ZMod 17) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 17) ≠ (16 : ZMod 17) → (4 : ZMod 17) ≠ c → (4 : ZMod 17) ≠ e → (16 : ZMod 17) ≠ c → (16 : ZMod 17) ≠ e → c ≠ e → good5 d17 (4 : ZMod 17) (16 : ZMod 17) c e = false from by decide)

theorem checkedTuples17 (a : ZMod 17) (hsmall : a.val ≤ 4) (b : ZMod 17) :
    ∀ c e : ZMod 17, a ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d17 a b c e = false := by
  have hh : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 := by omega
  rcases hh with hh | hh | hh | hh | hh
  · have ha : a = 0 := (ZMod.val_eq_zero a).mp hh
    subst a
    intro c e h0
    exact False.elim (h0 rfl)
  · have ha : a = 1 := ZMod.val_injective 17 (hh.trans (by decide))
    subst a
    exact tuple17_1 b
  · have ha : a = 2 := ZMod.val_injective 17 (hh.trans (by decide))
    subst a
    exact tuple17_2 b
  · have ha : a = 3 := ZMod.val_injective 17 (hh.trans (by decide))
    subst a
    exact tuple17_3 b
  · have ha : a = 4 := ZMod.val_injective 17 (hh.trans (by decide))
    subst a
    exact tuple17_4 b

theorem exact17 (S : Finset (ZMod 17)) (h : cluster d17 S) : S.card ≤ 4 :=
  upper_small_pair (by decide) d17 (fun a b c e hsmall => checkedTuples17 a hsmall b c e) S h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tuple20_1 (b : ZMod 20) : ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ b → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) b c e = false := by
  fin_cases b
  · intro c e ha hb; exact False.elim (hb rfl)
  · intro c e ha hb hc he hab; exact False.elim (hab rfl)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (2 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (2 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (2 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (3 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (3 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (3 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (4 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (4 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (4 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (5 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (5 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (5 : ZMod 20) ≠ c → (5 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (5 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (6 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (6 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (6 : ZMod 20) ≠ c → (6 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (6 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (7 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (7 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (7 : ZMod 20) ≠ c → (7 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (7 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (8 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (8 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (8 : ZMod 20) ≠ c → (8 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (8 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (9 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (9 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (9 : ZMod 20) ≠ c → (9 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (9 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (10 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (10 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (10 : ZMod 20) ≠ c → (10 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (10 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (11 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (11 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (11 : ZMod 20) ≠ c → (11 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (11 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (12 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (12 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (12 : ZMod 20) ≠ c → (12 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (12 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (13 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (13 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (13 : ZMod 20) ≠ c → (13 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (13 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (14 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (14 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (14 : ZMod 20) ≠ c → (14 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (14 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (15 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (15 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (15 : ZMod 20) ≠ c → (15 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (15 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (16 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (16 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (16 : ZMod 20) ≠ c → (16 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (16 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (17 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (17 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (17 : ZMod 20) ≠ c → (17 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (17 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (18 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (18 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (18 : ZMod 20) ≠ c → (18 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (18 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (1 : ZMod 20) ≠ 0 → (19 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (1 : ZMod 20) ≠ (19 : ZMod 20) → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → (19 : ZMod 20) ≠ c → (19 : ZMod 20) ≠ e → c ≠ e → good5 d20 (1 : ZMod 20) (19 : ZMod 20) c e = false from by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tuple20_2 (b : ZMod 20) : ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ b → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) b c e = false := by
  fin_cases b
  · intro c e ha hb; exact False.elim (hb rfl)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (1 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (1 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (1 : ZMod 20) c e = false from by decide)
  · intro c e ha hb hc he hab; exact False.elim (hab rfl)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (3 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (3 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (3 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (4 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (4 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (4 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (5 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (5 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (5 : ZMod 20) ≠ c → (5 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (5 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (6 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (6 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (6 : ZMod 20) ≠ c → (6 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (6 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (7 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (7 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (7 : ZMod 20) ≠ c → (7 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (7 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (8 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (8 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (8 : ZMod 20) ≠ c → (8 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (8 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (9 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (9 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (9 : ZMod 20) ≠ c → (9 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (9 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (10 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (10 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (10 : ZMod 20) ≠ c → (10 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (10 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (11 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (11 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (11 : ZMod 20) ≠ c → (11 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (11 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (12 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (12 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (12 : ZMod 20) ≠ c → (12 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (12 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (13 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (13 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (13 : ZMod 20) ≠ c → (13 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (13 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (14 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (14 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (14 : ZMod 20) ≠ c → (14 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (14 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (15 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (15 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (15 : ZMod 20) ≠ c → (15 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (15 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (16 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (16 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (16 : ZMod 20) ≠ c → (16 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (16 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (17 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (17 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (17 : ZMod 20) ≠ c → (17 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (17 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (18 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (18 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (18 : ZMod 20) ≠ c → (18 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (18 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (2 : ZMod 20) ≠ 0 → (19 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (2 : ZMod 20) ≠ (19 : ZMod 20) → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → (19 : ZMod 20) ≠ c → (19 : ZMod 20) ≠ e → c ≠ e → good5 d20 (2 : ZMod 20) (19 : ZMod 20) c e = false from by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tuple20_3 (b : ZMod 20) : ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ b → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) b c e = false := by
  fin_cases b
  · intro c e ha hb; exact False.elim (hb rfl)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (1 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (1 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (1 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (2 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (2 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (2 : ZMod 20) c e = false from by decide)
  · intro c e ha hb hc he hab; exact False.elim (hab rfl)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (4 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (4 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (4 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (5 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (5 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (5 : ZMod 20) ≠ c → (5 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (5 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (6 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (6 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (6 : ZMod 20) ≠ c → (6 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (6 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (7 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (7 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (7 : ZMod 20) ≠ c → (7 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (7 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (8 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (8 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (8 : ZMod 20) ≠ c → (8 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (8 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (9 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (9 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (9 : ZMod 20) ≠ c → (9 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (9 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (10 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (10 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (10 : ZMod 20) ≠ c → (10 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (10 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (11 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (11 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (11 : ZMod 20) ≠ c → (11 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (11 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (12 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (12 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (12 : ZMod 20) ≠ c → (12 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (12 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (13 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (13 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (13 : ZMod 20) ≠ c → (13 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (13 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (14 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (14 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (14 : ZMod 20) ≠ c → (14 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (14 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (15 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (15 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (15 : ZMod 20) ≠ c → (15 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (15 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (16 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (16 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (16 : ZMod 20) ≠ c → (16 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (16 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (17 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (17 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (17 : ZMod 20) ≠ c → (17 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (17 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (18 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (18 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (18 : ZMod 20) ≠ c → (18 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (18 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (3 : ZMod 20) ≠ 0 → (19 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (3 : ZMod 20) ≠ (19 : ZMod 20) → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → (19 : ZMod 20) ≠ c → (19 : ZMod 20) ≠ e → c ≠ e → good5 d20 (3 : ZMod 20) (19 : ZMod 20) c e = false from by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tuple20_4 (b : ZMod 20) : ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ b → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) b c e = false := by
  fin_cases b
  · intro c e ha hb; exact False.elim (hb rfl)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (1 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (1 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (1 : ZMod 20) ≠ c → (1 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (1 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (2 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (2 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (2 : ZMod 20) ≠ c → (2 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (2 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (3 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (3 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (3 : ZMod 20) ≠ c → (3 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (3 : ZMod 20) c e = false from by decide)
  · intro c e ha hb hc he hab; exact False.elim (hab rfl)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (5 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (5 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (5 : ZMod 20) ≠ c → (5 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (5 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (6 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (6 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (6 : ZMod 20) ≠ c → (6 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (6 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (7 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (7 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (7 : ZMod 20) ≠ c → (7 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (7 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (8 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (8 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (8 : ZMod 20) ≠ c → (8 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (8 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (9 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (9 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (9 : ZMod 20) ≠ c → (9 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (9 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (10 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (10 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (10 : ZMod 20) ≠ c → (10 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (10 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (11 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (11 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (11 : ZMod 20) ≠ c → (11 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (11 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (12 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (12 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (12 : ZMod 20) ≠ c → (12 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (12 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (13 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (13 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (13 : ZMod 20) ≠ c → (13 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (13 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (14 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (14 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (14 : ZMod 20) ≠ c → (14 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (14 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (15 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (15 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (15 : ZMod 20) ≠ c → (15 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (15 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (16 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (16 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (16 : ZMod 20) ≠ c → (16 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (16 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (17 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (17 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (17 : ZMod 20) ≠ c → (17 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (17 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (18 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (18 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (18 : ZMod 20) ≠ c → (18 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (18 : ZMod 20) c e = false from by decide)
  · exact (show ∀ c e : ZMod 20, (4 : ZMod 20) ≠ 0 → (19 : ZMod 20) ≠ 0 → c ≠ 0 → e ≠ 0 → (4 : ZMod 20) ≠ (19 : ZMod 20) → (4 : ZMod 20) ≠ c → (4 : ZMod 20) ≠ e → (19 : ZMod 20) ≠ c → (19 : ZMod 20) ≠ e → c ≠ e → good5 d20 (4 : ZMod 20) (19 : ZMod 20) c e = false from by decide)

theorem checkedTuples20 (a : ZMod 20) (hsmall : a.val ≤ 4) (b : ZMod 20) :
    ∀ c e : ZMod 20, a ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e → good5 d20 a b c e = false := by
  have hh : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 := by omega
  rcases hh with hh | hh | hh | hh | hh
  · have ha : a = 0 := (ZMod.val_eq_zero a).mp hh
    subst a
    intro c e h0
    exact False.elim (h0 rfl)
  · have ha : a = 1 := ZMod.val_injective 20 (hh.trans (by decide))
    subst a
    exact tuple20_1 b
  · have ha : a = 2 := ZMod.val_injective 20 (hh.trans (by decide))
    subst a
    exact tuple20_2 b
  · have ha : a = 3 := ZMod.val_injective 20 (hh.trans (by decide))
    subst a
    exact tuple20_3 b
  · have ha : a = 4 := ZMod.val_injective 20 (hh.trans (by decide))
    subst a
    exact tuple20_4 b

theorem exact20 (S : Finset (ZMod 20)) (h : cluster d20 S) : S.card ≤ 4 :=
  upper_small_pair (by decide) d20 (fun a b c e hsmall => checkedTuples20 a hsmall b c e) S h

theorem witness17 : ∃ S : Finset (ZMod 17), S.card = 4 ∧ cluster d17 S := by
  refine ⟨{11,12,15,16}, ?_, ?_⟩ <;> decide

theorem witness20 : ∃ S : Finset (ZMod 20), S.card = 4 ∧ cluster d20 S := by
  refine ⟨{14,15,18,19}, ?_, ?_⟩ <;> decide

#print axioms exact17
#print axioms exact20
#print axioms witness17
#print axioms witness20
end SquareRootFailure
