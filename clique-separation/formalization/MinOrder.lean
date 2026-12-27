import GraphFinite
import CycleRigidity

namespace CycleRigidity
open Separation

def Apart (g : α → α → Prop) (A B : List α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ ¬ g x y

theorem apart_append (g : α → α → Prop) (A B C : List α)
    (ab : Apart g A B) (ac : Apart g A C) :
    Apart g A (B ++ C) := by
  intro x hx y hy
  rcases List.mem_append.mp hy with h | h
  · exact ab x hx y h
  · exact ac x hx y h

theorem append_cluster (g : α → α → Prop) (A B : List α)
    (sym : ∀ x y, g x y → g y x)
    (ha : A.Nodup ∧ P3Free g A) (hb : B.Nodup ∧ P3Free g B)
    (ab : Apart g A B) :
    (A ++ B).Nodup ∧ P3Free g (A ++ B) := by
  constructor
  · exact List.pairwise_append.mpr ⟨ha.1, hb.1, fun x hx y hy => (ab x hx y hy).1⟩
  · intro x hx y hy z hz neq xy yz
    rcases List.mem_append.mp hx with hxa | hxb <;>
      rcases List.mem_append.mp hy with hya | hyb <;>
      rcases List.mem_append.mp hz with hza | hzb
    · exact ha.2 x hxa y hya z hza neq xy yz
    · exact False.elim ((ab y hya z hzb).2 yz)
    · exact False.elim ((ab x hxa y hyb).2 xy)
    · exact False.elim ((ab x hxa y hyb).2 xy)
    · exact False.elim ((ab y hya x hxb).2 (sym _ _ xy))
    · exact False.elim ((ab y hya x hxb).2 (sym _ _ xy))
    · exact False.elim ((ab z hza y hyb).2 (sym _ _ yz))
    · exact hb.2 x hxb y hyb z hzb neq xy yz

instance (m x y : Nat) : Decidable (Short m x y) := by
  unfold Short
  infer_instance

/-- A witness triple is consecutive modulo n, pairwise close, and
each of its starts is close to at least one member of the repeated pair. -/
def CoverWitness (n i j a : Nat) : Prop :=
  Short n a ((a+1)%n) ∧ Short n a ((a+2)%n) ∧
  Short n ((a+1)%n) ((a+2)%n) ∧
  (Short n i a ∨ Short n j a) ∧
  (Short n i ((a+1)%n) ∨ Short n j ((a+1)%n)) ∧
  (Short n i ((a+2)%n) ∨ Short n j ((a+2)%n))

instance (n i j a : Nat) : Decidable (CoverWitness n i j a) := by
  unfold CoverWitness
  infer_instance

def HasCover (n : Nat) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬Short n i.val j.val →
    ∃ a : Fin n, CoverWitness n i.val j.val a.val

theorem cover_seven : HasCover 7 := by
  intro i j ne hn
  have ne' : i.val ≠ j.val := fun e => ne (Fin.ext e)
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by omega
  rcases hi with hi | hi | hi | hi | hi | hi | hi <;>
    rcases hj with hj | hj | hj | hj | hj | hj | hj <;>
    rw [hi,hj] at ne' hn ⊢ <;>
    first | contradiction | exact False.elim (hn (by decide)) | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩

theorem cover_eight : HasCover 8 := by
  intro i j ne hn
  have ne' : i.val ≠ j.val := fun e => ne (Fin.ext e)
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by omega
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi <;>
    rcases hj with hj | hj | hj | hj | hj | hj | hj | hj <;>
    rw [hi,hj] at ne' hn ⊢ <;>
    first | contradiction | exact False.elim (hn (by decide)) | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩

/-- Abstract necessary conditions on the tight edge-type row projections.
No reuse of a base vertex is possible for a 7- or 8-cycle. -/
theorem no_reuse (g : α → α → Prop) (n D : Nat)
    (sym : ∀ x y, g x y → g y x)
    (cap : ∀ S : List α, S.Nodup → P3Free g S → S.length ≤ D)
    (W : Nat → List α) (hc : HasCover n)
    (good : ∀ i, i < n → (W i).Nodup ∧ P3Free g (W i))
    (apart : ∀ i j, Short n i j → Apart g (W i) (W j))
    (tight : ∀ a, a < n → (W a).length + (W ((a+1)%n)).length +
      (W ((a+2)%n)).length = D)
    (i j : Nat) (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (x : α) (xi : x ∈ W i) (xj : x ∈ W j) : False := by
  by_cases h : Short n i j
  · exact (apart i j h x xi x xj).1 rfl
  have finne : (⟨i,hi⟩ : Fin n) ≠ ⟨j,hj⟩ := fun e => ne (congrArg Fin.val e)
  obtain ⟨a, hab,hac,hbc, xa,xb,xc⟩ := hc ⟨i,hi⟩ ⟨j,hj⟩ finne h
  let b := (a.val+1)%n
  let c := (a.val+2)%n
  have hab' : Short n a.val b := hab
  have hac' : Short n a.val c := hac
  have hbc' : Short n b c := hbc
  have ab := apart _ _ hab'
  have ac := apart _ _ hac'
  have bc := apart _ _ hbc'
  have abc := append_cluster g (W a.val) (W b ++ W c) sym
    (good _ a.isLt) (append_cluster g _ _ sym (good _ hab'.2.1) (good _ hac'.2.1) bc)
    (apart_append g _ _ _ ab ac)
  have isolated (k : Nat) (hk : Short n i k ∨ Short n j k) :
      Apart g [x] (W k) := by
    intro u hu v hv
    have eq : u = x := by simpa using hu
    subst u
    rcases hk with h | h
    · exact apart i k h x xi v hv
    · exact apart j k h x xj v hv
  have singleton : ([x] : List α).Nodup ∧ P3Free g [x] := by
    constructor
    · simp
    · intro u hu v hv w hw neq uv vw
      have he : u = x := by simpa using hu
      have he' : w = x := by simpa using hw
      exact False.elim (neq (he.trans he'.symm))
  have big := append_cluster g [x] (W a.val ++ (W b ++ W c)) sym
    singleton abc
    (apart_append g _ _ _ (isolated _ xa) (apart_append g _ _ _ (isolated _ xb) (isolated _ xc)))
  have bound := cap _ big.1 big.2
  have eq := tight a.val a.isLt
  simp only [List.length_append, List.length_cons, List.length_nil] at bound
  change (W a.val).length + (W b).length + (W c).length = D at eq
  omega

/-- Pairwise disjoint lists over distinct indices concatenate without repetition. -/
theorem flatten_distinct (W : Nat → List α) (I : List Nat) (nd : I.Nodup)
    (wn : ∀ i ∈ I, (W i).Nodup)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ W i, x ∉ W j) :
    (I.flatMap W).Nodup := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have h := List.nodup_cons.mp nd
    have tail := ih h.2
      (fun j hj => wn j (List.mem_cons_of_mem i hj))
      (fun j hj k hk neq => sep j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk) neq)
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨wn i (by simp),tail,?_⟩
    intro x hx y hy eq
    obtain ⟨j,hj,hyj⟩ := List.mem_flatMap.mp hy
    have neq : i ≠ j := fun e => h.1 (e ▸ hj)
    exact sep i (by simp) j (List.mem_cons_of_mem i hj) neq x hx (eq ▸ hyj)

theorem total_ones (L : List α) : total L (fun _ => 1) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *; omega

theorem length_flatMap_uniform (W : Nat → List α) (I : List Nat) (k : Nat)
    (sz : ∀ i ∈ I, (W i).length = k) :
    (I.flatMap W).length = I.length * k := by
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul, Nat.one_mul]
    rw [sz i (by simp),ih (fun j hj => sz j (List.mem_cons_of_mem i hj))]
    omega

/-- Conditional order bound, starting from the tight row projections.
The graph-to-row hypotheses are used in the conventional proof. -/
theorem tight_projection_order [DecidableEq α] (g : α → α → Prop) (n D k : Nat)
    (G : List α) (W : Nat → List α)
    (Gnd : G.Nodup) (sym : ∀ x y, g x y → g y x)
    (cap : ∀ S : List α, S.Nodup → P3Free g S → S.length ≤ D)
    (hc : HasCover n)
    (good : ∀ i, i < n → (W i).Nodup ∧ P3Free g (W i))
    (apart : ∀ i j, Short n i j → Apart g (W i) (W j))
    (tight : ∀ a, a < n → (W a).length + (W ((a+1)%n)).length +
      (W ((a+2)%n)).length = D)
    (sz : ∀ i, i < n → (W i).length = k)
    (cov : ∀ i, i < n → ∀ x ∈ W i, x ∈ G) :
    n*k ≤ G.length := by
  let I := List.range n
  let S := I.flatMap W
  have nd : S.Nodup := flatten_distinct W I List.nodup_range
    (fun i hi => (good i (List.mem_range.mp hi)).1)
    (fun i hi j hj ne x xi xj =>
      no_reuse g n D sym cap W hc good apart tight i j
        (List.mem_range.mp hi) (List.mem_range.mp hj) ne x xi xj)
  have sub : ∀ x ∈ S, x ∈ G := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := List.mem_flatMap.mp hx
    exact cov i (List.mem_range.mp hi) x hx'
  have szS : S.length = n*k := by
    rw [length_flatMap_uniform W I k (fun i hi => sz i (List.mem_range.mp hi)),List.length_range]
  have score := canonical_selection_score G S Gnd nd sub (fun _ => 1)
  rw [total_ones,total_ones,szS] at score
  rw [score]
  exact List.length_filter_le _ _

theorem order_seven_or_eight [DecidableEq α] (g : α → α → Prop) (n D k : Nat)
    (G : List α) (W : Nat → List α)
    (ncase : n = 7 ∨ n = 8) (hk : 2 ≤ k)
    (Gnd : G.Nodup) (sym : ∀ x y, g x y → g y x)
    (cap : ∀ S : List α, S.Nodup → P3Free g S → S.length ≤ D)
    (good : ∀ i, i < n → (W i).Nodup ∧ P3Free g (W i))
    (apart : ∀ i j, Short n i j → Apart g (W i) (W j))
    (tight : ∀ a, a < n → (W a).length + (W ((a+1)%n)).length +
      (W ((a+2)%n)).length = D)
    (sz : ∀ i, i < n → (W i).length = k)
    (cov : ∀ i, i < n → ∀ x ∈ W i, x ∈ G) :
    2*n ≤ G.length := by
  have hc : HasCover n := by
    rcases ncase with rfl | rfl
    · exact cover_seven
    · exact cover_eight
  have h := tight_projection_order g n D k G W Gnd sym cap hc good apart tight sz cov
  simpa [Nat.mul_comm n 2] using (Nat.le_trans (Nat.mul_le_mul_left n hk) h)

#print axioms order_seven_or_eight
#print axioms tight_projection_order
#print axioms cover_seven
#print axioms cover_eight
#print axioms no_reuse
end CycleRigidity
