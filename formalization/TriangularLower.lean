import Std

namespace Triangular

abbrev Point := Int × Int
abbrev Residue := Fin 9 × Fin 3

def mod9 (x : Int) : Fin 9 :=
  ⟨(x % 9).toNat, by omega⟩
def mod3 (x : Int) : Fin 3 :=
  ⟨(x % 3).toNat, by omega⟩

def residue (p : Point) : Residue := (mod9 (p.1 - p.2), mod3 p.2)

def plus (p q : Point) : Point := (p.1+q.1, p.2+q.2)
def diff (p q : Point) : Point := (p.1-q.1, p.2-q.2)

def steps : List Point := [(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]
def step (i : Fin 6) : Point := steps.get (Fin.cast (by decide : 6 = steps.length) i)

def advance (r : Residue) (d : Point) : Residue :=
  (mod9 ((r.1.val : Int)+d.1-d.2), mod3 ((r.2.val : Int)+d.2))

theorem mod9_shift (x t : Int) : mod9 (x+t) = mod9 ((mod9 x).val+t) := by
  apply Fin.ext
  change ((x+t)%9).toNat = (((((x%9).toNat : Nat) : Int)+t)%9).toNat
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (9:Int) ≠ 0)), Int.emod_add_emod]

theorem mod3_shift (x t : Int) : mod3 (x+t) = mod3 ((mod3 x).val+t) := by
  apply Fin.ext
  change ((x+t)%3).toNat = (((((x%3).toNat : Nat) : Int)+t)%3).toNat
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (3:Int) ≠ 0)), Int.emod_add_emod]

theorem residue_plus (p d : Point) : residue (plus p d) = advance (residue p) d := by
  rcases p with ⟨x,y⟩
  rcases d with ⟨a,b⟩
  unfold residue plus advance
  simp only
  apply Prod.ext
  · change mod9 (x+a-(y+b)) = mod9 ((mod9 (x-y)).val+a-b)
    have he : x+a-(y+b)=x-y+(a-b) := by omega
    rw [he, mod9_shift (x-y) (a-b)]
    congr 1
    omega
  · exact mod3_shift y b

-- For the shear-periodic pattern in the note, change coordinates from
-- ((x + 6 * floor(y/3)) mod 9, y mod 3) to ((x-y) mod 9, y mod 3).
def cell : List (Nat × Nat) :=
  [(0,0),(1,0),(8,1),(4,0),(5,0),(3,1),
   (0,2),(1,1),(8,2),(5,1),(6,1),(4,2)]

def chosen (r : Residue) : Bool := cell.contains (r.1.val,r.2.val)
def selected (p : Point) : Bool := chosen (residue p)

def selectedSteps (r : Residue) :=
  (List.finRange 6).filter fun d => chosen (advance r (step d))

theorem selected_degree : ∀ a : Fin 9, ∀ b : Fin 3,
    chosen (a,b) = true → (selectedSteps (a,b)).length = 2 := by decide

theorem selected_neighbors_clique : ∀ a : Fin 9, ∀ b : Fin 3, ∀ d e : Fin 6,
    chosen (a,b) = true →
    chosen (advance (a,b) (step d)) = true →
    chosen (advance (a,b) (step e)) = true →
    d = e ∨ steps.contains (diff (step e) (step d)) = true := by decide

theorem cell_size : cell.length = 12 := by decide
theorem cell_nodup : cell.Nodup := by decide

theorem density_count :
    (((List.finRange 9).flatMap fun a => (List.finRange 3).map fun b => (a,b)).filter chosen).length = 12 := by decide

theorem quotient_size :
    ((List.finRange 9).flatMap fun a => (List.finRange 3).map fun b => (a,b)).length = 27 := by decide

#print axioms selected_degree
#print axioms selected_neighbors_clique
#print axioms density_count
end Triangular

namespace Triangular

theorem selected_lattice_degree (p : Point) (hp : selected p = true) :
    ((List.finRange 6).filter fun d => selected (plus p (step d))).length = 2 := by
  have he : (List.finRange 6).filter (fun d => selected (plus p (step d))) =
      selectedSteps (residue p) := by
    apply List.filter_congr
    intro d _
    simp [selected, residue_plus, selectedSteps]
  rw [he]
  exact selected_degree (residue p).1 (residue p).2 hp

def adjacent (p q : Point) : Prop :=
  ∃ i : Fin 6, q = plus p (step i)

def opposite (i : Fin 6) : Fin 6 :=
  ⟨if i.val % 2 = 0 then i.val+1 else i.val-1, by
    split <;> omega⟩

theorem inverse_step : ∀ i : Fin 6,
    plus (step i) (step (opposite i)) = (0,0) := by decide

theorem plus_assoc (p q r : Point) :
    plus (plus p q) r = plus p (plus q r) := by
  rcases p with ⟨x,y⟩; rcases q with ⟨a,b⟩; rcases r with ⟨c,d⟩
  apply Prod.ext <;> simp [plus] <;> omega

theorem plus_zero (p : Point) : plus p (0,0) = p := by
  rcases p with ⟨x,y⟩
  simp [plus]

theorem adjacent_symm (p q : Point) (H : adjacent p q) : adjacent q p := by
  obtain ⟨i,hi⟩ := H
  refine ⟨opposite i, ?_⟩
  rw [hi, plus_assoc, inverse_step, plus_zero]

theorem step_of_mem {p : Point} (h : p ∈ steps) : ∃ i : Fin 6, step i = p := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
  refine ⟨Fin.cast (by decide : steps.length = 6) j, ?_⟩
  simpa [step] using hj

theorem plus_diff (p q : Point) : plus p (diff q p) = q := by
  rcases p with ⟨x,y⟩; rcases q with ⟨a,b⟩
  apply Prod.ext <;> simp [plus,diff] <;> omega

theorem diff_shift (p a b : Point) : diff (plus p a) (plus p b) = diff a b := by
  rcases p with ⟨x,y⟩; rcases a with ⟨ax,ay⟩; rcases b with ⟨bx,byy⟩
  apply Prod.ext <;> simp [plus,diff] <;> omega

theorem local_lattice_clique (p : Point) (d e : Fin 6)
    (hp : selected p = true)
    (hd : selected (plus p (step d)) = true)
    (he : selected (plus p (step e)) = true) :
    plus p (step d) = plus p (step e) ∨
      adjacent (plus p (step d)) (plus p (step e)) := by
  simp only [selected, residue_plus] at hd he
  rcases selected_neighbors_clique (residue p).1 (residue p).2 d e hp hd he with h | h
  · subst e; exact Or.inl rfl
  · right
    have hm : diff (step e) (step d) ∈ steps := by simpa using h
    obtain ⟨i,hi⟩ := step_of_mem hm
    refine ⟨i, ?_⟩
    rw [hi, ← diff_shift p (step e) (step d), plus_diff]

/-- Reflexive adjacency is transitive on the infinite selected pattern.
    This proves the pattern is an induced disjoint union of triangles. -/
theorem infinite_cluster (a b c : Point)
    (ha : selected a = true) (hb : selected b = true) (hc : selected c = true)
    (hab : a = b ∨ adjacent a b) (hbc : b = c ∨ adjacent b c) :
    a = c ∨ adjacent a c := by
  rcases hab with h | h
  · simpa [h] using hbc
  · rcases hbc with h' | h'
    · rw [← h']; exact Or.inr h
    · obtain ⟨d,hd⟩ := adjacent_symm a b h
      obtain ⟨e,he⟩ := h'
      rw [hd,he]
      exact local_lattice_clique b d e hb (by simpa [← hd] using ha) (by simpa [← he] using hc)

#print axioms selected_lattice_degree
#print axioms infinite_cluster
end Triangular

namespace Triangular

def residues : List Residue :=
  (List.finRange 9).flatMap fun a => (List.finRange 3).map fun b => (a,b)

def lift (r : Residue) : Point := ((r.1.val : Int)+(r.2.val : Int), r.2.val)

def translated (r : Residue) (p : Point) : Bool := selected (plus p (lift r))

theorem period9 : ∀ a : Fin 9, ∀ b : Fin 3,
    advance (a,b) (9,0) = (a,b) := by decide

theorem period3 : ∀ a : Fin 9, ∀ b : Fin 3,
    advance (a,b) (3,3) = (a,b) := by decide

theorem actual_periods (p : Point) :
    selected (plus p (9,0)) = selected p ∧
    selected (plus p (3,3)) = selected p := by
  constructor
  · simp [selected, residue_plus, period9 (residue p).1 (residue p).2]
  · simp [selected, residue_plus, period3 (residue p).1 (residue p).2]

theorem translate_count : ∀ a : Fin 9, ∀ b : Fin 3,
    (residues.filter fun r => chosen (advance (a,b) (lift r))).length = 12 := by decide

theorem point_translate_count (p : Point) :
    (residues.filter fun r => translated r p).length = 12 := by
  have he : residues.filter (fun r => translated r p) =
      residues.filter (fun r => chosen (advance (residue p) (lift r))) := by
    apply List.filter_congr
    intro _ _
    simp [translated,selected,residue_plus]
  rw [he]
  exact translate_count (residue p).1 (residue p).2

def totalWeight (xs : List (Point × Nat)) : Nat :=
  (xs.map Prod.snd).sum

def translationScore (xs : List (Point × Nat)) (r : Residue) : Nat :=
  (xs.map fun p => if translated r p.1 then p.2 else 0).sum

theorem map_sum_filter {α : Type} (l : List α) (p : α → Bool) (w : Nat) :
    (l.map fun a => if p a then w else 0).sum = (l.filter p).length*w := by
  induction l with
  | nil => simp
  | cons a as ih =>
      cases hp : p a <;> simp [List.filter_cons, hp, ih, Nat.succ_mul] <;> omega

theorem map_sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

/-- A point belongs to exactly 12 of the 27 translates, so the summed
    selected weight over all translations equals twelve times total weight. -/
theorem sum_scores (xs : List (Point × Nat)) :
    (residues.map (translationScore xs)).sum = 12*totalWeight xs := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
      have he : (fun r => translationScore (p::ps) r) =
          (fun r => (if translated r p.1 then p.2 else 0) + translationScore ps r) := by
        funext r
        simp [translationScore]
      rw [show translationScore (p::ps) = _ from he]
      rw [map_sum_add, map_sum_filter, point_translate_count, ih]
      simp [totalWeight]
      omega

theorem sum_linear_bound {α : Type} (l : List α) (f : α → Nat) (C : Nat)
    (h : ∀ a ∈ l, 9*f a+1≤C) :
    9*(l.map f).sum+l.length ≤ l.length*C := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have ha := h a (by simp)
      have hs := ih (fun b hb => h b (by simp [hb]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega

/-- Weighted lower bound for any finite list of lattice vertices with
    nonnegative integer weights. Some translate retains at least 4/9 of
    the total weight. Use distinct vertices for an induced subgraph. -/
theorem weighted_four_ninths (xs : List (Point × Nat)) :
    ∃ r ∈ residues, 4*totalWeight xs ≤ 9*translationScore xs r := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ r ∈ residues, 9*translationScore xs r+1≤4*totalWeight xs := by
    intro r hr
    by_cases he : 4*totalWeight xs ≤ 9*translationScore xs r
    · exact False.elim (hn ⟨r,hr,he⟩)
    · omega
  have hs := sum_linear_bound residues (translationScore xs) (4*totalWeight xs) h
  have hlen : residues.length = 27 := by decide
  rw [sum_scores,hlen] at hs
  omega

#print axioms actual_periods
#print axioms sum_scores
#print axioms weighted_four_ninths
end Triangular

namespace Triangular

theorem plus_cancel (p q d : Point) :
    plus p d = plus q d ↔ p = q := by
  constructor
  · rcases p with ⟨px,py⟩; rcases q with ⟨qx,qy⟩; rcases d with ⟨dx,dy⟩
    intro h
    apply Prod.ext
    · have hx := congrArg Prod.fst h
      simp [plus] at hx
      exact hx
    · have hy := congrArg Prod.snd h
      simp [plus] at hy
      exact hy
  · intro h; rw [h]

theorem translate_step (p d v : Point) :
    plus (plus p v) d = plus (plus p d) v := by
  rcases p with ⟨px,py⟩; rcases d with ⟨dx,dy⟩; rcases v with ⟨vx,vy⟩
  apply Prod.ext <;> simp [plus] <;> omega

theorem translate_adjacent (p q d : Point) :
    adjacent (plus p d) (plus q d) ↔ adjacent p q := by
  constructor
  · intro h; obtain ⟨i,hi⟩ := h
    refine ⟨i,?_⟩
    rw [← translate_step] at hi
    exact (plus_cancel q (plus p (step i)) d).mp hi
  · intro h; obtain ⟨i,hi⟩ := h
    refine ⟨i,?_⟩
    rw [hi,translate_step]

/-- Every translated pattern is an induced cluster graph at arbitrary
    lattice coordinates, not merely at the 27 quotient representatives. -/
theorem translated_cluster (r : Residue) (a b c : Point)
    (ha : translated r a = true) (hb : translated r b = true)
    (hc : translated r c = true)
    (hab : a = b ∨ adjacent a b) (hbc : b = c ∨ adjacent b c) :
    a = c ∨ adjacent a c := by
  have htranslate (p q : Point) :
      plus p (lift r) = plus q (lift r) ∨ adjacent (plus p (lift r)) (plus q (lift r)) ↔
      p = q ∨ adjacent p q := by
    rw [plus_cancel,translate_adjacent]
  apply (htranslate a c).mp
  exact infinite_cluster (plus a (lift r)) (plus b (lift r)) (plus c (lift r))
      ha hb hc ((htranslate a b).mpr hab) ((htranslate b c).mpr hbc)

#print axioms translated_cluster
end Triangular
