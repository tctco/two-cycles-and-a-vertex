import Mathlib.Tactic
import Mathlib.Data.Finset.Card

namespace PlanarIndeque
abbrev V := Fin 10
abbrev Mask := Fin 1024

def edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),
   (1,2),(1,7),(2,3),(2,8),(3,4),(3,6),(3,7),(3,8),(3,9),
   (4,5),(4,9),(5,6),(6,7),(6,9),(7,8)]

def adj (v w : V) : Bool := edges.contains (min v.val w.val, max v.val w.val)
def linked (v w : V) : Prop := v = w ∨ adj v w = true
instance (v w : V) : Decidable (linked v w) := inferInstanceAs (Decidable (v = w ∨ adj v w = true))
def face (v : V) : Bool := [1,2,7,8].contains v.val

def selected (m : Mask) (v : V) : Bool := m.val.testBit v.val
def encode (s : V → Bool) : Mask :=
  (BitVec.cast (List.length_ofFn (f := s)) (BitVec.ofBoolListLE (List.ofFn s))).toFin

theorem encode_correct (s : V → Bool) (v : V) : selected (encode s) v = s v := by
  change (BitVec.cast (List.length_ofFn (f := s)) (BitVec.ofBoolListLE (List.ofFn s))).getLsbD v.val = s v
  simp only [BitVec.getLsbD_cast, BitVec.getLsb_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  rw [List.getElem_ofFn]
  rfl

def count (s : V → Bool) : Nat := ((List.finRange 10).filter s).length
def cluster (s : V → Bool) : Prop :=
  ∀ v w u : V, s v = true → s w = true → s u = true →
    linked v w → linked w u → linked v u

def isCluster (m : Mask) : Prop := cluster (selected m)
instance (m : Mask) : Decidable (isCluster m) := by
  unfold isCluster cluster
  infer_instance

def avoids (m : Mask) : Prop := ∀ v : V, face v = true → selected m v = false
instance (m : Mask) : Decidable (avoids m) := by unfold avoids; infer_instance

-- A complete (but only soundness is needed) list of induced 3-vertex paths.
def paths : List (V × V × V) := [(1,0,3),(1,0,4),(1,0,5),(1,0,6),(2,0,4),(2,0,5),(2,0,6),(2,0,7),(3,0,5),(4,0,6),(4,0,7),(5,0,7),(2,1,7),(0,2,8),(1,2,3),(1,2,8),(0,3,8),(0,3,9),(2,3,4),(2,3,6),(2,3,7),(2,3,9),(4,3,6),(4,3,7),(4,3,8),(6,3,8),(7,3,9),(8,3,9),(0,4,9),(3,4,5),(5,4,9),(4,5,6),(0,6,9),(3,6,5),(5,6,7),(5,6,9),(7,6,9),(0,7,8),(1,7,3),(1,7,6),(1,7,8),(6,7,8),(2,8,7),(4,9,6)]

def pathOK (p : V × V × V) : Bool :=
  decide (linked p.1 p.2.1 ∧ linked p.2.1 p.2.2 ∧ ¬ linked p.1 p.2.2)

theorem path_certificate : paths.all pathOK = true := by decide

def hasConflict (m : Mask) : Bool :=
  paths.any (fun p => selected m p.1 && selected m p.2.1 && selected m p.2.2)

theorem conflict_not_cluster (m : Mask) (h : hasConflict m = true) :
    ¬ isCluster m := by
  intro hc
  obtain ⟨p,hp,hsel⟩ := List.any_eq_true.mp h
  have hv := List.all_eq_true.mp path_certificate p hp
  have hd : linked p.1 p.2.1 ∧ linked p.2.1 p.2.2 ∧ ¬ linked p.1 p.2.2 :=
    of_decide_eq_true hv
  simp only [Bool.and_eq_true] at hsel
  exact hd.2.2 (hc p.1 p.2.1 p.2.2 hsel.1.1 hsel.1.2 hsel.2 hd.1 hd.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local_masks_fast : ∀ m : Mask, count (selected m) ≤ 4 ∨ hasConflict m = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem off_face_masks_fast : ∀ m : Mask,
    count (selected m) ≤ 3 ∨ hasConflict m = true ∨ ¬ avoids m := by decide

theorem local_masks (m : Mask) : count (selected m) ≤ 4 ∨ ¬ isCluster m := by
  rcases local_masks_fast m with h | h
  · exact Or.inl h
  · exact Or.inr (conflict_not_cluster m h)

theorem off_face_masks (m : Mask) :
    count (selected m) ≤ 3 ∨ ¬ isCluster m ∨ ¬ avoids m := by
  rcases off_face_masks_fast m with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (conflict_not_cluster m h))
  · exact Or.inr (Or.inr h)

theorem local_bound (s : V → Bool) (hs : cluster s) : count s ≤ 4 := by
  have he : selected (encode s) = s := funext (encode_correct s)
  rcases local_masks (encode s) with h | h
  · simpa only [he] using h
  · exact False.elim (h (by unfold isCluster; rw [he]; exact hs))

theorem off_face_bound (s : V → Bool) (hs : cluster s)
    (hf : ∀ v, face v = true → s v = false) : count s ≤ 3 := by
  have he : selected (encode s) = s := funext (encode_correct s)
  rcases off_face_masks (encode s) with h | h | h
  · simpa only [he] using h
  · exact False.elim (h (by unfold isCluster; rw [he]; exact hs))
  · exact False.elim (h (by unfold avoids; rw [he]; exact hf))

-- Core K_{r+1}, r attached copies of H, and one unadorned vertex.
abbrev W (r : Nat) := Option (Fin r) ⊕ (Fin r × V)
def root {r : Nat} (i : Fin r) : W r := Sum.inl (some i)
def free (r : Nat) : W r := Sum.inl none
def inside {r : Nat} (i : Fin r) (v : V) : W r := Sum.inr (i,v)

def glink {r : Nat} : W r → W r → Prop
  | Sum.inl _, Sum.inl _ => True
  | Sum.inl a, Sum.inr (i,v) => a = some i ∧ face v = true
  | Sum.inr (i,v), Sum.inl a => a = some i ∧ face v = true
  | Sum.inr (i,v), Sum.inr (j,w) => i = j ∧ linked v w

def gcluster {r : Nat} (s : W r → Bool) : Prop :=
  ∀ v w u, s v = true → s w = true → s u = true →
        glink v w → glink w u → glink v u

def localSel {r : Nat} (s : W r → Bool) (i : Fin r) (v : V) := s (inside i v)
def mark (b : Bool) : Nat := if b then 1 else 0

def total {r : Nat} (s : W r → Bool) : Nat :=
  mark (s (free r)) + ∑ i : Fin r, (mark (s (root i)) + count (localSel s i))

theorem restriction {r : Nat} (s : W r → Bool) (hs : gcluster s) (i : Fin r) :
    cluster (localSel s i) := by
  intro v w u hv hw hu hvw hwu
  have H := hs (inside i v) (inside i w) (inside i u) hv hw hu
    (by exact ⟨rfl,hvw⟩) (by exact ⟨rfl,hwu⟩)
  exact H.2

theorem penalty {r : Nat} (s : W r → Bool) (hs : gcluster s)
    (i : Fin r) (a : Option (Fin r)) (hne : a ≠ some i)
    (hi : s (root i) = true) (ha : s (Sum.inl a) = true) :
    count (localSel s i) ≤ 3 := by
  apply off_face_bound _ (restriction s hs i)
  intro v hv
  by_contra! h
  have hv' : s (inside i v) = true := by
    cases H : s (inside i v) <;> simp_all [localSel]
  have H := hs (inside i v) (root i) (Sum.inl a) hv' hi ha ⟨rfl,hv⟩ trivial
  exact hne H.1

theorem mark_le_one (b : Bool) : mark b ≤ 1 := by cases b <;> decide

-- Universal upper bound for this family.
theorem transfer {r : Nat} (s : W r → Bool) (hs : gcluster s) :
    total s ≤ 4*r+1 := by
  have Hlocal (i : Fin r) : count (localSel s i) ≤ 4 :=
    local_bound _ (restriction s hs i)
  by_cases hp : ∃ a b : Option (Fin r), a ≠ b ∧
      s (Sum.inl a) = true ∧ s (Sum.inl b) = true
  · obtain ⟨a,b,hab,ha,hb⟩ := hp
    have H (i : Fin r) : mark (s (root i)) + count (localSel s i) ≤ 4 := by
      cases hi : s (root i)
      · simp [mark,hi]; exact Hlocal i
      · have H' : count (localSel s i) ≤ 3 := by
          by_cases h : a = some i
          · exact penalty s hs i b (by intro h'; exact hab (h.trans h'.symm)) hi hb
          · exact penalty s hs i a h hi ha
        simp [mark,hi]
        omega
    have HH : (∑ i : Fin r, (mark (s (root i)) + count (localSel s i))) ≤ 4*r := by
      calc
        _ ≤ ∑ _i : Fin r, 4 := Finset.sum_le_sum (by intro i hi; exact H i)
        _ = _ := by simp [Nat.mul_comm]
    unfold total
    linarith [mark_le_one (s (free r))]
  · have Hcount : (∑ i : Fin r, count (localSel s i)) ≤ 4*r := by
      calc
        _ ≤ ∑ _i : Fin r, 4 := Finset.sum_le_sum (by intro i hi; exact Hlocal i)
        _ = _ := by simp [Nat.mul_comm]
    have Huniq {a b : Option (Fin r)} (ha : s (Sum.inl a) = true)
        (hb : s (Sum.inl b) = true) : a = b := by
      by_contra h; exact hp ⟨a,b,h,ha,hb⟩
    have Hcore : mark (s (free r)) + ∑ i : Fin r, mark (s (root i)) ≤ 1 := by
      by_cases hsel : ∃ a : Option (Fin r), s (Sum.inl a) = true
      · obtain ⟨a,ha⟩ := hsel
        cases a with
        | none =>
          have hf : s (free r) = true := ha
          have hroot (i : Fin r) : s (root i) = false := by
            cases hi : s (root i)
            · rfl
            · have ee : (none : Option (Fin r)) = some i := Huniq ha hi
              cases ee
          simp [mark,hf,hroot]
        | some j =>
          have hf : s (free r) = false := by
            cases h : s (free r)
            · rfl
            · have ee : (none : Option (Fin r)) = some j := Huniq h ha
              cases ee
          have hroot (i : Fin r) : mark (s (root i)) = if i = j then 1 else 0 := by
            by_cases h : i = j
            · subst i; simp [root,mark,ha]
            · have he : s (root i) = false := by
                cases hi : s (root i)
                · rfl
                · exact False.elim (h (Option.some.inj (Huniq hi ha)))
              simp [mark,he,h]
          have Hsum : (∑ i : Fin r, mark (s (root i))) = 1 := by
            simp_rw [hroot]
            simp
          rw [Hsum]
          simp [hf,mark]
      · have hfree : s (free r) = false := by
          cases h : s (free r)
          · rfl
          · exact False.elim (hsel ⟨none,h⟩)
        have hroot (i : Fin r) : s (root i) = false := by
          cases h : s (root i)
          · rfl
          · exact False.elim (hsel ⟨some i,h⟩)
        simp [mark,hfree,hroot]
    unfold total
    rw [Finset.sum_add_distrib]
    omega

theorem bound23 (s : W 2 → Bool) (hs : gcluster s) : total s ≤ 9 := transfer s hs
theorem bound34 (s : W 3 → Bool) (hs : gcluster s) : total s ≤ 13 := transfer s hs
theorem ratios : 5*9 < 2*23 ∧ 5*13 < 2*34 := by decide

#print axioms local_masks
#print axioms off_face_masks
#print axioms local_bound
#print axioms off_face_bound
#print axioms penalty
#print axioms transfer
#print axioms bound23
#print axioms bound34
#print axioms ratios
end PlanarIndeque
