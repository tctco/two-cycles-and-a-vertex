import PlanarCounterexample

namespace PlanarIndeque
abbrev C := Fin 8
abbrev R := Fin 4

def baseEdges : List (Nat × Nat) :=
  [(0,1),(0,3),(0,5),(0,6),(0,7),
   (1,2),(1,4),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,7),
   (3,4),(3,5),(3,6),(4,6),(5,7)]

def badj (u v : C) : Bool := baseEdges.contains (min u.val v.val, max u.val v.val)
def blink (u v : C) : Prop := u = v ∨ badj u v = true
instance (u v : C) : Decidable (blink u v) :=
  inferInstanceAs (Decidable (u = v ∨ badj u v = true))
def decor (i : R) : C := ⟨i.val+4, by omega⟩
def und (i : R) : C := ⟨i.val, by omega⟩

abbrev X := C ⊕ (R × V)
def bvertex (v : C) : X := Sum.inl v
def hvertex (i : R) (v : V) : X := Sum.inr (i,v)

def xlink : X → X → Prop
  | Sum.inl u, Sum.inl v => blink u v
  | Sum.inl u, Sum.inr (i,v) => u = decor i ∧ face v = true
  | Sum.inr (i,v), Sum.inl u => u = decor i ∧ face v = true
  | Sum.inr (i,v), Sum.inr (j,w) => i = j ∧ linked v w

def xcluster (s : X → Bool) : Prop :=
  ∀ v w u, s v = true → s w = true → s u = true →
    xlink v w → xlink w u → xlink v u

def hsel (s : X → Bool) (i : R) (v : V) := s (hvertex i v)
def bsel (s : X → Bool) (u : C) := s (bvertex u)
def hasNeighbor (s : C → Bool) (u : C) : Bool :=
  (List.finRange 8).any (fun v => badj u v && s v)
def keep (s : C → Bool) (u : C) : Bool :=
  s u && (decide (u.val < 4) || !hasNeighbor s u)

theorem baseSym (u v : C) : badj u v = badj v u := by decide +revert
theorem baseRefl (u : C) : badj u u = false := by decide +revert

theorem hrestriction (s : X → Bool) (hs : xcluster s) (i : R) :
    cluster (hsel s i) := by
  intro v w u hv hw hu hvw hwu
  exact (hs (hvertex i v) (hvertex i w) (hvertex i u) hv hw hu ⟨rfl,hvw⟩ ⟨rfl,hwu⟩).2

theorem hpenalty (s : X → Bool) (hs : xcluster s) (i : R)
    (hi : bsel s (decor i) = true) (hn : hasNeighbor (bsel s) (decor i) = true) :
    count (hsel s i) ≤ 3 := by
  obtain ⟨w, hw, hsome⟩ := List.any_eq_true.mp hn
  simp only [Bool.and_eq_true] at hsome
  apply off_face_bound _ (hrestriction s hs i)
  intro v hv
  by_contra! h
  have hv' : s (hvertex i v) = true := by
    cases H : s (hvertex i v) <;> simp_all [hsel]
  have H := hs (hvertex i v) (bvertex (decor i)) (bvertex w)
    hv' hi hsome.2 ⟨rfl,hv⟩ (Or.inr hsome.1)
  have he : w = decor i := H.1
  rw [he,baseRefl] at hsome
  simp at hsome

def bCount (s : C → Bool) : Nat :=
  (∑ i : R, mark (s (und i))) + ∑ i : R, mark (s (decor i))
def bcluster (s : C → Bool) : Prop :=
  ∀ v w u : C, s v = true → s w = true → s u = true →
    blink v w → blink w u → blink v u
def isolatedR (s : C → Bool) : Prop :=
  ∀ u v : C, 4 ≤ u.val → s u = true → s v = true → badj u v = false

abbrev BMask := Fin 256
def bselected (m : BMask) (v : C) : Bool := m.val.testBit v.val
def bencode (s : C → Bool) : BMask :=
  (BitVec.cast (List.length_ofFn (f := s)) (BitVec.ofBoolListLE (List.ofFn s))).toFin
theorem bencode_correct (s : C → Bool) (v : C) : bselected (bencode s) v = s v := by
  change (BitVec.cast (List.length_ofFn (f := s)) (BitVec.ofBoolListLE (List.ofFn s))).getLsbD v.val = s v
  simp only [BitVec.getLsbD_cast, List.getD_eq_getElem?_getD, BitVec.getLsb_ofBoolListLE]
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rfl

-- All four triples of the undecorated four-cycle are induced paths.
def corePaths : List (C × C × C) := [(0,1,2),(1,2,3),(2,3,0),(3,0,1)]
def corePairs : List (C × C) :=
  [(4,1),(4,2),(4,3),(4,6),(5,0),(5,2),(5,3),(5,7),
   (6,0),(6,1),(6,3),(7,0),(7,1),(7,2)]
def pathValid (p : C × C × C) : Bool :=
  decide (blink p.1 p.2.1 ∧ blink p.2.1 p.2.2 ∧ ¬ blink p.1 p.2.2)
def pairValid (p : C × C) : Bool :=
  decide (4 ≤ p.1.val) && badj p.1 p.2
theorem corePathCert : corePaths.all pathValid = true := by decide
theorem corePairCert : corePairs.all pairValid = true := by decide
def bconflict (m : BMask) : Bool :=
  corePaths.any (fun p => bselected m p.1 && bselected m p.2.1 && bselected m p.2.2) ||
  corePairs.any (fun p => bselected m p.1 && bselected m p.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coreMasks : ∀ m : BMask, bCount (bselected m) ≤ 2 ∨ bconflict m = true := by decide

theorem coreBound (s : C → Bool) (hs : bcluster s) (hi : isolatedR s) :
    bCount s ≤ 2 := by
  let m := bencode s
  have he : bselected m = s := funext (bencode_correct s)
  rcases coreMasks m with h | h
  · simpa only [he] using h
  · exfalso
    unfold bconflict at h
    rw [he] at h
    simp only [Bool.or_eq_true] at h
    rcases h with hp | hp
    · obtain ⟨p,hp,hsel⟩ := List.any_eq_true.mp hp
      have hv : blink p.1 p.2.1 ∧ blink p.2.1 p.2.2 ∧ ¬ blink p.1 p.2.2 :=
          of_decide_eq_true (List.all_eq_true.mp corePathCert p hp)
      simp only [Bool.and_eq_true] at hsel
      exact hv.2.2 (hs p.1 p.2.1 p.2.2 hsel.1.1 hsel.1.2 hsel.2 hv.1 hv.2.1)
    · obtain ⟨p,hp,hsel⟩ := List.any_eq_true.mp hp
      have hv := List.all_eq_true.mp corePairCert p hp
      simp only [pairValid,Bool.and_eq_true,decide_eq_true_eq] at hv
      simp only [Bool.and_eq_true] at hsel
      rw [hi p.1 p.2 hv.1 hsel.1 hsel.2] at hv
      simp at hv

theorem keepSelected (s : C → Bool) (v : C) (h : keep s v = true) :
    s v = true := by
  simp only [keep, Bool.and_eq_true] at h
  exact h.1

theorem keepCluster (s : C → Bool) (hs : bcluster s) : bcluster (keep s) := by
  intro v w u hv hw hu
  exact hs v w u (keepSelected s v hv) (keepSelected s w hw) (keepSelected s u hu)

theorem keepIsolated (s : C → Bool) : isolatedR (keep s) := by
  intro u v hu hku hkv
  have hn : hasNeighbor s u = false := by
    have hh := hku
    simp only [keep,Bool.and_eq_true] at hh
    have hnot : ¬u.val < 4 := by omega
    simpa [hnot] using hh.2
  cases ha : badj u v
  · rfl
  · have hv := keepSelected s v hkv
    have hn' : hasNeighbor s u = true := List.any_eq_true.mpr ⟨v, by simp, by simp [ha,hv]⟩
    rw [hn] at hn'
    contradiction

theorem hsum (s : X → Bool) (hs : xcluster s) (i : R) :
    mark (bsel s (decor i)) + count (hsel s i) ≤ 4 + mark (keep (bsel s) (decor i)) := by
  have hl := local_bound _ (hrestriction s hs i)
  have hnlt : ¬(decor i).val < 4 := by simp [decor]
  cases hi : bsel s (decor i)
  · simp [mark,keep,hi]; exact hl
  · cases hn : hasNeighbor (bsel s) (decor i)
    · simp [mark,keep,hi,hnlt,hn]; omega
    · have hp := hpenalty s hs i hi hn
      simp [mark,keep,hi,hnlt,hn]; omega

def xtotal (s : X → Bool) : Nat :=
  (∑ i : R, mark (bsel s (und i))) +
  ∑ i : R, (mark (bsel s (decor i)) + count (hsel s i))

theorem count_decomp (s : C → Bool) :
    bCount s = (∑ i : R, mark (s (und i))) + ∑ i : R, mark (s (decor i)) := rfl

theorem bound48 (s : X → Bool) (hs : xcluster s) :
    xtotal s ≤ 18 := by
  have hb : bcluster (bsel s) := by
    intro v w u hv hw hu hvw hwu
    exact hs (bvertex v) (bvertex w) (bvertex u) hv hw hu hvw hwu
  have hk := coreBound _ (keepCluster _ hb) (keepIsolated _)
  have hsum' : (∑ i : R, (mark (bsel s (decor i)) + count (hsel s i))) ≤
      ∑ i : R, (4 + mark (keep (bsel s) (decor i))) :=
    Finset.sum_le_sum (by intro i hi; exact hsum s hs i)
  simp only [Finset.sum_add_distrib] at hsum'
  have hc : (∑ _i : R, 4) = 16 := by decide
  rw [hc] at hsum'
  rw [count_decomp] at hk
  have hu (i : R) : keep (bsel s) (und i) = bsel s (und i) := by
    have hi : (und i).val < 4 := i.isLt
    simp [keep,hi]
  simp_rw [hu] at hk
  unfold xtotal
  simp only [Finset.sum_add_distrib]
  omega

theorem ratio48 : 18*8 = 3*48 ∧ 18*34 < 13*48 := by decide
#print axioms coreBound
#print axioms hpenalty
#print axioms bound48
#print axioms ratio48

end PlanarIndeque
