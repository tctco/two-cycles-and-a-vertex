import PlanarCore

namespace PlanarIndeque

-- Each flagged port omitted from the selection costs one unit of capacity.
def relCluster {A : Type} (L : A → A → Prop) (s : A → Bool) : Prop :=
  ∀ v w u, s v = true → s w = true → s u = true →
    L v w → L w u → L v u

def noPort {A : Type} (p s : A → Bool) : Prop :=
  ∀ v, p v = true → s v = false

structure PortGraph where
  Vertex : Type
  link : Vertex → Vertex → Prop
  entry : Vertex → Bool
  exit : Vertex → Bool
  total : (Vertex → Bool) → Nat
  order : Nat
  cap : Nat

def Valid (g : PortGraph) : Prop :=
  ∀ (s : g.Vertex → Bool) (f q : Bool),
    relCluster g.link s →
    (f = true → noPort g.entry s) →
    (q = true → noPort g.exit s) →
    g.total s + mark f + mark q ≤ g.cap

-- The two original four-cycles are disjoint ports.
def secondFace (v : V) : Bool := [4,5,6,9].contains v.val
def avoidsQ (m : Mask) : Prop := noPort secondFace (selected m)
instance (m : Mask) : Decidable (avoidsQ m) := by
  unfold avoidsQ noPort
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem offQ_masks : ∀ m : Mask,
    count (selected m) ≤ 3 ∨ hasConflict m = true ∨ ¬ avoidsQ m := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem offBoth_masks : ∀ m : Mask,
    count (selected m) ≤ 2 ∨ hasConflict m = true ∨ ¬ avoids m ∨ ¬ avoidsQ m := by decide

theorem offQ_bound (s : V → Bool) (hs : cluster s)
    (hq : noPort secondFace s) : count s ≤ 3 := by
  have he : selected (encode s) = s := funext (encode_correct s)
  rcases offQ_masks (encode s) with h | h | h
  · simpa only [he] using h
  · exact False.elim (conflict_not_cluster _ h (by unfold isCluster; rwa [he]))
  · exact False.elim (h (by unfold avoidsQ; rwa [he]))

theorem offBoth_bound (s : V → Bool) (hs : cluster s)
    (hf : noPort face s) (hq : noPort secondFace s) : count s ≤ 2 := by
  have he : selected (encode s) = s := funext (encode_correct s)
  rcases offBoth_masks (encode s) with h | h | h | h
  · simpa only [he] using h
  · exact False.elim (conflict_not_cluster _ h (by unfold isCluster; rwa [he]))
  · exact False.elim (h (by unfold avoids; rwa [he]))
  · exact False.elim (h (by unfold avoidsQ; rwa [he]))

def seed : PortGraph := ⟨V, linked, face, secondFace, count, 10, 4⟩

theorem seed_valid : Valid seed := by
  intro s f q hs hf hq
  have hsc : cluster s := hs
  change count s + mark f + mark q ≤ 4
  cases f <;> cases q
  · simpa [mark] using local_bound s hsc
  · have hh := offQ_bound s hsc (hq rfl)
    simp [mark]; omega
  · have hh := off_face_bound s hsc (hf rfl)
    simp [mark]; omega
  · have hh := offBoth_bound s hsc (hf rfl) (hq rfl)
    simp [mark]; omega

-- One copy of the input gadget is attached to each decorated root of B.
abbrev StepV (g : PortGraph) := C ⊕ (R × g.Vertex)
def cvertex {g : PortGraph} (u : C) : StepV g := Sum.inl u
def pvertex {g : PortGraph} (i : R) (v : g.Vertex) : StepV g := Sum.inr (i,v)

def stepLink (g : PortGraph) : StepV g → StepV g → Prop
  | Sum.inl u, Sum.inl v => blink u v
  | Sum.inl u, Sum.inr (i,v) => u = decor i ∧ g.entry v = true
  | Sum.inr (i,v), Sum.inl u => u = decor i ∧ g.entry v = true
  | Sum.inr (i,v), Sum.inr (j,w) => i = j ∧ g.link v w

def stepPort (g : PortGraph) (j : R) : StepV g → Bool
  | Sum.inl _ => false
  | Sum.inr (i,v) => decide (i = j) && g.exit v

def coreSel {g : PortGraph} (s : StepV g → Bool) (u : C) := s (cvertex u)
def childSel {g : PortGraph} (s : StepV g → Bool) (i : R) (v : g.Vertex) := s (pvertex i v)

def stepTotal (g : PortGraph) (s : StepV g → Bool) : Nat :=
  (∑ i : R, mark (coreSel s (und i))) +
  ∑ i : R, (mark (coreSel s (decor i)) + g.total (childSel s i))

def grow (g : PortGraph) : PortGraph :=
  ⟨StepV g, stepLink g, stepPort g 0, stepPort g 1, stepTotal g,
   8+4*g.order, 2+4*g.cap⟩

theorem stepCore {g : PortGraph} (s : StepV g → Bool)
    (hs : relCluster (stepLink g) s) : bcluster (coreSel s) := by
  intro v w u hv hw hu hvw hwu
  exact hs (cvertex v) (cvertex w) (cvertex u) hv hw hu hvw hwu

theorem stepRestriction {g : PortGraph} (s : StepV g → Bool)
    (hs : relCluster (stepLink g) s) (i : R) : relCluster g.link (childSel s i) := by
  intro a b c ha hb hc hab hbc
  exact (hs (pvertex i a) (pvertex i b) (pvertex i c) ha hb hc ⟨rfl,hab⟩ ⟨rfl,hbc⟩).2

def penalized (s : C → Bool) (i : R) : Bool :=
  s (decor i) && hasNeighbor s (decor i)

theorem stepAvoidEntry {g : PortGraph} (s : StepV g → Bool)
    (hs : relCluster (stepLink g) s) (i : R)
    (hp : penalized (coreSel s) i = true) : noPort g.entry (childSel s i) := by
  simp only [penalized,Bool.and_eq_true] at hp
  obtain ⟨w, hw, hsome⟩ := List.any_eq_true.mp hp.2
  simp only [Bool.and_eq_true] at hsome
  intro v hv
  by_contra! h
  have hv' : s (pvertex i v) = true := by
    cases H : s (pvertex i v) <;> simp_all [childSel]
  have H := hs (pvertex i v) (cvertex (decor i)) (cvertex w)
    hv' hp.1 hsome.2 ⟨rfl,hv⟩ (Or.inr hsome.1)
  have he : w = decor i := H.1
  rw [he,baseRefl] at hsome
  simp at hsome

def flagChild (f q : Bool) (i : R) : Bool :=
  if i = 0 then f else if i = 1 then q else false

theorem stepAvoidExit {g : PortGraph} (s : StepV g → Bool) (f q : Bool)
    (hf : f = true → noPort (stepPort g 0) s)
    (hq : q = true → noPort (stepPort g 1) s)
    (i : R) (h : flagChild f q i = true) :
    noPort g.exit (childSel s i) := by
  intro v hv
  by_cases h0 : i = 0
  · subst i
    have hh : f = true := by simpa [flagChild] using h
    exact hf hh (pvertex 0 v) (by simp [stepPort,pvertex,hv])
  · by_cases h1 : i = 1
    · subst i
      have hh : q = true := by simpa [flagChild] using h
      exact hq hh (pvertex 1 v) (by simp [stepPort,pvertex,hv])
    · simp [flagChild,h0,h1] at h

theorem kept_identity (s : C → Bool) (i : R) :
    mark (s (decor i)) = mark (keep s (decor i)) + mark (penalized s i) := by
  have hnlt : ¬(decor i).val < 4 := by simp [decor]
  cases hs : s (decor i) <;> cases hn : hasNeighbor s (decor i) <;>
    simp [mark,keep,penalized,hs,hn,hnlt]

theorem flag_sum (f q : Bool) :
    (∑ i : R, mark (flagChild f q i)) = mark f + mark q := by
  cases f <;> cases q <;> decide

theorem grow_valid (g : PortGraph) (hg : Valid g) : Valid (grow g) := by
  intro s f q hs hf hq
  change stepTotal g s + mark f + mark q ≤ 2+4*g.cap
  have hb : bcluster (coreSel s) := stepCore s hs
  have hk := coreBound _ (keepCluster _ hb) (keepIsolated _)
  have hlocal (i : R) :
      mark (coreSel s (decor i)) + g.total (childSel s i) + mark (flagChild f q i)
      ≤ g.cap + mark (keep (coreSel s) (decor i)) := by
    have h := hg (childSel s i) (penalized (coreSel s) i) (flagChild f q i)
      (stepRestriction s hs i) (stepAvoidEntry s hs i) (stepAvoidExit s f q hf hq i)
    have hi := kept_identity (coreSel s) i
    omega
  have Hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  simp only [Finset.sum_add_distrib] at Hsum
  rw [flag_sum] at Hsum
  have hc : (∑ _i : R, g.cap) = 4*g.cap := by simp [Nat.mul_comm]
  rw [hc] at Hsum
  rw [count_decomp] at hk
  have hu (i : R) : keep (coreSel s) (und i) = coreSel s (und i) := by
    have hi : (und i).val < 4 := i.isLt
    simp [keep,hi]
  simp_rw [hu] at hk
  unfold stepTotal
  simp only [Finset.sum_add_distrib]
  omega

def family : Nat → PortGraph
  | 0 => seed
  | t+1 => grow (family t)

theorem family_valid (t : Nat) : Valid (family t) := by
  induction t with
  | zero => exact seed_valid
  | succ t ih => exact grow_valid _ ih

theorem all_orders_upper (t : Nat) (s : (family t).Vertex → Bool)
    (h : relCluster (family t).link s) :
    (family t).total s ≤ (family t).cap := by
  have hh := family_valid t s false false h (by intro hfalse; contradiction) (by intro hfalse; contradiction)
  simpa [mark] using hh

-- The disjoint block orders and upper bounds obey an exact invariant.
theorem ratio_invariant (t : Nat) :
    19*(family t).cap = 7*(family t).order + 6 := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 19*(2+4*(family t).cap) = 7*(8+4*(family t).order)+6
    omega

theorem order_grows (t : Nat) : t+10 ≤ (family t).order := by
  induction t with
  | zero => decide
  | succ t ih =>
    change t+1+10 ≤ 8+4*(family t).order
    omega

theorem small_levels :
    (family 1).order = 48 ∧ (family 1).cap = 18 ∧
    (family 2).order = 200 ∧ (family 2).cap = 74 ∧
    (family 3).order = 808 ∧ (family 3).cap = 298 := by decide

-- Adding one cross edge between each pair of matched decorated blocks
-- cannot complete a triangle based on two original edges.
def extraLink (g : PortGraph) (a : g.Vertex) : StepV g → StepV g → Prop
  | Sum.inr (i,v), Sum.inr (j,w) =>
      v = a ∧ w = a ∧ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
                       (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))
  | _, _ => False

theorem decorInject (i j : R) (h : decor i = decor j) : i = j := by
  apply Fin.ext
  have hh := congrArg Fin.val h
  simp [decor] at hh
  exact hh

theorem extra_no_old_two_path (g : PortGraph) (a : g.Vertex) (v w u : StepV g)
    (he : extraLink g a v u) (hv : stepLink g v w) (hu : stepLink g w u) : False := by
  cases v with
  | inl c => exact he
  | inr z =>
    obtain ⟨i,x⟩ := z
    cases u with
    | inl c => exact he
    | inr z =>
      obtain ⟨j,y⟩ := z
      simp only [extraLink] at he
      have hn : i ≠ j := by
        rcases he.2.2 with h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> decide
      cases w with
      | inl c =>
        have hi : c = decor i := hv.1
        have hj : c = decor j := hu.1
        exact hn (decorInject i j (hi.symm.trans hj))
      | inr z =>
        obtain ⟨k,b⟩ := z
        have hi : i = k := hv.1
        have hj : k = j := hu.1
        exact hn (hi.trans hj)

def growAug (g : PortGraph) (a : g.Vertex) : PortGraph :=
  { grow g with link := fun v w => stepLink g v w ∨ extraLink g a v w }

theorem augment_valid (g : PortGraph) (a : g.Vertex) (hg : Valid g) :
    Valid (growAug g a) := by
  intro s f q hs hf hq
  have hsmall : relCluster (stepLink g) s := by
    intro v w u hv hw hu hvw hwu
    rcases hs v w u hv hw hu (Or.inl hvw) (Or.inl hwu) with h | h
    · exact h
    · exact False.elim (extra_no_old_two_path g a v w u h hvw hwu)
  exact grow_valid g hg s f q hsmall hf hq

-- Retain a named vertex in each designated port. Choosing any boundary
-- corner has the same upper-bound argument, including in the embedding.
def familyAug : Nat → (Σ g : PortGraph, g.Vertex × g.Vertex)
  | 0 => ⟨seed, ⟨(1 : V),(4 : V)⟩⟩
  | t+1 =>
      let p := familyAug t
      ⟨growAug p.1 p.2.1, ⟨pvertex 0 p.2.2,pvertex 1 p.2.2⟩⟩

theorem familyAug_valid (t : Nat) : Valid (familyAug t).1 := by
  induction t with
  | zero => exact seed_valid
  | succ t ih => exact augment_valid _ _ ih

theorem familyAug_same (t : Nat) :
    (familyAug t).1.order = (family t).order ∧
    (familyAug t).1.cap = (family t).cap := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 8+4*(familyAug t).1.order = 8+4*(family t).order ∧
      2+4*(familyAug t).1.cap = 2+4*(family t).cap
    exact ⟨by rw [ih.1],by rw [ih.2]⟩

theorem familyAug_ports (t : Nat) :
    (familyAug t).1.entry (familyAug t).2.1 = true ∧
    (familyAug t).1.exit (familyAug t).2.2 = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    change (stepPort (familyAug t).1 0 (pvertex 0 (familyAug t).2.2) = true) ∧
      (stepPort (familyAug t).1 1 (pvertex 1 (familyAug t).2.2) = true)
    simp [stepPort,pvertex,ih.2]

theorem familyAug_upper (t : Nat) (s : (familyAug t).1.Vertex → Bool)
    (h : relCluster (familyAug t).1.link s) :
    (familyAug t).1.total s ≤ (family t).cap := by
  have hh := familyAug_valid t s false false h
    (by intro hfalse; contradiction) (by intro hfalse; contradiction)
  rw [← (familyAug_same t).2]
  simpa [mark] using hh

#print axioms seed_valid
#print axioms grow_valid
#print axioms family_valid
#print axioms all_orders_upper
#print axioms ratio_invariant
#print axioms order_grows
#print axioms small_levels
#print axioms extra_no_old_two_path
#print axioms augment_valid
#print axioms familyAug_valid
#print axioms familyAug_same
#print axioms familyAug_ports
#print axioms familyAug_upper
end PlanarIndeque
