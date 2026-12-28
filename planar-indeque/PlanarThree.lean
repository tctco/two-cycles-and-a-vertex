import PlanarRecursive
namespace PlanarIndeque

-- A relaxed port may retain its distinguished corner, but only as an isolate.
def relaxedPort {A : Type} (L : A → A → Prop) (p : A → Bool)
    (e : A) (s : A → Bool) : Prop :=
  (∀ v, p v = true → s v = true → v = e) ∧
  (∀ v, s e = true → s v = true → L e v → v = e)

structure MarkedPortGraph where
  g : PortGraph
  entryPoint : g.Vertex
  entryAux : g.Vertex
  exitPoint : g.Vertex
  exitAux : g.Vertex

def WeakValid (p : MarkedPortGraph) : Prop :=
  ∀ (s : p.g.Vertex → Bool) (f q : Bool),
    relCluster p.g.link s →
    (f = true → relaxedPort p.g.link p.g.entry p.entryPoint s) →
    (q = true → relaxedPort p.g.link p.g.exit p.exitPoint s) →
    p.g.total s + mark f + mark q ≤ p.g.cap

def PortsMarked (p : MarkedPortGraph) : Prop :=
  p.g.entry p.entryPoint = true ∧ p.g.exit p.exitPoint = true ∧
  p.g.entry p.entryAux = true ∧ p.g.exit p.exitAux = true

def wseed : MarkedPortGraph := ⟨seed, (2 : V), (1 : V), (4 : V), (5 : V)⟩

def rf (m : Mask) : Prop := relaxedPort linked face (2 : V) (selected m)
def rq (m : Mask) : Prop := relaxedPort linked secondFace (4 : V) (selected m)
instance (m : Mask) : Decidable (rf m) := by unfold rf relaxedPort; infer_instance
instance (m : Mask) : Decidable (rq m) := by unfold rq relaxedPort; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rf_masks : ∀ m : Mask, count (selected m) ≤ 3 ∨ hasConflict m = true ∨ ¬ rf m := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rq_masks : ∀ m : Mask, count (selected m) ≤ 3 ∨ hasConflict m = true ∨ ¬ rq m := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rfq_masks : ∀ m : Mask,
    count (selected m) ≤ 2 ∨ hasConflict m = true ∨ ¬ rf m ∨ ¬ rq m := by decide

theorem rf_bound (s : V → Bool) (hs : cluster s)
    (hf : relaxedPort linked face (2 : V) s) : count s ≤ 3 := by
  have he : selected (encode s) = s := funext (encode_correct s)
  rcases rf_masks (encode s) with h | h | h
  · simpa only [he] using h
  · exact False.elim (conflict_not_cluster _ h (by unfold isCluster; rwa [he]))
  · exact False.elim (h (by unfold rf; rwa [he]))

theorem rq_bound (s : V → Bool) (hs : cluster s)
    (hq : relaxedPort linked secondFace (4 : V) s) : count s ≤ 3 := by
  have he : selected (encode s) = s := funext (encode_correct s)
  rcases rq_masks (encode s) with h | h | h
  · simpa only [he] using h
  · exact False.elim (conflict_not_cluster _ h (by unfold isCluster; rwa [he]))
  · exact False.elim (h (by unfold rq; rwa [he]))

theorem rfq_bound (s : V → Bool) (hs : cluster s)
    (hf : relaxedPort linked face (2 : V) s)
    (hq : relaxedPort linked secondFace (4 : V) s) : count s ≤ 2 := by
  have he : selected (encode s) = s := funext (encode_correct s)
  rcases rfq_masks (encode s) with h | h | h | h
  · simpa only [he] using h
  · exact False.elim (conflict_not_cluster _ h (by unfold isCluster; rwa [he]))
  · exact False.elim (h (by unfold rf; rwa [he]))
  · exact False.elim (h (by unfold rq; rwa [he]))

theorem wseed_valid : WeakValid wseed := by
  intro s f q hs hf hq
  have hsc : cluster s := hs
  change count s + mark f + mark q ≤ 4
  cases f <;> cases q
  · simpa [mark] using local_bound s hsc
  · have hh := rq_bound s hsc (hq rfl)
    simp [mark]; omega
  · have hh := rf_bound s hsc (hf rfl)
    simp [mark]; omega
  · have hh := rfq_bound s hsc (hf rfl) (hq rfl)
    simp [mark]; omega

theorem wseed_marked : PortsMarked wseed := by unfold PortsMarked; decide

def target (i : R) : C := if i.val % 2 = 0 then 1 else 2
theorem target_ne_decor (i j : R) : target i ≠ decor j := by decide +revert

-- In addition to the prior matching, join each distinguished corner
-- to the common undecorated root in its pair's triangular core face.
def sideLink (p : MarkedPortGraph) : StepV p.g → StepV p.g → Prop
  | Sum.inl u, Sum.inr (i,v) => u = target i ∧ v = p.entryPoint
  | Sum.inr (i,v), Sum.inl u => u = target i ∧ v = p.entryPoint
  | _, _ => False

def threeLink (p : MarkedPortGraph) (v w : StepV p.g) : Prop :=
  stepLink p.g v w ∨ sideLink p v w ∨ extraLink p.g p.entryAux v w

def threeGrow (p : MarkedPortGraph) : MarkedPortGraph :=
  ⟨{ grow p.g with link := threeLink p },
    pvertex 0 p.exitPoint, pvertex 0 p.exitAux,
    pvertex 1 p.exitPoint, pvertex 1 p.exitAux⟩

theorem threeMarked (p : MarkedPortGraph) (hp : PortsMarked p) :
    PortsMarked (threeGrow p) := by
  change (stepPort p.g 0 (pvertex 0 p.exitPoint) = true) ∧
    (stepPort p.g 1 (pvertex 1 p.exitPoint) = true) ∧
    (stepPort p.g 0 (pvertex 0 p.exitAux) = true) ∧
    (stepPort p.g 1 (pvertex 1 p.exitAux) = true)
  exact ⟨by simp [stepPort,pvertex,hp.2.1], by simp [stepPort,pvertex,hp.2.1],
    by simp [stepPort,pvertex,hp.2.2.2],by simp [stepPort,pvertex,hp.2.2.2]⟩

theorem same_pair_false (i : R) :
    ¬ ((i=0 ∧ i=2) ∨ (i=2 ∧ i=0) ∨ (i=1 ∧ i=3) ∨ (i=3 ∧ i=1)) := by decide +revert

theorem threeCore (p : MarkedPortGraph) (s : StepV p.g → Bool)
    (hs : relCluster (threeLink p) s) : bcluster (coreSel s) := by
  intro v w u hv hw hu hvw hwu
  have H := hs (cvertex v) (cvertex w) (cvertex u) hv hw hu (Or.inl hvw) (Or.inl hwu)
  simpa [threeLink, stepLink, sideLink, extraLink, cvertex] using H

theorem threeSame (p : MarkedPortGraph) (i : R) (v w : p.g.Vertex)
    (h : threeLink p (pvertex i v) (pvertex i w)) : p.g.link v w := by
  rcases h with h | h | h
  · exact h.2
  · exact False.elim h
  · exact False.elim (same_pair_false i h.2.2)

theorem threeRestriction (p : MarkedPortGraph) (s : StepV p.g → Bool)
    (hs : relCluster (threeLink p) s) (i : R) : relCluster p.g.link (childSel s i) := by
  intro a b c ha hb hc hab hbc
  exact threeSame p i a c
    (hs (pvertex i a) (pvertex i b) (pvertex i c) ha hb hc
      (Or.inl ⟨rfl,hab⟩) (Or.inl ⟨rfl,hbc⟩))

-- Crucial new penalty: if a decorated root shares a selected core component,
-- its child port is empty or consists of the distinguished isolated corner.
theorem threeRelaxEntry (p : MarkedPortGraph) (hm : PortsMarked p)
    (s : StepV p.g → Bool) (hs : relCluster (threeLink p) s) (i : R)
    (hp : penalized (coreSel s) i = true) :
    relaxedPort p.g.link p.g.entry p.entryPoint (childSel s i) := by
  simp only [penalized,Bool.and_eq_true] at hp
  obtain ⟨w, hw, hsome⟩ := List.any_eq_true.mp hp.2
  simp only [Bool.and_eq_true] at hsome
  have first : ∀ v, p.g.entry v = true → childSel s i v = true → v = p.entryPoint := by
    intro v hv hsv
    have H := hs (pvertex i v) (cvertex (decor i)) (cvertex w)
      hsv hp.1 hsome.2 (Or.inl ⟨rfl,hv⟩) (Or.inl (Or.inr hsome.1))
    rcases H with H | H | H
    · have he : w = decor i := H.1
      rw [he,baseRefl] at hsome
      simp at hsome
    · exact H.2
    · exact False.elim H
  refine ⟨first, ?_⟩
  intro v he hv hev
  have H := hs (cvertex (decor i)) (pvertex i p.entryPoint) (pvertex i v)
    hp.1 he hv (Or.inl ⟨rfl,hm.1⟩) (Or.inl ⟨rfl,hev⟩)
  rcases H with H | H | H
  · exact first v H.2 hv
  · exact False.elim (target_ne_decor i i H.1.symm)
  · exact False.elim H

theorem threeRelaxExitOne (p : MarkedPortGraph) (s : StepV p.g → Bool) (i : R)
    (h : relaxedPort (threeLink p) (stepPort p.g i) (pvertex i p.exitPoint) s) :
    relaxedPort p.g.link p.g.exit p.exitPoint (childSel s i) := by
  constructor
  · intro v hv hsel
    have hh := h.1 (pvertex i v) (by simp [stepPort,pvertex,hv]) hsel
    exact (Prod.mk.inj (Sum.inr.inj hh)).2
  · intro v he hv hl
    have hh := h.2 (pvertex i v) he hv (Or.inl ⟨rfl,hl⟩)
    exact (Prod.mk.inj (Sum.inr.inj hh)).2

theorem threeRelaxExit (p : MarkedPortGraph) (s : StepV p.g → Bool) (f q : Bool)
    (hf : f = true → relaxedPort (threeLink p) (stepPort p.g 0) (pvertex 0 p.exitPoint) s)
    (hq : q = true → relaxedPort (threeLink p) (stepPort p.g 1) (pvertex 1 p.exitPoint) s)
    (i : R) (h : flagChild f q i = true) :
    relaxedPort p.g.link p.g.exit p.exitPoint (childSel s i) := by
  by_cases h0 : i=0
  · subst i; exact threeRelaxExitOne p s 0 (hf (by simpa [flagChild] using h))
  · by_cases h1 : i=1
    · subst i; exact threeRelaxExitOne p s 1 (hq (by simpa [flagChild] using h))
    · simp [flagChild,h0,h1] at h

theorem threeGrow_valid (p : MarkedPortGraph) (hm : PortsMarked p)
    (hg : WeakValid p) : WeakValid (threeGrow p) := by
  intro s f q hs hf hq
  change stepTotal p.g s + mark f + mark q ≤ 2+4*p.g.cap
  have hb : bcluster (coreSel s) := threeCore p s hs
  have hk := coreBound _ (keepCluster _ hb) (keepIsolated _)
  have hlocal (i : R) :
      mark (coreSel s (decor i)) + p.g.total (childSel s i) + mark (flagChild f q i)
      ≤ p.g.cap + mark (keep (coreSel s) (decor i)) := by
    have h := hg (childSel s i) (penalized (coreSel s) i) (flagChild f q i)
      (threeRestriction p s hs i) (threeRelaxEntry p hm s hs i) (threeRelaxExit p s f q hf hq i)
    have hi := kept_identity (coreSel s) i
    omega
  have Hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  simp only [Finset.sum_add_distrib] at Hsum
  rw [flag_sum] at Hsum
  have hc : (∑ _i : R, p.g.cap) = 4*p.g.cap := by simp [Nat.mul_comm]
  rw [hc] at Hsum
  rw [count_decomp] at hk
  have hu (i : R) : keep (coreSel s) (und i) = coreSel s (und i) := by
    have hi : (und i).val < 4 := i.isLt
    simp [keep,hi]
  simp_rw [hu] at hk
  unfold stepTotal
  simp only [Finset.sum_add_distrib]
  omega

def threeFamily : Nat → MarkedPortGraph
  | 0 => wseed
  | t+1 => threeGrow (threeFamily t)

theorem threeFamily_marked (t : Nat) : PortsMarked (threeFamily t) := by
  induction t with
  | zero => exact wseed_marked
  | succ t ih => exact threeMarked _ ih

theorem threeFamily_valid (t : Nat) : WeakValid (threeFamily t) := by
  induction t with
  | zero => exact wseed_valid
  | succ t ih => exact threeGrow_valid _ (threeFamily_marked t) ih

theorem threeFamily_same (t : Nat) :
    (threeFamily t).g.order = (family t).order ∧
    (threeFamily t).g.cap = (family t).cap := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 8+4*(threeFamily t).g.order = 8+4*(family t).order ∧
      2+4*(threeFamily t).g.cap = 2+4*(family t).cap
    exact ⟨by rw [ih.1], by rw [ih.2]⟩

theorem threeFamily_upper (t : Nat) (s : (threeFamily t).g.Vertex → Bool)
    (h : relCluster (threeFamily t).g.link s) :
    (threeFamily t).g.total s ≤ (family t).cap := by
  have hh := threeFamily_valid t s false false h
    (by intro hfalse; contradiction) (by intro hfalse; contradiction)
  rw [← (threeFamily_same t).2]
  simpa [mark] using hh

-- Explicit lower witnesses, avoiding the two prescribed marks of both ports.
def GoodWitness (p : MarkedPortGraph) (s : p.g.Vertex → Bool) : Prop :=
  relCluster p.g.link s ∧ p.g.total s = p.g.cap ∧
  s p.entryPoint = false ∧ s p.entryAux = false ∧
  s p.exitPoint = false ∧ s p.exitAux = false

def corePick (u : C) : Bool := decide (u.val = 0 ∨ u.val = 1)
theorem corePick_decor (i : R) : corePick (decor i) = false := by decide +revert
theorem corePick_cluster : bcluster corePick := by
  unfold bcluster
  decide

def growWitness (p : MarkedPortGraph) (s : p.g.Vertex → Bool) : StepV p.g → Bool
  | Sum.inl u => corePick u
  | Sum.inr (_,v) => s v

theorem seed_goodWitness : GoodWitness wseed (selected (201 : Mask)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change isCluster (201 : Mask); decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem growWitness_no_new (p : MarkedPortGraph) (s : p.g.Vertex → Bool)
    (h : GoodWitness p s) (v w : StepV p.g)
    (hv : growWitness p s v = true) (hw : growWitness p s w = true)
    (hl : threeLink p v w) : stepLink p.g v w := by
  rcases hl with hL | hL | hL
  · exact hL
  · cases v with
    | inl c =>
      cases w with
      | inl d => exact False.elim hL
      | inr z =>
        obtain ⟨i,x⟩ := z
        have hx : x = p.entryPoint := hL.2
        change s x = true at hw
        rw [hx,h.2.2.1] at hw
        contradiction
    | inr z =>
      obtain ⟨i,x⟩ := z
      cases w with
      | inl d =>
        have hx : x = p.entryPoint := hL.2
        change s x = true at hv
        rw [hx,h.2.2.1] at hv
        contradiction
      | inr z => exact False.elim hL
  · cases v with
    | inl c => exact False.elim hL
    | inr z =>
      obtain ⟨i,x⟩ := z
      cases w with
      | inl c => exact False.elim hL
      | inr z =>
        obtain ⟨j,y⟩ := z
        have hx : x = p.entryAux := hL.1
        change s x = true at hv
        rw [hx,h.2.2.2.1] at hv
        contradiction

theorem growWitness_cluster (p : MarkedPortGraph) (s : p.g.Vertex → Bool)
    (h : GoodWitness p s) : relCluster (threeLink p) (growWitness p s) := by
  intro v w u hv hw hu hvw hwu
  have h1 := growWitness_no_new p s h v w hv hw hvw
  have h2 := growWitness_no_new p s h w u hw hu hwu
  apply Or.inl
  cases v with
  | inl a =>
    cases w with
    | inl b =>
      cases u with
      | inl c => exact corePick_cluster a b c hv hw hu h1 h2
      | inr z =>
        obtain ⟨i,x⟩ := z
        have eq : b = decor i := h2.1
        change corePick b = true at hw
        rw [eq,corePick_decor] at hw
        contradiction
    | inr z =>
      obtain ⟨i,x⟩ := z
      have eq : a = decor i := h1.1
      change corePick a = true at hv
      rw [eq,corePick_decor] at hv
      contradiction
  | inr z =>
    obtain ⟨i,x⟩ := z
    cases w with
    | inl b =>
      have eq : b = decor i := h1.1
      change corePick b = true at hw
      rw [eq,corePick_decor] at hw
      contradiction
    | inr z =>
      obtain ⟨j,y⟩ := z
      cases u with
      | inl c =>
        have eq : c = decor j := h2.1
        change corePick c = true at hu
        rw [eq,corePick_decor] at hu
        contradiction
      | inr z =>
        obtain ⟨k,z⟩ := z
        exact ⟨h1.1.trans h2.1,h.1 x y z hv hw hu h1.2 h2.2⟩

theorem threeGrow_witness (p : MarkedPortGraph) (s : p.g.Vertex → Bool)
    (h : GoodWitness p s) : GoodWitness (threeGrow p) (growWitness p s) := by
  refine ⟨growWitness_cluster p s h, ?_, ?_, ?_, ?_, ?_⟩
  · change stepTotal p.g (growWitness p s) = 2+4*p.g.cap
    unfold stepTotal
    have hu : (∑ i : R, mark (corePick (und i))) = 2 := by decide
    have hd (i : R) : mark (coreSel (growWitness p s) (decor i)) = 0 := by
      change mark (corePick (decor i)) = 0
      simp [corePick_decor,mark]
    have hc (i : R) : p.g.total (childSel (growWitness p s) i) = p.g.cap := h.2.1
    change (∑ i : R, mark (corePick (und i))) +
      ∑ i : R, (mark (coreSel (growWitness p s) (decor i)) +
        p.g.total (childSel (growWitness p s) i)) = 2+4*p.g.cap
    rw [hu]
    simp_rw [hd,hc]
    simp [Nat.mul_comm]
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

theorem threeFamily_exactWitness (t : Nat) :
    ∃ s : (threeFamily t).g.Vertex → Bool, GoodWitness (threeFamily t) s := by
  induction t with
  | zero => exact ⟨selected (201 : Mask),seed_goodWitness⟩
  | succ t ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨growWitness _ s,threeGrow_witness _ s hs⟩

theorem threeFamily_exact (t : Nat) :
    ∃ s : (threeFamily t).g.Vertex → Bool,
      relCluster (threeFamily t).g.link s ∧ (threeFamily t).g.total s = (family t).cap := by
  obtain ⟨s,hs⟩ := threeFamily_exactWitness t
  exact ⟨s, hs.1, hs.2.1.trans (threeFamily_same t).2⟩

#print axioms wseed_valid
#print axioms threeRelaxEntry
#print axioms threeGrow_valid
#print axioms threeFamily_marked
#print axioms threeFamily_valid
#print axioms threeFamily_same
#print axioms threeFamily_upper
#print axioms seed_goodWitness
#print axioms threeGrow_witness
#print axioms threeFamily_exactWitness
#print axioms threeFamily_exact
end PlanarIndeque
