import Std
namespace Separation

def total (L : List α) (w : α → Nat) : Nat := (L.map w).sum

theorem total_mono (L : List α) (f g : α → Nat)
    (h : ∀ i ∈ L, f i ≤ g i) : total L f ≤ total L g := by
  induction L with
  | nil => simp [total]
  | cons i L ih =>
    have h1 := h i (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem total_strict (L : List α) (f g : α → Nat)
    (h : ∀ i ∈ L, f i ≤ g i)
    (j : α) (hj : j ∈ L) (hs : f j < g j) : total L f < total L g := by
  induction L with
  | nil => simp at hj
  | cons i L ih =>
    have h1 := h i (by simp)
    have h2 : ∀ k ∈ L, f k ≤ g k := fun k hk => h k (by simp [hk])
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · have := total_mono L f g h2
      simp only [total, List.map_cons, List.sum_cons] at *
      omega
    · have := ih h2 hj
      simp only [total, List.map_cons, List.sum_cons] at *
      omega

theorem total_scale (L : List α) (m : Nat) (f : α → Nat) :
    total L (fun i => m * f i) = m * total L f := by
  induction L with
  | nil => simp [total]
  | cons i L ih => simp [total, Nat.mul_add, total] at *; rw [ih]

theorem total_plus_one (L : List α) (f : α → Nat) :
    total L (fun i => f i + 1) = total L f + L.length := by
  induction L with
  | nil => simp [total]
  | cons i L ih => simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *; omega

def Stable (adj : α → α → Prop) (L : List α) (p : α → Prop) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, p i → p j → ¬ adj i j

def mass (L : List α) (b : α → Nat) (p : α → Prop) [DecidablePred p] : Nat :=
  total L (fun i => if p i then b i else 0)

/-- Exact universal upper bound on the number of selected clones.
A heavy type (at least two selected independent twins) cannot have a
selected neighbor. D bounds every independent type-weight. -/
theorem blowup_upper [DecidableEq α] (L : List α)
    (adj : α → α → Prop) (sym : ∀ i j, adj i j → adj j i)
    (loopless : ∀ i, ¬ adj i i) (b c : α → Nat) (M D : Nat)
    (hM : L.length ≤ M)
    (cap : ∀ i ∈ L, c i ≤ M * b i)
    (heavyExclusion : ∀ i ∈ L, ∀ j ∈ L, 2 ≤ c i → adj i j → c j = 0)
    (stableCap : ∀ p : α → Prop, ∀ d : DecidablePred p,
      Stable adj L p → @mass α L b p d ≤ D) :
    total L c ≤ M * D := by
  let p : α → Prop := fun i => 2 ≤ c i
  have ps : Stable adj L p := by
    intro i hi j hj pi pj a
    have hz := heavyExclusion i hi j hj pi a
    have : 2 ≤ c j := pj
    omega
  have pm : mass L b p ≤ D := stableCap p _ ps
  by_cases h : ∃ j ∈ L, c j = 1
  · obtain ⟨j, hj, cj⟩ := h
    let q : α → Prop := fun i => 2 ≤ c i ∨ i = j
    have qs : Stable adj L q := by
      intro i hi k hk qi qk a
      change 2 ≤ c i ∨ i = j at qi
      change 2 ≤ c k ∨ k = j at qk
      rcases qi with hi2 | rfl
      · rcases qk with hk2 | rfl
        · exact ps i hi k hk hi2 hk2 a
        · have := heavyExclusion i hi k hk hi2 a
          omega
      · rcases qk with hk2 | rfl
        · have := heavyExclusion k hk i hi hk2 (sym i k a)
          omega
        · exact loopless _ a
    have qcap : mass L b q ≤ D := stableCap q _ qs
    have bj : 0 < b j := by
      have := cap j hj
      by_cases hz : 0 < b j
      · exact hz
      · 
        have : b j = 0 := by omega
        simp [this, cj] at *
    have strict : mass L b p < mass L b q := by
      unfold mass
      apply total_strict L _ _ _ j hj
      · simp [p, q, cj, bj]
      · intro i hi
        by_cases hp : 2 ≤ c i
        · simp [p, q, hp]
        · simp [p, q, hp]
    have bound : mass L b p + 1 ≤ D := by omega
    have ct : total L c ≤ M * mass L b p + L.length := by
      have hh : total L c ≤ total L (fun i => M * (if p i then b i else 0) + 1) := by
        apply total_mono
        intro i hi
        by_cases hp : p i
        · simp [hp]; exact Nat.le_trans (cap i hi) (by omega)
        · have hp' : ¬ 2 ≤ c i := hp
          simp [hp]; omega
      rw [total_plus_one, total_scale] at hh
      exact hh
    have bm := Nat.mul_le_mul_left M bound
    rw [Nat.mul_add, Nat.mul_one] at bm
    omega
  · have ct : total L c ≤ M * mass L b p := by
      have hh : total L c ≤ total L (fun i => M * (if p i then b i else 0)) := by
        apply total_mono
        intro i hi
        by_cases hp : p i
        · simp [hp]; exact cap i hi
        · have hp' : ¬ 2 ≤ c i := hp
          have nc : c i ≠ 1 := fun e => h ⟨i, hi, e⟩
          simp [hp]; omega
      rw [total_scale] at hh
      exact hh
    exact Nat.le_trans ct (Nat.mul_le_mul_left M pm)

/-- Fibers are the lists of selected clone indices, enumerated in order. -/
def ValidFibers (L : List α) (b : α → Nat) (M : Nat) (s : α → List Nat) : Prop :=
  ∀ i ∈ L, (s i).Sublist (List.range (M * b i))

/-- P3-free condition for the actual false-twin blow-up graph,
with an adjacency predicate on types; same-type vertices are nonadjacent. -/
def ClusterFibers (L : List α) (adj : α → α → Prop) (s : α → List Nat) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, ∀ x ∈ s i, ∀ y ∈ s j, ∀ z ∈ s k,
    (i,x) ≠ (k,z) → adj i j → adj j k → adj i k

theorem fiber_exclusion (L : List α) (adj : α → α → Prop)
    (sym : ∀ i j, adj i j → adj j i) (loopless : ∀ i, ¬ adj i i)
    (b : α → Nat) (M : Nat) (s : α → List Nat)
    (valid : ValidFibers L b M s) (cluster : ClusterFibers L adj s) :
    ∀ i ∈ L, ∀ j ∈ L, 2 ≤ (s i).length → adj i j → (s j).length = 0 := by
  intro i hi j hj h a
  have ni := (List.nodup_range (n := M * b i)).sublist (valid i hi)
  cases e : s i with
  | nil => simp [e] at h
  | cons x rest =>
    cases er : rest with
    | nil => simp [e, er] at h
    | cons z tail =>
      have hx : x ∈ s i := by simp [e]
      have hz : z ∈ s i := by simp [e, er]
      have neq : x ≠ z := by
        rw [e, er, List.nodup_cons] at ni
        intro h
        exact ni.1 (by simp [h])
      cases ej : s j with
      | nil => simp
      | cons y other =>
        have hy : y ∈ s j := by simp [ej]
        have endpoints : (i,x) ≠ (i,z) := by
          intro hh
          exact neq (congrArg Prod.snd hh)
        exact False.elim (loopless i (cluster i hi j hj i hi x hx y hy z hz endpoints a (sym i j a)))

theorem blowup_graph_upper [DecidableEq α] (L : List α)
    (adj : α → α → Prop) (sym : ∀ i j, adj i j → adj j i)
    (loopless : ∀ i, ¬ adj i i) (b : α → Nat) (M D : Nat)
    (hM : L.length ≤ M) (s : α → List Nat)
    (valid : ValidFibers L b M s) (cluster : ClusterFibers L adj s)
    (stableCap : ∀ p : α → Prop, ∀ d : DecidablePred p,
      Stable adj L p → @mass α L b p d ≤ D) :
    total L (fun i => (s i).length) ≤ M * D := by
  apply blowup_upper L adj sym loopless b _ M D hM
  · intro i hi
    have := (valid i hi).length_le
    simpa using this
  · exact fiber_exclusion L adj sym loopless b M s valid cluster
  · exact stableCap

def stableFibers (b : α → Nat) (M : Nat)
    (p : α → Prop) [DecidablePred p] (i : α) : List Nat :=
  if p i then List.range (M * b i) else []

theorem stable_fibers_valid (L : List α) (b : α → Nat) (M : Nat)
    (p : α → Prop) [DecidablePred p] : ValidFibers L b M (stableFibers b M p) := by
  intro i hi
  unfold stableFibers
  split <;> simp

theorem stable_fibers_cluster (L : List α) (adj : α → α → Prop)
    (b : α → Nat) (M : Nat) (p : α → Prop) [DecidablePred p]
    (stable : Stable adj L p) : ClusterFibers L adj (stableFibers b M p) := by
  intro i hi j hj k hk x hx y hy z hz neq a a'
  have pi : p i := by
    by_cases hp : p i
    · exact hp
    · simp [stableFibers, hp] at hx
  have pj : p j := by
    by_cases hp : p j
    · exact hp
    · simp [stableFibers, hp] at hy
  exact False.elim (stable i hi j hj pi pj a)

theorem stable_fibers_total (L : List α) (b : α → Nat) (M : Nat)
    (p : α → Prop) [DecidablePred p] :
    total L (fun i => (stableFibers b M p i).length) = M * mass L b p := by
  unfold mass
  rw [← total_scale]
  congr 1
  funext i
  by_cases hp : p i <;> simp [stableFibers, hp]

/-- Upper bound and attainment in the actual finite graph represented by
ordered selected fibers. D is the weighted independence optimum. -/
theorem blowup_graph_exact [DecidableEq α] (L : List α)
    (adj : α → α → Prop) (sym : ∀ i j, adj i j → adj j i)
    (loopless : ∀ i, ¬ adj i i) (b : α → Nat) (M D : Nat)
    (hM : L.length ≤ M)
    (stableCap : ∀ p : α → Prop, ∀ d : DecidablePred p,
      Stable adj L p → @mass α L b p d ≤ D)
    (p : α → Prop) [DecidablePred p] (stable : Stable adj L p)
    (opt : mass L b p = D) :
    (∀ s, ValidFibers L b M s → ClusterFibers L adj s →
      total L (fun i => (s i).length) ≤ M * D) ∧
    (∃ s, ValidFibers L b M s ∧ ClusterFibers L adj s ∧
      total L (fun i => (s i).length) = M * D) := by
  constructor
  · intro s vs cs
    exact blowup_graph_upper L adj sym loopless b M D hM s vs cs stableCap
  · refine ⟨stableFibers b M p, stable_fibers_valid L b M p,
      stable_fibers_cluster L adj b M p stable, ?_⟩
    rw [stable_fibers_total, opt]

#print axioms blowup_graph_exact

/-- Closed adjacency includes equality. For a product it is simply
the conjunction of the two closed-adjacency relations. -/
def Close (adj : α → α → Prop) (x y : α) : Prop := x = y ∨ adj x y

structure RowUnit (α β γ : Type) where
  base : α
  label : γ
  members : List β

def Touch (adj : β → β → Prop) (Q R : List β) : Prop :=
  ∃ x ∈ Q, ∃ y ∈ R, Close adj x y

def ValidUnits (g : α → α → Prop) (h : β → β → Prop)
    (L : List (RowUnit α β γ)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, ∀ x ∈ u.members, ∀ y ∈ v.members,
    (u.label = v.label ↔ Close g u.base v.base ∧ Close h x y)

def LabeledCluster (g : α → α → Prop) (L : List (α × γ)) : Prop :=
  L.Pairwise (fun a b => a.1 ≠ b.1 ∧ (g a.1 b.1 ↔ a.2 = b.2))

/-- A list of touching clique types from an actual labeled product cluster
projects to distinct base vertices, retaining the clique-component labels. -/
theorem project_touching (g : α → α → Prop) (h : β → β → Prop)
    (L : List (RowUnit α β γ))
    (valid : ValidUnits g h L)
    (keyDistinct : L.Pairwise (fun u v => (u.base,u.label) ≠ (v.base,v.label)))
    (touch : L.Pairwise (fun u v => Touch h u.members v.members)) :
    LabeledCluster g (L.map (fun u => (u.base,u.label))) := by
  unfold LabeledCluster
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (keyDistinct.imp₂ (fun _ _ a b => And.intro a b) touch)
  intro u v hu hv both
  obtain ⟨neq, x, hx, y, hy, hxy⟩ := both
  have eqv := valid u hu v hv x hx y hy
  have gne : u.base ≠ v.base := by
    intro eq
    exact neq (Prod.ext eq (eqv.mpr ⟨Or.inl eq,hxy⟩))
  refine ⟨gne, ?_, ?_⟩
  · intro a
    exact eqv.mpr ⟨Or.inr a, hxy⟩
  · intro same
    exact (eqv.mp same).1.resolve_left gne

/-- The actual total weight of the projected cluster equals the sum of
row-unit weights. This is the stable-set constraint in the dual LP. -/
theorem projection_capacity (g : α → α → Prop) (h : β → β → Prop)
    (L : List (RowUnit α β γ)) (w : α → Nat) (D : Nat)
    (valid : ValidUnits g h L)
    (keyDistinct : L.Pairwise (fun u v => (u.base,u.label) ≠ (v.base,v.label)))
    (touch : L.Pairwise (fun u v => Touch h u.members v.members))
    (cap : ∀ C : List (α × γ), LabeledCluster g C →
      total C (fun p => w p.1) ≤ D) :
    total L (fun u => w u.base) ≤ D := by
  have t := cap _ (project_touching g h L valid keyDistinct touch)
  simpa [total, List.map_map, Function.comp_def] using t

def CloneAdj (adj : α → α → Prop) (u v : α × Nat) : Prop := adj u.1 v.1

/-- Witness selection: a clone of Q gets the entire vertical clique Q.
Different clones cannot touch in the product, including when their types
are equal. This proves the clique-component structure of the lower witness. -/
theorem product_witness (adj : α → α → Prop) (h : β → β → Prop)
    (Q : α → List β)
    (clique : ∀ i, ∀ x ∈ Q i, ∀ y ∈ Q i, Close h x y)
    (separated : ∀ i j, adj i j → ∀ x ∈ Q i, ∀ y ∈ Q j, ¬ Close h x y)
    (u v : α × Nat) (x y : β) (hx : x ∈ Q u.1) (hy : y ∈ Q v.1) :
    u = v ↔ Close (CloneAdj adj) u v ∧ Close h x y := by
  constructor
  · intro eq
    subst v
    exact ⟨Or.inl rfl, clique u.1 x hx y hy⟩
  · intro he
    rcases he.1 with eq | a
    · exact eq
    · exact False.elim (separated u.1 v.1 a x hx y hy he.2)

#print axioms projection_capacity
#print axioms product_witness

theorem total_add (L : List α) (f g : α → Nat) :
    total L (fun i => f i + g i) = total L f + total L g := by
  induction L with
  | nil => simp [total]
  | cons i L ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

theorem total_zero (L : List α) : total L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change 0 + total L (fun _ => 0) = 0
    rw [ih]

theorem total_filter (L : List α) (w : α → Nat) (p : α → Prop) [DecidablePred p] :
    total L (fun i => if p i then w i else 0) =
    total (L.filter (fun i => decide (p i))) w := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases hp : p i
    · simp [total, hp] at *
      exact ih
    · simpa [total, hp] using ih

theorem total_swap (L : List α) (K : List β) (f : α → β → Nat) :
    total L (fun i => total K (f i)) = total K (fun j => total L (fun i => f i j)) := by
  induction L with
  | nil =>
    change 0 = total K (fun _ => 0)
    exact (total_zero K).symm
  | cons i L ih =>
    change total K (f i) + total L (fun i => total K (f i)) =
      total K (fun j => f i j + total L (fun i => f i j))
    rw [total_add, ih]

theorem total_indicator [DecidableEq β] (K : List β) (k : β) (b : Nat)
    (nd : K.Nodup) :
    total K (fun j => if k = j then b else 0) = if k ∈ K then b else 0 := by
  induction K with
  | nil => simp [total]
  | cons j K ih =>
    rw [List.nodup_cons] at nd
    have h := ih nd.2
    change (if k = j then b else 0) + total K (fun j => if k = j then b else 0) = _
    rw [h]
    by_cases eq : k = j
    · subst j
      simp [nd.1]
    · simp [List.mem_cons, eq, Ne.symm eq]

theorem mass_from_load [DecidableEq β] (K : List β) (L : List α)
    (ty : α → β) (w : α → Nat) (p : β → Prop) [DecidablePred p]
    (nd : K.Nodup) (covered : ∀ i ∈ L, ty i ∈ K) :
    mass K (fun j => total L (fun i => if ty i = j then w i else 0)) p =
      total (L.filter (fun i => decide (p (ty i)))) w := by
  -- Expand the stable type loads and commute the two finite sums.
  unfold mass
  have per (j : β) :
      (if p j then total L (fun i => if ty i = j then w i else 0) else 0) =
      total L (fun i => if ty i = j ∧ p j then w i else 0) := by
    by_cases hp : p j
    · simp [hp]
    · simp [hp]
      exact (total_zero L).symm
  have eq : total K (fun j => if p j then total L (fun i => if ty i = j then w i else 0) else 0) =
      total K (fun j => total L (fun i => if ty i = j ∧ p j then w i else 0)) := by
    congr 1; funext j; exact per j
  rw [eq, total_swap]
  have each (i : α) (hi : i ∈ L) :
      total K (fun j => if ty i = j ∧ p j then w i else 0) =
      if p (ty i) then w i else 0 := by
    have inner : (fun j => if ty i = j ∧ p j then w i else 0) =
      (fun j => if ty i = j then (if p (ty i) then w i else 0) else 0) := by
      funext j
      by_cases eq : ty i = j
      · subst j; simp
      · simp [eq]
    rw [inner, total_indicator K (ty i) _ nd]
    simp [covered i hi]
  have eq2 : total L (fun i => total K (fun j => if ty i = j ∧ p j then w i else 0)) =
      total L (fun i => if p (ty i) then w i else 0) := by
    apply Nat.le_antisymm <;> apply total_mono <;> intro i hi <;> rw [each i hi] <;> exact Nat.le_refl _
  rw [eq2]
  exact total_filter L w (fun i => p (ty i))

def SepAdj (h : β → β → Prop) (Q : τ → List β) (i j : τ) : Prop :=
  ¬ Touch h (Q i) (Q j)

/-- The integer dual load vector extracted from a product cluster:
every independent set of clique types has total load at most D. -/
theorem all_independent_loads [DecidableEq τ]
    (g : α → α → Prop) (h : β → β → Prop)
    (L : List (RowUnit α β γ)) (K : List τ) (Q : τ → List β)
    (ty : RowUnit α β γ → τ) (w : α → Nat) (D : Nat)
    (valid : ValidUnits g h L)
    (keyDistinct : L.Pairwise (fun u v => (u.base,u.label) ≠ (v.base,v.label)))
    (cap : ∀ C : List (α × γ), LabeledCluster g C →
      total C (fun p => w p.1) ≤ D)
    (nd : K.Nodup) (covered : ∀ u ∈ L, ty u ∈ K)
    (memberEq : ∀ u ∈ L, u.members = Q (ty u))
    (p : τ → Prop) [DecidablePred p] (stable : Stable (SepAdj h Q) K p) :
    mass K (fun j => total L (fun u => if ty u = j then w u.base else 0)) p ≤ D := by
  rw [mass_from_load K L ty (fun u => w u.base) p nd covered]
  let F := L.filter (fun u => decide (p (ty u)))
  have mem (u : RowUnit α β γ) (hu : u ∈ F) : u ∈ L ∧ p (ty u) := by
    simpa [F] using hu
  have vF : ValidUnits g h F := by
    intro u hu v hv x hx y hy
    exact valid u (mem u hu).1 v (mem v hv).1 x hx y hy
  have kF : F.Pairwise (fun u v => (u.base,u.label) ≠ (v.base,v.label)) :=
    keyDistinct.filter _
  have tF : F.Pairwise (fun u v => Touch h u.members v.members) := by
    apply List.Pairwise.imp_of_mem _ kF
    intro u v hu hv _
    have um := mem u hu
    have vm := mem v hv
    have hh := stable (ty u) (covered u um.1) (ty v) (covered v vm.1) um.2 vm.2
    rw [memberEq u um.1, memberEq v vm.1]
    exact Classical.byContradiction hh
  exact projection_capacity g h F w D vF kF tF cap

/-- Integer objective decomposition for type loads and the weight of
each vertical clique. This entails the unnormalized LP objective identity. -/
theorem load_objective [DecidableEq τ] (K : List τ) (L : List α)
    (ty : α → τ) (w : α → Nat) (d : τ → Nat)
    (nd : K.Nodup) (covered : ∀ i ∈ L, ty i ∈ K) :
    total K (fun j => d j * total L (fun i => if ty i = j then w i else 0)) =
      total L (fun i => w i * d (ty i)) := by
  have eq : total K (fun j => d j * total L (fun i => if ty i = j then w i else 0)) =
      total K (fun j => total L (fun i => if ty i = j then w i * d j else 0)) := by
    congr 1
    funext j
    rw [← total_scale]
    congr 1
    funext i
    by_cases he : ty i = j <;> simp [he, Nat.mul_comm]
  rw [eq, total_swap]
  have each (i : α) (hi : i ∈ L) :
      total K (fun j => if ty i = j then w i * d j else 0) = w i * d (ty i) := by
    have inner : (fun j => if ty i = j then w i * d j else 0) =
      (fun j => if ty i = j then w i * d (ty i) else 0) := by
      funext j
      by_cases he : ty i = j
      · simp [he]
      · simp [he]
    rw [inner, total_indicator K (ty i) _ nd]
    simp [covered i hi]
  apply Nat.le_antisymm <;> apply total_mono <;> intro i hi <;> rw [each i hi] <;> exact Nat.le_refl _

#print axioms all_independent_loads
#print axioms load_objective

/-- For rational numerator N / positive denominator S, the dual bound
implies the product score bound after clearing denominators. The LP
optimization itself is external to this integer combinatorial theorem. -/
theorem upper_from_dual [DecidableEq τ]
    (g : α → α → Prop) (h : β → β → Prop)
    (L : List (RowUnit α β γ)) (K : List τ) (Q : τ → List β)
    (ty : RowUnit α β γ → τ) (w : α → Nat) (D N S : Nat)
    (d : τ → Nat)
    (valid : ValidUnits g h L)
    (keyDistinct : L.Pairwise (fun u v => (u.base,u.label) ≠ (v.base,v.label)))
    (cap : ∀ C : List (α × γ), LabeledCluster g C →
      total C (fun p => w p.1) ≤ D)
    (nd : K.Nodup) (covered : ∀ u ∈ L, ty u ∈ K)
    (memberEq : ∀ u ∈ L, u.members = Q (ty u))
    (dualBound : ∀ b : τ → Nat,
      (∀ p : τ → Prop, ∀ e : DecidablePred p,
        Stable (SepAdj h Q) K p → @mass τ K b p e ≤ D) →
      S * total K (fun j => d j * b j) ≤ D * N) :
    S * total L (fun u => w u.base * d (ty u)) ≤ D * N := by
  let b := fun j => total L (fun u => if ty u = j then w u.base else 0)
  have bound := dualBound b (fun p e stable =>
    all_independent_loads (τ := τ) g h L K Q ty w D valid keyDistinct cap nd covered memberEq p stable)
  have obj : total K (fun j => d j * b j) = total L (fun u => w u.base * d (ty u)) :=
    load_objective K L ty (fun u => w u.base) d nd covered
  rw [obj] at bound
  exact bound

/-- The witness consists of the selected points in the finite fibers
of each type i, with M*b(i) clones. Its weight is M*sum_i b(i)d(i). -/
theorem witness_score (K : List τ) (b d : τ → Nat) (M : Nat) :
    total K (fun i => M * b i * d i) = M * total K (fun i => d i * b i) := by
  rw [← total_scale]
  congr 1
  funext i
  rw [Nat.mul_assoc, Nat.mul_comm (b i) (d i)]

#print axioms upper_from_dual
#print axioms witness_score
end Separation
