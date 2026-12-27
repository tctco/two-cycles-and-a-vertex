import Separation

namespace Separation

/-- Original graph definition: no induced P3 in the selected vertices. -/
def P3Free (adj : α → α → Prop) (S : List α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → adj x y → adj y z → adj x z

def StrongAdj (g : α → α → Prop) (h : β → β → Prop) (p q : α × β) : Prop :=
  p ≠ q ∧ Close g p.1 q.1 ∧ Close h p.2 q.2

theorem strong_close_iff (g : α → α → Prop) (h : β → β → Prop) (p q : α × β) :
    Close (StrongAdj g h) p q ↔ Close g p.1 q.1 ∧ Close h p.2 q.2 := by
  constructor
  · intro r
    rcases r with rfl | ⟨_, a, b⟩
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨a,b⟩
  · intro r
    classical
    by_cases e : p = q
    · exact Or.inl e
    · exact Or.inr ⟨e, r⟩

theorem close_symm (a : α → α → Prop) (sym : ∀ x y, a x y → a y x)
    (x y : α) : Close a x y → Close a y x := by
  intro h
  rcases h with he | ha
  · exact Or.inl he.symm
  · exact Or.inr (sym x y ha)

theorem strong_symm (g : α → α → Prop) (h : β → β → Prop)
    (gs : ∀ x y, g x y → g y x) (hs : ∀ x y, h x y → h y x) (p q : α × β) :
    StrongAdj g h p q → StrongAdj g h q p := by
  intro a
  exact ⟨Ne.symm a.1, close_symm g gs _ _ a.2.1, close_symm h hs _ _ a.2.2⟩

theorem cluster_close_trans (a : α → α → Prop) (S : List α)
    (cl : P3Free a S) (x y z : α) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : Close a x y) (yz : Close a y z) : Close a x z := by
  classical
  rcases xy with rfl | xy
  · exact yz
  rcases yz with rfl | yz
  · exact Or.inr xy
  by_cases eq : x = z
  · exact Or.inl eq
  · exact Or.inr (cl x hx y hy z hz eq xy yz)

noncomputable def component (a : α → α → Prop) (S : List α) (x : α) : List α := by
  classical
  exact S.filter (fun y => decide (Close a x y))

theorem mem_component (a : α → α → Prop) (S : List α) (x y : α) :
    y ∈ component a S x ↔ y ∈ S ∧ Close a x y := by
  classical
  simp [component]

theorem component_eq (a : α → α → Prop) (S : List α)
    (sym : ∀ x y, a x y → a y x) (cl : P3Free a S)
    (x y : α) (hx : x ∈ S) (hy : y ∈ S) :
    component a S x = component a S y ↔ Close a x y := by
  classical
  constructor
  · intro e
    have m : y ∈ component a S y := (mem_component a S y y).mpr ⟨hy,Or.inl rfl⟩
    rw [← e] at m
    exact ((mem_component a S x y).mp m).2
  · intro xy
    have each : ∀ z ∈ S, Close a x z ↔ Close a y z := by
      intro z hz
      constructor
      · intro xz
        exact cluster_close_trans a S cl y x z hy hx hz (close_symm a sym x y xy) xz
      · intro yz
        exact cluster_close_trans a S cl x y z hx hy hz xy yz
    unfold component
    apply List.filter_congr
    intro z hz
    simp [each z hz]

/-- A deterministic equivalence-class label of every vertex of a product
cluster is simply its closed-neighborhood list among the selected vertices. -/
theorem actual_component_labels (g : α → α → Prop) (h : β → β → Prop)
    (gs : ∀ x y, g x y → g y x) (hs : ∀ x y, h x y → h y x)
    (S : List (α × β)) (cl : P3Free (StrongAdj g h) S)
    (p q : α × β) (hp : p ∈ S) (hq : q ∈ S) :
    component (StrongAdj g h) S p = component (StrongAdj g h) S q ↔
      Close g p.1 q.1 ∧ Close h p.2 q.2 := by
  rw [← strong_close_iff]
  exact component_eq _ S (strong_symm g h gs hs) cl p q hp hq

#print axioms actual_component_labels

def unique [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest => if a ∈ rest then unique rest else a :: unique rest

theorem mem_unique [DecidableEq α] (L : List α) (x : α) :
    x ∈ unique L ↔ x ∈ L := by
  induction L with
  | nil => simp [unique]
  | cons a L ih =>
    by_cases h : a ∈ L
    · simp [unique,h,ih]
      intro he
      simpa [he] using h
    · simp [unique,h,ih]

theorem unique_nodup [DecidableEq α] (L : List α) : (unique L).Nodup := by
  induction L with
  | nil => simp [unique]
  | cons a L ih =>
    by_cases h : a ∈ L
    · simp [unique,h,ih]
    · simpa [unique,h,List.nodup_cons,mem_unique] using ih

noncomputable def rowKey (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (p : α × β) : α × List (α × β) :=
  (p.1, component (StrongAdj g h) S p)

noncomputable def rowKeys (g : α → α → Prop) (h : β → β → Prop) (S : List (α × β)) :
    List (α × List (α × β)) := by
  classical
  exact unique (S.map (rowKey g h S))

theorem mem_rowKeys (g : α → α → Prop) (h : β → β → Prop) (S : List (α × β)) (k : α × List (α × β)) :
    k ∈ rowKeys g h S ↔ ∃ p ∈ S, rowKey g h S p = k := by
  classical
  simp [rowKeys,mem_unique,List.mem_map]

theorem rowKeys_nodup (g : α → α → Prop) (h : β → β → Prop) (S : List (α × β)) :
    (rowKeys g h S).Nodup := by
  classical
  exact unique_nodup _

/-- Members of each row use the order of an enumerated H vertex list,
so two rows carrying the same clique have literally the same list. -/
noncomputable def canonicalMembers (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (H : List β) (k : α × List (α × β)) : List β := by
  classical
  exact H.filter (fun y => decide ((k.1,y) ∈ S ∧ rowKey g h S (k.1,y) = k))

theorem mem_canonicalMembers (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (H : List β) (k : α × List (α × β)) (y : β) :
    y ∈ canonicalMembers g h S H k ↔
      y ∈ H ∧ (k.1,y) ∈ S ∧ rowKey g h S (k.1,y) = k := by
  classical
  simp [canonicalMembers]

noncomputable def canonicalUnit (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (H : List β) (k : α × List (α × β)) :
    RowUnit α β (List (α × β)) :=
  ⟨k.1,k.2,canonicalMembers g h S H k⟩

noncomputable def actualRows (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (H : List β) : List (RowUnit α β (List (α × β))) :=
  (rowKeys g h S).map (canonicalUnit g h S H)

theorem actualRows_distinct (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (H : List β) :
    (actualRows g h S H).Pairwise (fun u v => (u.base,u.label) ≠ (v.base,v.label)) := by
  unfold actualRows
  rw [List.pairwise_map]
  exact rowKeys_nodup g h S

/-- The rows constructed from an arbitrary original P3-free selection
satisfy the published core's ValidUnits condition. -/
theorem actualRows_valid (g : α → α → Prop) (h : β → β → Prop)
    (gs : ∀ x y, g x y → g y x) (hs : ∀ x y, h x y → h y x)
    (S : List (α × β)) (H : List β) (cl : P3Free (StrongAdj g h) S) :
    ValidUnits g h (actualRows g h S H) := by
  intro u hu v hv x hx y hy
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  have hxp := (mem_canonicalMembers g h S H k x).mp hx
  have hyp := (mem_canonicalMembers g h S H l y).mp hy
  have eqx := congrArg Prod.snd hxp.2.2
  have eqy := congrArg Prod.snd hyp.2.2
  change component (StrongAdj g h) S (k.1,x) = k.2 at eqx
  change component (StrongAdj g h) S (l.1,y) = l.2 at eqy
  change k.2 = l.2 ↔ Close g k.1 l.1 ∧ Close h x y
  rw [← eqx,← eqy]
  exact actual_component_labels g h gs hs S cl (k.1,x) (l.1,y) hxp.2.1 hyp.2.1

theorem actualRows_nonempty (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (H : List β) (cover : ∀ p ∈ S, p.2 ∈ H)
    (u : RowUnit α β (List (α × β))) (hu : u ∈ actualRows g h S H) :
    u.members ≠ [] := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
  obtain ⟨p,hp,ep⟩ := (mem_rowKeys g h S k).mp hk
  have base : p.1 = k.1 := congrArg Prod.fst ep
  have eqp : (k.1,p.2) = p := Prod.ext base.symm rfl
  have hm : p.2 ∈ canonicalMembers g h S H k := by
    apply (mem_canonicalMembers g h S H k p.2).mpr
    rw [eqp]
    exact ⟨cover p hp,hp,ep⟩
  intro he
  change canonicalMembers g h S H k = [] at he
  simp [he] at hm

theorem actualRows_cliques (g : α → α → Prop) (h : β → β → Prop)
    (gs : ∀ x y, g x y → g y x) (hs : ∀ x y, h x y → h y x)
    (S : List (α × β)) (H : List β) (cl : P3Free (StrongAdj g h) S)
    (u : RowUnit α β (List (α × β))) (hu : u ∈ actualRows g h S H)
    (x y : β) (hx : x ∈ u.members) (hy : y ∈ u.members) :
    Close h x y := by
  have hh := actualRows_valid g h gs hs S H cl u hu u hu x hx y hy
  exact (hh.mp rfl).2

/-- Each selected graph vertex appears in the row corresponding to its
base vertex and its component. No nonexistent product point is added. -/
theorem actualRows_cover (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (H : List β) (cover : ∀ p ∈ S, p.2 ∈ H) (p : α × β) :
    p ∈ S ↔ ∃ u ∈ actualRows g h S H, u.base = p.1 ∧ p.2 ∈ u.members := by
  constructor
  · intro hp
    let k := rowKey g h S p
    have hk : k ∈ rowKeys g h S := (mem_rowKeys g h S k).mpr ⟨p,hp,rfl⟩
    refine ⟨canonicalUnit g h S H k,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl,?_⟩
    apply (mem_canonicalMembers g h S H k p.2).mpr
    exact ⟨cover p hp,by simpa [k,rowKey] using hp,by simp [k,rowKey]⟩
  · intro he
    obtain ⟨u,hu,base,mem⟩ := he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    have hs := ((mem_canonicalMembers g h S H k p.2).mp mem).2.1
    change k.1 = p.1 at base
    simpa [base] using hs

#print axioms actualRows_valid
#print axioms actualRows_cover
#print axioms actualRows_cliques
#print axioms actualRows_distinct
#print axioms actualRows_nonempty

theorem total_congr_mem (L : List α) (f g : α → Nat)
    (eq : ∀ x ∈ L, f x = g x) : total L f = total L g := by
  apply Nat.le_antisymm <;> apply total_mono <;> intro x hx <;> rw [eq x hx] <;> exact Nat.le_refl _

/-- The sum for one row matches the weights of all original selected
points carrying that (base, component) key, counting each point once. -/
theorem one_row_score [DecidableEq α] [DecidableEq β] (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (H : List β) (Snd : S.Nodup) (Hnd : H.Nodup)
    (cover : ∀ p ∈ S, p.2 ∈ H)
    (k : α × List (α × β)) (u : α → Nat) (v : β → Nat) :
    total S (fun p => if rowKey g h S p = k then u p.1 * v p.2 else 0) =
      u k.1 * total (canonicalMembers g h S H k) v := by
  classical
  have expanded :
      total S (fun p => if rowKey g h S p = k then u p.1 * v p.2 else 0) =
      total S (fun p => total H (fun y => if p.2 = y then
        (if rowKey g h S p = k then u p.1 * v p.2 else 0) else 0)) := by
    apply total_congr_mem
    intro p hp
    rw [total_indicator H p.2 _ Hnd, if_pos (cover p hp)]
  rw [expanded,total_swap]
  have each (y : β) :
      total S (fun p => if p.2 = y then (if rowKey g h S p = k then u p.1 * v p.2 else 0) else 0) =
        if (k.1,y) ∈ S ∧ rowKey g h S (k.1,y) = k then u k.1 * v y else 0 := by
    have inn :
        (fun p : α × β => if p.2 = y then (if rowKey g h S p = k then u p.1 * v p.2 else 0) else 0) =
        (fun p : α × β => if (k.1,y) = p then
          (if rowKey g h S (k.1,y) = k then u k.1 * v y else 0) else 0) := by
      funext p
      by_cases e : (k.1,y) = p
      · subst p
        simp
      · by_cases ey : p.2 = y
        · by_cases ek : rowKey g h S p = k
          · have ep : p.1 = k.1 := congrArg Prod.fst ek
            exfalso
            exact e (Prod.ext ep.symm ey.symm)
          · simp [e,ey,ek]
        · simp [e,ey]
    rw [inn,total_indicator S (k.1,y) _ Snd]
    by_cases m : (k.1,y) ∈ S <;> simp [m]
  have rearr : total H (fun y => total S (fun p => if p.2 = y then (if rowKey g h S p = k then u p.1 * v p.2 else 0) else 0)) =
      total H (fun y => if (k.1,y) ∈ S ∧ rowKey g h S (k.1,y) = k then u k.1 * v y else 0) := by
    apply total_congr_mem
    intro y hy
    exact each y
  rw [rearr]
  have feq : H.filter (fun y => decide ((k.1,y) ∈ S ∧ rowKey g h S (k.1,y) = k)) =
      canonicalMembers g h S H k := by
    unfold canonicalMembers
    apply List.filter_congr
    intro y hy
    by_cases hp : (k.1,y) ∈ S ∧ rowKey g h S (k.1,y) = k <;> simp [hp]
  rw [← feq, ← total_filter H v (fun y => (k.1,y) ∈ S ∧ rowKey g h S (k.1,y) = k), ← total_scale]
  apply total_congr_mem
  intro y hy
  by_cases p : (k.1,y) ∈ S ∧ rowKey g h S (k.1,y) = k <;> simp [p]

/-- Original selected product weight equals the sum of weighted
canonical row cliques. This does not assume the rows are supplied. -/
theorem actualRows_score [DecidableEq α] [DecidableEq β] (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (H : List β) (Snd : S.Nodup) (Hnd : H.Nodup)
    (cover : ∀ p ∈ S, p.2 ∈ H) (u : α → Nat) (v : β → Nat) :
    total (actualRows g h S H) (fun r => u r.base * total r.members v) =
      total S (fun p => u p.1 * v p.2) := by
  classical
  let K := rowKeys g h S
  have covered : ∀ p ∈ S, rowKey g h S p ∈ K :=
    fun p hp => (mem_rowKeys g h S _).mpr ⟨p,hp,rfl⟩
  have hh := load_objective K S (rowKey g h S) (fun p => u p.1 * v p.2)
    (fun _ => 1) (rowKeys_nodup g h S) covered
  simp only [Nat.one_mul,Nat.mul_one] at hh
  rw [← hh]
  have lhs : total (actualRows g h S H) (fun r => u r.base * total r.members v) =
     total K (fun k => u k.1 * total (canonicalMembers g h S H k) v) := by
    simp [actualRows,total,List.map_map,Function.comp_def,canonicalUnit,K]
  rw [lhs]
  apply total_congr_mem
  intro k _
  exact (one_row_score g h S H Snd Hnd cover k u v).symm

#print axioms one_row_score
#print axioms actualRows_score

def sublistsOf : List α → List (List α)
  | [] => [[]]
  | a :: L => sublistsOf L ++ (sublistsOf L).map (fun R => a :: R)

theorem mem_sublistsOf (L Q : List α) : Q ∈ sublistsOf L ↔ Q.Sublist L := by
  induction L generalizing Q with
  | nil => simp [sublistsOf]
  | cons a L ih =>
    simp only [sublistsOf,List.mem_append,List.mem_map,List.sublist_cons_iff,ih]
    constructor
    · intro h
      rcases h with h | ⟨r,hr,e⟩
      · exact Or.inl h
      · exact Or.inr ⟨r,e.symm,hr⟩
    · intro h
      rcases h with h | ⟨r,e,hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨r,hr,e.symm⟩

def IsClique (h : β → β → Prop) (Q : List β) : Prop :=
  Q ≠ [] ∧ ∀ x ∈ Q, ∀ y ∈ Q, Close h x y

noncomputable def allCliques (h : β → β → Prop) (H : List β) : List (List β) := by
  classical
  exact unique ((sublistsOf H).filter (fun Q => decide (IsClique h Q)))

theorem mem_allCliques (h : β → β → Prop) (H Q : List β) :
    Q ∈ allCliques h H ↔ Q.Sublist H ∧ IsClique h Q := by
  classical
  simp [allCliques,mem_unique,mem_sublistsOf]

theorem allCliques_nodup (h : β → β → Prop) (H : List β) :
    (allCliques h H).Nodup := by
  classical
  exact unique_nodup _

theorem actualRows_type_cover (g : α → α → Prop) (h : β → β → Prop)
    (gs : ∀ x y, g x y → g y x) (hs : ∀ x y, h x y → h y x)
    (S : List (α × β)) (H : List β) (cl : P3Free (StrongAdj g h) S)
    (cover : ∀ p ∈ S, p.2 ∈ H)
    (r : RowUnit α β (List (α × β))) (hr : r ∈ actualRows g h S H) :
    r.members ∈ allCliques h H := by
  have hc : IsClique h r.members :=
    ⟨actualRows_nonempty g h S H cover r hr,
      fun x hx y hy => actualRows_cliques g h gs hs S H cl r hr x y hx hy⟩
  apply (mem_allCliques h H r.members).mpr
  refine ⟨?_,hc⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
  change (canonicalMembers g h S H k).Sublist H
  unfold canonicalMembers
  exact List.filter_sublist

theorem pairwise_any (R : α → α → Prop) (sym : ∀ x y, R x y → R y x)
    (L : List α) (pair : L.Pairwise R) (x y : α)
    (hx : x ∈ L) (hy : y ∈ L) (neq : x ≠ y) : R x y := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rw [List.pairwise_cons] at pair
    rcases List.mem_cons.mp hx with ea | hx'
    · subst a
      rcases List.mem_cons.mp hy with e | hy'
      · exact False.elim (neq e.symm)
      · exact pair.1 y hy'
    · rcases List.mem_cons.mp hy with ea | hy'
      · subst a
        exact sym _ _ (pair.1 x hx')
      · exact ih pair.2 hx' hy' 

theorem labeled_projection_nodup (g : α → α → Prop) (C : List (α × γ))
    (cl : LabeledCluster g C) : (C.map Prod.fst).Nodup := by
  unfold LabeledCluster at cl
  rw [List.Nodup,List.pairwise_map]
  exact cl.imp (fun a => a.1)

theorem labeled_projection_cluster (g : α → α → Prop)
    (gs : ∀ x y, g x y → g y x) (gl : ∀ x, ¬ g x x)
    (C : List (α × γ)) (cl : LabeledCluster g C) :
    P3Free g (C.map Prod.fst) := by
  intro x hx y hy z hz xz xy yz
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,eb⟩ := List.mem_map.mp hy
  obtain ⟨c,hc,ec⟩ := List.mem_map.mp hz
  have ab : a ≠ b := by
    intro e
    have eq : x = y := ea.symm.trans ((congrArg Prod.fst e).trans eb)
    exact gl x (by simpa [eq] using xy)
  have bc : b ≠ c := by
    intro e
    have eq : y = z := eb.symm.trans ((congrArg Prod.fst e).trans ec)
    exact gl y (by simpa [eq] using yz)
  have ac : a ≠ c := by
    intro e
    exact xz (ea.symm.trans ((congrArg Prod.fst e).trans ec))
  let R : (α × γ) → (α × γ) → Prop :=
    fun i j => i.1 ≠ j.1 ∧ (g i.1 j.1 ↔ i.2 = j.2)
  have rSym : ∀ i j, R i j → R j i := by
    intro i j hh
    refine ⟨hh.1.symm,?_⟩
    constructor
    · intro a
      exact (hh.2.mp (gs _ _ a)).symm
    · intro eq
      exact gs _ _ (hh.2.mpr eq.symm)
  have hab := pairwise_any R rSym C cl a b ha hb ab
  have hbc := pairwise_any R rSym C cl b c hb hc bc
  have hac := pairwise_any R rSym C cl a c ha hc ac
  have h1 := hab.2.mp (by simpa [ea,eb] using xy)
  have h2 := hbc.2.mp (by simpa [eb,ec] using yz)
  have h3 := hac.2.mpr (h1.trans h2)
  simpa [ea,ec] using h3

/-- Original-graph integer upper bound. Graph selections are represented
as lists of distinct vertices, and the all-clique enumeration is built
from the H vertex list. Only the numerical LP bound is supplied. -/
theorem graph_upper_from_dual {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → α → Prop) (h : β → β → Prop)
    (gs : ∀ x y, g x y → g y x) (hs : ∀ x y, h x y → h y x) (gl : ∀ x, ¬ g x x)
    (S : List (α × β)) (H : List β) (Snd : S.Nodup) (Hnd : H.Nodup)
    (cover : ∀ p ∈ S, p.2 ∈ H) (cl : P3Free (StrongAdj g h) S)
    (u : α → Nat) (v : β → Nat) (D N T : Nat)
    (cap : ∀ C : List α, C.Nodup → P3Free g C → total C u ≤ D)
    (dualBound : ∀ b : List β → Nat,
      (∀ p : List β → Prop, ∀ e : DecidablePred p,
        Stable (SepAdj h id) (allCliques h H) p → @mass (List β) (allCliques h H) b p e ≤ D) →
      T * total (allCliques h H) (fun Q => total Q v * b Q) ≤ D * N) :
    T * total S (fun p => u p.1 * v p.2) ≤ D * N := by
  classical
  have ccap : ∀ C : List (α × List (α × β)), LabeledCluster g C →
      total C (fun p => u p.1) ≤ D := by
    intro C lab
    have hh := cap (C.map Prod.fst) (labeled_projection_nodup g C lab)
      (labeled_projection_cluster g gs gl C lab)
    simpa [total,List.map_map,Function.comp_def] using hh
  have bound : T * total (actualRows g h S H) (fun r => u r.base * total r.members v) ≤ D * N := by
    exact upper_from_dual g h (actualRows g h S H) (allCliques h H)
      id (fun r => r.members) u D N T (fun Q => total Q v)
      (actualRows_valid g h gs hs S H cl) (actualRows_distinct g h S H) ccap
      (allCliques_nodup h H) (actualRows_type_cover g h gs hs S H cl cover)
      (fun r hr => rfl) dualBound
  rw [actualRows_score g h S H Snd Hnd cover u v] at bound
  exact bound

#print axioms graph_upper_from_dual
end Separation
