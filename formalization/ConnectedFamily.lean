import LocalBlocks

namespace SharpFamily

theorem base_has_role : ∀ r : Role, has (15 : Mask) r = true ↔ r ≠ 4 := by decide
theorem full_has_role : ∀ r : Role, has (31 : Mask) r = true := by decide

theorem getD_replicate_full (n i : Nat) :
    (List.replicate n (31 : Mask)).getD i 0 = if i < n then 31 else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < n
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    simp [h]

/-- The actual finite chain has blocks 0,...,k, with only the initial z absent. -/
theorem full_mask_membership (k i : Nat) (r : Role) :
    globalHas (fullMask k) (i,r) = true ↔
      i ≤ k ∧ (i ≠ 0 ∨ r ≠ 4) := by
  cases i with
  | zero => simp [globalHas, fullMask, base_has_role]
  | succ i =>
    change has ((List.replicate k (31 : Mask)).getD i 0) r = true ↔
      i+1 ≤ k ∧ (i+1 ≠ 0 ∨ r ≠ 4)
    rw [getD_replicate_full]
    by_cases h : i < k
    · simp [h, full_has_role]; omega
    · simp [h, zero_mask]; omega

/-- Reflexive-transitive closure of edges with both endpoints in the finite
    induced graph. Every constructor stays inside the actual finite vertex mask. -/
inductive WithinReach (k : Nat) : GlobalVertex → GlobalVertex → Prop where
  | here (u) (hu : globalHas (fullMask k) u = true) : WithinReach k u u
  | edge {u v} (hu : globalHas (fullMask k) u = true)
      (hv : globalHas (fullMask k) v = true) (h : globalAdj u v = true) :
        WithinReach k u v
  | trans {u v w} : WithinReach k u v → WithinReach k v w → WithinReach k u w

theorem within_reach_symmetric {k : Nat} {u v : GlobalVertex}
    (h : WithinReach k u v) : WithinReach k v u := by
  induction h with
  | here u hu => exact .here u hu
  | edge hu hv h =>
      exact .edge hv hu (by rwa [global_symmetric])
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

theorem roles_exhaustive : ∀ r : Role,
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by decide

theorem block_edge (k i : Nat) (u v : Role) (hi : i ≤ k)
    (hu : i ≠ 0 ∨ u ≠ 4) (hv : i ≠ 0 ∨ v ≠ 4)
    (h : innerAdj u v = true) : WithinReach k (i,u) (i,v) := by
  exact .edge ((full_mask_membership k i u).mpr ⟨hi,hu⟩)
      ((full_mask_membership k i v).mpr ⟨hi,hv⟩) (by simpa [globalAdj] using h)

/-- A fixed spanning star/short path inside each block reaches all its roles,
    without using the missing initial z. -/
theorem a_to_role (k i : Nat) (r : Role) (hi : i ≤ k)
    (hr : i ≠ 0 ∨ r ≠ 4) : WithinReach k (i,0) (i,r) := by
  have ha : i ≠ 0 ∨ (0 : Role) ≠ 4 := Or.inr (by decide)
  have hb : i ≠ 0 ∨ (1 : Role) ≠ 4 := Or.inr (by decide)
  have hc : i ≠ 0 ∨ (2 : Role) ≠ 4 := Or.inr (by decide)
  have hd : i ≠ 0 ∨ (3 : Role) ≠ 4 := Or.inr (by decide)
  have ab := block_edge k i 0 1 hi ha hb (by decide)
  rcases roles_exhaustive r with he | he | he | he | he
  · subst r; exact .here (i,0) ((full_mask_membership k i 0).mpr ⟨hi,ha⟩)
  · subst r; exact ab
  · subst r; exact .trans ab (block_edge k i 1 2 hi hb hc (by decide))
  · subst r; exact block_edge k i 0 3 hi ha hd (by decide)
  · subst r; exact block_edge k i 0 4 hi ha hr (by decide)

/-- One actual bridge from each preceding b to the next block's a. -/
theorem next_block_bridge (k i : Nat) (hi : i+1 ≤ k) :
    WithinReach k (i,1) (i+1,0) := by
  have hm : i ≤ k := by omega
  have h1 : i ≠ 0 ∨ (1 : Role) ≠ 4 := Or.inr (by decide)
  have h0 : i+1 ≠ 0 ∨ (0 : Role) ≠ 4 := Or.inr (by decide)
  refine .edge ((full_mask_membership k i 1).mpr ⟨hm,h1⟩)
      ((full_mask_membership k (i+1) 0).mpr ⟨hi,h0⟩) ?_
  have hn : i ≠ i+1 := by omega
  have hc : crossAdj 1 0 = true := by decide
  simp [globalAdj, hn, hc]

theorem root_to_a (k i : Nat) (hi : i ≤ k) :
    WithinReach k (0,0) (i,0) := by
  induction i with
  | zero =>
      exact .here _ ((full_mask_membership k 0 0).mpr ⟨hi,Or.inr (by decide)⟩)
  | succ i ih =>
      have hprev : i ≤ k := by omega
      have ha := ih hprev
      have hb := a_to_role k i 1 hprev (Or.inr (by decide))
      exact .trans (.trans ha hb) (next_block_bridge k i hi)

theorem root_to_vertex (k : Nat) (u : GlobalVertex)
    (hu : globalHas (fullMask k) u = true) : WithinReach k (0,0) u := by
  rcases u with ⟨i,r⟩
  obtain ⟨hi,hr⟩ := (full_mask_membership k i r).mp hu
  exact .trans (root_to_a k i hi) (a_to_role k i r hi hr)

/-- Every member of the sharp finite family is connected. Combined with the
    exact order/optimum and universal lower bound, the two-fifths sharpness
    therefore also holds when restricted to connected graphs. -/
theorem family_connected (k : Nat) (u v : GlobalVertex)
    (hu : globalHas (fullMask k) u = true)
    (hv : globalHas (fullMask k) v = true) : WithinReach k u v :=
  .trans (within_reach_symmetric (root_to_vertex k u hu)) (root_to_vertex k v hv)

/-- A larger rational universal retention bound fails even for a connected
    finite chain. The mask upper bound and connectivity use the same family. -/
theorem no_larger_connected_rational_bound (p q : Nat) (h : 2*q < 5*p) :
    ∃ k : Nat,
      (∀ u v : GlobalVertex,
        globalHas (fullMask k) u = true →
        globalHas (fullMask k) v = true → WithinReach k u v) ∧
      (∀ b bs, (b :: bs : List Mask).length = k+1 →
        has b 4 = false → globalCluster (b :: bs) →
        q * totalCount (b :: bs) < p * totalCount (fullMask k)) := by
  obtain ⟨k, hk⟩ := no_larger_rational_bound p q h
  refine ⟨k, family_connected k, ?_⟩
  intro b bs hl hb hc
  have hupper := (repeating_exact_cluster_number k).1 b bs hl hb hc
  rw [order_of_family]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q hupper) hk

#print axioms no_larger_connected_rational_bound
#print axioms full_mask_membership
#print axioms family_connected

end SharpFamily
