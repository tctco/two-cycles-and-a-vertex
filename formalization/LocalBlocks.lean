import Std

namespace SharpFamily

abbrev Role := Fin 5
abbrev Mask := Fin 32
abbrev PairVertex := Fin 10

-- 0,1,2,3 are a,b,c,d; 4 is z (absent from the initial block).
def innerEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(0,3),(0,4),(1,4),(3,4)]

def innerAdj (u v : Role) : Bool :=
  innerEdges.contains (min u.val v.val, max u.val v.val)

def has (s : Mask) (r : Role) : Bool := s.val.testBit r.val

def count (s : Mask) : Nat :=
  ((List.finRange 5).filter (has s)).length

def active (s : Mask) : Bool := has s 0 && has s 4

def credit (s : Mask) : Nat := if active s then 1 else 0

def innerLinked (u v : Role) : Prop := u = v ∨ innerAdj u v = true
instance (u v : Role) : Decidable (innerLinked u v) :=
  inferInstanceAs (Decidable (u = v ∨ innerAdj u v = true))

def clusterBlock (s : Mask) : Prop :=
  ∀ u v w : Role, has s u = true → has s v = true → has s w = true →
    innerLinked u v → innerLinked v w → innerLinked u w

instance (s : Mask) : Decidable (clusterBlock s) := by
  unfold clusterBlock
  infer_instance

theorem single_bound : ∀ s : Mask, clusterBlock s → count s ≤ 2 + credit s := by decide

/-- If the next block is active, the previous block may retain only a,z.
    The following small local lemma converts this restriction into a count. -/
theorem restricted_bound : ∀ s : Mask,
    has s 1 = false → has s 2 = false → has s 3 = false →
    count s + 1 ≤ 2 + credit s := by decide

def pairRole (u : PairVertex) : Role := ⟨u.val % 5, by omega⟩

def later (u : PairVertex) : Bool := decide (5 ≤ u.val)

def crossAdj (prev curr : Role) : Bool :=
  ((prev.val == 1 || prev.val == 2) && curr.val == 0) ||
  (prev.val == 3 && curr.val == 4)

def pairAdj (u v : PairVertex) : Bool :=
  if later u == later v then innerAdj (pairRole u) (pairRole v)
  else if later u then crossAdj (pairRole v) (pairRole u)
  else crossAdj (pairRole u) (pairRole v)

def pairHas (prev curr : Mask) (u : PairVertex) : Bool :=
  if later u then has curr (pairRole u) else has prev (pairRole u)

def pairLinked (u v : PairVertex) : Prop := u = v ∨ pairAdj u v = true
instance (u v : PairVertex) : Decidable (pairLinked u v) :=
  inferInstanceAs (Decidable (u = v ∨ pairAdj u v = true))

def pairCluster (p q : Mask) : Prop :=
  ∀ u v w : PairVertex, pairHas p q u = true → pairHas p q v = true →
    pairHas p q w = true → pairLinked u v → pairLinked v w → pairLinked u w

theorem active_successor_restricts (p q : Mask)
    (H : pairCluster p q) (h : active q = true) :
    has p 1 = false ∧ has p 2 = false ∧ has p 3 = false := by
  have hq : has q 0 = true ∧ has q 4 = true := by
    simpa [active, Bool.and_eq_true] using h
  have hqa : pairHas p q 5 = true := by
    change has q 0 = true
    exact hq.1
  have hqz : pairHas p q 9 = true := by
    change has q 4 = true
    exact hq.2
  refine ⟨?_, ?_, ?_⟩
  · cases hb : has p 1
    · rfl
    · have hp : pairHas p q 1 = true := hb
      have bad := H 1 5 9 hp hqa hqz (by decide) (by decide)
      exact False.elim ((by decide : ¬ pairLinked 1 9) bad)
  · cases hc : has p 2
    · rfl
    · have hp : pairHas p q 2 = true := hc
      have bad := H 2 5 9 hp hqa hqz (by decide) (by decide)
      exact False.elim ((by decide : ¬ pairLinked 2 9) bad)
  · cases hd : has p 3
    · rfl
    · have hp : pairHas p q 3 = true := hd
      have bad := H 3 9 5 hp hqz hqa (by decide) (by decide)
      exact False.elim ((by decide : ¬ pairLinked 3 5) bad)

theorem linked_bound (p q : Mask) (hc : clusterBlock p)
    (hp : pairCluster p q) :
    count p + credit q ≤ 2 + credit p := by
  cases h : active q
  · simpa [credit, h] using single_bound p hc
  · obtain ⟨hb,hc',hd⟩ := active_successor_restricts p q hp h
    simpa [credit, h] using restricted_bound p hb hc' hd

#print axioms single_bound
#print axioms linked_bound

end SharpFamily

namespace SharpFamily

abbrev GlobalVertex := Nat × Role

/-- Adjacency of G_k, extended to an infinite indexed chain. The selected
    masks are zero outside a finite list and the initial z is excluded. -/
def globalAdj (u v : GlobalVertex) : Bool :=
  if u.1 = v.1 then innerAdj u.2 v.2
  else if u.1 + 1 = v.1 then crossAdj u.2 v.2
  else if v.1 + 1 = u.1 then crossAdj v.2 u.2
  else false

def globalLinked (u v : GlobalVertex) : Prop :=
  u = v ∨ globalAdj u v = true

instance (u v : GlobalVertex) : Decidable (globalLinked u v) :=
  inferInstanceAs (Decidable (u = v ∨ globalAdj u v = true))

def globalHas (s : List Mask) (v : GlobalVertex) : Bool :=
  has (s.getD v.1 0) v.2

def globalCluster (s : List Mask) : Prop :=
  ∀ u v w : GlobalVertex, globalHas s u = true → globalHas s v = true →
    globalHas s w = true → globalLinked u v → globalLinked v w → globalLinked u w

def totalCount : List Mask → Nat
  | [] => 0
  | s :: ss => count s + totalCount ss

theorem sameBlock (i : Nat) (u v : Role) :
    globalLinked (i,u) (i,v) ↔ innerLinked u v := by
  simp [globalLinked, globalAdj, innerLinked]

theorem head_cluster (b : Mask) (bs : List Mask) (H : globalCluster (b :: bs)) :
    clusterBlock b := by
  intro u v w hu hv hw huv hvw
  apply (sameBlock 0 u w).mp
  exact H (0,u) (0,v) (0,w) hu hv hw ((sameBlock 0 u v).mpr huv) ((sameBlock 0 v w).mpr hvw)

def shift (v : GlobalVertex) : GlobalVertex := (v.1 + 1, v.2)

theorem shift_has (b : Mask) (bs : List Mask) (v : GlobalVertex) :
    globalHas (b :: bs) (shift v) = globalHas bs v := by
  cases v
  rfl

theorem shift_link (u v : GlobalVertex) :
    globalLinked (shift u) (shift v) ↔ globalLinked u v := by
  cases u
  cases v
  simp [shift, globalLinked, globalAdj, Nat.add_right_cancel_iff]

theorem tail_cluster (b : Mask) (bs : List Mask) (H : globalCluster (b :: bs)) :
    globalCluster bs := by
  intro u v w hu hv hw huv hvw
  apply (shift_link u w).mp
  apply H (shift u) (shift v) (shift w)
  · rw [shift_has]; exact hu
  · rw [shift_has]; exact hv
  · rw [shift_has]; exact hw
  · exact (shift_link u v).mpr huv
  · exact (shift_link v w).mpr hvw

def embedPair (u : PairVertex) : GlobalVertex :=
  (if later u then 1 else 0, pairRole u)

theorem pair_embed_link : ∀ u v : PairVertex,
    globalLinked (embedPair u) (embedPair v) ↔ pairLinked u v := by decide

theorem pair_embed_has (p q : Mask) (ss : List Mask) (u : PairVertex) :
    globalHas (p :: q :: ss) (embedPair u) = pairHas p q u := by
  cases h : later u <;> simp [embedPair, globalHas, pairHas, h]

theorem head_pair_cluster (p q : Mask) (ss : List Mask)
    (H : globalCluster (p :: q :: ss)) : pairCluster p q := by
  intro u v w hu hv hw huv hvw
  apply (pair_embed_link u w).mp
  apply H (embedPair u) (embedPair v) (embedPair w)
  · rw [pair_embed_has]; exact hu
  · rw [pair_embed_has]; exact hv
  · rw [pair_embed_has]; exact hw
  · exact (pair_embed_link u v).mpr huv
  · exact (pair_embed_link v w).mpr hvw

theorem global_upper_aux (b : Mask) (bs : List Mask)
    (H : globalCluster (b :: bs)) :
    totalCount (b :: bs) ≤ 2*(b :: bs).length + credit b := by
  induction bs generalizing b with
  | nil =>
      simpa [totalCount] using single_bound b (head_cluster b [] H)
  | cons q ss ih =>
      have hb := linked_bound b q (head_cluster b (q :: ss) H) (head_pair_cluster b q ss H)
      have ht := ih q (tail_cluster b (q :: ss) H)
      simp only [totalCount, List.length_cons] at *
      omega

/-- An induced disjoint union of cliques in the repeating graph with one
    initial square and k five-vertex blocks has at most 2(k+1) vertices.
    The initial square omits z, hence the zero initial credit. -/
theorem repeating_upper_bound (b : Mask) (bs : List Mask)
    (H : globalCluster (b :: bs)) (base : has b 4 = false) :
    totalCount (b :: bs) ≤ 2*(b :: bs).length := by
  have h := global_upper_aux b bs H
  simpa [credit, active, base] using h

#print axioms repeating_upper_bound

end SharpFamily

namespace SharpFamily
def witness : Mask := 10  -- b,d in every block

theorem witness_count : count witness = 2 := by decide

theorem witness_roles : ∀ r : Role, has witness r = true → r = 1 ∨ r = 3 := by decide

theorem zero_mask : ∀ r : Role, has (0 : Mask) r = false := by decide

theorem getD_replicate_mask (n i : Nat) :
    (List.replicate n witness).getD i 0 = if i < n then witness else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < n
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    simp [h]

theorem witness_global_roles (n : Nat) (u : GlobalVertex)
    (h : globalHas (List.replicate n witness) u = true) :
    u.2 = 1 ∨ u.2 = 3 := by
  unfold globalHas at h
  rw [getD_replicate_mask] at h
  split at h
  · exact witness_roles u.2 h
  · rw [zero_mask] at h
    contradiction

theorem witness_inner_nonedge : ∀ u v : Role,
    (u = 1 ∨ u = 3) → (v = 1 ∨ v = 3) → innerAdj u v = false := by decide

theorem witness_cross_nonedge : ∀ u v : Role,
    (u = 1 ∨ u = 3) → (v = 1 ∨ v = 3) → crossAdj u v = false := by decide

theorem witness_global_nonedge (u v : GlobalVertex)
    (hu : u.2 = 1 ∨ u.2 = 3) (hv : v.2 = 1 ∨ v.2 = 3) :
    globalAdj u v = false := by
  simp [globalAdj, witness_inner_nonedge _ _ hu hv,
      witness_cross_nonedge _ _ hu hv, witness_cross_nonedge _ _ hv hu]

theorem witness_global_cluster (n : Nat) :
    globalCluster (List.replicate n witness) := by
  intro u v w hu hv hw huv hvw
  have hu' := witness_global_roles n u hu
  have hv' := witness_global_roles n v hv
  have hw' := witness_global_roles n w hw
  unfold globalLinked at *
  rw [witness_global_nonedge u v hu' hv'] at huv
  rw [witness_global_nonedge v w hv' hw'] at hvw
  simp only [Bool.false_eq_true, or_false] at huv hvw
  exact Or.inl (huv.trans hvw)

theorem witness_total_count (n : Nat) :
    totalCount (List.replicate n witness) = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate_succ, totalCount, witness_count, ih]
      omega

theorem witness_base : has witness 4 = false := by decide

/-- For any k, the largest cluster size in the chain with k+1 blocks is
    exactly 2(k+1), with z absent in the initial block. -/
theorem repeating_exact_cluster_number (k : Nat) :
    (∀ b bs, (b :: bs : List Mask).length = k+1 →
      has b 4 = false → globalCluster (b :: bs) → totalCount (b :: bs) ≤ 2*(k+1))
    ∧ (∃ b bs, (b :: bs : List Mask).length = k+1 ∧
      has b 4 = false ∧ globalCluster (b :: bs) ∧ totalCount (b :: bs) = 2*(k+1)) := by
  constructor
  · intro b bs h hb hc
    rw [← h]
    exact repeating_upper_bound b bs hc hb
  · refine ⟨witness, List.replicate k witness, by simp, witness_base, ?_, ?_⟩
    · rw [← List.replicate_succ]
      exact witness_global_cluster (k+1)
    · rw [← List.replicate_succ]
      exact witness_total_count (k+1)

#print axioms repeating_exact_cluster_number
end SharpFamily

namespace SharpFamily

-- Reverse of the peeling order c,b,d,z,a, so every vertex has at most
-- two earlier neighbors in this numbering.
def roleRank (r : Role) : Nat :=
  if r = 0 then 0 else if r = 4 then 1 else if r = 3 then 2 else if r = 1 then 3 else 4

def rank (u : GlobalVertex) : Nat := 5*u.1 + roleRank u.2

def predOne (u : GlobalVertex) : GlobalVertex :=
  if u.2 = 0 then (u.1-1,1)
  else if u.2 = 2 then (u.1,1) else (u.1,0)

def predTwo (u : GlobalVertex) : GlobalVertex :=
  if u.2 = 0 then (u.1-1,2)
  else if u.2 = 4 then (u.1-1,3)
  else if u.2 = 2 then (u.1,3)
  else (u.1,4)

theorem rank_bound : ∀ r : Role, roleRank r < 5 := by decide

theorem same_block_candidates : ∀ u v : Role,
    innerAdj u v = true → roleRank v < roleRank u →
    (u ≠ 0 ∧ v = (if u = 2 then 1 else 0)) ∨
    (u ≠ 0 ∧ u ≠ 4 ∧ v = (if u = 2 then 3 else 4)) := by decide

theorem previous_block_candidates : ∀ u v : Role,
    crossAdj v u = true → (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 4 ∧ v = 3) := by decide

/-- All earlier neighbors lie in a list of at most two vertices. This is
    the explicit 2-degenerate ordering of every finite initial segment. -/
theorem earlier_neighbor_candidates (u v : GlobalVertex)
    (h : globalAdj u v = true) (hr : rank v < rank u) :
    v = predOne u ∨ v = predTwo u := by
  rcases u with ⟨i,r⟩
  rcases v with ⟨j,s⟩
  unfold globalAdj at h
  simp only at h
  unfold rank at hr
  simp only at hr
  have hb1 := rank_bound r
  have hb2 := rank_bound s
  split at h
  · next heq =>
      subst j
      have hr' : roleRank s < roleRank r := by omega
      rcases same_block_candidates r s h hr' with hh | hh
      · left
        by_cases hc : r = 2 <;> simp [predOne, hh.1, hh.2, hc]
      · right
        by_cases hc : r = 2 <;> simp [predTwo, hh.1, hh.2.1, hh.2.2, hc]
  · next hne =>
      split at h
      · next hnext =>
          omega
      · next hnext =>
          split at h
          · next hprev =>
              have hj : j = i-1 := by omega
              rcases previous_block_candidates r s h with ⟨hr0,hs⟩ | ⟨hr4,hs⟩
              · rcases hs with hs | hs
                · left; simp [predOne, hr0, hs, hj]
                · right; simp [predTwo, hr0, hs, hj]
              · right; simp [predTwo, hr4, hs, hj]
          · contradiction

theorem role_rank_injective : ∀ u v : Role, roleRank u = roleRank v → u = v := by decide

theorem rank_injective (u v : GlobalVertex) (h : rank u = rank v) :
    u = v := by
  rcases u with ⟨i,r⟩
  rcases v with ⟨j,s⟩
  have hr := rank_bound r
  have hs := rank_bound s
  unfold rank at h
  simp only at h
  have hij : i = j := by omega
  subst j
  have hrs : r = s := role_rank_injective r s (by omega)
  subst s
  rfl

theorem global_no_loops (u : GlobalVertex) : globalAdj u u = false := by
  have h : ∀ r : Role, innerAdj r r = false := by decide
  simp [globalAdj, h]

/-- Every finite subset of the chain has a vertex with at most two neighbors
    in that subset: choose its maximum-rank vertex. This version gives
    two explicit possible neighbors rather than hiding a count in a checker. -/
theorem finite_subset_two_degenerate (vs : List GlobalVertex) (hne : vs ≠ []) :
    ∃ u, u ∈ vs ∧ ∀ v, v ∈ vs → globalAdj u v = true →
      v = predOne u ∨ v = predTwo u := by
  have max_rank : ∀ (xs : List GlobalVertex), xs ≠ [] →
      ∃ u, u ∈ xs ∧ ∀ v, v ∈ xs → rank v ≤ rank u := by
    intro xs h
    induction xs with
    | nil => contradiction
    | cons a as ih =>
        by_cases he : as = []
        · subst as
          exact ⟨a, by simp, by simp⟩
        · obtain ⟨m, hm, hb⟩ := ih he
          by_cases hr : rank a ≤ rank m
          · refine ⟨m, by simp [hm], ?_⟩
            intro v hv
            rcases List.mem_cons.mp hv with hv | hv
            · simpa [hv] using hr
            · exact hb v hv
          · refine ⟨a, by simp, ?_⟩
            intro v hv
            rcases List.mem_cons.mp hv with hv | hv
            · simp [hv]
            · have hvm := hb v hv
              omega
  obtain ⟨u, hu, hmax⟩ := max_rank vs hne
  refine ⟨u, hu, ?_⟩
  intro v hv hadj
  have hle := hmax v hv
  have hne' : rank v ≠ rank u := by
    intro hr
    have he := rank_injective v u hr
    subst v
    rw [global_no_loops] at hadj
    contradiction
  exact earlier_neighbor_candidates u v hadj (by omega)

#print axioms earlier_neighbor_candidates
#print axioms finite_subset_two_degenerate
end SharpFamily

namespace SharpFamily

theorem inner_symmetric : ∀ u v : Role, innerAdj u v = innerAdj v u := by decide

theorem global_symmetric (u v : GlobalVertex) :
    globalAdj u v = globalAdj v u := by
  rcases u with ⟨i,r⟩
  rcases v with ⟨j,s⟩
  by_cases h : i = j
  · simp [globalAdj, h, inner_symmetric]
  · have h' : j ≠ i := Ne.symm h
    by_cases hi : i+1=j
    · have hj : j+1≠i := by omega
      simp [globalAdj, h, h', hi, hj]
    · by_cases hj : j+1=i
      · simp [globalAdj, h, h', hi, hj]
      · simp [globalAdj, h, h', hi, hj]

def fullMask (k : Nat) : List Mask := 15 :: List.replicate k 31

theorem full_count : ∀ k, totalCount (List.replicate k (31 : Mask)) = 5*k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : count (31 : Mask) = 5 := by decide
      simp [List.replicate_succ, totalCount, h, ih]
      omega

theorem order_of_family (k : Nat) : totalCount (fullMask k) = 5*k+4 := by
  have h : count (15 : Mask) = 4 := by decide
  simp [fullMask, totalCount, full_count, h]
  omega

theorem mask_length (k : Nat) : (fullMask k).length = k+1 := by simp [fullMask]

/-- For the finite chain of k+1 blocks (z absent from the initial square),
    the count and cluster optimum have their exact rational ratio. -/
theorem family_size_and_optimum (k : Nat) :
    totalCount (fullMask k) = 5*k+4 ∧
    (∀ b bs, (b :: bs : List Mask).length = k+1 →
      has b 4 = false → globalCluster (b :: bs) → totalCount (b :: bs) ≤ 2*(k+1))
    ∧ (∃ b bs, (b :: bs : List Mask).length = k+1 ∧
      has b 4 = false ∧ globalCluster (b :: bs) ∧ totalCount (b :: bs) = 2*(k+1)) :=
  ⟨order_of_family k, repeating_exact_cluster_number k⟩

#print axioms global_symmetric
#print axioms family_size_and_optimum
end SharpFamily

namespace SharpFamily

/-- Every rational proposed universal retention fraction p/q greater than
    2/5 is violated by an explicit member of the sharp family. The strict
    inequality is expressed without any floating point or real analysis. -/
theorem no_larger_rational_bound (p q : Nat) (h : 2*q < 5*p) :
    ∃ k : Nat, q * (2*(k+1)) < p * (5*k+4) := by
  refine ⟨2*q, ?_⟩
  have hgap : 2*q+1 ≤ 5*p := by omega
  have hm := Nat.mul_le_mul_right (2*q) hgap
  have hppos : 0 < p := by omega
  calc
    q * (2*(2*q+1)) = (2*q+1)*(2*q) := by
      simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ (5*p)*(2*q) := hm
    _ < p*(5*(2*q)+4) := by
      have he : p * (5*(2*q)) = (5*p)*(2*q) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [Nat.mul_add, he]
      omega

#print axioms no_larger_rational_bound
end SharpFamily

namespace SharpFamily

theorem at_most_two_of_choices {α : Type} (xs : List α) (hn : xs.Nodup) (a b : α)
    (h : ∀ x ∈ xs, x = a ∨ x = b) : xs.length ≤ 2 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y xs =>
      cases xs with
      | nil => simp
      | cons z xs =>
        have hxy : x ≠ y := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
        have hxz : x ≠ z := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
        have hyz : y ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [e])
        have hx := h x (by simp)
        have hy := h y (by simp)
        have hz := h z (by simp)
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
          first
          | exact False.elim (hxy (hx.trans hy.symm))
          | exact False.elim (hxz (hx.trans hz.symm))
          | exact False.elim (hyz (hy.trans hz.symm))

/-- In the standard degree-as-neighbor-count formulation, every nonempty
    finite induced subgraph of the chain has minimum degree at most two. -/
theorem finite_subset_degree_count (vs : List GlobalVertex) (hn : vs.Nodup)
    (hne : vs ≠ []) :
    ∃ u ∈ vs, (vs.filter (globalAdj u)).length ≤ 2 := by
  obtain ⟨u,hu,hc⟩ := finite_subset_two_degenerate vs hne
  refine ⟨u,hu,?_⟩
  apply at_most_two_of_choices (vs.filter (globalAdj u))
      (List.filter_sublist.nodup hn) (predOne u) (predTwo u)
  intro v hv
  have h := List.mem_filter.mp hv
  exact hc v h.1 h.2

#print axioms finite_subset_degree_count
end SharpFamily
