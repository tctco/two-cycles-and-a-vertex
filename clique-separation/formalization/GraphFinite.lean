import GraphWitness
namespace Separation

/-- A list of distinct selected vertices may be put into the canonical
order of the finite vertex universe without changing its total. -/
theorem canonical_selection_score [DecidableEq α] (L T : List α)
    (ndL : L.Nodup) (ndT : T.Nodup) (cover : ∀ x ∈ T, x ∈ L) (w : α → Nat) :
    total T w = total (L.filter fun x => decide (x ∈ T)) w := by
  have exp : total T w = total T (fun x => total L (fun y => if x = y then w x else 0)) := by
    apply total_congr_mem
    intro x hx
    rw [total_indicator L x _ ndL, if_pos (cover x hx)]
  rw [exp,total_swap]
  have each (y : α) :
      total T (fun x => if x = y then w x else 0) = if y ∈ T then w y else 0 := by
    have eq : (fun x => if x = y then w x else 0) =
      (fun x => if y = x then w y else 0) := by
      funext x
      by_cases he : x = y
      · subst x; simp
      · simp [he,Ne.symm he]
    rw [eq,total_indicator T y _ ndT]
  have eq2 : total L (fun y => total T (fun x => if x = y then w x else 0)) =
      total L (fun y => if y ∈ T then w y else 0) := by
    apply total_congr_mem
    intro y hy
    exact each y
  rw [eq2,total_filter]

theorem finite_selection_capacity [DecidableEq α] (G T : List α)
    (g : α → α → Prop) (u : α → Nat) (D : Nat)
    (Gnd : G.Nodup) (Tnd : T.Nodup)
    (cover : ∀ x ∈ T, x ∈ G) (cl : P3Free g T)
    (cap : ∀ C, C.Sublist G → P3Free g C → total C u ≤ D) :
    total T u ≤ D := by
  rw [canonical_selection_score G T Gnd Tnd cover u]
  apply cap _ List.filter_sublist
  intro x hx y hy z hz neq xy yz
  exact cl x (of_decide_eq_true (List.mem_filter.mp hx).2)
    y (of_decide_eq_true (List.mem_filter.mp hy).2)
    z (of_decide_eq_true (List.mem_filter.mp hz).2) neq xy yz

theorem actualRows_base_cover (g : α → α → Prop) (h : β → β → Prop)
    (S : List (α × β)) (G : List α) (H : List β)
    (cover : ∀ p ∈ S, p.1 ∈ G) (r : RowUnit α β (List (α × β))) (hr : r ∈ actualRows g h S H) :
    r.base ∈ G := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,hp,eq⟩ := (mem_rowKeys g h S k).mp hk
  have base : p.1 = k.1 := congrArg Prod.fst eq
  simpa [canonicalUnit,← base] using cover p hp

/-- The original-graph upper bound with an explicit finite base vertex
universe, rather than a capacity over every vertex of an ambient type. -/
theorem graph_upper_finite {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → α → Prop) (h : β → β → Prop)
    (gs : ∀ x y, g x y → g y x) (hs : ∀ x y, h x y → h y x) (gl : ∀ x, ¬ g x x)
    (G : List α) (S : List (α × β)) (H : List β)
    (Gnd : G.Nodup) (Snd : S.Nodup) (Hnd : H.Nodup)
    (coverG : ∀ p ∈ S, p.1 ∈ G) (coverH : ∀ p ∈ S, p.2 ∈ H)
    (cl : P3Free (StrongAdj g h) S)
    (u : α → Nat) (v : β → Nat) (D N T : Nat)
    (cap : ∀ C, C.Sublist G → P3Free g C → total C u ≤ D)
    (dualBound : ∀ b : List β → Nat,
      (∀ p : List β → Prop, ∀ e : DecidablePred p,
        Stable (SepAdj h id) (allCliques h H) p → @mass (List β) (allCliques h H) b p e ≤ D) →
      T * total (allCliques h H) (fun Q => total Q v * b Q) ≤ D * N) :
    T * total S (fun p => u p.1 * v p.2) ≤ D * N := by
  classical
  let L := actualRows g h S H
  let K := allCliques h H
  let ty : RowUnit α β (List (α × β)) → List β := fun r => r.members
  have valid := actualRows_valid g h gs hs S H cl
  have kd := actualRows_distinct g h S H
  have cov : ∀ r ∈ L, ty r ∈ K := actualRows_type_cover g h gs hs S H cl coverH
  let b := fun Q => total L (fun r => if ty r = Q then u r.base else 0)
  have loadcap : ∀ p : List β → Prop, ∀ e : DecidablePred p,
      Stable (SepAdj h id) K p → @mass (List β) K b p e ≤ D := by
    intro p e st
    change mass K (fun Q => total L (fun r => if ty r = Q then u r.base else 0)) p ≤ D
    rw [mass_from_load K L ty (fun r => u r.base) p (allCliques_nodup h H) cov]
    let F := L.filter (fun r => decide (p (ty r)))
    have fm : ∀ r ∈ F, r ∈ L ∧ p (ty r) := by
      intro r hr
      simpa [F] using hr
    have vf : ValidUnits g h F := by
      intro r hr s hs' x hx y hy
      exact valid r (fm r hr).1 s (fm s hs').1 x hx y hy
    have kf : F.Pairwise (fun r s => (r.base,r.label) ≠ (s.base,s.label)) := kd.filter _
    have tf : F.Pairwise (fun r s => Touch h r.members s.members) := by
      apply List.Pairwise.imp_of_mem _ kf
      intro r s hr hs' _
      have hh := st (ty r) (cov r (fm r hr).1) (ty s) (cov s (fm s hs').1)
        (fm r hr).2 (fm s hs').2
      exact Classical.byContradiction hh
    let C := F.map (fun r => (r.base,r.label))
    have lc : LabeledCluster g C := project_touching g h F vf kf tf
    let B := C.map Prod.fst
    have Bnd : B.Nodup := labeled_projection_nodup g C lc
    have Bcl : P3Free g B := labeled_projection_cluster g gs gl C lc
    have Bcov : ∀ x ∈ B, x ∈ G := by
      intro x hx
      obtain ⟨c,hc,ec⟩ := List.mem_map.mp hx
      obtain ⟨r,hr,er⟩ := List.mem_map.mp hc
      have hrG := actualRows_base_cover g h S G H coverG r (fm r hr).1
      have eBase := congrArg Prod.fst er
      exact (eBase.trans ec) ▸ hrG
    have bb := finite_selection_capacity G B g u D Gnd Bnd Bcov Bcl cap
    simpa [B,C,total,List.map_map,Function.comp_def,F] using bb
  have bound := dualBound b loadcap
  have obj := load_objective K L ty (fun r => u r.base) (fun Q => total Q v) (allCliques_nodup h H) cov
  change total K (fun Q => total Q v * b Q) = total L (fun r => u r.base * total r.members v) at obj
  rw [obj,actualRows_score g h S H Snd Hnd coverH u v] at bound
  exact bound

#print axioms graph_upper_finite
end Separation
