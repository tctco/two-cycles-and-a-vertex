import GraphFinite
namespace Separation

/-- Integer formulation of the fractional clique-separation LP.
Capacity B means every independent type set has integer load at most B. -/
def TypeFeasible (h : β → β → Prop) (H : List β) (b : List β → Nat) (B : Nat) : Prop :=
  ∀ p : List β → Prop, ∀ e : DecidablePred p,
    Stable (SepAdj h id) (allCliques h H) p → @mass (List β) (allCliques h H) b p e ≤ B

noncomputable def TypeObjective (h : β → β → Prop) (H : List β) (v : β → Nat) (b : List β → Nat) : Nat :=
  total (allCliques h H) (fun Q => total Q v * b Q)

/-- Rational optimum certificate b/B: feasibility, a tight independent
set, and optimality against every integer-normalized feasible vector.
Ordinary rational LP attainment (existence of this certificate for
each real-weight objective) is not asserted by this definition. -/
structure RationalOptimum (h : β → β → Prop) (H : List β) (v : β → Nat)
    (b : List β → Nat) (B : Nat) : Prop where
  pos : 0 < B
  feasible : TypeFeasible h H b B
  tight : ∃ p : List β → Prop, ∃ e : DecidablePred p,
    Stable (SepAdj h id) (allCliques h H) p ∧ @mass (List β) (allCliques h H) b p e = B
  optimal : ∀ c C, TypeFeasible h H c C →
    B * TypeObjective h H v c ≤ C * TypeObjective h H v b

/-- Exact optimum of the original finite graph, with subsets represented
by ordered sublists of its explicit distinct vertex universe. -/
def IsClusterMax (V : List α) (adj : α → α → Prop) (w : α → Nat) (D : Nat) : Prop :=
  (∀ S, S.Sublist V → P3Free adj S → total S w ≤ D) ∧
    ∃ S, S.Sublist V ∧ P3Free adj S ∧ total S w = D

/-- Frozen graph-level upper statement: any finite first graph, any
integer nonnegative first weights, any actual cluster set in its product.
No row/fiber inputs appear. -/
theorem rational_certificate_upper {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → α → Prop) (h : β → β → Prop)
    (gs : ∀ x y, g x y → g y x) (hs : ∀ x y, h x y → h y x) (gl : ∀ x, ¬ g x x)
    (G : List α) (H : List β) (Gnd : G.Nodup) (Hnd : H.Nodup)
    (u : α → Nat) (v : β → Nat)
    (b : List β → Nat) (B D : Nat) (cert : RationalOptimum h H v b B)
    (cap : ∀ C, C.Sublist G → P3Free g C → total C u ≤ D)
    (S : List (α × β)) (sub : S.Sublist (pairList G (fun _ => H)))
    (cl : P3Free (StrongAdj g h) S) :
    B * total S (fun p => u p.1 * v p.2) ≤ D * TypeObjective h H v b := by
  have nd := sub.nodup (pairList_nodup G (fun _ => H) Gnd (fun _ _ => Hnd))
  have covG : ∀ p ∈ S, p.1 ∈ G := fun p hp =>
    ((mem_pairList G (fun _ => H) p.1 p.2).mp (sub.subset hp)).1
  have covH : ∀ p ∈ S, p.2 ∈ H := fun p hp =>
    ((mem_pairList G (fun _ => H) p.1 p.2).mp (sub.subset hp)).2
  exact graph_upper_finite g h gs hs gl G S H Gnd nd Hnd covG covH cl u v D
    (TypeObjective h H v b) B cap (fun c hc => cert.optimal c D hc)

/-- Frozen graph-level attainment statement. A specific finite unweighted
first graph (the clone graph) attains the rational LP ratio exactly, and
its original graph optimum and original product optimum are both proved. -/
theorem rational_certificate_attainment {β : Type} [DecidableEq β]
    (h : β → β → Prop) (hs : ∀ x y, h x y → h y x)
    (H : List β) (Hnd : H.Nodup) (v : β → Nat)
    (b : List β → Nat) (B : Nat) (cert : RationalOptimum h H v b B) :
    let K := allCliques h H
    let M := K.length+1
    let G := cloneList K b M
    G.Nodup ∧ G ≠ [] ∧
      IsClusterMax G (CloneAdj (SimpleSep h)) (fun _ => 1) (M*B) ∧
      IsClusterMax (pairList G (fun _ => H))
        (StrongAdj (CloneAdj (SimpleSep h)) h) (fun p => v p.2)
        (M * TypeObjective h H v b) := by
  classical
  let K := allCliques h H
  let M := K.length+1
  let G := cloneList K b M
  let g := CloneAdj (SimpleSep h)
  obtain ⟨p,e,st,opt⟩ := cert.tight
  letI : DecidablePred p := e
  have lw := @graph_lower_witness β _ h hs H Hnd v b B cert.pos cert.feasible p e st opt
  change G.Nodup ∧ G ≠ [] ∧
    (∀ T, T.Sublist G → P3Free g T → T.length ≤ M*B) ∧
    (∃ T, T.Sublist G ∧ P3Free g T ∧ T.length = M*B) ∧
    ∃ W, W.Sublist (pairList G (fun _ => H)) ∧ W.Nodup ∧
      P3Free (StrongAdj g h) W ∧ total W (fun x => v x.2) = M * TypeObjective h H v b at lw
  obtain ⟨nd,ne,cap,⟨A,asub,acl,ae⟩,W,wsub,wn,wcl,we⟩ := lw
  have gsym : ∀ x y, g x y → g y x := fun x y => simpleSep_symm h hs x.1 y.1
  have gloop : ∀ x, ¬ g x x := fun x => simpleSep_loopless h x.1
  have cap' : ∀ C, C.Sublist G → P3Free g C → total C (fun _ => 1) ≤ M*B := by
    intro C csub ccl
    rw [total_ones]
    exact cap C csub ccl
  refine ⟨nd,ne,⟨cap',A,asub,acl,by rw [total_ones,ae]⟩,?_⟩
  refine ⟨?_,W,wsub,wcl,we⟩
  intro S ssub scl
  have bound := rational_certificate_upper g h gsym hs gloop G H nd Hnd (fun _ => 1)
    v b B (M*B) cert cap' S ssub scl
  simp only [Nat.one_mul] at bound
  have rew : M * B * TypeObjective h H v b = B * (M * TypeObjective h H v b) := by
    rw [Nat.mul_comm M B,Nat.mul_assoc]
  rw [rew] at bound
  exact Nat.le_of_mul_le_mul_left bound cert.pos

#print axioms rational_certificate_upper
#print axioms rational_certificate_attainment

/-- A finite rational dual-cover certificate implies the universally
quantified optimality condition, by summing the stable-set constraints.
The masks represent stable sets of clique types, and r is the integer
coefficient of each constraint. E is their positive common denominator. -/
theorem rational_optimum_from_cover {β : Type}
    (h : β → β → Prop) (H : List β) (v : β → Nat)
    (b : List β → Nat) (B : Nat) (Bpos : 0 < B)
    (feas : TypeFeasible h H b B)
    (tight : ∃ p : List β → Prop, ∃ e : DecidablePred p,
      Stable (SepAdj h id) (allCliques h H) p ∧ @mass (List β) (allCliques h H) b p e = B)
    (F : List (List β → Bool)) (r : (List β → Bool) → Nat)
    (E : Nat) (Epos : 0 < E)
    (stable : ∀ p ∈ F, Stable (SepAdj h id) (allCliques h H) (fun Q => p Q = true))
    (cover : ∀ Q ∈ allCliques h H,
      E * total Q v ≤ total F (fun p => if p Q then r p else 0))
    (optEq : B * total F r = E * TypeObjective h H v b) :
    RationalOptimum h H v b B := by
  refine ⟨Bpos,feas,tight,?_⟩
  intro c C cf
  let K := allCliques h H
  have lower : E * TypeObjective h H v c ≤
      total K (fun Q => total F (fun p => if p Q then r p else 0) * c Q) := by
    unfold TypeObjective
    rw [← total_scale]
    apply total_mono
    intro Q hQ
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right (c Q) (cover Q hQ)
  have expand : total K (fun Q => total F (fun p => if p Q then r p else 0) * c Q) =
      total F (fun p => r p * mass K c (fun Q => p Q = true)) := by
    have eq : total K (fun Q => total F (fun p => if p Q then r p else 0) * c Q) =
        total K (fun Q => total F (fun p => if p Q then r p * c Q else 0)) := by
      apply total_congr_mem
      intro Q hQ
      rw [Nat.mul_comm (total F _) (c Q), ← total_scale]
      apply total_congr_mem
      intro p hp
      by_cases ph : p Q = true <;> simp [ph,Nat.mul_comm]
    rw [eq,total_swap]
    apply total_congr_mem
    intro p hp
    unfold mass
    rw [← total_scale]
    apply total_congr_mem
    intro Q hQ
    by_cases ph : p Q = true <;> simp [ph]
  have upper : total F (fun p => r p * mass K c (fun Q => p Q = true)) ≤ C * total F r := by
    rw [← total_scale]
    apply total_mono
    intro p hp
    rw [Nat.mul_comm C (r p)]
    exact Nat.mul_le_mul_left (r p) (cf (fun Q => p Q = true) _ (stable p hp))
  rw [expand] at lower
  have both := Nat.le_trans lower upper
  have multiplied := Nat.mul_le_mul_left B both
  have leftEq : B * (E * TypeObjective h H v c) = E * (B * TypeObjective h H v c) := by
    rw [← Nat.mul_assoc,Nat.mul_comm B E,Nat.mul_assoc]
  have rightEq : B * (C * total F r) = E * (C * TypeObjective h H v b) := by
    rw [← Nat.mul_assoc,Nat.mul_comm B C,Nat.mul_assoc,optEq,← Nat.mul_assoc,Nat.mul_comm C E,Nat.mul_assoc]
  rw [leftEq,rightEq] at multiplied
  exact Nat.le_of_mul_le_mul_left multiplied Epos

#print axioms rational_optimum_from_cover
end Separation
