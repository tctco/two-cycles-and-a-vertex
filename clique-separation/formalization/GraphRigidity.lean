import GraphRows
import CycleRigidity
namespace CycleRigidity
open Separation

/-- Four vertices with all edges absent except possibly the endpoints
form a cluster graph. -/
theorem four_cluster (g : α → α → Prop) (a b c d : α)
    (sym : ∀ x y, g x y → g y x)
    (loopless : ∀ x, ¬ g x x)
    (ab : ¬ g a b) (ac : ¬ g a c) (bc : ¬ g b c)
    (bd : ¬ g b d) (cd : ¬ g c d) :
    P3Free g [a,b,c,d] := by
  have ba : ¬g b a := fun e => ab (sym _ _ e)
  have ca : ¬g c a := fun e => ac (sym _ _ e)
  have cb : ¬g c b := fun e => bc (sym _ _ e)
  have db : ¬g d b := fun e => bd (sym _ _ e)
  have dc : ¬g d c := fun e => cd (sym _ _ e)
  intro x hx y hy z hz neq xy yz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first | contradiction | exact False.elim (loopless _ xy) | exact False.elim (loopless _ yz)

theorem no_periodic_three_cluster (g : α → α → Prop)
    (sym : ∀ x y, g x y → g y x) (loopless : ∀ x, ¬ g x x)
    (cap : ∀ S : List α, S.Nodup → P3Free g S → S.length ≤ 3)
    (n : Nat) (hn : n % 3 ≠ 0) (f : Nat → α)
    (pn : ∀ i, f (i+n) = f i)
    (one : ∀ i, f i ≠ f (i+1) ∧ ¬ g (f i) (f (i+1)))
    (two : ∀ i, f i ≠ f (i+2) ∧ ¬ g (f i) (f (i+2))) : False := by
  have period : ∀ i, f (i+3) = f i := by
    intro i
    apply Classical.byContradiction
    intro neq
    have ab := one i
    have ac := two i
    have bc := one (i+1)
    have bd := two (i+1)
    have cd := one (i+2)
    have e1 : i+1+1=i+2 := by omega
    have e2 : i+1+2=i+3 := by omega
    have e3 : i+2+1=i+3 := by omega
    rw [e1] at bc
    rw [e2] at bd
    rw [e3] at cd
    have nd : [f i,f (i+1),f (i+2),f (i+3)].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      exact ⟨fun h => h.elim ab.1 (fun h => h.elim ac.1 (fun e => neq e.symm)),
        fun h => h.elim bc.1 bd.1, cd.1, fun h => h⟩
    have h := cap _ nd (four_cluster g _ _ _ _ sym loopless ab.2 ac.2 bc.2 bd.2 cd.2)
    simp at h
  exact (one 0).1 (coprime_three_period_constant f n hn period pn 0 1)

#print axioms four_cluster
#print axioms no_periodic_three_cluster
end CycleRigidity
