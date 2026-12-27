import ProductWord
namespace CycleRigidity
open Separation

def baseUniverse (m : Nat) : List (Nat × Fin 2) :=
  (List.range (2*m)).map fun k => (k/2, ⟨k%2,by omega⟩)

instance (m x y : Nat) : Decidable (Short m x y) := by
  unfold Short
  infer_instance

instance (m : Nat) (x y : Nat × Fin 2) : Decidable (baseAdj m x y) := by
  unfold baseAdj
  infer_instance

instance (m : Nat) (S : List (Nat × Fin 2)) : Decidable (P3Free (baseAdj m) S) := by
  unfold P3Free
  infer_instance

/-- Branch on whether the next vertex is selected. Pruning a noncluster
prefix is sound since the property is hereditary. -/
def checkAux (m : Nat) (P : List (Nat × Fin 2)) : List (Nat × Fin 2) → Bool
  | [] => if P.length > 6 then !decide (P3Free (baseAdj m) P) else true
  | x :: L =>
    if !decide (P3Free (baseAdj m) P) then true
    else if P.length+L.length+1≤6 then true
    else checkAux m P L && checkAux m (P++[x]) L

def capCheck (m : Nat) : Bool := checkAux m [] (baseUniverse m)

theorem checkAux_sound (m : Nat) (L P S : List (Nat × Fin 2))
    (sub : S.Sublist L) (cert : checkAux m P L = true)
    (cl : P3Free (baseAdj m) (P++S)) : (P++S).length ≤ 6 := by
  induction L generalizing P S with
  | nil =>
    have e : S=[] := by simpa using sub
    subst S
    simp [checkAux] at cert
    have cp : P3Free (baseAdj m) P := by simpa using cl
    by_cases h : P.length>6
    · simp [h,cp] at cert
      simpa using cert
    · simp; omega
  | cons x L ih =>
    have cp : P3Free (baseAdj m) P := by
      intro a ha b hb c hc ne ab bc
      exact cl a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)
          c (List.mem_append_left _ hc) ne ab bc
    rw [checkAux] at cert
    simp only [cp,decide_true,Bool.not_true,Bool.false_eq_true,if_false] at cert
    by_cases h : P.length+L.length+1≤6
    · have h2 := sub.length_le
      simp only [List.length_append,List.length_cons] at *
      omega
    · rw [if_neg h] at cert
      have both := Bool.and_eq_true_iff.mp cert
      rcases List.sublist_cons_iff.mp sub with no | ⟨R,rfl,yes⟩
      · exact ih P S no both.1 cl
      · have cl' : P3Free (baseAdj m) ((P++[x])++R) := by simpa using cl
        have h' := ih (P++[x]) R yes both.2 cl'
        simpa using h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem capCheck7 : capCheck 7 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem capCheck8 : capCheck 8 = true := by decide

theorem finite_base_capacity (m : Nat) (cert : capCheck m = true)
    (S : List (Nat × Fin 2)) (sub : S.Sublist (baseUniverse m))
    (p3 : P3Free (baseAdj m) S) : S.length≤6 := by
  simpa using checkAux_sound m (baseUniverse m) [] S sub cert (by simpa using p3)


theorem baseUniverse_cover (m : Nat) (x : Nat × Fin 2) (hx : x.1<m) :
    x ∈ baseUniverse m := by
  apply List.mem_map.mpr
  let k := 2*x.1+x.2.val
  have hc := x.2.isLt
  have kh : k<2*m := by unfold k; omega
  refine ⟨k,List.mem_range.mpr kh,?_⟩
  apply Prod.ext
  · change k/2=x.1
    unfold k
    omega
  · apply Fin.ext
    change k%2=x.2.val
    unfold k
    omega

theorem witness_base_cover (a m : Nat) (hm : 7≤m) :
    ∀ p ∈ witnesses a m, p.1 ∈ baseUniverse m ∧ p.2 < 3*a+m := by
  intro p hp
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  have hi := List.mem_range.mp hk
  refine ⟨baseUniverse_cover m _ (word_range a m (k/4) (by omega) (by omega)),?_⟩
  exact edgeVertex_range _ _ _ (by omega) (by omega) (by omega)

def baseWitness (m : Nat) := (baseUniverse m).take 6
theorem baseWitness7 : (baseWitness 7).length = 6 ∧ P3Free (baseAdj 7) (baseWitness 7) := by decide
theorem baseWitness8 : (baseWitness 8).length = 6 ∧ P3Free (baseAdj 8) (baseWitness 8) := by decide
theorem baseWitness_sub (m : Nat) : (baseWitness m).Sublist (baseUniverse m) := List.take_sublist 6 (baseUniverse m)

#print axioms baseWitness7
#print axioms baseWitness8
#print axioms witness_base_cover
#print axioms capCheck7
#print axioms capCheck8
#print axioms finite_base_capacity
end CycleRigidity
